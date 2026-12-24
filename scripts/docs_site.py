# Copyright (c) 2026 Tony Yan. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Finishes the documentation website that doc-gen4 makes of this library.

doc-gen4 would also document everything the library imports, which is all of Mathlib. Here it documents
this library alone, and names from elsewhere link to the documentation or the source of their own project.

    lake env lean --run scripts/AgentDocs.lean --site build/site.json
    (doc-gen4 single, for every module, see .github/workflows/docs-site.yml)
    python3 scripts/docs_site.py links  build     # before `doc-gen4 fromDb`
    python3 scripts/docs_site.py finish build     # after it; the site is build/doc

The front page is the README, with the names in it linked to their statements.

The same file is used in physlib_ColdAtoms, physlib_QuantumMechanics, physlib_QuantumOptics and
physlib_Relativity.
"""

import html
import json
import pathlib
import re
import sqlite3
import subprocess
import sys
from urllib.parse import quote, unquote

MATHLIB = "https://leanprover-community.github.io/mathlib4_docs/"
# Top-level modules whose source is linked at the pinned commit, by package.
SOURCES = {"Physlib": "Physlib", "PhyslibAlpha": "Physlib", "QuantumInfo": "Physlib", "TauCeti": "TauCeti"}
# Libraries with a website like this one.
SITES = {"PhyslibQuantumMechanics": "https://tonyxtyan.github.io/physlib_QuantumMechanics/"}

STYLE = """
/* Added by scripts/docs_site.py */
/* Implicit and instance arguments can be hypotheses, so they stay readable. */
.decl_header:not(:hover) .impl_arg, .constructor:not(:hover) .impl_arg,
.structure_field_info:not(:hover) .impl_arg { opacity: 80%; }
header h1 a { color: var(--text-color) !important; }
main.front { padding: 0 1ex; margin-bottom: 4em; overflow-wrap: break-word; }
main.front h2 { margin: 2.2rem 0 .6rem; }
main.front h3 { margin: 1.8rem 0 .4rem; }
main.front table { border-collapse: collapse; width: 100%; font-size: 92%; margin: 1em 0; }
main.front th, main.front td { border-top: 1px solid var(--hamburger-border-color); padding: .6em .8em .6em 0;
  text-align: left; vertical-align: top; }
main.front th { border-top: 0; }
main.front td:nth-child(1) { width: 46%; }
main.front td:nth-child(2) { width: 32%; }
main.front td:nth-child(2) a { display: inline-block; max-width: 100%; }
main.front code { overflow-wrap: break-word; }
main.front td { word-break: break-word; }
main.front summary { cursor: pointer; }
main.front .lead { border-left: 4px solid var(--link-color); padding: .2em 0 .2em 1em; }
main.front nav { all: unset; }
@media screen and (max-width: 700px) {
  main.front table, main.front tbody, main.front tr, main.front td { display: block; width: auto !important; }
  main.front thead { display: none; }
  main.front td { border-top: 0; padding: .2em 0; }
  main.front tr { border-top: 1px solid var(--hamburger-border-color); padding: .8em 0; }
}
"""


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.strip()


class Site:
    def __init__(self, build):
        self.build = pathlib.Path(build)
        data = json.loads((self.build / "site.json").read_text())
        self.lib = data["library"]
        self.lean = data["lean"]
        self.modules = dict(data["modules"])
        self.kinds = {n: k for n, k, _ in data["declarations"]}
        self.home = {n: m for n, _, m in data["declarations"]}
        self.external = {n: (m, line) for n, m, line in data["external"]}
        remote = run("git", "remote", "get-url", "origin").removesuffix(".git")
        self.repo = re.sub(r"^git@github\.com:", "https://github.com/", remote)
        self.name = self.repo.rsplit("/", 1)[1]
        self.commit = run("git", "rev-parse", "HEAD")
        manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
        self.packages = {p["name"]: (p["url"].removesuffix(".git"), p["rev"]) for p in manifest["packages"]}

    def own(self, module):
        return module == self.lib or module.startswith(self.lib + ".")

    def outside(self, module, name=None):
        """The address of a declaration or a module of another project."""
        root = module.split(".")[0]
        path = module.replace(".", "/")
        if root in SOURCES:
            url, rev = self.packages[SOURCES[root]]
            line = self.external.get(name, (None, 0))[1]
            return f"{url}/blob/{rev}/{path}.lean" + (f"#L{line}" if line else "")
        base = SITES.get(root, MATHLIB)
        return f"{base}find/?pattern={quote(name)}#doc" if name else f"{base}{path}.html"

    # Before `fromDb`

    def links(self):
        """Tells doc-gen4 where the names from other projects live, so that it links them."""
        db = sqlite3.connect(self.build / "api-docs.db")
        rows = db.execute("SELECT importer, imported FROM module_imports").fetchall()
        elsewhere = {}
        for importer, imported in rows:
            if not self.own(imported):
                elsewhere.setdefault(importer, []).append(imported)
        (self.build / "imports.json").write_text(json.dumps(elsewhere))
        for imported in {i for v in elsewhere.values() for i in v}:
            # an import that is not in the database would be documented too, and fail
            db.execute("DELETE FROM module_imports WHERE imported = ?", (imported,))
        for m in {m for m, _ in self.external.values()}:
            db.execute("INSERT OR IGNORE INTO modules (name, source_url) VALUES (?, '')", (m,))
        for i, (n, (m, _)) in enumerate(self.external.items()):
            db.execute(
                "INSERT OR IGNORE INTO name_info (module_name, position, kind, name, type, sorried, render)"
                " VALUES (?, ?, 'theorem', ?, x'', 0, 0)", (m, i, n))
        db.commit()

    # After `fromDb`

    def relink(self, text, up):
        def one(m):
            path, frag = m[1], html.unescape(m[2] or "")
            module = path.replace("/", ".")
            if self.own(module) or "." not in module and module not in self.roots:
                return m[0]
            return f'href="{html.escape(self.outside(module, frag or None))}"'
        return re.sub(r'href="(?:\.{1,2}/)*((?:[^"#:?./]+/)*[^"#:?./]+)\.html(?:#([^"]*))?"', one, text)

    def finish(self):
        doc = self.build / "doc"
        elsewhere = json.loads((self.build / "imports.json").read_text())
        self.roots = {m.split(".")[0] for m, _ in self.external.values()}
        self.roots |= {i.split(".")[0] for v in elsewhere.values() for i in v}
        for page in sorted(doc.rglob("*.html")):
            rel = page.relative_to(doc)
            up = "../" * (len(rel.parts) - 1) or "./"
            text = self.relink(page.read_text(), up)
            text = text.replace("<span>Documentation</span>", f'<span><a href="{up}">{self.name}</a></span>')
            module = ".".join(rel.with_suffix("").parts)
            if module in elsewhere:
                items = "".join(f'<li><a href="{html.escape(self.outside(i))}">{html.escape(i)}</a></li>'
                                for i in sorted(elsewhere[module]))
                text = re.sub(r"(<summary>Imports</summary>\s*<ul>)", lambda m: m[1] + items, text, count=1)
            page.write_text(text)
        nav = doc / "navbar.html"
        text = nav.read_text().replace("General documentation", "This site").replace(">index<", ">Overview<")
        text = re.sub(r'<div class="nav_link"><a href="[^"]*(?:tactics|foundational_types)\.html">[^<]*</a></div>',
                      "", text)
        nav.write_text(text)
        with open(doc / "style.css", "a") as f:
            f.write(STYLE)
        self.front(doc)
        (doc / "llms.txt").write_text(self.llms())
        (doc / ".nojekyll").touch()
        self.check(doc)

    def front(self, doc):
        page = doc / "index.html"
        text = page.read_text()
        body, blurb = self.readme()
        thms = sum(k == "theorem" for k in self.kinds.values())
        lead = (f'<p class="lead">{thms} theorems and {len(self.kinds) - thms} definitions in '
                f"{len(self.modules)} files, checked by Lean {html.escape(self.lean)}. Search by name at the top"
                + ", or browse the files in the menu. Each page shows the statement as Lean prints it, with all of "
                "its hypotheses. <b>That statement is what is proved</b>; the text beside it is a summary. "
                f'The same reference as plain text, for AI agents: <a href="{self.repo}/blob/main/docs/README.md">'
                f"docs/README.md</a>.</p>")
        body = re.sub(r"(</h1>)", lambda m: m[1] + lead, body, count=1)
        foot = (f'<hr><p>Made from commit <a href="{self.repo}/tree/{self.commit}">{self.commit[:7]}</a> with '
                '<a href="https://github.com/leanprover/doc-gen4">doc-gen4</a>.</p>')
        text = re.sub(r"<main>.*?</main>", lambda _: f'<main class="front">{body}{foot}</main>', text, flags=re.S)
        text = re.sub(r"<title>.*?</title>", lambda _: f"<title>{self.name}: Lean documentation</title>"
                      f'<meta name="description" content="{html.escape(blurb)}">', text, flags=re.S)
        text = re.sub(r'(<h2 class="header_filename[^>]*>).*?(</h2>)', r"\1Overview\2", text, flags=re.S)
        page.write_text(text)

    def readme(self):
        from markdown_it import MarkdownIt
        md = MarkdownIt("commonmark", {"html": True}).enable("table")
        out = md.render(pathlib.Path("README.md").read_text())
        # the line of the README that sends readers here
        site = f"https://tonyxtyan.github.io/{self.name}/"
        out = re.sub(r"<p>(?:(?!</p>).)*?" + re.escape(site) + r".*?</p>\n?", "", out, count=1, flags=re.S)
        slugs = {}

        def heading(m):
            plain = html.unescape(re.sub(r"<[^>]*>", "", m[2]))
            slug = re.sub(r"[^\w\- ]", "", plain.lower()).strip().replace(" ", "-")
            n = slugs.get(slug, 0)
            slugs[slug] = n + 1
            return f'<h{m[1]} id="{slug}{f"-{n}" if n else ""}">{m[2]}</h{m[1]}>'
        out = re.sub(r"<h([1-6])>(.*?)</h\1>", heading, out, flags=re.S)
        # files of the repository
        out = re.sub(r'href="(?!https?:|#)([^"]+)"', lambda m: f'href="{self.repo}/blob/main/{m[1]}"', out)
        self.unresolved = []
        folder = [""]

        def piece(m):
            """Works through the text in order, to know which folder a table is about."""
            if m[1]:
                found = re.findall(r"<code>([A-Z]\w*)/</code>", m[1])
                folder[0] = found[0] if len(found) == 1 else ""
                return m[0]
            return self.cell(m[0], folder[0])
        out = re.sub(r"<p>(Files in .*?)</p>|<td>.*?</td>", piece, out, flags=re.S)
        first = re.search(r"<p>(.*?)</p>", out, flags=re.S)
        blurb = " ".join(html.unescape(re.sub(r"<[^>]*>", "", first[1])).split())
        return out, blurb[:297].rsplit(" ", 1)[0] + "…" if len(blurb) > 300 else blurb

    def cell(self, text, folder):
        """Links the declarations and files that a table cell names."""
        spans = [html.unescape(s) for s in re.findall(r"<code>([^<]*)</code>", text)]
        files = [s for s in spans if self.file(s, folder)]

        def one(m):
            s = html.unescape(m[1])
            if module := self.file(s, folder):
                return f'<a href="./{module.replace(".", "/")}.html">{m[0]}</a>'
            if not re.fullmatch(r"[^\W\d][\w'.!?₀-₉]*", s):
                return m[0]
            hits = [n for n in self.home if n == s or n.endswith("." + s)]
            if len(hits) > 1:
                near = {self.file(f, folder) for f in files}
                hits = [n for n in hits if self.home[n] in near] or \
                       [n for n in hits if folder and f".{folder}." in self.home[n]] or hits
            if len(hits) != 1:
                if len(s) > 2 and ("_" in s or len(hits) > 1):
                    self.unresolved.append((s, len(hits)))
                return m[0]
            n = hits[0]
            shown = re.sub(r"([_])", r"\1<wbr>", m[0])  # where a long name may break
            return f'<a href="./{self.home[n].replace(".", "/")}.html#{quote(n)}">{shown}</a>'
        return re.sub(r"<code>([^<]*)</code>", one, text)

    def file(self, s, folder):
        if not re.fullmatch(r"[A-Z]\w*(/[A-Z]\w*)*", s):
            return None
        for stem in (s, f"{folder}/{s}"):
            module = f"{self.lib}.{stem.replace('/', '.')}"
            if ("/" in stem) and module in self.modules:
                return module
        return None

    def llms(self):
        raw = self.repo.replace("github.com", "raw.githubusercontent.com") + "/main/docs"
        return (f"# {self.name}\n\n> Lean 4 library. This website is made for people; the same reference as plain "
                f"text is in the repository.\n\n- [Index]({raw}/README.md): start here\n"
                f"- [All declarations]({raw}/declarations.tsv): name, kind, page, source, summary\n"
                f"- [Source]({self.repo})\n")

    def check(self, doc):
        """Fails if a link inside the site leads nowhere."""
        ids, bad = {}, set()
        pages = {p.resolve(): p.read_text() for p in doc.rglob("*.html")}
        for p, text in pages.items():
            ids[p] = {html.unescape(i) for i in re.findall(r'\bid="([^"]*)"', text)}
        for p, text in pages.items():
            for href in re.findall(r'<a [^>]*?href="([^"]*)"', text):
                href = html.unescape(href)
                if re.match(r"[a-z]+:", href):
                    continue
                path, _, frag = href.partition("#")
                target = (p.parent / path.partition("?")[0]).resolve() if path else p
                if target.is_dir():
                    target /= "index.html"
                if target not in ids and not target.exists():
                    bad.add((str(p.relative_to(doc.resolve())), href))
                elif frag not in ("", "top") and target in ids and unquote(frag) not in ids[target]:
                    bad.add((str(p.relative_to(doc.resolve())), href))
        for s, n in self.unresolved:
            print(f"README name without a link: {s} ({n} matches)")
        for b in sorted(bad)[:40]:
            print("broken link:", *b)
        print(f"{len(pages)} pages, {len(bad)} broken links")
        if bad:
            sys.exit(1)


if __name__ == "__main__":
    step, build = sys.argv[1:]
    {"links": Site.links, "finish": Site.finish}[step](Site(build))
