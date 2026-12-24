/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
Writes `docs/`: the plain-text reference of the library, for AI agents and for `grep`.

    lake build && lake env lean --run scripts/AgentDocs.lean

Everything is read from the compiled library: statements are printed by Lean with every variable and
hypothesis, and prose is copied from the docstrings. Nothing in `docs/` is written by hand. CI runs this
script and fails if the result differs from what is committed. Line numbers are left out on purpose, so
that a change to a proof alone does not change `docs/`.

With `--site FILE` it writes no text, but the data that `scripts/docs_site.py` needs for the links of the
website, which is made from the same compiled library.

The same file is used in physlib_ColdAtoms, physlib_QuantumMechanics, physlib_QuantumOptics and
physlib_Relativity.
-/

open Lean Meta System

/-- The library is the one `lean_lib` of `lakefile.toml`. -/
def libraryName : IO Name := do
  let lines := (← IO.FS.lines "lakefile.toml").toList
  let rec go : List String → Option String
    | [] => none
    | l :: ls => if l.trimAscii.toString == "[[lean_lib]]" then
        ls.findSome? fun l => match l.splitOn "\"" with
          | [k, v, _] => if k.startsWith "name" then some v else none
          | _ => none
      else go ls
  match go lines with
  | some n => return n.toName
  | none => throw <| IO.userError "no [[lean_lib]] with a name in lakefile.toml"

structure Entry where
  name : Name
  kind : String
  line : Nat
  doc : String
  signature : String
  hypotheses : Array String
  source : Option String
  deriving Inhabited

def squeeze (s : String) : String :=
  " ".intercalate <| (s.split Char.isWhitespace).toStringList.filter (· ≠ "")

/-- First sentence of a docstring, on one line. -/
def summary (doc : String) : String := Id.run do
  let para := squeeze ((doc.trimAscii.toString.splitOn "\n\n").headD "")
  let parts := para.splitOn ". "
  if parts.length ≤ 1 then return para
  return parts.head! ++ "."

def slashes (m : Name) : String := "/".intercalate (m.components.map (·.toString (escape := false)))

/-- Declarations that a reader of the source would look for. -/
def wanted (env : Environment) (c : ConstantInfo) : MetaM Bool := do
  let n := c.name
  if n.isInternalDetail || isPrivateName n then return false
  if (declRangeExt.find? env n).isNone then return false
  if isAuxRecursor env n || isNoConfusion env n || (← isMatcher n) then return false
  if env.isProjectionFn n then return false
  match c with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false
  | _ => return true

def kindOf (env : Environment) (c : ConstantInfo) : MetaM String := do
  if ← isInstance c.name then return "instance"
  match c with
  | .thmInfo _ => return "theorem"
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | .inductInfo _ =>
    if isClass env c.name then return "class"
    return if isStructure env c.name then "structure" else "inductive"
  | .defnInfo d => return if d.hints.isAbbrev then "abbrev" else "def"
  | _ => return "constant"

/-- Every argument that is a proposition, named or not, instance arguments included. -/
def hypothesesOf (type : Expr) : MetaM (Array String) :=
  forallTelescope type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless ← isProp d.type do continue
      let t := squeeze (toString (← ppExpr d.type))
      out := out.push <|
        if d.binderInfo.isInstImplicit then s!"[{t}]"
        else if d.userName.hasMacroScopes then t
        else s!"{d.userName} : {t}"
    return out

def entryOf (lines : Array String) (c : ConstantInfo) : MetaM Entry := do
  let env ← getEnv
  let some r := declRangeExt.find? env c.name | unreachable!
  let kind ← kindOf env c
  let sig ← PrettyPrinter.ppSignature c.name
  let isThm := c matches .thmInfo _
  let src := "\n".intercalate (lines.extract (r.range.pos.line - 1) r.range.endPos.line).toList
  return {
    name := c.name, kind, line := r.range.pos.line
    doc := ((← findDocString? env c.name).getD "").trimAscii.toString
    signature := (sig.fmt.pretty 100)
    hypotheses := ← if isThm then hypothesesOf c.type else pure #[]
    source := if isThm then none else some src }

/-- The source of a definition without its docstring, which is printed above it. -/
def dropDoc (s : String) : String :=
  if s.trimAscii.startsWith "/--" then
    match s.splitOn "-/" with
    | _ :: rest => ("-/".intercalate rest).trimAscii.toString
    | [] => s
  else s

/-- Puts headings of a comment below the headings of the page: `top` is the smallest number of `#`.
Code blocks are left alone. -/
def demote (top : Nat) (s : String) : String := Id.run do
  let mut code := false
  let mut out := #[]
  for l in s.trimAscii.toString.splitOn "\n" do
    if l.startsWith "```" then code := !code
    let level := (l.takeWhile (· == '#')).toString.length
    out := out.push <| if code || level == 0 then l
      else "".pushn '#' (max top (level + top - 2)) ++ (l.drop level).toString
  return "\n".intercalate out.toList

def Entry.render (e : Entry) : String := Id.run do
  let mut s := s!"### `{e.name}`\n\n"
  unless e.doc.isEmpty do s := s ++ demote 4 e.doc ++ "\n\n"
  s := s ++ s!"```lean\n{e.kind} {e.signature}\n```\n"
  unless e.hypotheses.isEmpty do
    s := s ++ "\nHypotheses:\n\n" ++ String.join (e.hypotheses.toList.map fun h => s!"- `{h}`\n")
  if let some src := e.source then
    s := s ++ s!"\nDefinition:\n\n```lean\n{dropDoc src}\n```\n"
  return s

structure Page where
  module : Name
  title : String
  entries : Array Entry
  text : String

def pageOf (m : Name) (idx : Nat) : MetaM Page := do
  let env ← getEnv
  let file := slashes m ++ ".lean"
  let lines ← IO.FS.lines file
  let mut entries := #[]
  for n in env.header.moduleData[idx]!.constNames do
    let some c := env.find? n | continue
    unless ← wanted env c do continue
    let e ← entryOf lines c
    -- instances made by `deriving` have no text of their own
    if (e.source.getD "").trimAscii.startsWith "deriving" then continue
    entries := entries.push e
  entries := entries.qsort fun a b =>
    a.line < b.line || (a.line == b.line && a.name.toString < b.name.toString)
  let mdocs := (getModuleDoc? env m).getD #[]
  let title := (mdocs.findSome? fun d => (d.doc.splitOn "\n").findSome? fun l =>
    if l.trimAscii.startsWith "# " then some (l.trimAscii.toString.drop 2).trimAscii.toString else none).getD
    (m.componentsRev.head!.toString)
  let up := String.join (m.components.map fun _ => "../")
  let mut s := s!"# {title}\n\nModule `{m}`, source [`{file}`]({up}{file}).\n"
  let mut i := 0
  for d in mdocs do
    while i < entries.size && entries[i]!.line < d.declarationRange.pos.line do
      s := s ++ "\n" ++ entries[i]!.render; i := i + 1
    let body := "\n".intercalate <| (d.doc.splitOn "\n").filter fun l => l.trimAscii.toString != s!"# {title}"
    let body := demote 2 body
    unless body.isEmpty do s := s ++ s!"\n{body}\n"
  for e in entries.extract i entries.size do s := s ++ "\n" ++ e.render
  return { module := m, title, entries, text := s }

def count (n : Nat) (one : String) : String := if n == 1 then s!"1 {one}" else s!"{n} {one}s"

def indexOf (lib : Name) (pages : Array Page) : String := Id.run do
  let all := pages.flatMap (·.entries)
  let thms := (all.filter (·.kind == "theorem")).size
  let mut s := s!"# {lib}: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
{count thms "theorem"} and {count (all.size - thms) "definition"} (with structures and instances) in
{count pages.size "file"}.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn \"Real.sqrt\" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**
"
  let mut folder := "?"
  for p in pages do
    let parts := (p.module.components.drop 1).dropLast.map (·.toString)
    let f := "/".intercalate parts
    if f != folder then
      folder := f
      s := s ++ (if f.isEmpty then "\n" else s!"\n`{f}/`\n\n")
    let t := (p.entries.filter (·.kind == "theorem")).size
    s := s ++ s!"- [{p.title}]({slashes p.module}.md): `{p.module}`, {count t "theorem"}, {count (p.entries.size - t) "definition"}\n"
  return s

def tsv (pages : Array Page) : String := Id.run do
  let mut s := "name\tkind\tpage\tsource\tsummary\n"
  for p in pages do
    for e in p.entries do
      let f := slashes p.module
      s := s ++ s!"{e.name}\t{e.kind}\tdocs/{f}.md\t{f}.lean\t{summary e.doc}\n"
  return s

/-- For the website: where each constant that the statements mention is declared. -/
def siteData (lib : Name) (mods : Array (Name × Nat)) (pages : Array Page) : MetaM Json := do
  let env ← getEnv
  let mut seen : NameSet := {}
  for (_, idx) in mods do
    for c in env.header.moduleData[idx]!.constants do
      seen := c.type.getUsedConstants.foldl .insert seen
      unless c matches .thmInfo _ do
        if let some v := c.value? then seen := v.getUsedConstants.foldl .insert seen
  let mut ext : Array Json := #[]
  for n in seen.toList do
    if n.isInternalDetail || isPrivateName n then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if lib.isPrefixOf m then continue
    let line := ((declRangeExt.find? env n).map (·.range.pos.line)).getD 0
    ext := ext.push <| .arr #[toJson n.toString, toJson m.toString, toJson line]
  let decls := pages.flatMap fun p => p.entries.map fun e =>
    Json.arr #[toJson e.name.toString, toJson e.kind, toJson p.module.toString]
  let ps := pages.map fun p => Json.arr #[toJson p.module.toString, toJson p.title]
  return Json.mkObj [("library", toJson lib.toString), ("lean", toJson Lean.versionString),
    ("modules", .arr ps), ("declarations", .arr decls), ("external", .arr ext)]

partial def removeStale (keep : Std.HashSet String) (dir : FilePath) : IO Unit := do
  for e in ← dir.readDir do
    if ← e.path.isDir then removeStale keep e.path
    else if (e.path.extension == some "md") && !keep.contains e.path.toString then IO.FS.removeFile e.path

unsafe def main (args : List String) : IO UInt32 := do
  let lib ← libraryName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := lib }] {} (loadExts := true)
  let mods := env.header.moduleNames.zipIdx.filter (fun (m, _) => lib.isPrefixOf m)
    |>.qsort (fun a b => a.1.toString < b.1.toString)
  let run {α} (x : MetaM α) : IO α := Prod.fst <$> Meta.MetaM.toIO x
    { fileName := "", fileMap := default, maxHeartbeats := 0, options := {} } { env }
  let pages ← mods.filterMapM fun (m, i) => run do
    let p ← pageOf m i
    -- files that only import others have nothing to show
    return if p.entries.isEmpty then none else some p
  if pages.isEmpty then throw <| IO.userError s!"no declarations found in {lib}"
  match args with
  | ["--site", out] => IO.FS.writeFile out (← run (siteData lib mods pages)).compress
  | [] =>
    let dir : FilePath := "docs"
    let mut keep : Std.HashSet String := {}
    let files := #[("README.md", indexOf lib pages), ("declarations.tsv", tsv pages)] ++
      pages.map fun p => (slashes p.module ++ ".md", p.text)
    for (f, text) in files do
      let path := dir / f
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path text
      keep := keep.insert path.toString
    removeStale keep dir
    IO.println s!"wrote {pages.size} pages, {(pages.flatMap (·.entries)).size} declarations"
  | _ => throw <| IO.userError "usage: lake env lean --run scripts/AgentDocs.lean [--site FILE]"
  return 0
