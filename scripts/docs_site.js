// Dresses a page of the website before it is drawn, and gives it the menu behind the circle: colours as the
// device has them, light or dark, and the style, Modern or Academic. Every page has this in its head. The style
// sheets wait for data-look and data-theme on <html>. A page without doc-gen4's search or a bar of links says by
// data-view where the circle goes. The same file is site/view.js in physlib_Extensions.
//
// A choice is kept in the browser under the names that the physics kits use, so it holds there as well. Until a
// visitor chooses, the style is the one that the page came with.
{
  const root = document.documentElement, first = root.dataset.look || 'academic';
  const device = matchMedia('(prefers-color-scheme: dark)');
  const ROWS = {
    // "theme" is the name that doc-gen4 uses
    colours: { words: 'Colours', keys: ['qmkit-theme', 'theme'], all: ['system', 'light', 'dark'], start: 'system' },
    look: { words: 'Style', keys: ['physics-kits-look'], all: ['modern', 'academic'], start: first },
  };
  const chosen = {}; // for a browser that keeps nothing
  const now = name => {
    const { keys, all, start } = ROWS[name];
    const kept = keys.map(key => { try { return localStorage.getItem(key); } catch { return null; } });
    return [chosen[name], ...kept, start].find(it => all.includes(it));
  };
  const dress = () => {
    const colours = now('colours');
    let look = now('look'), theme = colours === 'system' ? (device.matches ? 'dark' : 'light') : colours;
    // the list of files is a page of its own, and goes by the page round it, also where the browser keeps nothing
    if (parent !== window) try {
      const round = parent.document.documentElement.dataset;
      if (round.look && round.theme) ({ look, theme } = round);
    } catch { /* the page round it is another site's */ }
    const pages = [root];
    for (const frame of document.querySelectorAll('iframe')) {
      try { pages.push(frame.contentDocument.documentElement); } catch { /* not there yet: it dresses itself */ }
    }
    for (const page of pages) Object.assign(page.dataset, { look, theme });
  };
  const choose = (name, value) => {
    chosen[name] = value;
    for (const key of ROWS[name].keys) try { localStorage.setItem(key, value); } catch { /* it lasts for this page */ }
    dress();
  };
  dress();
  device.addEventListener('change', dress);
  // another tab, or the page round this one, has chosen
  addEventListener('storage', () => { for (const name in chosen) delete chosen[name]; dress(); });

  const STYLE = `
.look { display: grid; place-items: center; flex: none; width: 40px; height: 40px; margin: 0 -8px 0 4px; padding: 0;
  color: inherit; background: none; border: 0; cursor: pointer; }
[data-view] { display: flex; align-items: center; }
[data-view] > .look { margin-left: auto; }
#search_form { display: flex; align-items: center; gap: 4px; }
#search_form .look { display: grid; } /* doc-gen4 hides the button beside it on a phone */
.look svg { width: 20px; height: 20px; fill: none; stroke: currentcolor; stroke-width: 1.6; }
.look path { fill: currentcolor; stroke: none; }
.look:focus-visible, .view :focus-visible { outline: 2px solid; outline-offset: -2px; }
.view { --ink: light-dark(#000, #eee); --paper: light-dark(#fff, #171717); --edge: light-dark(#aaa, #666);
  position: fixed; z-index: 9; right: 8px; box-sizing: border-box; max-width: calc(100vw - 16px); overflow: auto; padding: 12px 14px; font-size: 15px; line-height: 1.3; color: var(--ink);
  background: var(--paper); border: 1px solid var(--edge); border-radius: 5px; box-shadow: 0 8px 24px rgb(0 0 0 / .25); }
.view[hidden] { display: none; }
.view fieldset { display: flex; flex-wrap: wrap; align-items: center; min-width: 0; margin: 0; padding: 4px 0; border: 0; }
.view legend { float: left; width: 68px; padding: 0; }
.view label { position: relative; }
.view input { position: absolute; inset: 0; width: 100%; height: 100%; margin: 0; opacity: 0; cursor: pointer; }
.view span { display: block; margin-left: -1px; padding: 7px 12px; border: 1px solid var(--edge); }
.view :checked + span { color: var(--paper); background: var(--ink); }
.view :focus-visible + span { outline: 2px solid var(--ink); outline-offset: 2px; }
[data-look="academic"] .view { border-color: var(--ink); border-radius: 0; box-shadow: none; }
[data-look="academic"] .view label { display: flex; align-items: center; gap: 4px; min-height: 28px; margin-right: 12px; }
[data-look="academic"] .view input { position: static; width: auto; height: auto; opacity: 1; accent-color: auto; }
[data-look="academic"] .view span { margin: 0; padding: 0; color: inherit; background: none; border: 0; outline: 0; }
@media (pointer: coarse) { .view span { padding-block: 12px; } [data-look="academic"] .view label { min-height: 44px; } }
@media print { .look, .view { display: none; } }`;

  addEventListener('DOMContentLoaded', () => {
    const bar = document.querySelector('[data-view], #search_form, body > nav');
    if (!bar) return; // the list of files has none
    document.head.append(Object.assign(document.createElement('style'), { textContent: STYLE }));
    const button = Object.assign(document.createElement('button'), { className: 'look', type: 'button', title: 'View: colours and style' });
    button.setAttribute('aria-label', button.title);
    button.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8.5"/><path d="M12 3.5a8.5 8.5 0 0 1 0 17z"/></svg>';
    const menu = Object.assign(document.createElement('div'), { className: 'view' });
    menu.innerHTML = Object.entries(ROWS).map(([name, { words, all }]) => `<fieldset><legend>${words}</legend>${all.map(it =>
      `<label><input type="radio" name="view-${name}" value="${it}"><span>${it[0].toUpperCase() + it.slice(1)}</span></label>`).join('')}</fieldset>`).join('');
    bar.append(button);
    document.body.append(menu);
    const show = open => {
      menu.hidden = !open;
      button.setAttribute('aria-expanded', String(open));
      if (!open) return;
      for (const it of menu.querySelectorAll('input')) it.checked = it.value === now(it.name.slice(5));
      place();
    };
    const place = () => {
      const at = button.getBoundingClientRect(), top = at.bottom + 4;
      // under the circle, and inside the window however small that is
      menu.style.top = `${top}px`;
      menu.style.maxHeight = `${Math.max(80, innerHeight - top - 8)}px`;
      menu.style.right = `${Math.max(8, Math.min(root.clientWidth - at.right, root.clientWidth - menu.offsetWidth - 8))}px`;
    };
    show(false);
    button.addEventListener('click', e => { show(menu.hidden); if (!menu.hidden && !e.detail) menu.querySelector(':checked').focus(); });
    menu.addEventListener('change', ({ target }) => {
      const line = document.elementFromPoint(innerWidth / 2, innerHeight / 2), top = line?.getBoundingClientRect().top;
      choose(target.name.slice(5), target.value);
      if (line && scrollY) scrollBy(0, line.getBoundingClientRect().top - top); // the reader stays at the same line
      place();
    });
    for (const type of ['click', 'focusin']) addEventListener(type, ({ target }) => {
      if (!menu.hidden && !menu.contains(target) && !button.contains(target)) show(false);
    });
    addEventListener('blur', () => { if (document.activeElement?.tagName === 'IFRAME') show(false); }); // a press in the list of files
    // while the menu is open the keys are for it: the page has shortcuts of its own, and Escape there closes other things
    addEventListener('keydown', e => {
      if (menu.hidden) return;
      e.stopPropagation();
      if (e.key === 'Escape') { show(false); button.focus(); }
    }, true);
    for (const type of ['scroll', 'resize']) addEventListener(type, () => { if (!menu.hidden) place(); }, { passive: true });
  });
}
