// scripts/notebook_live/_runtime.js: the live cells of the notebook: a figure with its controls, computed from the Lean definitions.
//
// A cell file s<section>.js calls LIVE.add('10.13', spec) with
//   title     the cell's heading
//   formula   the In[n] text: the computation in ordinary mathematical notation, the Lean definition's formula
//   controls  [{k, label, min, max, step, value}] for a slider (it gets a ▶ button), [{k, label, options, value}] for a menu
//   lean      full Lean names whose statements the formula is read from (the generator stops if one is not on disk)
//   draw(v)   v maps each control's k to its value; returns {svg, rows, check}:
//             svg: a string from plot(...).svg(name) (or ''), rows: [[label, value], ...],
//             check: [ok, text], a statement of the Lean theorem tested at the computed numbers
//   note      one paragraph: what the picture is, what is proved, what is only computed
// draw must not touch the DOM; `node scripts/notebook_live/_test.js` runs it at the ends of every slider.
const LIVE = {cells: {}, add(sec, spec) { (this.cells[sec] = this.cells[sec] || []).push(spec); }};

function liveCell(host) {
  const spec = (LIVE.cells[host.dataset.sec] || [])[+host.dataset.k], n = host.dataset.n;
  if (!spec) { host.textContent = 'no live cell ' + host.dataset.sec + '/' + host.dataset.k; return; }
  host.innerHTML = `<div class="cell in"><span class="lab">In[${n}]:=</span><div class="c"><pre class="wl"></pre></div></div>` +
    `<div class="cell out"><span class="lab">Out[${n}]=</span><div class="c mani"><h3></h3><div class="mctl"></div><div class="plot mplot"></div>` +
    `<div class="mrows"></div><div class="mcheck"></div><p class="note mnote"></p>` +
    `<details class="lean"><summary>The Lean statements this is computed from</summary><div class="mlean"></div></details></div></div>`;
  host.querySelector('.wl').textContent = spec.formula || spec.input || '';
  host.querySelector('h3').textContent = spec.title;
  host.querySelector('.mnote').innerHTML = spec.note || '';
  host.querySelector('.mlean').innerHTML = (spec.lean || []).map(x => { const s = LEAN[x];
    return s ? `<div class="src"><b>${esc(x)}</b> · ${esc(s.p)}:${s.l}</div><pre>${esc(s.s)}</pre>` : `<div class="src"><b>${esc(x)}</b> · not found</div>`; }).join('');
  const v = {}, box = host.querySelector('.mctl'), timers = [];
  const run = () => {
    let r;
    try { r = spec.draw(Object.assign({}, v)); } catch (e) { console.error(spec.title, e);
      host.querySelector('.mcheck').innerHTML = '<span class="bad">error: ' + esc(e.message) + '</span>'; return; }
    host.querySelector('.mplot').innerHTML = r.svg || '';
    host.querySelector('.mrows').innerHTML = (r.rows || []).map(([a, b]) => `<span>${a}</span><b>${b}</b>`).join('');
    const c = r.check;
    host.querySelector('.mcheck').innerHTML = c ? (c[0] ? '<span class="ok">✓</span> ' : '<span class="bad">✗</span> ') + c[1] : '';
  };
  (spec.controls || []).forEach(c => {
    v[c.k] = c.value;
    const row = document.createElement('div'); row.className = 'mrow';
    const lab = document.createElement('span'); lab.className = 'mlab'; lab.textContent = c.label;
    const val = document.createElement('output'); val.className = 'mval mono';
    let inp;
    if (c.options) {
      inp = document.createElement('select');
      c.options.forEach(o => { const e = document.createElement('option'); e.value = o; e.textContent = o; if (o == c.value) e.selected = true; inp.appendChild(e); });
      inp.addEventListener('change', () => { v[c.k] = isNaN(+inp.value) ? inp.value : +inp.value; val.textContent = ''; run(); });
      row.append(lab, inp);
    } else {
      inp = document.createElement('input'); inp.type = 'range'; inp.min = c.min; inp.max = c.max; inp.step = c.step; inp.value = c.value;
      const show = () => { val.textContent = (+inp.value).toFixed(Math.max(0, -Math.floor(Math.log10(c.step) + 1e-9))); };
      inp.addEventListener('input', () => { v[c.k] = +inp.value; show(); run(); });
      const play = document.createElement('button'); play.className = 'mplay'; play.textContent = '▶'; play.title = 'play';
      let t = null;
      play.addEventListener('click', () => {
        if (t) { clearInterval(t); t = null; play.textContent = '▶'; return; }
        play.textContent = '❚❚';
        const d = Math.max(+c.step, (c.max - c.min) / 120);
        t = setInterval(() => { let x = +inp.value + d; if (x > c.max + 1e-12) x = c.min; inp.value = x; v[c.k] = +inp.value; show(); run(); }, 70);
        timers.push(() => clearInterval(t));
      });
      show(); row.append(lab, inp, val, play);
    }
    box.appendChild(row);
  });
  run();
}
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
function liveAll() {
  document.querySelectorAll('.lpair').forEach(h => {
    const d = h.closest('details.sec'), go = () => { if (!h.dataset.done) { h.dataset.done = 1; liveCell(h); } };
    if (!d || d.open) go(); else d.addEventListener('toggle', () => { if (d.open) go(); });
  });
}
