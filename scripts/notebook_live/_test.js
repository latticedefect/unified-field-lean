// node scripts/notebook_live/_test.js [s10_13.js ...]: run every live cell outside the browser.
// For each cell: the defaults, both ends of every slider and three points between, every option of every menu.
// A cell fails if draw throws, returns no svg string and no rows, takes more than 1.5 s, or its check is false anywhere.
const fs = require('fs'), vm = require('vm'), path = require('path');
const dir = __dirname;
vm.runInThisContext(fs.readFileSync(path.join(dir, '_lib.js'), 'utf8'), {filename: '_lib.js'});
vm.runInThisContext("var LIVE = {cells: {}, add(sec, spec) { (this.cells[sec] = this.cells[sec] || []).push(spec); }};");
const args = process.argv.slice(2), files = args.length ? args.map(f => path.basename(f)) : fs.readdirSync(dir).filter(f => /^s[\d_]+\.js$/.test(f)).sort();
for (const f of files) vm.runInThisContext(fs.readFileSync(path.join(dir, f), 'utf8'), {filename: f});
let bad = 0, cells = 0;
for (const sec of Object.keys(LIVE.cells).sort((a, b) => a.localeCompare(b, undefined, {numeric: true}))) {
  LIVE.cells[sec].forEach((s, k) => {
    cells++;
    const why = [];
    if (typeof s.title !== 'string' || !s.title) why.push('no title');
    if (typeof s.formula !== 'string' || s.formula.length < 8) why.push('no formula');
    if ('input' in s) why.push('has an input field: use formula, in ordinary notation');
    if (/Manipulate\[/.test(JSON.stringify(s) + String(s.draw))) why.push('Wolfram syntax: write the formula in ordinary notation');
    if (!Array.isArray(s.lean) || !s.lean.length || !s.lean.every(x => typeof x === 'string' && x.length)) why.push('no lean names');
    if (typeof s.draw !== 'function') why.push('no draw');
    const ctl = s.controls || [], base = {};
    ctl.forEach(c => { base[c.k] = c.value; if (!c.options && !(c.min <= c.value && c.value <= c.max && c.step > 0)) why.push('bad control ' + c.k); });
    const tries = [Object.assign({}, base)];
    ctl.forEach(c => {
      const vals = c.options ? c.options : [c.min, c.max, ...[0.25, 0.5, 0.75].map(u => +(c.min + Math.round(u * (c.max - c.min) / c.step) * c.step).toFixed(10))];
      vals.forEach(x => tries.push(Object.assign({}, base, {[c.k]: x})));
    });
    let worst = 0, fails = 0, first = '';
    if (typeof s.draw === 'function') for (const v of tries) {
      const t0 = Date.now();
      let r;
      try { r = s.draw(Object.assign({}, v)); } catch (e) { fails++; first = first || 'throws at ' + JSON.stringify(v) + ': ' + e.message; continue; }
      worst = Math.max(worst, Date.now() - t0);
      if (!r || (typeof r.svg !== 'string' && !Array.isArray(r.rows))) { fails++; first = first || 'returns nothing at ' + JSON.stringify(v); continue; }
      if (r.svg && !r.svg.startsWith('<svg')) { fails++; first = first || 'svg is not an svg at ' + JSON.stringify(v); }
      if (r.rows && !r.rows.every(x => Array.isArray(x) && x.length === 2)) { fails++; first = first || 'rows are not pairs'; }
      if (!r.check || r.check.length !== 2) { fails++; first = first || 'no check at ' + JSON.stringify(v); }
      else if (!r.check[0]) { fails++; first = first || 'check false at ' + JSON.stringify(v) + ': ' + String(r.check[1]).replace(/<[^>]+>/g, ''); }
    }
    if (worst > 1500) why.push('slow: ' + worst + ' ms');
    if (fails) why.push(fails + ' of ' + tries.length + ' runs fail; first: ' + first);
    if (why.length) bad++;
    console.log((why.length ? 'FAIL ' : 'ok   ') + sec + '/' + k + '  ' + s.title + '  (' + tries.length + ' runs, ' + worst + ' ms)' + (why.length ? '\n       ' + why.join('\n       ') : ''));
  });
}
console.log(cells + ' cells, ' + bad + ' failing');
process.exit(bad ? 1 : 0);
