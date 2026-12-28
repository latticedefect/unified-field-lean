#!/usr/bin/env python3
"""scripts/filmview.py — write dag/viewer/film.html: the film in five parts, with its chapters and subtitles.

Tom 2026-12-27: "I mean we have a script and video and stuff if you want to update the viewer", "but I want to to make sure it can be deployed on
github". The page plays the files beside it, dag/viewer/explainer_part1.mp4 to explainer_part5.mp4, and copies none of them. Chapters, lengths and
subtitles are read off the files themselves (ffprobe, ffmpeg), so run this again after a part is rendered. The five small stills
film_part1.jpg to film_part5.jpg are frames of the parts. film.html#2-3 opens Part II at its third chapter. The generator stops if a part has no
chapters or no subtitles, or is over GitHub's limit of 100 MB for one file."""
import html, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402
import viewer_nav  # noqa: E402

VIEW = RL.P('dag', 'viewer')
PARTS = [('I', 'What fell', 'the questions'), ('II', 'How they were proved', 'the proofs, one idea each'), ('III', 'How they are connected', 'one mechanism under them'),
         ('IV', 'Deeper: Turok and the turn that changes time', 'real time and imaginary time as one turn'), ('V', 'Deeper: Penrose and what light sees', 'aeons, codes, folds and planes')]


def run(*a):
    return subprocess.run(a, check=True, capture_output=True, text=True).stdout


def secs(t):
    h, m, s = t.replace(',', '.').split(':')
    return round(int(h) * 3600 + int(m) * 60 + float(s), 2)


def cues(path):
    out = []
    for block in run('ffmpeg', '-v', 'error', '-i', path, '-map', '0:s:0', '-f', 'srt', '-').strip().split('\n\n'):
        lines = block.split('\n')
        k = next((i for i, l in enumerate(lines) if '-->' in l), None)
        if k is not None:
            a, b = lines[k].split(' --> ')
            text = re.sub(r'<[^>]+>|\{[^}]*\}', '', '\n'.join(lines[k + 1:])).strip()
            if text:
                out.append([secs(a.strip()), secs(b.strip().split()[0]), text])
    return out


def main():
    parts = []
    for i, (num, title, about) in enumerate(PARTS, 1):
        name = f'explainer_part{i}.mp4'
        path = os.path.join(VIEW, name)
        size = os.path.getsize(path)
        info = json.loads(run('ffprobe', '-v', 'error', '-show_chapters', '-show_entries', 'format=duration', '-of', 'json', path))
        ch = [[round(float(c['start_time']), 2), c['tags']['title']] for c in info['chapters']]
        cu = cues(path)
        if not ch or not cu or size > 100 * 1024 ** 2:
            sys.exit(f'filmview: {name}: {len(ch)} chapters, {len(cu)} subtitles, {size / 1e6:.0f} MB')
        still = f'film_part{i}.jpg'
        run('ffmpeg', '-v', 'error', '-y', '-ss', str(ch[min(1, len(ch) - 1)][0] + 24), '-i', path, '-frames:v', '1', '-vf', 'scale=640:-2', '-q:v', '5', os.path.join(VIEW, still))
        parts.append({'num': num, 'title': title, 'about': about, 'file': name, 'still': still, 'dur': round(float(info['format']['duration']), 1), 'ch': ch, 'cues': cu, 'mb': round(size / 1e6)})
    total = sum(p['dur'] for p in parts) / 60
    cards = ''.join(f'<button class="btn pcard" type="button" data-p="{i}"><img src="{p["still"]}" alt=""><b>Part {p["num"]}</b><span>{html.escape(p["title"])}</span>'
                    f'<small>{round(p["dur"] / 60)} min</small></button>' for i, p in enumerate(parts))
    body = f'''
<style>
video{{display:block;width:100%;aspect-ratio:16/9;background:#000;border-radius:10px}}
.film{{display:grid;grid-template-columns:minmax(0,3fr) minmax(220px,1fr);gap:14px;align-items:start}}
.chaps{{display:flex;flex-direction:column;gap:2px;max-height:560px;overflow:auto}}
.chaps button{{font:inherit;font-size:14px;text-align:left;border:0;background:none;color:var(--ink);padding:6px 8px;border-radius:7px;cursor:pointer;display:grid;grid-template-columns:3.4em 1fr;gap:6px}}
.chaps button span{{color:var(--muted);font-family:var(--mono);font-size:12.5px;padding-top:1px}}
.chaps button:hover{{background:var(--soft)}}
.chaps button.on{{background:var(--soft);font-weight:600}}
.pcards{{display:grid;grid-template-columns:repeat(5,1fr);gap:10px;margin:14px 0}}
.pcard{{display:flex;flex-direction:column;gap:2px;padding:8px;text-align:left;min-width:0}}
.pcard img{{width:100%;aspect-ratio:16/9;object-fit:cover;border-radius:6px;background:#000;margin-bottom:4px}}
.pcard span{{font-size:13px}} .pcard small{{opacity:.7}}
@media (max-width:820px){{.film{{grid-template-columns:1fr}}.pcards{{grid-template-columns:repeat(2,1fr)}}.chaps{{max-height:300px}}}}
</style>
<section id="film-s">
  <h2 id="fh"></h2>
  <div class="film"><video id="v" controls playsinline preload="none"></video><div class="chaps" id="chaps" aria-label="chapters"></div></div>
  <div class="pcards">{cards}</div>
  <p class="lede">An animated account of the project in five parts, {total:.0f} minutes in all, with subtitles and a chapter for each section. What each sentence and picture rests on,
  and what is claimed, open or schematic, is in the <a href="../../scripts/explainer/STORYBOARD_3B1B.md">storyboard</a>.</p>
</section>
'''
    footer = ('Generated by <span class="mono">scripts/filmview.py</span> from <span class="mono">dag/viewer/explainer_part1.mp4</span> to <span class="mono">explainer_part5.mp4</span>; '
              'chapters and subtitles are the files\' own. The film is made by <span class="mono">scripts/explainer/</span>.')
    script = r'''
// the film's page (scripts/filmview.py). D is the list of parts: file, still, chapters [start, title], subtitles [from, to, text]
const vid = $('v'), hms = t => `${Math.floor(t / 60)}:${String(Math.floor(t % 60)).padStart(2, '0')}`;
let FP = -1, FC = -1, track = null;
function markChapter(){ const t = vid.currentTime + 0.05, ch = D[FP].ch; let k = 0; ch.forEach((c, i) => { if (c[0] <= t) k = i; }); if (k === FC) return; FC = k;
  document.querySelectorAll('#chaps button').forEach((b, i) => { b.classList.toggle('on', i === k); b.setAttribute('aria-current', i === k); }); }
function openPart(p, c, play){ const at = D[p].ch[c] ? D[p].ch[c][0] : 0;
  if (p !== FP){ FP = p; FC = -1; vid.poster = D[p].still; vid.src = D[p].file; $('fh').textContent = `Part ${D[p].num}: ${D[p].title}`;
    if (!track) track = vid.addTextTrack('subtitles', 'English', 'en');
    const mode = track.mode; track.mode = 'hidden'; while (track.cues && track.cues.length) track.removeCue(track.cues[0]); D[p].cues.forEach(q => track.addCue(new VTTCue(q[0], q[1], q[2]))); track.mode = mode === 'disabled' ? 'disabled' : mode;
    $('chaps').innerHTML = D[p].ch.map((q, i) => `<button type="button" data-c="${i}"><span>${hms(q[0])}</span>${esc(q[1])}</button>`).join('');
    document.querySelectorAll('#chaps button').forEach(b => b.addEventListener('click', () => { history.replaceState(null, '', `#${FP + 1}-${+b.dataset.c + 1}`); openPart(FP, +b.dataset.c, true); }));
    document.querySelectorAll('.pcard').forEach((b, i) => b.classList.toggle('on', i === p)); }
  if (vid.readyState >= 1) vid.currentTime = at; else if (at){ vid.addEventListener('loadedmetadata', () => { vid.currentTime = at; }, {once: true}); if (!play) vid.preload = 'metadata'; }
  document.querySelectorAll('#chaps button').forEach((b, i) => b.classList.toggle('on', i === c)); FC = c; if (play) vid.play().catch(() => {}); }
const fromHash = play => { const m = location.hash.match(/^#(\d)(?:-(\d+))?$/), p = m ? Math.min(D.length, Math.max(1, +m[1])) - 1 : 0, c = m && m[2] ? Math.min(D[p].ch.length, Math.max(1, +m[2])) - 1 : 0; openPart(p, c, play); };
vid.addEventListener('timeupdate', markChapter); vid.addEventListener('seeked', markChapter);
vid.addEventListener('ended', () => { if (FP + 1 < D.length){ history.replaceState(null, '', `#${FP + 2}`); openPart(FP + 1, 0, true); } });
document.querySelectorAll('.pcard').forEach(b => b.addEventListener('click', () => { history.replaceState(null, '', `#${+b.dataset.p + 1}`); openPart(+b.dataset.p, 0, true); scrollTo({top: 0, behavior: 'smooth'}); }));
addEventListener('hashchange', () => fromHash(false)); fromHash(false);
'''
    out = RL.page('film.html', 'The film', [], body, footer, parts, script)
    with open(os.path.join(VIEW, 'film.html'), 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'film.html: {len(parts)} parts, {sum(len(p["ch"]) for p in parts)} chapters, {sum(len(p["cues"]) for p in parts)} subtitles, {total:.0f} min, {sum(p["mb"] for p in parts)} MB of video beside it; {len(out) // 1024} KB')
    viewer_nav.main()


if __name__ == '__main__':
    main()
