"""The ladder scene of the explainer video, narrated: run with Sage's Python (it has PIL), e.g.
  /usr/local/bin/sage -python scripts/explainer/preview.py <workdir> <out.mp4>
Narration by macOS `say`, frames by headless Blender (ladder_scene.py), captions by PIL, muxed by ffmpeg."""
import os, subprocess, sys, json
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
BLENDER = '/Applications/Blender.app/Contents/MacOS/Blender'
FONT = '/System/Library/Fonts/Supplemental/Arial Unicode.ttf'
FPS = 24
work, out = sys.argv[1], sys.argv[2]
os.makedirs(work, exist_ok=True)

TITLE = 'The Grassmannian ladder is a ladder of singularities'
SUB = 'the seed of Gr(3, b + 4)  =  the Milnor lattice of  z² + x³ + y^(b+1)'
FOOT = 'Lean: RH.GrassmannCluster.milnor_ladder · milnor_det · milnor_icosian — standard axioms'
DRAWN = 'drawn: the curve x³ + y^(b+1) = 0 on the sphere S³, stereographically projected'
# (rung b, narration, caption)
CHUNKS = [
    (1, 'A second thread is the Grassmannian ladder. Its seeds turn out to be the lattices of the singularity: z squared, plus x cubed, '
        'plus y to the power b plus one. At the first rung, the curve x cubed plus y squared has the trefoil knot as its link, and the lattice is A two.',
     'b = 1     z² + x³ + y²     A₂     its curve’s link: the trefoil'),
    (2, 'At the second rung, x cubed plus y cubed: three linked circles, and D four.',
     'b = 2     z² + x³ + y³     D₄     three linked circles'),
    (3, 'At the third, a torus knot that turns four times, and E six.',
     'b = 3     z² + x³ + y⁴     E₆     the torus knot T(3, 4)'),
    (4, 'At the fourth, E eight: the singularity whose link is Poincaré’s homology sphere, built from the icosahedron.',
     'b = 4     z² + x³ + y⁵     E₈     its link is Poincaré’s homology sphere'),
    (4, 'Each rung past that adds E eight, plus U, plus U, and the numbers repeat every six steps.',
     'each further rung adds E₈ ⊕ U ⊕ U;   determinants 1, 3, 4, 3, 1, 0 repeat every six'),
]

def dur(path):
    r = subprocess.run(['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of', 'json', path], capture_output=True, text=True, check=True)
    return float(json.loads(r.stdout)['format']['duration'])

# narration
segs = []
for i, (b, text, cap) in enumerate(CHUNKS):
    a = f'{work}/n{i}.aiff'
    subprocess.run(['say', '-v', 'Samantha', '-r', '168', '-o', a, text], check=True)
    pad = 0.6
    segs.append({'b': b, 'cap': cap, 'audio': a, 'sec': dur(a) + pad, 'pad': pad})
# frames per rung; the camera keeps turning across the whole clip
total = sum(round(s['sec'] * FPS) for s in segs)
ang, deg_per_frame = -25.0, 75.0 / total
frame_list = []                                    # (png, caption)
groups = []
for s in segs:
    if groups and groups[-1]['b'] == s['b']:
        groups[-1]['parts'].append(s)
    else:
        groups.append({'b': s['b'], 'parts': [s]})
for g in groups:
    nf = sum(round(s['sec'] * FPS) for s in g['parts'])
    d = f"{work}/b{g['b']}"
    os.makedirs(d, exist_ok=True)
    a1 = ang + deg_per_frame * (nf - 1)
    if not os.path.exists(f'{d}/f_{nf - 1:04d}.png'):
        subprocess.run([BLENDER, '-b', '-P', f'{HERE}/ladder_scene.py', '--', str(g['b']), str(nf), str(ang), str(a1), d],
                       check=True, stdout=subprocess.DEVNULL)
    ang = a1 + deg_per_frame
    k = 0
    for s in g['parts']:
        for _ in range(round(s['sec'] * FPS)):
            frame_list.append((f'{d}/f_{k:04d}.png', s['cap'], k, nf))
            k += 1

# captions
f_t, f_s, f_c, f_f = (ImageFont.truetype(FONT, z) for z in (34, 22, 27, 15))
os.makedirs(f'{work}/out', exist_ok=True)
for i, (png, cap, k, nf) in enumerate(frame_list):
    im = Image.open(png).convert('RGB')
    fade = min(1.0, k / 8, (nf - 1 - k) / 8) if nf > 16 else 1.0
    if fade < 1:
        im = Image.blend(Image.new('RGB', im.size, (4, 5, 9)), im, max(0.0, fade))
    dr = ImageDraw.Draw(im, 'RGBA')
    dr.rectangle([0, 0, 1280, 92], fill=(4, 6, 12, 170))
    dr.text((40, 16), TITLE, font=f_t, fill=(240, 232, 214))
    dr.text((40, 58), SUB, font=f_s, fill=(190, 200, 220))
    dr.rectangle([0, 610, 1280, 720], fill=(4, 6, 12, 170))
    dr.text((40, 624), cap, font=f_c, fill=(244, 200, 110))
    dr.text((40, 668), DRAWN, font=f_f, fill=(160, 170, 190))
    dr.text((40, 690), FOOT, font=f_f, fill=(160, 170, 190))
    im.save(f'{work}/out/o_{i:05d}.png')

# audio: each chunk padded to its segment length, then joined
lst = f'{work}/audio.txt'
with open(lst, 'w') as fh:
    for i, s in enumerate(segs):
        w = f'{work}/n{i}.wav'
        n = round(s['sec'] * FPS)
        subprocess.run(['ffmpeg', '-y', '-v', 'error', '-i', s['audio'], '-af', f'apad', '-t', f'{n / FPS:.4f}', '-ar', '48000', '-ac', '2', w], check=True)
        fh.write(f"file '{w}'\n")
subprocess.run(['ffmpeg', '-y', '-v', 'error', '-f', 'concat', '-safe', '0', '-i', lst, '-c', 'copy', f'{work}/audio.wav'], check=True)
subprocess.run(['ffmpeg', '-y', '-v', 'error', '-framerate', str(FPS), '-i', f'{work}/out/o_%05d.png', '-i', f'{work}/audio.wav',
                '-c:v', 'libx264', '-pix_fmt', 'yuv420p', '-crf', '20', '-c:a', 'aac', '-b:a', '160k', '-shortest', out], check=True)
print('wrote', out, len(frame_list), 'frames', f'{len(frame_list) / FPS:.1f} s')
