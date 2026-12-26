"""Blender scene for the explainer video: the link of the curve x³ + y^(b+1) = 0 on the unit sphere S³ of C², stereographically
projected to R³, on the torus |x| = σ it lies on. This is the curve inside the ladder's singularity z² + x³ + y^(b+1)
(RH.GrassmannCluster.milnor_ladder: the seed of Gr(3, b + 4) is its Milnor lattice).

Run headless:  Blender -b -P scripts/explainer/ladder_scene.py -- <b> <frames> <angle0> <angle1> <outdir>
renders frames <outdir>/f_0000.png … with the camera turning from angle0 to angle1 (degrees).
"""
import bpy, math, sys, cmath

argv = sys.argv[sys.argv.index('--') + 1:]
b, nframes, ang0, ang1, outdir = int(argv[0]), int(argv[1]), float(argv[2]), float(argv[3]), argv[4]
n = b + 1

# |x| = σ, |y| = ρ on S³ with σ³ = ρⁿ: solve ρ² + ρ^(2n/3) = 1 by bisection
lo, hi = 0.0, 1.0
for _ in range(80):
    mid = (lo + hi) / 2
    (lo, hi) = (mid, hi) if mid * mid + mid ** (2 * n / 3) < 1 else (lo, mid)
rho = (lo + hi) / 2
sig = rho ** (n / 3)

d = math.gcd(3, n)                      # number of components of the link


def point(t, k):
    """A point of {x³ + yⁿ = 0} ∩ S³: y = ρ e^{iβ}, x = σ e^{iα} with 3α = π + nβ + 2πk."""
    beta = 3 * t / d
    alpha = (math.pi + n * beta + 2 * math.pi * k) / 3
    return sig * cmath.exp(1j * alpha), rho * cmath.exp(1j * beta)


def proj(x, y):
    """Stereographic projection from the pole (x, y) = (i, 0)."""
    s = 1 - x.imag
    return (x.real / s, y.real / s, y.imag / s)


# the check: every sampled point is on S³ and on the curve
worst = 0.0
for k in range(d):
    for i in range(200):
        x, y = point(2 * math.pi * i / 200, k)
        worst = max(worst, abs(x ** 3 + y ** n), abs(abs(x) ** 2 + abs(y) ** 2 - 1))
print(f'LINK b={b} components={d} sigma={sig:.6f} rho={rho:.6f} residual={worst:.2e}')

bpy.ops.wm.read_factory_settings(use_empty=True)
sc = bpy.context.scene
sc.render.engine = 'BLENDER_EEVEE'
sc.eevee.taa_render_samples = 48
sc.render.resolution_x, sc.render.resolution_y = 1280, 720
sc.render.film_transparent = False

# the knot, scaled to a common size
N = 900
comps = [[proj(*point(2 * math.pi * i / N, k)) for i in range(N)] for k in range(d)]
allp = [p for c in comps for p in c]
cx, cy, cz = (sum(p[j] for p in allp) / len(allp) for j in range(3))
R = max(math.dist(p, (cx, cy, cz)) for p in allp)
S = 2.05 / R
cols = [(0.92, 0.66, 0.22), (0.85, 0.36, 0.30), (0.30, 0.55, 0.88)]
for k, c in enumerate(comps):
    cu = bpy.data.curves.new(f'knot{k}', 'CURVE')
    cu.dimensions = '3D'
    cu.bevel_depth = 0.075
    cu.bevel_resolution = 8
    sp = cu.splines.new('POLY')
    sp.points.add(N - 1)
    for i, p in enumerate(c):
        sp.points[i].co = ((p[0] - cx) * S, (p[1] - cy) * S, (p[2] - cz) * S, 1)
    sp.use_cyclic_u = True
    m = bpy.data.materials.new(f'k{k}')
    m.use_nodes = True
    bs = m.node_tree.nodes['Principled BSDF']
    bs.inputs['Base Color'].default_value = (*cols[k % 3], 1)
    bs.inputs['Metallic'].default_value = 0.55
    bs.inputs['Roughness'].default_value = 0.28
    cu.materials.append(m)
    sc.collection.objects.link(bpy.data.objects.new(f'knot{k}', cu))

# the torus |x| = σ it lies on, glassy
M = 120
verts, faces = [], []
for i in range(M):
    for j in range(M):
        x, y = sig * cmath.exp(2j * math.pi * i / M), rho * cmath.exp(2j * math.pi * j / M)
        p = proj(x, y)
        verts.append(((p[0] - cx) * S, (p[1] - cy) * S, (p[2] - cz) * S))
        faces.append((i * M + j, i * M + (j + 1) % M, ((i + 1) % M) * M + (j + 1) % M, ((i + 1) % M) * M + j))
me = bpy.data.meshes.new('torus')
me.from_pydata(verts, [], faces)
me.update()
for poly in me.polygons:
    poly.use_smooth = True
tor = bpy.data.objects.new('torus', me)
sc.collection.objects.link(tor)
mt = bpy.data.materials.new('glass')
mt.use_nodes = True
bt = mt.node_tree.nodes['Principled BSDF']
bt.inputs['Base Color'].default_value = (0.55, 0.7, 0.95, 1)
bt.inputs['Alpha'].default_value = 0.07
bt.inputs['Roughness'].default_value = 0.2
try:
    mt.surface_render_method = 'BLENDED'
except AttributeError:
    pass
me.materials.append(mt)

# light and world
w = bpy.data.worlds.new('w')
sc.world = w
w.use_nodes = True
w.node_tree.nodes['Background'].inputs['Color'].default_value = (0.015, 0.02, 0.035, 1)
w.node_tree.nodes['Background'].inputs['Strength'].default_value = 1.0
for loc, energy in [((5, -5, 6), 900), ((-6, 3, 2), 350), ((0, 6, -4), 200)]:
    L = bpy.data.objects.new('L', bpy.data.lights.new('L', 'AREA'))
    L.data.energy = energy
    L.data.size = 4
    L.location = loc
    L.rotation_euler = (0, 0, 0)
    c = L.constraints.new('TRACK_TO')
    c.target = tor
    c.track_axis = 'TRACK_NEGATIVE_Z'
    c.up_axis = 'UP_Y'
    sc.collection.objects.link(L)

# camera on a circle, looking at the centre
cam = bpy.data.objects.new('cam', bpy.data.cameras.new('cam'))
cam.data.lens = 50
sc.collection.objects.link(cam)
sc.camera = cam
tc = cam.constraints.new('TRACK_TO')
tc.target = tor
tc.track_axis = 'TRACK_NEGATIVE_Z'
tc.up_axis = 'UP_Y'
for f in range(nframes):
    a = math.radians(ang0 + (ang1 - ang0) * f / max(1, nframes - 1))
    cam.location = (11.5 * math.cos(a), 11.5 * math.sin(a), 4.2)
    sc.render.filepath = f'{outdir}/f_{f:04d}.png'
    bpy.ops.render.render(write_still=True)
print('RENDERED', nframes)
