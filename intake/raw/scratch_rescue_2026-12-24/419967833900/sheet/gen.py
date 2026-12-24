import json
d=json.load(open('ssj.json'))
adj={tuple(eval(k)):[tuple(x) for x in v] for k,v in d['adj'].items()}
cells=[(58,0),(89,0),(59,0),(131,0),(88,22),(30,0),(88,145),(79,140),(79,27),(112,0),(15,0),(0,0),(132,0),(27,0),(151,0)]
f=lambda z: f"⟨{z[0]}, {z[1]}⟩"
print("def jss : Fin 15 → F := ![" + ", ".join(f(z) for z in cells) + "]")
rows=[]
for c in cells:
    rs=adj[c]
    rows.append("![" + ", ".join(f(z) for z in rs) + "]")
print("def rt : Fin 15 → Fin 3 → F := ![" + ",\n    ".join(rows) + "]")
