import json
d=json.load(open('ssj.json'))
seen=[tuple(x) for x in d['seen']]
adj={}
for k,v in d['adj'].items():
    adj[tuple(eval(k))]=[tuple(x) for x in v]
B=[[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],[0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
[0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]
def M(j,k): return adj[j].count(k)
sols=[]
def bt(assign, used):
    i=len(assign)
    if i==15:
        sols.append(list(assign)); return
    for j in seen:
        if j in used: continue
        ok=all(M(j,assign[k])==B[i][k] and M(assign[k],j)==B[k][i] for k in range(i)) and M(j,j)==B[i][i]
        if ok:
            assign.append(j); used.add(j); bt(assign,used); assign.pop(); used.discard(j)
bt([],set())
print(len(sols))
for s in sols[:4]: print(s)
