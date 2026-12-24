import sys,re
S='/private/tmp/claude-501/s/494616407871/scratchpad'
tag=sys.argv[1];mods=sys.argv[2:]
s=open('scripts/graph.lean',encoding='utf-8').read();t=s[s.index('open Lean Meta'):]
t=t.replace('"dag/graph.jsonl"','"%s/graph_%s.jsonl"'%(S,tag))
st=lambda m:'  (← IO.FS.Handle.mk "%s/stamp_%s" .append).putStrLn s!"%s {(← IO.monoMsNow) - t0}ms"\n'%(S,tag,m)
t=t.replace('  let env ← getEnv\n','  let env ← getEnv\n  let t0 ← IO.monoMsNow\n'+st('imported'),1)
t=t.replace('  let mut out : Array String := #[]\n',st('nodes {frozen.size}')+'  let mut out : Array String := #[]\n',1)
t=t.replace('  -- the port theorems met above',st('walk, port nodes {portUsed.toList.length}')+'  -- the port theorems met above',1)
t=t.replace('  for p in portNames do\n    let mask',st('ports {below.size} constants')+'  for p in portNames do\n    let mask',1)
t=t.replace('    let some ci := env.find? s | continue\n','    let some ci := env.find? s | continue\n    if out.size %% 500 == 0 then (← IO.FS.Handle.mk "%s/stamp_%s" .append).putStrLn s!"  {out.size} {(← IO.monoMsNow) - t0}ms"\n'%(S,tag),1)
open(S+'/graph_%s.lean'%tag,'w',encoding='utf-8').write(''.join('import %s\n'%m for m in mods)+t)
