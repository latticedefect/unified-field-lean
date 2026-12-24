# guard.py LIMIT_GB TIMEOUT_S LOG -- cmd...: run cmd, poll the summed RSS of it and its descendants every 2 s,
# kill the group past LIMIT_GB or TIMEOUT_S, print the peak.
import os, signal, subprocess, sys, time
lim, tmo, log = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
cmd = sys.argv[5:] if sys.argv[4] == '--' else sys.argv[4:]
f = open(log, 'w')
p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
def tree_rss(root):
    out = subprocess.run(['ps', '-axo', 'pid=,ppid=,rss='], capture_output=True, text=True).stdout.split('\n')
    kids, rss = {}, {}
    for l in out:
        x = l.split()
        if len(x) == 3:
            kids.setdefault(int(x[1]), []).append(int(x[0])); rss[int(x[0])] = int(x[2])
    tot, todo = 0, [root]
    while todo:
        q = todo.pop(); tot += rss.get(q, 0); todo += kids.get(q, [])
    return tot / 1048576
peak, t0, why = 0.0, time.time(), None
while p.poll() is None:
    m = tree_rss(p.pid); peak = max(peak, m)
    if m > lim: why = f'memory {m:.1f} GB'
    elif time.time() - t0 > tmo: why = f'time {tmo:.0f} s'
    if why:
        for sig in (signal.SIGTERM, signal.SIGKILL):
            try: os.killpg(p.pid, sig)
            except (ProcessLookupError, PermissionError): pass
            time.sleep(3)
        break
    time.sleep(2)
p.wait()
print(f'exit {p.returncode}  peak {peak:.1f} GB  {time.time()-t0:.0f} s' + (f'  STOPPED: {why}' if why else ''))
