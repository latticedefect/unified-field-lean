import subprocess, sys, time, os, signal
limit_gb = float(sys.argv[1]); limit_s = float(sys.argv[2]); cmd = sys.argv[3:]
p = subprocess.Popen(cmd, start_new_session=True)
peak = 0.0; t0 = time.time(); reason = None
def tree_rss(pid):
    try:
        out = subprocess.run(['ps', '-A', '-o', 'pid=,ppid=,rss='], capture_output=True, text=True).stdout
    except Exception:
        return 0
    kids = {}; rss = {}
    for line in out.split('\n'):
        f = line.split()
        if len(f) == 3:
            a, b, c = map(int, f); kids.setdefault(b, []).append(a); rss[a] = c
    tot = 0; st = [pid]
    while st:
        q = st.pop(); tot += rss.get(q, 0); st += kids.get(q, [])
    return tot / 1e6
while p.poll() is None:
    g = tree_rss(p.pid); peak = max(peak, g)
    if g > limit_gb: reason = 'memory %.1f GB' % g
    elif time.time() - t0 > limit_s: reason = 'time %.0f s' % (time.time() - t0)
    if reason:
        os.killpg(p.pid, signal.SIGKILL); p.wait(); break
    time.sleep(0.5)
print('[memguard] exit=%s peak=%.2f GB time=%.0f s%s' % (p.returncode, peak, time.time() - t0, (' KILLED: ' + reason) if reason else ''))
