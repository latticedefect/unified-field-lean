# Writes intake/raw/plans_2026-12-24/x_icosian/Axioms.lean: imports the IcosianStitch modules, one #print axioms per theorem.
import re, sys
root = '/Users/tomblackburn/Developer/unified-field-lean/'
files = sys.argv[1:]
out = []
names = []
for f in files:
    out.append('import Vendor.Whole.Dec24.IcosianStitch.' + f)
for f in files:
    src = open(root + 'Vendor/Whole/Dec24/IcosianStitch/' + f + '.lean').read()
    for m in re.finditer(r'^theorem (\S+)', src, re.M):
        names.append('RH.IcosianStitch.' + m.group(1))
out.append('')
for n in names:
    out.append('#print axioms ' + n)
open(root + 'intake/raw/plans_2026-12-24/x_icosian/Axioms.lean', 'w').write('\n'.join(out) + '\n')
print(len(names), 'theorems')
