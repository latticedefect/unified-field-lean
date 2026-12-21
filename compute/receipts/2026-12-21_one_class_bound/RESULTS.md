# one_class_bound — results (2026-12-21)

VERDICT: negative

| quantity | value |
|---|---|
| p = 3: N_p, |shell p^2|, lambda_p | [1120, 181680, '28000/81'] |
| p = 3: old / S(E8), new / S(E8) | ['364', '-1484/81'] |
| p = 3: max, min, mean of |S_l|/S(E8); count with |S_l| = S(E8) | [1.0, 0.231824, 0.544738, 112] |
| p = 3: one-class bound on |lambda_p|; Ramanujan window | ['1120', [336, 444]] |
| p = 3: fluctuation lambda_p - (p^5+p^4+p^3+p^2+p), tr Sym^2 = fluctuation/p^3 | ['-1403/81', -0.641518] |
| p = 5: N_p, |shell p^2|, lambda_p | [19656, 3780240, '59995656/15625'] |
| p = 5: old / S(E8), new / S(E8) | ['3906', '-1035594/15625'] |
| p = 5: max, min, mean of |S_l|/S(E8); count with |S_l| = S(E8) | [1.0, 0.0976, 0.440842, 808] |
| p = 5: one-class bound on |lambda_p|; Ramanujan window | ['19656', [3780, 4280]] |
| p = 5: fluctuation lambda_p - (p^5+p^4+p^3+p^2+p), tr Sym^2 = fluctuation/p^3 | ['-1019969/15625', -0.522224] |

| check | holds |
|---|---|
| E8: 240 roots, S(E8) = 30720 | True |
| (a) p = 3: every neighbour has 240 roots | True |
| (b) p = 3: lambda_p = p^5 + p^4 + p^2 + p + tau(p)^2/p^8 | True |
| (c) p = 3: old = p^5+...+1, new = (tau(p^2) - p^8)/p^8 | True |
| hypothesis p = 3: term-by-term one-class bound inside the Ramanujan window | False |
| (a) p = 5: every neighbour has 240 roots | True |
| (b) p = 5: lambda_p = p^5 + p^4 + p^2 + p + tau(p)^2/p^8 | True |
| (c) p = 5: old = p^5+...+1, new = (tau(p^2) - p^8)/p^8 | True |
| hypothesis p = 5: term-by-term one-class bound inside the Ramanujan window | False |
