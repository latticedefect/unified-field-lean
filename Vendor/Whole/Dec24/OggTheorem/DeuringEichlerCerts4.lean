import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScan
/-!
# Certificates at the primes `p ≡ 3 mod 8`, `28001 ≤ p < 34001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 152 primes `p ≡ 3 mod 8` with `28001 ≤ p < 34001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found among the `2`-isogeny neighbours of `j = 1728`. `rowScan8_certRows8_4`: every prime `p ≡ 3 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_28019 : SsCert 28019 22400 191 = true := by decide +kernel
theorem ssCert_28027 : SsCert 28027 12264 7137 = true := by decide +kernel
theorem ssCert_28051 : SsCert 28051 26654 5937 = true := by decide +kernel
theorem ssCert_28099 : SsCert 28099 16181 6432 = true := by decide +kernel
theorem ssCert_28123 : SsCert 28123 6306 20755 = true := by decide +kernel
theorem ssCert_28163 : SsCert 28163 4680 23392 = true := by decide +kernel
theorem ssCert_28211 : SsCert 28211 17467 21012 = true := by decide +kernel
theorem ssCert_28219 : SsCert 28219 25136 8851 = true := by decide +kernel
theorem ssCert_28283 : SsCert 28283 19995 27364 = true := by decide +kernel
theorem ssCert_28307 : SsCert 28307 14162 4390 = true := by decide +kernel
theorem ssCert_28387 : SsCert 28387 19990 7869 = true := by decide +kernel
theorem ssCert_28403 : SsCert 28403 17912 24316 = true := by decide +kernel
theorem ssCert_28411 : SsCert 28411 18332 20928 = true := by decide +kernel
theorem ssCert_28499 : SsCert 28499 25407 4128 = true := by decide +kernel
theorem ssCert_28547 : SsCert 28547 22219 15929 = true := by decide +kernel
theorem ssCert_28571 : SsCert 28571 2688 18487 = true := by decide +kernel
theorem ssCert_28579 : SsCert 28579 20537 11417 = true := by decide +kernel
theorem ssCert_28603 : SsCert 28603 25967 4639 = true := by decide +kernel
theorem ssCert_28619 : SsCert 28619 17670 224 = true := by decide +kernel
theorem ssCert_28627 : SsCert 28627 11811 13574 = true := by decide +kernel
theorem ssCert_28643 : SsCert 28643 13854 22474 = true := by decide +kernel
theorem ssCert_28723 : SsCert 28723 20286 25359 = true := by decide +kernel
theorem ssCert_28771 : SsCert 28771 25458 21450 = true := by decide +kernel
theorem ssCert_28843 : SsCert 28843 21857 3698 = true := by decide +kernel
theorem ssCert_28859 : SsCert 28859 10393 11074 = true := by decide +kernel
theorem ssCert_28867 : SsCert 28867 23326 26317 = true := by decide +kernel
theorem ssCert_28979 : SsCert 28979 12117 11270 = true := by decide +kernel
theorem ssCert_29027 : SsCert 29027 2496 2235 = true := by decide +kernel
theorem ssCert_29059 : SsCert 29059 22407 15987 = true := by decide +kernel
theorem ssCert_29123 : SsCert 29123 15543 8531 = true := by decide +kernel
theorem ssCert_29131 : SsCert 29131 26138 26680 = true := by decide +kernel
theorem ssCert_29147 : SsCert 29147 13106 9076 = true := by decide +kernel
theorem ssCert_29179 : SsCert 29179 5387 17837 = true := by decide +kernel
theorem ssCert_29243 : SsCert 29243 1983 16973 = true := by decide +kernel
theorem ssCert_29251 : SsCert 29251 8708 15983 = true := by decide +kernel
theorem ssCert_29339 : SsCert 29339 1547 8397 = true := by decide +kernel
theorem ssCert_29347 : SsCert 29347 15780 3223 = true := by decide +kernel
theorem ssCert_29363 : SsCert 29363 28689 25101 = true := by decide +kernel
theorem ssCert_29387 : SsCert 29387 24271 25321 = true := by decide +kernel
theorem ssCert_29411 : SsCert 29411 22682 13464 = true := by decide +kernel
theorem ssCert_29443 : SsCert 29443 7019 26872 = true := by decide +kernel
theorem ssCert_29483 : SsCert 29483 19037 16643 = true := by decide +kernel
theorem ssCert_29531 : SsCert 29531 7551 18668 = true := by decide +kernel
theorem ssCert_29587 : SsCert 29587 7433 28947 = true := by decide +kernel
theorem ssCert_29611 : SsCert 29611 10670 1554 = true := by decide +kernel
theorem ssCert_29683 : SsCert 29683 23771 28349 = true := by decide +kernel
theorem ssCert_29723 : SsCert 29723 22037 20277 = true := by decide +kernel
theorem ssCert_29803 : SsCert 29803 11085 26680 = true := by decide +kernel
theorem ssCert_29819 : SsCert 29819 19170 24121 = true := by decide +kernel
theorem ssCert_29851 : SsCert 29851 975 26111 = true := by decide +kernel
theorem ssCert_29867 : SsCert 29867 13172 11939 = true := by decide +kernel
theorem ssCert_29947 : SsCert 29947 20560 12854 = true := by decide +kernel
theorem ssCert_30011 : SsCert 30011 12112 22341 = true := by decide +kernel
theorem ssCert_30059 : SsCert 30059 6000 16794 = true := by decide +kernel
theorem ssCert_30091 : SsCert 30091 10353 13405 = true := by decide +kernel
theorem ssCert_30139 : SsCert 30139 22598 13133 = true := by decide +kernel
theorem ssCert_30187 : SsCert 30187 4858 13953 = true := by decide +kernel
theorem ssCert_30203 : SsCert 30203 21749 3101 = true := by decide +kernel
theorem ssCert_30211 : SsCert 30211 15100 19807 = true := by decide +kernel
theorem ssCert_30259 : SsCert 30259 22368 14699 = true := by decide +kernel
theorem ssCert_30307 : SsCert 30307 6319 11538 = true := by decide +kernel
theorem ssCert_30323 : SsCert 30323 27496 19286 = true := by decide +kernel
theorem ssCert_30347 : SsCert 30347 11706 22695 = true := by decide +kernel
theorem ssCert_30403 : SsCert 30403 25600 27713 = true := by decide +kernel
theorem ssCert_30427 : SsCert 30427 22679 11990 = true := by decide +kernel
theorem ssCert_30467 : SsCert 30467 27475 2072 = true := by decide +kernel
theorem ssCert_30491 : SsCert 30491 9777 13241 = true := by decide +kernel
theorem ssCert_30539 : SsCert 30539 12165 17055 = true := by decide +kernel
theorem ssCert_30643 : SsCert 30643 4335 24032 = true := by decide +kernel
theorem ssCert_30707 : SsCert 30707 8168 8510 = true := by decide +kernel
theorem ssCert_30763 : SsCert 30763 3087 22633 = true := by decide +kernel
theorem ssCert_30803 : SsCert 30803 15541 10553 = true := by decide +kernel
theorem ssCert_30851 : SsCert 30851 138 22361 = true := by decide +kernel
theorem ssCert_30859 : SsCert 30859 17971 5469 = true := by decide +kernel
theorem ssCert_30931 : SsCert 30931 3906 5714 = true := by decide +kernel
theorem ssCert_30971 : SsCert 30971 10454 1259 = true := by decide +kernel
theorem ssCert_31019 : SsCert 31019 803 27929 = true := by decide +kernel
theorem ssCert_31051 : SsCert 31051 5437 11242 = true := by decide +kernel
theorem ssCert_31091 : SsCert 31091 13000 28354 = true := by decide +kernel
theorem ssCert_31123 : SsCert 31123 29387 27748 = true := by decide +kernel
theorem ssCert_31139 : SsCert 31139 6434 22645 = true := by decide +kernel
theorem ssCert_31147 : SsCert 31147 3704 28726 = true := by decide +kernel
theorem ssCert_31219 : SsCert 31219 3838 2011 = true := by decide +kernel
theorem ssCert_31259 : SsCert 31259 26820 16425 = true := by decide +kernel
theorem ssCert_31267 : SsCert 31267 2299 17120 = true := by decide +kernel
theorem ssCert_31307 : SsCert 31307 22510 592 = true := by decide +kernel
theorem ssCert_31379 : SsCert 31379 29843 12460 = true := by decide +kernel
theorem ssCert_31387 : SsCert 31387 19608 28542 = true := by decide +kernel
theorem ssCert_31531 : SsCert 31531 24757 16510 = true := by decide +kernel
theorem ssCert_31547 : SsCert 31547 8929 9450 = true := by decide +kernel
theorem ssCert_31627 : SsCert 31627 8679 29800 = true := by decide +kernel
theorem ssCert_31643 : SsCert 31643 17963 2966 = true := by decide +kernel
theorem ssCert_31667 : SsCert 31667 7401 13475 = true := by decide +kernel
theorem ssCert_31699 : SsCert 31699 4345 8616 = true := by decide +kernel
theorem ssCert_31723 : SsCert 31723 25084 14926 = true := by decide +kernel
theorem ssCert_31771 : SsCert 31771 25274 12781 = true := by decide +kernel
theorem ssCert_31859 : SsCert 31859 21106 28081 = true := by decide +kernel
theorem ssCert_31883 : SsCert 31883 19355 11421 = true := by decide +kernel
theorem ssCert_31891 : SsCert 31891 24467 9165 = true := by decide +kernel
theorem ssCert_31907 : SsCert 31907 17959 3248 = true := by decide +kernel
theorem ssCert_31963 : SsCert 31963 23183 29499 = true := by decide +kernel
theorem ssCert_32003 : SsCert 32003 8802 8966 = true := by decide +kernel
theorem ssCert_32027 : SsCert 32027 17431 17916 = true := by decide +kernel
theorem ssCert_32051 : SsCert 32051 29347 23606 = true := by decide +kernel
theorem ssCert_32059 : SsCert 32059 4095 27865 = true := by decide +kernel
theorem ssCert_32083 : SsCert 32083 31833 17751 = true := by decide +kernel
theorem ssCert_32099 : SsCert 32099 18797 27168 = true := by decide +kernel
theorem ssCert_32203 : SsCert 32203 28935 18922 = true := by decide +kernel
theorem ssCert_32251 : SsCert 32251 19180 26038 = true := by decide +kernel
theorem ssCert_32299 : SsCert 32299 31198 13462 = true := by decide +kernel
theorem ssCert_32323 : SsCert 32323 31916 14950 = true := by decide +kernel
theorem ssCert_32363 : SsCert 32363 23839 12134 = true := by decide +kernel
theorem ssCert_32371 : SsCert 32371 19905 785 = true := by decide +kernel
theorem ssCert_32411 : SsCert 32411 20229 7446 = true := by decide +kernel
theorem ssCert_32443 : SsCert 32443 17678 5533 = true := by decide +kernel
theorem ssCert_32467 : SsCert 32467 17097 6058 = true := by decide +kernel
theorem ssCert_32491 : SsCert 32491 6545 11454 = true := by decide +kernel
theorem ssCert_32507 : SsCert 32507 166 10317 = true := by decide +kernel
theorem ssCert_32531 : SsCert 32531 28457 11911 = true := by decide +kernel
theorem ssCert_32563 : SsCert 32563 8460 31357 = true := by decide +kernel
theorem ssCert_32579 : SsCert 32579 21148 7952 = true := by decide +kernel
theorem ssCert_32587 : SsCert 32587 1962 13719 = true := by decide +kernel
theorem ssCert_32603 : SsCert 32603 22029 11061 = true := by decide +kernel
theorem ssCert_32611 : SsCert 32611 21973 2346 = true := by decide +kernel
theorem ssCert_32707 : SsCert 32707 13348 17011 = true := by decide +kernel
theorem ssCert_32771 : SsCert 32771 27171 24435 = true := by decide +kernel
theorem ssCert_32779 : SsCert 32779 12041 29546 = true := by decide +kernel
theorem ssCert_32803 : SsCert 32803 4302 24883 = true := by decide +kernel
theorem ssCert_32843 : SsCert 32843 32230 6513 = true := by decide +kernel
theorem ssCert_32939 : SsCert 32939 13014 22310 = true := by decide +kernel
theorem ssCert_32971 : SsCert 32971 17545 13160 = true := by decide +kernel
theorem ssCert_32987 : SsCert 32987 19683 25031 = true := by decide +kernel
theorem ssCert_33083 : SsCert 33083 19789 18673 = true := by decide +kernel
theorem ssCert_33091 : SsCert 33091 16103 6318 = true := by decide +kernel
theorem ssCert_33107 : SsCert 33107 921 7800 = true := by decide +kernel
theorem ssCert_33179 : SsCert 33179 20448 2292 = true := by decide +kernel
theorem ssCert_33203 : SsCert 33203 31869 29718 = true := by decide +kernel
theorem ssCert_33211 : SsCert 33211 29234 27279 = true := by decide +kernel
theorem ssCert_33331 : SsCert 33331 2684 16868 = true := by decide +kernel
theorem ssCert_33347 : SsCert 33347 6046 5912 = true := by decide +kernel
theorem ssCert_33403 : SsCert 33403 10148 2662 = true := by decide +kernel
theorem ssCert_33427 : SsCert 33427 5437 28525 = true := by decide +kernel
theorem ssCert_33547 : SsCert 33547 2175 27046 = true := by decide +kernel
theorem ssCert_33563 : SsCert 33563 26006 30430 = true := by decide +kernel
theorem ssCert_33587 : SsCert 33587 8683 9553 = true := by decide +kernel
theorem ssCert_33619 : SsCert 33619 10974 20637 = true := by decide +kernel
theorem ssCert_33739 : SsCert 33739 22223 25476 = true := by decide +kernel
theorem ssCert_33811 : SsCert 33811 14540 2268 = true := by decide +kernel
theorem ssCert_33827 : SsCert 33827 13844 20125 = true := by decide +kernel
theorem ssCert_33851 : SsCert 33851 15553 2089 = true := by decide +kernel
theorem ssCert_33923 : SsCert 33923 1794 24415 = true := by decide +kernel
theorem ssCert_33931 : SsCert 33931 17058 8992 = true := by decide +kernel

/-- The rows of the primes `p ≡ 3 mod 8`, `28001 ≤ p < 34001`, in increasing order. -/
def certRows8_4 : List CertRow := [
  ⟨28019, 22400, 191, ssCert_28019⟩, ⟨28027, 12264, 7137, ssCert_28027⟩, ⟨28051, 26654, 5937, ssCert_28051⟩, ⟨28099, 16181, 6432, ssCert_28099⟩,
  ⟨28123, 6306, 20755, ssCert_28123⟩, ⟨28163, 4680, 23392, ssCert_28163⟩, ⟨28211, 17467, 21012, ssCert_28211⟩, ⟨28219, 25136, 8851, ssCert_28219⟩,
  ⟨28283, 19995, 27364, ssCert_28283⟩, ⟨28307, 14162, 4390, ssCert_28307⟩, ⟨28387, 19990, 7869, ssCert_28387⟩, ⟨28403, 17912, 24316, ssCert_28403⟩,
  ⟨28411, 18332, 20928, ssCert_28411⟩, ⟨28499, 25407, 4128, ssCert_28499⟩, ⟨28547, 22219, 15929, ssCert_28547⟩, ⟨28571, 2688, 18487, ssCert_28571⟩,
  ⟨28579, 20537, 11417, ssCert_28579⟩, ⟨28603, 25967, 4639, ssCert_28603⟩, ⟨28619, 17670, 224, ssCert_28619⟩, ⟨28627, 11811, 13574, ssCert_28627⟩,
  ⟨28643, 13854, 22474, ssCert_28643⟩, ⟨28723, 20286, 25359, ssCert_28723⟩, ⟨28771, 25458, 21450, ssCert_28771⟩, ⟨28843, 21857, 3698, ssCert_28843⟩,
  ⟨28859, 10393, 11074, ssCert_28859⟩, ⟨28867, 23326, 26317, ssCert_28867⟩, ⟨28979, 12117, 11270, ssCert_28979⟩, ⟨29027, 2496, 2235, ssCert_29027⟩,
  ⟨29059, 22407, 15987, ssCert_29059⟩, ⟨29123, 15543, 8531, ssCert_29123⟩, ⟨29131, 26138, 26680, ssCert_29131⟩, ⟨29147, 13106, 9076, ssCert_29147⟩,
  ⟨29179, 5387, 17837, ssCert_29179⟩, ⟨29243, 1983, 16973, ssCert_29243⟩, ⟨29251, 8708, 15983, ssCert_29251⟩, ⟨29339, 1547, 8397, ssCert_29339⟩,
  ⟨29347, 15780, 3223, ssCert_29347⟩, ⟨29363, 28689, 25101, ssCert_29363⟩, ⟨29387, 24271, 25321, ssCert_29387⟩, ⟨29411, 22682, 13464, ssCert_29411⟩,
  ⟨29443, 7019, 26872, ssCert_29443⟩, ⟨29483, 19037, 16643, ssCert_29483⟩, ⟨29531, 7551, 18668, ssCert_29531⟩, ⟨29587, 7433, 28947, ssCert_29587⟩,
  ⟨29611, 10670, 1554, ssCert_29611⟩, ⟨29683, 23771, 28349, ssCert_29683⟩, ⟨29723, 22037, 20277, ssCert_29723⟩, ⟨29803, 11085, 26680, ssCert_29803⟩,
  ⟨29819, 19170, 24121, ssCert_29819⟩, ⟨29851, 975, 26111, ssCert_29851⟩, ⟨29867, 13172, 11939, ssCert_29867⟩, ⟨29947, 20560, 12854, ssCert_29947⟩,
  ⟨30011, 12112, 22341, ssCert_30011⟩, ⟨30059, 6000, 16794, ssCert_30059⟩, ⟨30091, 10353, 13405, ssCert_30091⟩, ⟨30139, 22598, 13133, ssCert_30139⟩,
  ⟨30187, 4858, 13953, ssCert_30187⟩, ⟨30203, 21749, 3101, ssCert_30203⟩, ⟨30211, 15100, 19807, ssCert_30211⟩, ⟨30259, 22368, 14699, ssCert_30259⟩,
  ⟨30307, 6319, 11538, ssCert_30307⟩, ⟨30323, 27496, 19286, ssCert_30323⟩, ⟨30347, 11706, 22695, ssCert_30347⟩, ⟨30403, 25600, 27713, ssCert_30403⟩,
  ⟨30427, 22679, 11990, ssCert_30427⟩, ⟨30467, 27475, 2072, ssCert_30467⟩, ⟨30491, 9777, 13241, ssCert_30491⟩, ⟨30539, 12165, 17055, ssCert_30539⟩,
  ⟨30643, 4335, 24032, ssCert_30643⟩, ⟨30707, 8168, 8510, ssCert_30707⟩, ⟨30763, 3087, 22633, ssCert_30763⟩, ⟨30803, 15541, 10553, ssCert_30803⟩,
  ⟨30851, 138, 22361, ssCert_30851⟩, ⟨30859, 17971, 5469, ssCert_30859⟩, ⟨30931, 3906, 5714, ssCert_30931⟩, ⟨30971, 10454, 1259, ssCert_30971⟩,
  ⟨31019, 803, 27929, ssCert_31019⟩, ⟨31051, 5437, 11242, ssCert_31051⟩, ⟨31091, 13000, 28354, ssCert_31091⟩, ⟨31123, 29387, 27748, ssCert_31123⟩,
  ⟨31139, 6434, 22645, ssCert_31139⟩, ⟨31147, 3704, 28726, ssCert_31147⟩, ⟨31219, 3838, 2011, ssCert_31219⟩, ⟨31259, 26820, 16425, ssCert_31259⟩,
  ⟨31267, 2299, 17120, ssCert_31267⟩, ⟨31307, 22510, 592, ssCert_31307⟩, ⟨31379, 29843, 12460, ssCert_31379⟩, ⟨31387, 19608, 28542, ssCert_31387⟩,
  ⟨31531, 24757, 16510, ssCert_31531⟩, ⟨31547, 8929, 9450, ssCert_31547⟩, ⟨31627, 8679, 29800, ssCert_31627⟩, ⟨31643, 17963, 2966, ssCert_31643⟩,
  ⟨31667, 7401, 13475, ssCert_31667⟩, ⟨31699, 4345, 8616, ssCert_31699⟩, ⟨31723, 25084, 14926, ssCert_31723⟩, ⟨31771, 25274, 12781, ssCert_31771⟩,
  ⟨31859, 21106, 28081, ssCert_31859⟩, ⟨31883, 19355, 11421, ssCert_31883⟩, ⟨31891, 24467, 9165, ssCert_31891⟩, ⟨31907, 17959, 3248, ssCert_31907⟩,
  ⟨31963, 23183, 29499, ssCert_31963⟩, ⟨32003, 8802, 8966, ssCert_32003⟩, ⟨32027, 17431, 17916, ssCert_32027⟩, ⟨32051, 29347, 23606, ssCert_32051⟩,
  ⟨32059, 4095, 27865, ssCert_32059⟩, ⟨32083, 31833, 17751, ssCert_32083⟩, ⟨32099, 18797, 27168, ssCert_32099⟩, ⟨32203, 28935, 18922, ssCert_32203⟩,
  ⟨32251, 19180, 26038, ssCert_32251⟩, ⟨32299, 31198, 13462, ssCert_32299⟩, ⟨32323, 31916, 14950, ssCert_32323⟩, ⟨32363, 23839, 12134, ssCert_32363⟩,
  ⟨32371, 19905, 785, ssCert_32371⟩, ⟨32411, 20229, 7446, ssCert_32411⟩, ⟨32443, 17678, 5533, ssCert_32443⟩, ⟨32467, 17097, 6058, ssCert_32467⟩,
  ⟨32491, 6545, 11454, ssCert_32491⟩, ⟨32507, 166, 10317, ssCert_32507⟩, ⟨32531, 28457, 11911, ssCert_32531⟩, ⟨32563, 8460, 31357, ssCert_32563⟩,
  ⟨32579, 21148, 7952, ssCert_32579⟩, ⟨32587, 1962, 13719, ssCert_32587⟩, ⟨32603, 22029, 11061, ssCert_32603⟩, ⟨32611, 21973, 2346, ssCert_32611⟩,
  ⟨32707, 13348, 17011, ssCert_32707⟩, ⟨32771, 27171, 24435, ssCert_32771⟩, ⟨32779, 12041, 29546, ssCert_32779⟩, ⟨32803, 4302, 24883, ssCert_32803⟩,
  ⟨32843, 32230, 6513, ssCert_32843⟩, ⟨32939, 13014, 22310, ssCert_32939⟩, ⟨32971, 17545, 13160, ssCert_32971⟩, ⟨32987, 19683, 25031, ssCert_32987⟩,
  ⟨33083, 19789, 18673, ssCert_33083⟩, ⟨33091, 16103, 6318, ssCert_33091⟩, ⟨33107, 921, 7800, ssCert_33107⟩, ⟨33179, 20448, 2292, ssCert_33179⟩,
  ⟨33203, 31869, 29718, ssCert_33203⟩, ⟨33211, 29234, 27279, ssCert_33211⟩, ⟨33331, 2684, 16868, ssCert_33331⟩, ⟨33347, 6046, 5912, ssCert_33347⟩,
  ⟨33403, 10148, 2662, ssCert_33403⟩, ⟨33427, 5437, 28525, ssCert_33427⟩, ⟨33547, 2175, 27046, ssCert_33547⟩, ⟨33563, 26006, 30430, ssCert_33563⟩,
  ⟨33587, 8683, 9553, ssCert_33587⟩, ⟨33619, 10974, 20637, ssCert_33619⟩, ⟨33739, 22223, 25476, ssCert_33739⟩, ⟨33811, 14540, 2268, ssCert_33811⟩,
  ⟨33827, 13844, 20125, ssCert_33827⟩, ⟨33851, 15553, 2089, ssCert_33851⟩, ⟨33923, 1794, 24415, ssCert_33923⟩, ⟨33931, 17058, 8992, ssCert_33931⟩
]

/-- **The scan over `28001 ≤ n < 34001` passes**, checked by the kernel. -/
theorem rowScan8_certRows8_4 : rowScan8 6000 28001 certRows8_4 = true := by
  decide +kernel

end RH.OggTheorem
