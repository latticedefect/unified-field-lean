import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScanSeven
/-!
# Certificates at the primes `p ≡ 7 mod 8`, `16001 ≤ p < 22001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 146 primes `p ≡ 7 mod 8` with `16001 ≤ p < 22001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found in the `2`-isogeny graph from `j = 1728`. `rowScan87_certRows87_2`: every prime `p ≡ 7 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_16007 : SsCert 16007 609 10932 = true := by decide +kernel
theorem ssCert_16063 : SsCert 16063 7515 14948 = true := by decide +kernel
theorem ssCert_16087 : SsCert 16087 12553 7153 = true := by decide +kernel
theorem ssCert_16103 : SsCert 16103 8782 14078 = true := by decide +kernel
theorem ssCert_16111 : SsCert 16111 484 447 = true := by decide +kernel
theorem ssCert_16127 : SsCert 16127 3198 7483 = true := by decide +kernel
theorem ssCert_16183 : SsCert 16183 4154 12629 = true := by decide +kernel
theorem ssCert_16223 : SsCert 16223 13734 2570 = true := by decide +kernel
theorem ssCert_16231 : SsCert 16231 13233 14538 = true := by decide +kernel
theorem ssCert_16319 : SsCert 16319 3251 3761 = true := by decide +kernel
theorem ssCert_16447 : SsCert 16447 7094 12739 = true := by decide +kernel
theorem ssCert_16487 : SsCert 16487 13731 491 = true := by decide +kernel
theorem ssCert_16519 : SsCert 16519 2279 13557 = true := by decide +kernel
theorem ssCert_16567 : SsCert 16567 15600 4691 = true := by decide +kernel
theorem ssCert_16607 : SsCert 16607 13149 4648 = true := by decide +kernel
theorem ssCert_16631 : SsCert 16631 14986 1412 = true := by decide +kernel
theorem ssCert_16703 : SsCert 16703 1714 7908 = true := by decide +kernel
theorem ssCert_16759 : SsCert 16759 5195 10311 = true := by decide +kernel
theorem ssCert_16823 : SsCert 16823 4026 2185 = true := by decide +kernel
theorem ssCert_16831 : SsCert 16831 11533 2315 = true := by decide +kernel
theorem ssCert_16871 : SsCert 16871 13110 8737 = true := by decide +kernel
theorem ssCert_16879 : SsCert 16879 10325 12427 = true := by decide +kernel
theorem ssCert_16903 : SsCert 16903 5945 1611 = true := by decide +kernel
theorem ssCert_16927 : SsCert 16927 14605 5640 = true := by decide +kernel
theorem ssCert_16943 : SsCert 16943 1025 12115 = true := by decide +kernel
theorem ssCert_17047 : SsCert 17047 16061 10354 = true := by decide +kernel
theorem ssCert_17159 : SsCert 17159 12854 6911 = true := by decide +kernel
theorem ssCert_17167 : SsCert 17167 6954 3326 = true := by decide +kernel
theorem ssCert_17183 : SsCert 17183 3483 8527 = true := by decide +kernel
theorem ssCert_17191 : SsCert 17191 8498 5493 = true := by decide +kernel
theorem ssCert_17207 : SsCert 17207 12612 11446 = true := by decide +kernel
theorem ssCert_17231 : SsCert 17231 8264 5014 = true := by decide +kernel
theorem ssCert_17239 : SsCert 17239 6590 16278 = true := by decide +kernel
theorem ssCert_17327 : SsCert 17327 1449 16783 = true := by decide +kernel
theorem ssCert_17351 : SsCert 17351 16271 15806 = true := by decide +kernel
theorem ssCert_17359 : SsCert 17359 7631 11820 = true := by decide +kernel
theorem ssCert_17383 : SsCert 17383 7735 11940 = true := by decide +kernel
theorem ssCert_17431 : SsCert 17431 14787 7443 = true := by decide +kernel
theorem ssCert_17471 : SsCert 17471 16738 15813 = true := by decide +kernel
theorem ssCert_17519 : SsCert 17519 9590 15159 = true := by decide +kernel
theorem ssCert_17551 : SsCert 17551 7254 6217 = true := by decide +kernel
theorem ssCert_17599 : SsCert 17599 1679 15357 = true := by decide +kernel
theorem ssCert_17623 : SsCert 17623 1524 16112 = true := by decide +kernel
theorem ssCert_17783 : SsCert 17783 9294 16049 = true := by decide +kernel
theorem ssCert_17791 : SsCert 17791 6159 11346 = true := by decide +kernel
theorem ssCert_17807 : SsCert 17807 17116 9163 = true := by decide +kernel
theorem ssCert_17839 : SsCert 17839 11889 15338 = true := by decide +kernel
theorem ssCert_17863 : SsCert 17863 1729 751 = true := by decide +kernel
theorem ssCert_17903 : SsCert 17903 17565 3547 = true := by decide +kernel
theorem ssCert_17911 : SsCert 17911 5797 8381 = true := by decide +kernel
theorem ssCert_17959 : SsCert 17959 12634 13898 = true := by decide +kernel
theorem ssCert_18047 : SsCert 18047 17279 2222 = true := by decide +kernel
theorem ssCert_18119 : SsCert 18119 16018 6094 = true := by decide +kernel
theorem ssCert_18127 : SsCert 18127 274 4708 = true := by decide +kernel
theorem ssCert_18143 : SsCert 18143 16940 702 = true := by decide +kernel
theorem ssCert_18191 : SsCert 18191 17909 11605 = true := by decide +kernel
theorem ssCert_18199 : SsCert 18199 12812 17159 = true := by decide +kernel
theorem ssCert_18223 : SsCert 18223 17032 14811 = true := by decide +kernel
theorem ssCert_18287 : SsCert 18287 15316 5925 = true := by decide +kernel
theorem ssCert_18311 : SsCert 18311 8677 6771 = true := by decide +kernel
theorem ssCert_18367 : SsCert 18367 4366 11738 = true := by decide +kernel
theorem ssCert_18439 : SsCert 18439 3761 3284 = true := by decide +kernel
theorem ssCert_18503 : SsCert 18503 14067 2627 = true := by decide +kernel
theorem ssCert_18583 : SsCert 18583 13101 17468 = true := by decide +kernel
theorem ssCert_18671 : SsCert 18671 2078 11170 = true := by decide +kernel
theorem ssCert_18679 : SsCert 18679 4230 10864 = true := by decide +kernel
theorem ssCert_18719 : SsCert 18719 687 4444 = true := by decide +kernel
theorem ssCert_18743 : SsCert 18743 7044 15205 = true := by decide +kernel
theorem ssCert_18839 : SsCert 18839 394 2801 = true := by decide +kernel
theorem ssCert_18911 : SsCert 18911 15959 3488 = true := by decide +kernel
theorem ssCert_18919 : SsCert 18919 13299 17608 = true := by decide +kernel
theorem ssCert_18959 : SsCert 18959 3312 1410 = true := by decide +kernel
theorem ssCert_19031 : SsCert 19031 4178 4581 = true := by decide +kernel
theorem ssCert_19079 : SsCert 19079 16529 10795 = true := by decide +kernel
theorem ssCert_19087 : SsCert 19087 7155 13234 = true := by decide +kernel
theorem ssCert_19183 : SsCert 19183 7508 12936 = true := by decide +kernel
theorem ssCert_19207 : SsCert 19207 75 13321 = true := by decide +kernel
theorem ssCert_19231 : SsCert 19231 2082 10584 = true := by decide +kernel
theorem ssCert_19319 : SsCert 19319 16376 17744 = true := by decide +kernel
theorem ssCert_19391 : SsCert 19391 1992 9580 = true := by decide +kernel
theorem ssCert_19423 : SsCert 19423 9340 2276 = true := by decide +kernel
theorem ssCert_19447 : SsCert 19447 7997 13065 = true := by decide +kernel
theorem ssCert_19463 : SsCert 19463 18022 1555 = true := by decide +kernel
theorem ssCert_19471 : SsCert 19471 7692 1958 = true := by decide +kernel
theorem ssCert_19543 : SsCert 19543 13838 19394 = true := by decide +kernel
theorem ssCert_19559 : SsCert 19559 12902 14236 = true := by decide +kernel
theorem ssCert_19583 : SsCert 19583 9687 3527 = true := by decide +kernel
theorem ssCert_19687 : SsCert 19687 11265 9012 = true := by decide +kernel
theorem ssCert_19727 : SsCert 19727 16285 15553 = true := by decide +kernel
theorem ssCert_19751 : SsCert 19751 16705 9659 = true := by decide +kernel
theorem ssCert_19759 : SsCert 19759 74 19754 = true := by decide +kernel
theorem ssCert_19919 : SsCert 19919 9099 11919 = true := by decide +kernel
theorem ssCert_19927 : SsCert 19927 7517 15702 = true := by decide +kernel
theorem ssCert_19991 : SsCert 19991 886 13813 = true := by decide +kernel
theorem ssCert_20023 : SsCert 20023 4878 4083 = true := by decide +kernel
theorem ssCert_20047 : SsCert 20047 1859 14435 = true := by decide +kernel
theorem ssCert_20063 : SsCert 20063 16279 18809 = true := by decide +kernel
theorem ssCert_20071 : SsCert 20071 11874 8061 = true := by decide +kernel
theorem ssCert_20143 : SsCert 20143 10065 9554 = true := by decide +kernel
theorem ssCert_20183 : SsCert 20183 11461 13230 = true := by decide +kernel
theorem ssCert_20231 : SsCert 20231 4853 11924 = true := by decide +kernel
theorem ssCert_20287 : SsCert 20287 15878 20246 = true := by decide +kernel
theorem ssCert_20327 : SsCert 20327 15532 9809 = true := by decide +kernel
theorem ssCert_20359 : SsCert 20359 11704 17083 = true := by decide +kernel
theorem ssCert_20399 : SsCert 20399 5325 6334 = true := by decide +kernel
theorem ssCert_20407 : SsCert 20407 8928 12035 = true := by decide +kernel
theorem ssCert_20431 : SsCert 20431 6874 14980 = true := by decide +kernel
theorem ssCert_20479 : SsCert 20479 847 12127 = true := by decide +kernel
theorem ssCert_20543 : SsCert 20543 8872 7674 = true := by decide +kernel
theorem ssCert_20551 : SsCert 20551 6208 20227 = true := by decide +kernel
theorem ssCert_20599 : SsCert 20599 19740 4442 = true := by decide +kernel
theorem ssCert_20639 : SsCert 20639 16581 1866 = true := by decide +kernel
theorem ssCert_20663 : SsCert 20663 20606 18863 = true := by decide +kernel
theorem ssCert_20719 : SsCert 20719 12869 437 = true := by decide +kernel
theorem ssCert_20743 : SsCert 20743 20607 1652 = true := by decide +kernel
theorem ssCert_20759 : SsCert 20759 15944 8437 = true := by decide +kernel
theorem ssCert_20807 : SsCert 20807 4796 9610 = true := by decide +kernel
theorem ssCert_20879 : SsCert 20879 155 1163 = true := by decide +kernel
theorem ssCert_20887 : SsCert 20887 5070 3953 = true := by decide +kernel
theorem ssCert_20903 : SsCert 20903 17634 1859 = true := by decide +kernel
theorem ssCert_20959 : SsCert 20959 6638 5619 = true := by decide +kernel
theorem ssCert_20983 : SsCert 20983 19812 10104 = true := by decide +kernel
theorem ssCert_21023 : SsCert 21023 7193 13745 = true := by decide +kernel
theorem ssCert_21031 : SsCert 21031 6790 2174 = true := by decide +kernel
theorem ssCert_21143 : SsCert 21143 15735 3351 = true := by decide +kernel
theorem ssCert_21191 : SsCert 21191 17485 2531 = true := by decide +kernel
theorem ssCert_21247 : SsCert 21247 16669 4695 = true := by decide +kernel
theorem ssCert_21319 : SsCert 21319 5925 12561 = true := by decide +kernel
theorem ssCert_21383 : SsCert 21383 7748 14187 = true := by decide +kernel
theorem ssCert_21391 : SsCert 21391 1317 19937 = true := by decide +kernel
theorem ssCert_21407 : SsCert 21407 17644 9398 = true := by decide +kernel
theorem ssCert_21487 : SsCert 21487 7791 1890 = true := by decide +kernel
theorem ssCert_21503 : SsCert 21503 12315 4129 = true := by decide +kernel
theorem ssCert_21559 : SsCert 21559 9381 16239 = true := by decide +kernel
theorem ssCert_21599 : SsCert 21599 5490 14316 = true := by decide +kernel
theorem ssCert_21647 : SsCert 21647 16946 13045 = true := by decide +kernel
theorem ssCert_21727 : SsCert 21727 15529 14514 = true := by decide +kernel
theorem ssCert_21751 : SsCert 21751 60 9063 = true := by decide +kernel
theorem ssCert_21767 : SsCert 21767 7210 1150 = true := by decide +kernel
theorem ssCert_21799 : SsCert 21799 47 16145 = true := by decide +kernel
theorem ssCert_21839 : SsCert 21839 5973 10708 = true := by decide +kernel
theorem ssCert_21863 : SsCert 21863 14503 16107 = true := by decide +kernel
theorem ssCert_21871 : SsCert 21871 6142 16227 = true := by decide +kernel
theorem ssCert_21911 : SsCert 21911 8740 989 = true := by decide +kernel
theorem ssCert_21943 : SsCert 21943 9286 20360 = true := by decide +kernel
theorem ssCert_21991 : SsCert 21991 1017 19912 = true := by decide +kernel

/-- The rows of the primes `p ≡ 7 mod 8`, `16001 ≤ p < 22001`, in increasing order. -/
def certRows87_2 : List CertRow := [
  ⟨16007, 609, 10932, ssCert_16007⟩, ⟨16063, 7515, 14948, ssCert_16063⟩, ⟨16087, 12553, 7153, ssCert_16087⟩, ⟨16103, 8782, 14078, ssCert_16103⟩,
  ⟨16111, 484, 447, ssCert_16111⟩, ⟨16127, 3198, 7483, ssCert_16127⟩, ⟨16183, 4154, 12629, ssCert_16183⟩, ⟨16223, 13734, 2570, ssCert_16223⟩,
  ⟨16231, 13233, 14538, ssCert_16231⟩, ⟨16319, 3251, 3761, ssCert_16319⟩, ⟨16447, 7094, 12739, ssCert_16447⟩, ⟨16487, 13731, 491, ssCert_16487⟩,
  ⟨16519, 2279, 13557, ssCert_16519⟩, ⟨16567, 15600, 4691, ssCert_16567⟩, ⟨16607, 13149, 4648, ssCert_16607⟩, ⟨16631, 14986, 1412, ssCert_16631⟩,
  ⟨16703, 1714, 7908, ssCert_16703⟩, ⟨16759, 5195, 10311, ssCert_16759⟩, ⟨16823, 4026, 2185, ssCert_16823⟩, ⟨16831, 11533, 2315, ssCert_16831⟩,
  ⟨16871, 13110, 8737, ssCert_16871⟩, ⟨16879, 10325, 12427, ssCert_16879⟩, ⟨16903, 5945, 1611, ssCert_16903⟩, ⟨16927, 14605, 5640, ssCert_16927⟩,
  ⟨16943, 1025, 12115, ssCert_16943⟩, ⟨17047, 16061, 10354, ssCert_17047⟩, ⟨17159, 12854, 6911, ssCert_17159⟩, ⟨17167, 6954, 3326, ssCert_17167⟩,
  ⟨17183, 3483, 8527, ssCert_17183⟩, ⟨17191, 8498, 5493, ssCert_17191⟩, ⟨17207, 12612, 11446, ssCert_17207⟩, ⟨17231, 8264, 5014, ssCert_17231⟩,
  ⟨17239, 6590, 16278, ssCert_17239⟩, ⟨17327, 1449, 16783, ssCert_17327⟩, ⟨17351, 16271, 15806, ssCert_17351⟩, ⟨17359, 7631, 11820, ssCert_17359⟩,
  ⟨17383, 7735, 11940, ssCert_17383⟩, ⟨17431, 14787, 7443, ssCert_17431⟩, ⟨17471, 16738, 15813, ssCert_17471⟩, ⟨17519, 9590, 15159, ssCert_17519⟩,
  ⟨17551, 7254, 6217, ssCert_17551⟩, ⟨17599, 1679, 15357, ssCert_17599⟩, ⟨17623, 1524, 16112, ssCert_17623⟩, ⟨17783, 9294, 16049, ssCert_17783⟩,
  ⟨17791, 6159, 11346, ssCert_17791⟩, ⟨17807, 17116, 9163, ssCert_17807⟩, ⟨17839, 11889, 15338, ssCert_17839⟩, ⟨17863, 1729, 751, ssCert_17863⟩,
  ⟨17903, 17565, 3547, ssCert_17903⟩, ⟨17911, 5797, 8381, ssCert_17911⟩, ⟨17959, 12634, 13898, ssCert_17959⟩, ⟨18047, 17279, 2222, ssCert_18047⟩,
  ⟨18119, 16018, 6094, ssCert_18119⟩, ⟨18127, 274, 4708, ssCert_18127⟩, ⟨18143, 16940, 702, ssCert_18143⟩, ⟨18191, 17909, 11605, ssCert_18191⟩,
  ⟨18199, 12812, 17159, ssCert_18199⟩, ⟨18223, 17032, 14811, ssCert_18223⟩, ⟨18287, 15316, 5925, ssCert_18287⟩, ⟨18311, 8677, 6771, ssCert_18311⟩,
  ⟨18367, 4366, 11738, ssCert_18367⟩, ⟨18439, 3761, 3284, ssCert_18439⟩, ⟨18503, 14067, 2627, ssCert_18503⟩, ⟨18583, 13101, 17468, ssCert_18583⟩,
  ⟨18671, 2078, 11170, ssCert_18671⟩, ⟨18679, 4230, 10864, ssCert_18679⟩, ⟨18719, 687, 4444, ssCert_18719⟩, ⟨18743, 7044, 15205, ssCert_18743⟩,
  ⟨18839, 394, 2801, ssCert_18839⟩, ⟨18911, 15959, 3488, ssCert_18911⟩, ⟨18919, 13299, 17608, ssCert_18919⟩, ⟨18959, 3312, 1410, ssCert_18959⟩,
  ⟨19031, 4178, 4581, ssCert_19031⟩, ⟨19079, 16529, 10795, ssCert_19079⟩, ⟨19087, 7155, 13234, ssCert_19087⟩, ⟨19183, 7508, 12936, ssCert_19183⟩,
  ⟨19207, 75, 13321, ssCert_19207⟩, ⟨19231, 2082, 10584, ssCert_19231⟩, ⟨19319, 16376, 17744, ssCert_19319⟩, ⟨19391, 1992, 9580, ssCert_19391⟩,
  ⟨19423, 9340, 2276, ssCert_19423⟩, ⟨19447, 7997, 13065, ssCert_19447⟩, ⟨19463, 18022, 1555, ssCert_19463⟩, ⟨19471, 7692, 1958, ssCert_19471⟩,
  ⟨19543, 13838, 19394, ssCert_19543⟩, ⟨19559, 12902, 14236, ssCert_19559⟩, ⟨19583, 9687, 3527, ssCert_19583⟩, ⟨19687, 11265, 9012, ssCert_19687⟩,
  ⟨19727, 16285, 15553, ssCert_19727⟩, ⟨19751, 16705, 9659, ssCert_19751⟩, ⟨19759, 74, 19754, ssCert_19759⟩, ⟨19919, 9099, 11919, ssCert_19919⟩,
  ⟨19927, 7517, 15702, ssCert_19927⟩, ⟨19991, 886, 13813, ssCert_19991⟩, ⟨20023, 4878, 4083, ssCert_20023⟩, ⟨20047, 1859, 14435, ssCert_20047⟩,
  ⟨20063, 16279, 18809, ssCert_20063⟩, ⟨20071, 11874, 8061, ssCert_20071⟩, ⟨20143, 10065, 9554, ssCert_20143⟩, ⟨20183, 11461, 13230, ssCert_20183⟩,
  ⟨20231, 4853, 11924, ssCert_20231⟩, ⟨20287, 15878, 20246, ssCert_20287⟩, ⟨20327, 15532, 9809, ssCert_20327⟩, ⟨20359, 11704, 17083, ssCert_20359⟩,
  ⟨20399, 5325, 6334, ssCert_20399⟩, ⟨20407, 8928, 12035, ssCert_20407⟩, ⟨20431, 6874, 14980, ssCert_20431⟩, ⟨20479, 847, 12127, ssCert_20479⟩,
  ⟨20543, 8872, 7674, ssCert_20543⟩, ⟨20551, 6208, 20227, ssCert_20551⟩, ⟨20599, 19740, 4442, ssCert_20599⟩, ⟨20639, 16581, 1866, ssCert_20639⟩,
  ⟨20663, 20606, 18863, ssCert_20663⟩, ⟨20719, 12869, 437, ssCert_20719⟩, ⟨20743, 20607, 1652, ssCert_20743⟩, ⟨20759, 15944, 8437, ssCert_20759⟩,
  ⟨20807, 4796, 9610, ssCert_20807⟩, ⟨20879, 155, 1163, ssCert_20879⟩, ⟨20887, 5070, 3953, ssCert_20887⟩, ⟨20903, 17634, 1859, ssCert_20903⟩,
  ⟨20959, 6638, 5619, ssCert_20959⟩, ⟨20983, 19812, 10104, ssCert_20983⟩, ⟨21023, 7193, 13745, ssCert_21023⟩, ⟨21031, 6790, 2174, ssCert_21031⟩,
  ⟨21143, 15735, 3351, ssCert_21143⟩, ⟨21191, 17485, 2531, ssCert_21191⟩, ⟨21247, 16669, 4695, ssCert_21247⟩, ⟨21319, 5925, 12561, ssCert_21319⟩,
  ⟨21383, 7748, 14187, ssCert_21383⟩, ⟨21391, 1317, 19937, ssCert_21391⟩, ⟨21407, 17644, 9398, ssCert_21407⟩, ⟨21487, 7791, 1890, ssCert_21487⟩,
  ⟨21503, 12315, 4129, ssCert_21503⟩, ⟨21559, 9381, 16239, ssCert_21559⟩, ⟨21599, 5490, 14316, ssCert_21599⟩, ⟨21647, 16946, 13045, ssCert_21647⟩,
  ⟨21727, 15529, 14514, ssCert_21727⟩, ⟨21751, 60, 9063, ssCert_21751⟩, ⟨21767, 7210, 1150, ssCert_21767⟩, ⟨21799, 47, 16145, ssCert_21799⟩,
  ⟨21839, 5973, 10708, ssCert_21839⟩, ⟨21863, 14503, 16107, ssCert_21863⟩, ⟨21871, 6142, 16227, ssCert_21871⟩, ⟨21911, 8740, 989, ssCert_21911⟩,
  ⟨21943, 9286, 20360, ssCert_21943⟩, ⟨21991, 1017, 19912, ssCert_21991⟩
]

/-- **The scan over `16001 ≤ n < 22001` passes**, checked by the kernel. -/
theorem rowScan87_certRows87_2 : rowScanMod8 7 6000 16001 certRows87_2 = true := by
  decide +kernel

end RH.OggTheorem
