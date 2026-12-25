import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScanSeven
/-!
# Certificates at the primes `p ≡ 7 mod 8`, `22001 ≤ p < 28001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 151 primes `p ≡ 7 mod 8` with `22001 ≤ p < 28001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found in the `2`-isogeny graph from `j = 1728`. `rowScan87_certRows87_3`: every prime `p ≡ 7 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_22031 : SsCert 22031 909 19846 = true := by decide +kernel
theorem ssCert_22039 : SsCert 22039 5414 8347 = true := by decide +kernel
theorem ssCert_22063 : SsCert 22063 20737 5869 = true := by decide +kernel
theorem ssCert_22079 : SsCert 22079 19443 6053 = true := by decide +kernel
theorem ssCert_22111 : SsCert 22111 14387 16920 = true := by decide +kernel
theorem ssCert_22159 : SsCert 22159 13261 2234 = true := by decide +kernel
theorem ssCert_22247 : SsCert 22247 10109 17551 = true := by decide +kernel
theorem ssCert_22271 : SsCert 22271 1564 8917 = true := by decide +kernel
theorem ssCert_22279 : SsCert 22279 8006 14866 = true := by decide +kernel
theorem ssCert_22303 : SsCert 22303 3382 422 = true := by decide +kernel
theorem ssCert_22343 : SsCert 22343 4992 454 = true := by decide +kernel
theorem ssCert_22367 : SsCert 22367 2502 5136 = true := by decide +kernel
theorem ssCert_22391 : SsCert 22391 9772 14956 = true := by decide +kernel
theorem ssCert_22447 : SsCert 22447 12470 3658 = true := by decide +kernel
theorem ssCert_22511 : SsCert 22511 20225 13953 = true := by decide +kernel
theorem ssCert_22543 : SsCert 22543 20959 14447 = true := by decide +kernel
theorem ssCert_22567 : SsCert 22567 8402 14092 = true := by decide +kernel
theorem ssCert_22639 : SsCert 22639 21610 10302 = true := by decide +kernel
theorem ssCert_22679 : SsCert 22679 9083 8206 = true := by decide +kernel
theorem ssCert_22727 : SsCert 22727 2432 4822 = true := by decide +kernel
theorem ssCert_22751 : SsCert 22751 20393 3409 = true := by decide +kernel
theorem ssCert_22783 : SsCert 22783 21772 61 = true := by decide +kernel
theorem ssCert_22807 : SsCert 22807 22404 18644 = true := by decide +kernel
theorem ssCert_22871 : SsCert 22871 21318 9792 = true := by decide +kernel
theorem ssCert_22943 : SsCert 22943 4431 9672 = true := by decide +kernel
theorem ssCert_23039 : SsCert 23039 2405 16573 = true := by decide +kernel
theorem ssCert_23063 : SsCert 23063 21431 12592 = true := by decide +kernel
theorem ssCert_23071 : SsCert 23071 13383 17631 = true := by decide +kernel
theorem ssCert_23087 : SsCert 23087 15203 8446 = true := by decide +kernel
theorem ssCert_23143 : SsCert 23143 19664 21799 = true := by decide +kernel
theorem ssCert_23159 : SsCert 23159 16093 22726 = true := by decide +kernel
theorem ssCert_23167 : SsCert 23167 16081 9037 = true := by decide +kernel
theorem ssCert_23279 : SsCert 23279 21695 20897 = true := by decide +kernel
theorem ssCert_23311 : SsCert 23311 5112 7914 = true := by decide +kernel
theorem ssCert_23327 : SsCert 23327 4225 22958 = true := by decide +kernel
theorem ssCert_23399 : SsCert 23399 18653 22412 = true := by decide +kernel
theorem ssCert_23431 : SsCert 23431 1013 17052 = true := by decide +kernel
theorem ssCert_23447 : SsCert 23447 22925 4286 = true := by decide +kernel
theorem ssCert_23567 : SsCert 23567 12171 5109 = true := by decide +kernel
theorem ssCert_23599 : SsCert 23599 2205 5480 = true := by decide +kernel
theorem ssCert_23623 : SsCert 23623 19859 23108 = true := by decide +kernel
theorem ssCert_23663 : SsCert 23663 22770 17574 = true := by decide +kernel
theorem ssCert_23671 : SsCert 23671 1058 9961 = true := by decide +kernel
theorem ssCert_23687 : SsCert 23687 21484 17457 = true := by decide +kernel
theorem ssCert_23719 : SsCert 23719 426 14912 = true := by decide +kernel
theorem ssCert_23743 : SsCert 23743 23070 9089 = true := by decide +kernel
theorem ssCert_23767 : SsCert 23767 9660 1432 = true := by decide +kernel
theorem ssCert_23831 : SsCert 23831 8796 7799 = true := by decide +kernel
theorem ssCert_23879 : SsCert 23879 21846 13703 = true := by decide +kernel
theorem ssCert_23887 : SsCert 23887 6073 3389 = true := by decide +kernel
theorem ssCert_23911 : SsCert 23911 10411 2895 = true := by decide +kernel
theorem ssCert_24007 : SsCert 24007 18629 1784 = true := by decide +kernel
theorem ssCert_24023 : SsCert 24023 3524 7597 = true := by decide +kernel
theorem ssCert_24071 : SsCert 24071 6282 22485 = true := by decide +kernel
theorem ssCert_24103 : SsCert 24103 17795 12589 = true := by decide +kernel
theorem ssCert_24151 : SsCert 24151 1232 20432 = true := by decide +kernel
theorem ssCert_24223 : SsCert 24223 5555 645 = true := by decide +kernel
theorem ssCert_24239 : SsCert 24239 16650 14013 = true := by decide +kernel
theorem ssCert_24247 : SsCert 24247 6489 15795 = true := by decide +kernel
theorem ssCert_24359 : SsCert 24359 7538 13077 = true := by decide +kernel
theorem ssCert_24391 : SsCert 24391 20614 10333 = true := by decide +kernel
theorem ssCert_24407 : SsCert 24407 16720 2205 = true := by decide +kernel
theorem ssCert_24439 : SsCert 24439 18169 2443 = true := by decide +kernel
theorem ssCert_24527 : SsCert 24527 23645 14085 = true := by decide +kernel
theorem ssCert_24551 : SsCert 24551 12167 6879 = true := by decide +kernel
theorem ssCert_24623 : SsCert 24623 9963 17444 = true := by decide +kernel
theorem ssCert_24631 : SsCert 24631 22497 5192 = true := by decide +kernel
theorem ssCert_24671 : SsCert 24671 20862 2719 = true := by decide +kernel
theorem ssCert_24767 : SsCert 24767 19116 12876 = true := by decide +kernel
theorem ssCert_24799 : SsCert 24799 23063 10862 = true := by decide +kernel
theorem ssCert_24847 : SsCert 24847 1328 15530 = true := by decide +kernel
theorem ssCert_24919 : SsCert 24919 24915 20203 = true := by decide +kernel
theorem ssCert_24943 : SsCert 24943 15581 7004 = true := by decide +kernel
theorem ssCert_24967 : SsCert 24967 7330 11360 = true := by decide +kernel
theorem ssCert_25031 : SsCert 25031 1437 10420 = true := by decide +kernel
theorem ssCert_25087 : SsCert 25087 2738 7643 = true := by decide +kernel
theorem ssCert_25111 : SsCert 25111 1809 10526 = true := by decide +kernel
theorem ssCert_25127 : SsCert 25127 23924 24859 = true := by decide +kernel
theorem ssCert_25183 : SsCert 25183 4458 2436 = true := by decide +kernel
theorem ssCert_25247 : SsCert 25247 24368 12491 = true := by decide +kernel
theorem ssCert_25303 : SsCert 25303 23955 20898 = true := by decide +kernel
theorem ssCert_25343 : SsCert 25343 14994 8829 = true := by decide +kernel
theorem ssCert_25367 : SsCert 25367 14810 11966 = true := by decide +kernel
theorem ssCert_25391 : SsCert 25391 4192 241 = true := by decide +kernel
theorem ssCert_25423 : SsCert 25423 21746 12415 = true := by decide +kernel
theorem ssCert_25439 : SsCert 25439 17850 6893 = true := by decide +kernel
theorem ssCert_25447 : SsCert 25447 18740 1923 = true := by decide +kernel
theorem ssCert_25463 : SsCert 25463 8704 12456 = true := by decide +kernel
theorem ssCert_25471 : SsCert 25471 21544 23733 = true := by decide +kernel
theorem ssCert_25583 : SsCert 25583 3442 4213 = true := by decide +kernel
theorem ssCert_25639 : SsCert 25639 15481 10019 = true := by decide +kernel
theorem ssCert_25679 : SsCert 25679 14065 4481 = true := by decide +kernel
theorem ssCert_25703 : SsCert 25703 3611 10031 = true := by decide +kernel
theorem ssCert_25759 : SsCert 25759 15713 11393 = true := by decide +kernel
theorem ssCert_25799 : SsCert 25799 1066 21345 = true := by decide +kernel
theorem ssCert_25847 : SsCert 25847 3347 3162 = true := by decide +kernel
theorem ssCert_25903 : SsCert 25903 23499 18982 = true := by decide +kernel
theorem ssCert_25919 : SsCert 25919 6022 24998 = true := by decide +kernel
theorem ssCert_25943 : SsCert 25943 5578 25549 = true := by decide +kernel
theorem ssCert_25951 : SsCert 25951 20672 10804 = true := by decide +kernel
theorem ssCert_25999 : SsCert 25999 4196 10293 = true := by decide +kernel
theorem ssCert_26111 : SsCert 26111 25630 24160 = true := by decide +kernel
theorem ssCert_26119 : SsCert 26119 1665 3007 = true := by decide +kernel
theorem ssCert_26183 : SsCert 26183 39 13499 = true := by decide +kernel
theorem ssCert_26263 : SsCert 26263 19521 19168 = true := by decide +kernel
theorem ssCert_26399 : SsCert 26399 13589 18447 = true := by decide +kernel
theorem ssCert_26407 : SsCert 26407 9642 16174 = true := by decide +kernel
theorem ssCert_26423 : SsCert 26423 19649 1166 = true := by decide +kernel
theorem ssCert_26431 : SsCert 26431 15928 94 = true := by decide +kernel
theorem ssCert_26479 : SsCert 26479 14069 10139 = true := by decide +kernel
theorem ssCert_26591 : SsCert 26591 4148 13085 = true := by decide +kernel
theorem ssCert_26647 : SsCert 26647 10439 13152 = true := by decide +kernel
theorem ssCert_26687 : SsCert 26687 12523 13723 = true := by decide +kernel
theorem ssCert_26711 : SsCert 26711 1565 12776 = true := by decide +kernel
theorem ssCert_26759 : SsCert 26759 15723 22878 = true := by decide +kernel
theorem ssCert_26783 : SsCert 26783 25431 3902 = true := by decide +kernel
theorem ssCert_26839 : SsCert 26839 15142 18489 = true := by decide +kernel
theorem ssCert_26863 : SsCert 26863 25843 7607 = true := by decide +kernel
theorem ssCert_26879 : SsCert 26879 24602 21119 = true := by decide +kernel
theorem ssCert_26903 : SsCert 26903 16735 2778 = true := by decide +kernel
theorem ssCert_26927 : SsCert 26927 16111 11304 = true := by decide +kernel
theorem ssCert_26951 : SsCert 26951 20860 3835 = true := by decide +kernel
theorem ssCert_26959 : SsCert 26959 6190 16480 = true := by decide +kernel
theorem ssCert_27031 : SsCert 27031 8348 9043 = true := by decide +kernel
theorem ssCert_27103 : SsCert 27103 7594 11945 = true := by decide +kernel
theorem ssCert_27127 : SsCert 27127 200 13915 = true := by decide +kernel
theorem ssCert_27143 : SsCert 27143 24526 152 = true := by decide +kernel
theorem ssCert_27191 : SsCert 27191 26754 3978 = true := by decide +kernel
theorem ssCert_27239 : SsCert 27239 7521 23946 = true := by decide +kernel
theorem ssCert_27271 : SsCert 27271 15137 19737 = true := by decide +kernel
theorem ssCert_27367 : SsCert 27367 8683 26039 = true := by decide +kernel
theorem ssCert_27407 : SsCert 27407 14663 8378 = true := by decide +kernel
theorem ssCert_27431 : SsCert 27431 13484 22980 = true := by decide +kernel
theorem ssCert_27479 : SsCert 27479 23170 20388 = true := by decide +kernel
theorem ssCert_27487 : SsCert 27487 15684 11999 = true := by decide +kernel
theorem ssCert_27527 : SsCert 27527 12993 7242 = true := by decide +kernel
theorem ssCert_27551 : SsCert 27551 18136 20374 = true := by decide +kernel
theorem ssCert_27583 : SsCert 27583 16512 19547 = true := by decide +kernel
theorem ssCert_27631 : SsCert 27631 675 16730 = true := by decide +kernel
theorem ssCert_27647 : SsCert 27647 20242 12101 = true := by decide +kernel
theorem ssCert_27743 : SsCert 27743 273 17844 = true := by decide +kernel
theorem ssCert_27751 : SsCert 27751 25606 6930 = true := by decide +kernel
theorem ssCert_27767 : SsCert 27767 15090 21329 = true := by decide +kernel
theorem ssCert_27791 : SsCert 27791 20463 18787 = true := by decide +kernel
theorem ssCert_27799 : SsCert 27799 5709 73 = true := by decide +kernel
theorem ssCert_27823 : SsCert 27823 23714 21439 = true := by decide +kernel
theorem ssCert_27847 : SsCert 27847 11608 6448 = true := by decide +kernel
theorem ssCert_27919 : SsCert 27919 7007 26647 = true := by decide +kernel
theorem ssCert_27943 : SsCert 27943 3075 5051 = true := by decide +kernel
theorem ssCert_27967 : SsCert 27967 10877 17385 = true := by decide +kernel
theorem ssCert_27983 : SsCert 27983 23172 12876 = true := by decide +kernel

/-- The rows of the primes `p ≡ 7 mod 8`, `22001 ≤ p < 28001`, in increasing order. -/
def certRows87_3 : List CertRow := [
  ⟨22031, 909, 19846, ssCert_22031⟩, ⟨22039, 5414, 8347, ssCert_22039⟩, ⟨22063, 20737, 5869, ssCert_22063⟩, ⟨22079, 19443, 6053, ssCert_22079⟩,
  ⟨22111, 14387, 16920, ssCert_22111⟩, ⟨22159, 13261, 2234, ssCert_22159⟩, ⟨22247, 10109, 17551, ssCert_22247⟩, ⟨22271, 1564, 8917, ssCert_22271⟩,
  ⟨22279, 8006, 14866, ssCert_22279⟩, ⟨22303, 3382, 422, ssCert_22303⟩, ⟨22343, 4992, 454, ssCert_22343⟩, ⟨22367, 2502, 5136, ssCert_22367⟩,
  ⟨22391, 9772, 14956, ssCert_22391⟩, ⟨22447, 12470, 3658, ssCert_22447⟩, ⟨22511, 20225, 13953, ssCert_22511⟩, ⟨22543, 20959, 14447, ssCert_22543⟩,
  ⟨22567, 8402, 14092, ssCert_22567⟩, ⟨22639, 21610, 10302, ssCert_22639⟩, ⟨22679, 9083, 8206, ssCert_22679⟩, ⟨22727, 2432, 4822, ssCert_22727⟩,
  ⟨22751, 20393, 3409, ssCert_22751⟩, ⟨22783, 21772, 61, ssCert_22783⟩, ⟨22807, 22404, 18644, ssCert_22807⟩, ⟨22871, 21318, 9792, ssCert_22871⟩,
  ⟨22943, 4431, 9672, ssCert_22943⟩, ⟨23039, 2405, 16573, ssCert_23039⟩, ⟨23063, 21431, 12592, ssCert_23063⟩, ⟨23071, 13383, 17631, ssCert_23071⟩,
  ⟨23087, 15203, 8446, ssCert_23087⟩, ⟨23143, 19664, 21799, ssCert_23143⟩, ⟨23159, 16093, 22726, ssCert_23159⟩, ⟨23167, 16081, 9037, ssCert_23167⟩,
  ⟨23279, 21695, 20897, ssCert_23279⟩, ⟨23311, 5112, 7914, ssCert_23311⟩, ⟨23327, 4225, 22958, ssCert_23327⟩, ⟨23399, 18653, 22412, ssCert_23399⟩,
  ⟨23431, 1013, 17052, ssCert_23431⟩, ⟨23447, 22925, 4286, ssCert_23447⟩, ⟨23567, 12171, 5109, ssCert_23567⟩, ⟨23599, 2205, 5480, ssCert_23599⟩,
  ⟨23623, 19859, 23108, ssCert_23623⟩, ⟨23663, 22770, 17574, ssCert_23663⟩, ⟨23671, 1058, 9961, ssCert_23671⟩, ⟨23687, 21484, 17457, ssCert_23687⟩,
  ⟨23719, 426, 14912, ssCert_23719⟩, ⟨23743, 23070, 9089, ssCert_23743⟩, ⟨23767, 9660, 1432, ssCert_23767⟩, ⟨23831, 8796, 7799, ssCert_23831⟩,
  ⟨23879, 21846, 13703, ssCert_23879⟩, ⟨23887, 6073, 3389, ssCert_23887⟩, ⟨23911, 10411, 2895, ssCert_23911⟩, ⟨24007, 18629, 1784, ssCert_24007⟩,
  ⟨24023, 3524, 7597, ssCert_24023⟩, ⟨24071, 6282, 22485, ssCert_24071⟩, ⟨24103, 17795, 12589, ssCert_24103⟩, ⟨24151, 1232, 20432, ssCert_24151⟩,
  ⟨24223, 5555, 645, ssCert_24223⟩, ⟨24239, 16650, 14013, ssCert_24239⟩, ⟨24247, 6489, 15795, ssCert_24247⟩, ⟨24359, 7538, 13077, ssCert_24359⟩,
  ⟨24391, 20614, 10333, ssCert_24391⟩, ⟨24407, 16720, 2205, ssCert_24407⟩, ⟨24439, 18169, 2443, ssCert_24439⟩, ⟨24527, 23645, 14085, ssCert_24527⟩,
  ⟨24551, 12167, 6879, ssCert_24551⟩, ⟨24623, 9963, 17444, ssCert_24623⟩, ⟨24631, 22497, 5192, ssCert_24631⟩, ⟨24671, 20862, 2719, ssCert_24671⟩,
  ⟨24767, 19116, 12876, ssCert_24767⟩, ⟨24799, 23063, 10862, ssCert_24799⟩, ⟨24847, 1328, 15530, ssCert_24847⟩, ⟨24919, 24915, 20203, ssCert_24919⟩,
  ⟨24943, 15581, 7004, ssCert_24943⟩, ⟨24967, 7330, 11360, ssCert_24967⟩, ⟨25031, 1437, 10420, ssCert_25031⟩, ⟨25087, 2738, 7643, ssCert_25087⟩,
  ⟨25111, 1809, 10526, ssCert_25111⟩, ⟨25127, 23924, 24859, ssCert_25127⟩, ⟨25183, 4458, 2436, ssCert_25183⟩, ⟨25247, 24368, 12491, ssCert_25247⟩,
  ⟨25303, 23955, 20898, ssCert_25303⟩, ⟨25343, 14994, 8829, ssCert_25343⟩, ⟨25367, 14810, 11966, ssCert_25367⟩, ⟨25391, 4192, 241, ssCert_25391⟩,
  ⟨25423, 21746, 12415, ssCert_25423⟩, ⟨25439, 17850, 6893, ssCert_25439⟩, ⟨25447, 18740, 1923, ssCert_25447⟩, ⟨25463, 8704, 12456, ssCert_25463⟩,
  ⟨25471, 21544, 23733, ssCert_25471⟩, ⟨25583, 3442, 4213, ssCert_25583⟩, ⟨25639, 15481, 10019, ssCert_25639⟩, ⟨25679, 14065, 4481, ssCert_25679⟩,
  ⟨25703, 3611, 10031, ssCert_25703⟩, ⟨25759, 15713, 11393, ssCert_25759⟩, ⟨25799, 1066, 21345, ssCert_25799⟩, ⟨25847, 3347, 3162, ssCert_25847⟩,
  ⟨25903, 23499, 18982, ssCert_25903⟩, ⟨25919, 6022, 24998, ssCert_25919⟩, ⟨25943, 5578, 25549, ssCert_25943⟩, ⟨25951, 20672, 10804, ssCert_25951⟩,
  ⟨25999, 4196, 10293, ssCert_25999⟩, ⟨26111, 25630, 24160, ssCert_26111⟩, ⟨26119, 1665, 3007, ssCert_26119⟩, ⟨26183, 39, 13499, ssCert_26183⟩,
  ⟨26263, 19521, 19168, ssCert_26263⟩, ⟨26399, 13589, 18447, ssCert_26399⟩, ⟨26407, 9642, 16174, ssCert_26407⟩, ⟨26423, 19649, 1166, ssCert_26423⟩,
  ⟨26431, 15928, 94, ssCert_26431⟩, ⟨26479, 14069, 10139, ssCert_26479⟩, ⟨26591, 4148, 13085, ssCert_26591⟩, ⟨26647, 10439, 13152, ssCert_26647⟩,
  ⟨26687, 12523, 13723, ssCert_26687⟩, ⟨26711, 1565, 12776, ssCert_26711⟩, ⟨26759, 15723, 22878, ssCert_26759⟩, ⟨26783, 25431, 3902, ssCert_26783⟩,
  ⟨26839, 15142, 18489, ssCert_26839⟩, ⟨26863, 25843, 7607, ssCert_26863⟩, ⟨26879, 24602, 21119, ssCert_26879⟩, ⟨26903, 16735, 2778, ssCert_26903⟩,
  ⟨26927, 16111, 11304, ssCert_26927⟩, ⟨26951, 20860, 3835, ssCert_26951⟩, ⟨26959, 6190, 16480, ssCert_26959⟩, ⟨27031, 8348, 9043, ssCert_27031⟩,
  ⟨27103, 7594, 11945, ssCert_27103⟩, ⟨27127, 200, 13915, ssCert_27127⟩, ⟨27143, 24526, 152, ssCert_27143⟩, ⟨27191, 26754, 3978, ssCert_27191⟩,
  ⟨27239, 7521, 23946, ssCert_27239⟩, ⟨27271, 15137, 19737, ssCert_27271⟩, ⟨27367, 8683, 26039, ssCert_27367⟩, ⟨27407, 14663, 8378, ssCert_27407⟩,
  ⟨27431, 13484, 22980, ssCert_27431⟩, ⟨27479, 23170, 20388, ssCert_27479⟩, ⟨27487, 15684, 11999, ssCert_27487⟩, ⟨27527, 12993, 7242, ssCert_27527⟩,
  ⟨27551, 18136, 20374, ssCert_27551⟩, ⟨27583, 16512, 19547, ssCert_27583⟩, ⟨27631, 675, 16730, ssCert_27631⟩, ⟨27647, 20242, 12101, ssCert_27647⟩,
  ⟨27743, 273, 17844, ssCert_27743⟩, ⟨27751, 25606, 6930, ssCert_27751⟩, ⟨27767, 15090, 21329, ssCert_27767⟩, ⟨27791, 20463, 18787, ssCert_27791⟩,
  ⟨27799, 5709, 73, ssCert_27799⟩, ⟨27823, 23714, 21439, ssCert_27823⟩, ⟨27847, 11608, 6448, ssCert_27847⟩, ⟨27919, 7007, 26647, ssCert_27919⟩,
  ⟨27943, 3075, 5051, ssCert_27943⟩, ⟨27967, 10877, 17385, ssCert_27967⟩, ⟨27983, 23172, 12876, ssCert_27983⟩
]

/-- **The scan over `22001 ≤ n < 28001` passes**, checked by the kernel. -/
theorem rowScan87_certRows87_3 : rowScanMod8 7 6000 22001 certRows87_3 = true := by
  decide +kernel

end RH.OggTheorem
