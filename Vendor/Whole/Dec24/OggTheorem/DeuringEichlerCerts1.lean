import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScan
/-!
# Certificates at the primes `p ≡ 3 mod 8`, `10001 ≤ p < 16001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 159 primes `p ≡ 3 mod 8` with `10001 ≤ p < 16001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found among the `2`-isogeny neighbours of `j = 1728`. `rowScan8_certRows8_1`: every prime `p ≡ 3 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_10067 : SsCert 10067 9914 6323 = true := by decide +kernel
theorem ssCert_10091 : SsCert 10091 7742 6633 = true := by decide +kernel
theorem ssCert_10099 : SsCert 10099 8588 5888 = true := by decide +kernel
theorem ssCert_10139 : SsCert 10139 173 1613 = true := by decide +kernel
theorem ssCert_10163 : SsCert 10163 980 3414 = true := by decide +kernel
theorem ssCert_10211 : SsCert 10211 6965 9524 = true := by decide +kernel
theorem ssCert_10243 : SsCert 10243 8062 9617 = true := by decide +kernel
theorem ssCert_10259 : SsCert 10259 6625 8882 = true := by decide +kernel
theorem ssCert_10267 : SsCert 10267 6117 9403 = true := by decide +kernel
theorem ssCert_10331 : SsCert 10331 1453 6954 = true := by decide +kernel
theorem ssCert_10427 : SsCert 10427 213 7992 = true := by decide +kernel
theorem ssCert_10459 : SsCert 10459 4922 4335 = true := by decide +kernel
theorem ssCert_10499 : SsCert 10499 5664 5183 = true := by decide +kernel
theorem ssCert_10531 : SsCert 10531 1373 737 = true := by decide +kernel
theorem ssCert_10627 : SsCert 10627 9030 6016 = true := by decide +kernel
theorem ssCert_10651 : SsCert 10651 2153 7716 = true := by decide +kernel
theorem ssCert_10667 : SsCert 10667 2961 2748 = true := by decide +kernel
theorem ssCert_10691 : SsCert 10691 7721 3781 = true := by decide +kernel
theorem ssCert_10723 : SsCert 10723 7545 7173 = true := by decide +kernel
theorem ssCert_10739 : SsCert 10739 7338 8924 = true := by decide +kernel
theorem ssCert_10771 : SsCert 10771 9554 7767 = true := by decide +kernel
theorem ssCert_10859 : SsCert 10859 8912 4038 = true := by decide +kernel
theorem ssCert_10867 : SsCert 10867 7515 5355 = true := by decide +kernel
theorem ssCert_10883 : SsCert 10883 5535 1568 = true := by decide +kernel
theorem ssCert_10891 : SsCert 10891 5951 5440 = true := by decide +kernel
theorem ssCert_10939 : SsCert 10939 10545 4566 = true := by decide +kernel
theorem ssCert_10979 : SsCert 10979 555 1395 = true := by decide +kernel
theorem ssCert_10987 : SsCert 10987 1492 3959 = true := by decide +kernel
theorem ssCert_11003 : SsCert 11003 5193 6242 = true := by decide +kernel
theorem ssCert_11027 : SsCert 11027 7535 8187 = true := by decide +kernel
theorem ssCert_11059 : SsCert 11059 8571 8138 = true := by decide +kernel
theorem ssCert_11083 : SsCert 11083 419 4209 = true := by decide +kernel
theorem ssCert_11131 : SsCert 11131 3935 4595 = true := by decide +kernel
theorem ssCert_11171 : SsCert 11171 1069 9936 = true := by decide +kernel
theorem ssCert_11243 : SsCert 11243 2795 928 = true := by decide +kernel
theorem ssCert_11251 : SsCert 11251 8361 2602 = true := by decide +kernel
theorem ssCert_11299 : SsCert 11299 2091 7263 = true := by decide +kernel
theorem ssCert_11411 : SsCert 11411 10818 9720 = true := by decide +kernel
theorem ssCert_11443 : SsCert 11443 10133 3923 = true := by decide +kernel
theorem ssCert_11467 : SsCert 11467 8928 8728 = true := by decide +kernel
theorem ssCert_11483 : SsCert 11483 9720 66 = true := by decide +kernel
theorem ssCert_11491 : SsCert 11491 1319 1741 = true := by decide +kernel
theorem ssCert_11579 : SsCert 11579 6372 236 = true := by decide +kernel
theorem ssCert_11587 : SsCert 11587 2789 965 = true := by decide +kernel
theorem ssCert_11699 : SsCert 11699 7843 41 = true := by decide +kernel
theorem ssCert_11731 : SsCert 11731 10518 1678 = true := by decide +kernel
theorem ssCert_11779 : SsCert 11779 8981 6478 = true := by decide +kernel
theorem ssCert_11827 : SsCert 11827 310 10135 = true := by decide +kernel
theorem ssCert_11867 : SsCert 11867 4777 5981 = true := by decide +kernel
theorem ssCert_11923 : SsCert 11923 3540 11190 = true := by decide +kernel
theorem ssCert_11939 : SsCert 11939 8595 2172 = true := by decide +kernel
theorem ssCert_11971 : SsCert 11971 10606 3916 = true := by decide +kernel
theorem ssCert_11987 : SsCert 11987 5935 1187 = true := by decide +kernel
theorem ssCert_12011 : SsCert 12011 11226 1777 = true := by decide +kernel
theorem ssCert_12043 : SsCert 12043 6215 10353 = true := by decide +kernel
theorem ssCert_12107 : SsCert 12107 12075 11424 = true := by decide +kernel
theorem ssCert_12163 : SsCert 12163 7695 10222 = true := by decide +kernel
theorem ssCert_12203 : SsCert 12203 7195 5579 = true := by decide +kernel
theorem ssCert_12211 : SsCert 12211 1137 1908 = true := by decide +kernel
theorem ssCert_12227 : SsCert 12227 1453 5245 = true := by decide +kernel
theorem ssCert_12251 : SsCert 12251 11738 239 = true := by decide +kernel
theorem ssCert_12323 : SsCert 12323 2235 2163 = true := by decide +kernel
theorem ssCert_12347 : SsCert 12347 5171 2064 = true := by decide +kernel
theorem ssCert_12379 : SsCert 12379 821 6737 = true := by decide +kernel
theorem ssCert_12451 : SsCert 12451 5575 1711 = true := by decide +kernel
theorem ssCert_12491 : SsCert 12491 3071 11125 = true := by decide +kernel
theorem ssCert_12539 : SsCert 12539 6551 9315 = true := by decide +kernel
theorem ssCert_12547 : SsCert 12547 5550 9632 = true := by decide +kernel
theorem ssCert_12611 : SsCert 12611 8896 2884 = true := by decide +kernel
theorem ssCert_12619 : SsCert 12619 4432 10593 = true := by decide +kernel
theorem ssCert_12659 : SsCert 12659 1775 4491 = true := by decide +kernel
theorem ssCert_12739 : SsCert 12739 1254 11882 = true := by decide +kernel
theorem ssCert_12763 : SsCert 12763 3259 9516 = true := by decide +kernel
theorem ssCert_12899 : SsCert 12899 8375 6658 = true := by decide +kernel
theorem ssCert_12907 : SsCert 12907 9642 2475 = true := by decide +kernel
theorem ssCert_12923 : SsCert 12923 10075 54 = true := by decide +kernel
theorem ssCert_12979 : SsCert 12979 7278 7736 = true := by decide +kernel
theorem ssCert_13003 : SsCert 13003 8872 11981 = true := by decide +kernel
theorem ssCert_13043 : SsCert 13043 4523 6436 = true := by decide +kernel
theorem ssCert_13099 : SsCert 13099 4587 6200 = true := by decide +kernel
theorem ssCert_13147 : SsCert 13147 4305 6369 = true := by decide +kernel
theorem ssCert_13163 : SsCert 13163 1395 13057 = true := by decide +kernel
theorem ssCert_13171 : SsCert 13171 5012 1393 = true := by decide +kernel
theorem ssCert_13187 : SsCert 13187 342 8035 = true := by decide +kernel
theorem ssCert_13219 : SsCert 13219 11420 8113 = true := by decide +kernel
theorem ssCert_13259 : SsCert 13259 2416 3388 = true := by decide +kernel
theorem ssCert_13267 : SsCert 13267 1200 4065 = true := by decide +kernel
theorem ssCert_13291 : SsCert 13291 6310 10505 = true := by decide +kernel
theorem ssCert_13331 : SsCert 13331 10072 4379 = true := by decide +kernel
theorem ssCert_13339 : SsCert 13339 9277 8852 = true := by decide +kernel
theorem ssCert_13411 : SsCert 13411 3681 6030 = true := by decide +kernel
theorem ssCert_13451 : SsCert 13451 12351 12788 = true := by decide +kernel
theorem ssCert_13499 : SsCert 13499 10333 3390 = true := by decide +kernel
theorem ssCert_13523 : SsCert 13523 6321 1889 = true := by decide +kernel
theorem ssCert_13619 : SsCert 13619 11272 2869 = true := by decide +kernel
theorem ssCert_13627 : SsCert 13627 5732 1229 = true := by decide +kernel
theorem ssCert_13691 : SsCert 13691 4493 9684 = true := by decide +kernel
theorem ssCert_13723 : SsCert 13723 6018 10592 = true := by decide +kernel
theorem ssCert_13763 : SsCert 13763 13072 9077 = true := by decide +kernel
theorem ssCert_13859 : SsCert 13859 12109 8473 = true := by decide +kernel
theorem ssCert_13883 : SsCert 13883 13803 13189 = true := by decide +kernel
theorem ssCert_13907 : SsCert 13907 1059 7902 = true := by decide +kernel
theorem ssCert_13931 : SsCert 13931 3738 6705 = true := by decide +kernel
theorem ssCert_13963 : SsCert 13963 10453 13767 = true := by decide +kernel
theorem ssCert_14011 : SsCert 14011 991 9457 = true := by decide +kernel
theorem ssCert_14051 : SsCert 14051 4555 3009 = true := by decide +kernel
theorem ssCert_14083 : SsCert 14083 13731 3806 = true := by decide +kernel
theorem ssCert_14107 : SsCert 14107 10143 10051 = true := by decide +kernel
theorem ssCert_14243 : SsCert 14243 11092 11231 = true := by decide +kernel
theorem ssCert_14251 : SsCert 14251 4696 2331 = true := by decide +kernel
theorem ssCert_14323 : SsCert 14323 837 948 = true := by decide +kernel
theorem ssCert_14347 : SsCert 14347 9168 11346 = true := by decide +kernel
theorem ssCert_14387 : SsCert 14387 5372 11297 = true := by decide +kernel
theorem ssCert_14411 : SsCert 14411 2811 2521 = true := by decide +kernel
theorem ssCert_14419 : SsCert 14419 9251 2957 = true := by decide +kernel
theorem ssCert_14563 : SsCert 14563 11309 5501 = true := by decide +kernel
theorem ssCert_14627 : SsCert 14627 4288 9511 = true := by decide +kernel
theorem ssCert_14683 : SsCert 14683 7066 9303 = true := by decide +kernel
theorem ssCert_14699 : SsCert 14699 591 50 = true := by decide +kernel
theorem ssCert_14723 : SsCert 14723 1077 10421 = true := by decide +kernel
theorem ssCert_14731 : SsCert 14731 11650 11010 = true := by decide +kernel
theorem ssCert_14747 : SsCert 14747 10554 1692 = true := by decide +kernel
theorem ssCert_14771 : SsCert 14771 8329 9690 = true := by decide +kernel
theorem ssCert_14779 : SsCert 14779 218 2676 = true := by decide +kernel
theorem ssCert_14827 : SsCert 14827 5425 3397 = true := by decide +kernel
theorem ssCert_14843 : SsCert 14843 2325 8957 = true := by decide +kernel
theorem ssCert_14851 : SsCert 14851 4128 6809 = true := by decide +kernel
theorem ssCert_14867 : SsCert 14867 2287 10448 = true := by decide +kernel
theorem ssCert_14891 : SsCert 14891 8397 10096 = true := by decide +kernel
theorem ssCert_14923 : SsCert 14923 443 5797 = true := by decide +kernel
theorem ssCert_14939 : SsCert 14939 6057 1227 = true := by decide +kernel
theorem ssCert_14947 : SsCert 14947 6206 6913 = true := by decide +kernel
theorem ssCert_15083 : SsCert 15083 4743 10506 = true := by decide +kernel
theorem ssCert_15091 : SsCert 15091 3981 8601 = true := by decide +kernel
theorem ssCert_15107 : SsCert 15107 8728 13161 = true := by decide +kernel
theorem ssCert_15131 : SsCert 15131 13131 5143 = true := by decide +kernel
theorem ssCert_15139 : SsCert 15139 8314 4262 = true := by decide +kernel
theorem ssCert_15187 : SsCert 15187 15038 4948 = true := by decide +kernel
theorem ssCert_15227 : SsCert 15227 2297 9210 = true := by decide +kernel
theorem ssCert_15259 : SsCert 15259 11021 11411 = true := by decide +kernel
theorem ssCert_15299 : SsCert 15299 1015 4323 = true := by decide +kernel
theorem ssCert_15307 : SsCert 15307 14818 10719 = true := by decide +kernel
theorem ssCert_15331 : SsCert 15331 13006 11366 = true := by decide +kernel
theorem ssCert_15427 : SsCert 15427 4306 14244 = true := by decide +kernel
theorem ssCert_15443 : SsCert 15443 14363 15053 = true := by decide +kernel
theorem ssCert_15451 : SsCert 15451 9848 10680 = true := by decide +kernel
theorem ssCert_15467 : SsCert 15467 10866 13388 = true := by decide +kernel
theorem ssCert_15619 : SsCert 15619 9272 3619 = true := by decide +kernel
theorem ssCert_15643 : SsCert 15643 10559 11931 = true := by decide +kernel
theorem ssCert_15667 : SsCert 15667 2326 3404 = true := by decide +kernel
theorem ssCert_15683 : SsCert 15683 12353 10059 = true := by decide +kernel
theorem ssCert_15731 : SsCert 15731 15186 4970 = true := by decide +kernel
theorem ssCert_15739 : SsCert 15739 10166 2632 = true := by decide +kernel
theorem ssCert_15787 : SsCert 15787 13274 4233 = true := by decide +kernel
theorem ssCert_15803 : SsCert 15803 12548 7210 = true := by decide +kernel
theorem ssCert_15859 : SsCert 15859 6193 8427 = true := by decide +kernel
theorem ssCert_15907 : SsCert 15907 23 243 = true := by decide +kernel
theorem ssCert_15923 : SsCert 15923 13650 3154 = true := by decide +kernel
theorem ssCert_15971 : SsCert 15971 11458 4155 = true := by decide +kernel

/-- The rows of the primes `p ≡ 3 mod 8`, `10001 ≤ p < 16001`, in increasing order. -/
def certRows8_1 : List CertRow := [
  ⟨10067, 9914, 6323, ssCert_10067⟩, ⟨10091, 7742, 6633, ssCert_10091⟩, ⟨10099, 8588, 5888, ssCert_10099⟩, ⟨10139, 173, 1613, ssCert_10139⟩,
  ⟨10163, 980, 3414, ssCert_10163⟩, ⟨10211, 6965, 9524, ssCert_10211⟩, ⟨10243, 8062, 9617, ssCert_10243⟩, ⟨10259, 6625, 8882, ssCert_10259⟩,
  ⟨10267, 6117, 9403, ssCert_10267⟩, ⟨10331, 1453, 6954, ssCert_10331⟩, ⟨10427, 213, 7992, ssCert_10427⟩, ⟨10459, 4922, 4335, ssCert_10459⟩,
  ⟨10499, 5664, 5183, ssCert_10499⟩, ⟨10531, 1373, 737, ssCert_10531⟩, ⟨10627, 9030, 6016, ssCert_10627⟩, ⟨10651, 2153, 7716, ssCert_10651⟩,
  ⟨10667, 2961, 2748, ssCert_10667⟩, ⟨10691, 7721, 3781, ssCert_10691⟩, ⟨10723, 7545, 7173, ssCert_10723⟩, ⟨10739, 7338, 8924, ssCert_10739⟩,
  ⟨10771, 9554, 7767, ssCert_10771⟩, ⟨10859, 8912, 4038, ssCert_10859⟩, ⟨10867, 7515, 5355, ssCert_10867⟩, ⟨10883, 5535, 1568, ssCert_10883⟩,
  ⟨10891, 5951, 5440, ssCert_10891⟩, ⟨10939, 10545, 4566, ssCert_10939⟩, ⟨10979, 555, 1395, ssCert_10979⟩, ⟨10987, 1492, 3959, ssCert_10987⟩,
  ⟨11003, 5193, 6242, ssCert_11003⟩, ⟨11027, 7535, 8187, ssCert_11027⟩, ⟨11059, 8571, 8138, ssCert_11059⟩, ⟨11083, 419, 4209, ssCert_11083⟩,
  ⟨11131, 3935, 4595, ssCert_11131⟩, ⟨11171, 1069, 9936, ssCert_11171⟩, ⟨11243, 2795, 928, ssCert_11243⟩, ⟨11251, 8361, 2602, ssCert_11251⟩,
  ⟨11299, 2091, 7263, ssCert_11299⟩, ⟨11411, 10818, 9720, ssCert_11411⟩, ⟨11443, 10133, 3923, ssCert_11443⟩, ⟨11467, 8928, 8728, ssCert_11467⟩,
  ⟨11483, 9720, 66, ssCert_11483⟩, ⟨11491, 1319, 1741, ssCert_11491⟩, ⟨11579, 6372, 236, ssCert_11579⟩, ⟨11587, 2789, 965, ssCert_11587⟩,
  ⟨11699, 7843, 41, ssCert_11699⟩, ⟨11731, 10518, 1678, ssCert_11731⟩, ⟨11779, 8981, 6478, ssCert_11779⟩, ⟨11827, 310, 10135, ssCert_11827⟩,
  ⟨11867, 4777, 5981, ssCert_11867⟩, ⟨11923, 3540, 11190, ssCert_11923⟩, ⟨11939, 8595, 2172, ssCert_11939⟩, ⟨11971, 10606, 3916, ssCert_11971⟩,
  ⟨11987, 5935, 1187, ssCert_11987⟩, ⟨12011, 11226, 1777, ssCert_12011⟩, ⟨12043, 6215, 10353, ssCert_12043⟩, ⟨12107, 12075, 11424, ssCert_12107⟩,
  ⟨12163, 7695, 10222, ssCert_12163⟩, ⟨12203, 7195, 5579, ssCert_12203⟩, ⟨12211, 1137, 1908, ssCert_12211⟩, ⟨12227, 1453, 5245, ssCert_12227⟩,
  ⟨12251, 11738, 239, ssCert_12251⟩, ⟨12323, 2235, 2163, ssCert_12323⟩, ⟨12347, 5171, 2064, ssCert_12347⟩, ⟨12379, 821, 6737, ssCert_12379⟩,
  ⟨12451, 5575, 1711, ssCert_12451⟩, ⟨12491, 3071, 11125, ssCert_12491⟩, ⟨12539, 6551, 9315, ssCert_12539⟩, ⟨12547, 5550, 9632, ssCert_12547⟩,
  ⟨12611, 8896, 2884, ssCert_12611⟩, ⟨12619, 4432, 10593, ssCert_12619⟩, ⟨12659, 1775, 4491, ssCert_12659⟩, ⟨12739, 1254, 11882, ssCert_12739⟩,
  ⟨12763, 3259, 9516, ssCert_12763⟩, ⟨12899, 8375, 6658, ssCert_12899⟩, ⟨12907, 9642, 2475, ssCert_12907⟩, ⟨12923, 10075, 54, ssCert_12923⟩,
  ⟨12979, 7278, 7736, ssCert_12979⟩, ⟨13003, 8872, 11981, ssCert_13003⟩, ⟨13043, 4523, 6436, ssCert_13043⟩, ⟨13099, 4587, 6200, ssCert_13099⟩,
  ⟨13147, 4305, 6369, ssCert_13147⟩, ⟨13163, 1395, 13057, ssCert_13163⟩, ⟨13171, 5012, 1393, ssCert_13171⟩, ⟨13187, 342, 8035, ssCert_13187⟩,
  ⟨13219, 11420, 8113, ssCert_13219⟩, ⟨13259, 2416, 3388, ssCert_13259⟩, ⟨13267, 1200, 4065, ssCert_13267⟩, ⟨13291, 6310, 10505, ssCert_13291⟩,
  ⟨13331, 10072, 4379, ssCert_13331⟩, ⟨13339, 9277, 8852, ssCert_13339⟩, ⟨13411, 3681, 6030, ssCert_13411⟩, ⟨13451, 12351, 12788, ssCert_13451⟩,
  ⟨13499, 10333, 3390, ssCert_13499⟩, ⟨13523, 6321, 1889, ssCert_13523⟩, ⟨13619, 11272, 2869, ssCert_13619⟩, ⟨13627, 5732, 1229, ssCert_13627⟩,
  ⟨13691, 4493, 9684, ssCert_13691⟩, ⟨13723, 6018, 10592, ssCert_13723⟩, ⟨13763, 13072, 9077, ssCert_13763⟩, ⟨13859, 12109, 8473, ssCert_13859⟩,
  ⟨13883, 13803, 13189, ssCert_13883⟩, ⟨13907, 1059, 7902, ssCert_13907⟩, ⟨13931, 3738, 6705, ssCert_13931⟩, ⟨13963, 10453, 13767, ssCert_13963⟩,
  ⟨14011, 991, 9457, ssCert_14011⟩, ⟨14051, 4555, 3009, ssCert_14051⟩, ⟨14083, 13731, 3806, ssCert_14083⟩, ⟨14107, 10143, 10051, ssCert_14107⟩,
  ⟨14243, 11092, 11231, ssCert_14243⟩, ⟨14251, 4696, 2331, ssCert_14251⟩, ⟨14323, 837, 948, ssCert_14323⟩, ⟨14347, 9168, 11346, ssCert_14347⟩,
  ⟨14387, 5372, 11297, ssCert_14387⟩, ⟨14411, 2811, 2521, ssCert_14411⟩, ⟨14419, 9251, 2957, ssCert_14419⟩, ⟨14563, 11309, 5501, ssCert_14563⟩,
  ⟨14627, 4288, 9511, ssCert_14627⟩, ⟨14683, 7066, 9303, ssCert_14683⟩, ⟨14699, 591, 50, ssCert_14699⟩, ⟨14723, 1077, 10421, ssCert_14723⟩,
  ⟨14731, 11650, 11010, ssCert_14731⟩, ⟨14747, 10554, 1692, ssCert_14747⟩, ⟨14771, 8329, 9690, ssCert_14771⟩, ⟨14779, 218, 2676, ssCert_14779⟩,
  ⟨14827, 5425, 3397, ssCert_14827⟩, ⟨14843, 2325, 8957, ssCert_14843⟩, ⟨14851, 4128, 6809, ssCert_14851⟩, ⟨14867, 2287, 10448, ssCert_14867⟩,
  ⟨14891, 8397, 10096, ssCert_14891⟩, ⟨14923, 443, 5797, ssCert_14923⟩, ⟨14939, 6057, 1227, ssCert_14939⟩, ⟨14947, 6206, 6913, ssCert_14947⟩,
  ⟨15083, 4743, 10506, ssCert_15083⟩, ⟨15091, 3981, 8601, ssCert_15091⟩, ⟨15107, 8728, 13161, ssCert_15107⟩, ⟨15131, 13131, 5143, ssCert_15131⟩,
  ⟨15139, 8314, 4262, ssCert_15139⟩, ⟨15187, 15038, 4948, ssCert_15187⟩, ⟨15227, 2297, 9210, ssCert_15227⟩, ⟨15259, 11021, 11411, ssCert_15259⟩,
  ⟨15299, 1015, 4323, ssCert_15299⟩, ⟨15307, 14818, 10719, ssCert_15307⟩, ⟨15331, 13006, 11366, ssCert_15331⟩, ⟨15427, 4306, 14244, ssCert_15427⟩,
  ⟨15443, 14363, 15053, ssCert_15443⟩, ⟨15451, 9848, 10680, ssCert_15451⟩, ⟨15467, 10866, 13388, ssCert_15467⟩, ⟨15619, 9272, 3619, ssCert_15619⟩,
  ⟨15643, 10559, 11931, ssCert_15643⟩, ⟨15667, 2326, 3404, ssCert_15667⟩, ⟨15683, 12353, 10059, ssCert_15683⟩, ⟨15731, 15186, 4970, ssCert_15731⟩,
  ⟨15739, 10166, 2632, ssCert_15739⟩, ⟨15787, 13274, 4233, ssCert_15787⟩, ⟨15803, 12548, 7210, ssCert_15803⟩, ⟨15859, 6193, 8427, ssCert_15859⟩,
  ⟨15907, 23, 243, ssCert_15907⟩, ⟨15923, 13650, 3154, ssCert_15923⟩, ⟨15971, 11458, 4155, ssCert_15971⟩
]

/-- **The scan over `10001 ≤ n < 16001` passes**, checked by the kernel. -/
theorem rowScan8_certRows8_1 : rowScan8 6000 10001 certRows8_1 = true := by
  decide +kernel

end RH.OggTheorem
