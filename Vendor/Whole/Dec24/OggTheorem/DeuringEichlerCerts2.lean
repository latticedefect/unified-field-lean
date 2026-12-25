import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScan
/-!
# Certificates at the primes `p ≡ 3 mod 8`, `16001 ≤ p < 22001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 153 primes `p ≡ 3 mod 8` with `16001 ≤ p < 22001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found among the `2`-isogeny neighbours of `j = 1728`. `rowScan8_certRows8_2`: every prime `p ≡ 3 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_16067 : SsCert 16067 15447 4197 = true := by decide +kernel
theorem ssCert_16091 : SsCert 16091 270 7999 = true := by decide +kernel
theorem ssCert_16139 : SsCert 16139 10472 7518 = true := by decide +kernel
theorem ssCert_16187 : SsCert 16187 5212 4371 = true := by decide +kernel
theorem ssCert_16267 : SsCert 16267 4364 7113 = true := by decide +kernel
theorem ssCert_16339 : SsCert 16339 4709 1535 = true := by decide +kernel
theorem ssCert_16363 : SsCert 16363 781 10908 = true := by decide +kernel
theorem ssCert_16411 : SsCert 16411 6089 4025 = true := by decide +kernel
theorem ssCert_16427 : SsCert 16427 2155 5322 = true := by decide +kernel
theorem ssCert_16451 : SsCert 16451 10297 8654 = true := by decide +kernel
theorem ssCert_16547 : SsCert 16547 290 1659 = true := by decide +kernel
theorem ssCert_16603 : SsCert 16603 5489 14791 = true := by decide +kernel
theorem ssCert_16619 : SsCert 16619 13745 9199 = true := by decide +kernel
theorem ssCert_16651 : SsCert 16651 3266 3918 = true := by decide +kernel
theorem ssCert_16691 : SsCert 16691 10642 3977 = true := by decide +kernel
theorem ssCert_16699 : SsCert 16699 4719 16335 = true := by decide +kernel
theorem ssCert_16747 : SsCert 16747 15820 6392 = true := by decide +kernel
theorem ssCert_16763 : SsCert 16763 13852 15718 = true := by decide +kernel
theorem ssCert_16787 : SsCert 16787 5369 7587 = true := by decide +kernel
theorem ssCert_16811 : SsCert 16811 7308 1951 = true := by decide +kernel
theorem ssCert_16843 : SsCert 16843 10197 6981 = true := by decide +kernel
theorem ssCert_16883 : SsCert 16883 4680 292 = true := by decide +kernel
theorem ssCert_16931 : SsCert 16931 12784 16751 = true := by decide +kernel
theorem ssCert_16963 : SsCert 16963 7164 7682 = true := by decide +kernel
theorem ssCert_16979 : SsCert 16979 4261 16854 = true := by decide +kernel
theorem ssCert_16987 : SsCert 16987 13037 7078 = true := by decide +kernel
theorem ssCert_17011 : SsCert 17011 9719 8915 = true := by decide +kernel
theorem ssCert_17027 : SsCert 17027 5032 15727 = true := by decide +kernel
theorem ssCert_17099 : SsCert 17099 4913 2753 = true := by decide +kernel
theorem ssCert_17107 : SsCert 17107 13095 16406 = true := by decide +kernel
theorem ssCert_17123 : SsCert 17123 12017 16880 = true := by decide +kernel
theorem ssCert_17203 : SsCert 17203 17129 2662 = true := by decide +kernel
theorem ssCert_17291 : SsCert 17291 2511 1631 = true := by decide +kernel
theorem ssCert_17299 : SsCert 17299 10561 3269 = true := by decide +kernel
theorem ssCert_17387 : SsCert 17387 12177 9481 = true := by decide +kernel
theorem ssCert_17419 : SsCert 17419 14464 9577 = true := by decide +kernel
theorem ssCert_17443 : SsCert 17443 16183 8492 = true := by decide +kernel
theorem ssCert_17467 : SsCert 17467 10482 16439 = true := by decide +kernel
theorem ssCert_17483 : SsCert 17483 16068 17110 = true := by decide +kernel
theorem ssCert_17491 : SsCert 17491 13658 7650 = true := by decide +kernel
theorem ssCert_17539 : SsCert 17539 13824 6054 = true := by decide +kernel
theorem ssCert_17579 : SsCert 17579 1484 1693 = true := by decide +kernel
theorem ssCert_17627 : SsCert 17627 10203 3171 = true := by decide +kernel
theorem ssCert_17659 : SsCert 17659 16577 10639 = true := by decide +kernel
theorem ssCert_17683 : SsCert 17683 15304 7663 = true := by decide +kernel
theorem ssCert_17707 : SsCert 17707 6992 9147 = true := by decide +kernel
theorem ssCert_17747 : SsCert 17747 12854 15481 = true := by decide +kernel
theorem ssCert_17827 : SsCert 17827 3399 1603 = true := by decide +kernel
theorem ssCert_17851 : SsCert 17851 15014 15185 = true := by decide +kernel
theorem ssCert_17891 : SsCert 17891 14756 4903 = true := by decide +kernel
theorem ssCert_17923 : SsCert 17923 17208 13434 = true := by decide +kernel
theorem ssCert_17939 : SsCert 17939 14110 1830 = true := by decide +kernel
theorem ssCert_17971 : SsCert 17971 4101 14649 = true := by decide +kernel
theorem ssCert_17987 : SsCert 17987 7626 14472 = true := by decide +kernel
theorem ssCert_18043 : SsCert 18043 5368 7426 = true := by decide +kernel
theorem ssCert_18059 : SsCert 18059 26 4753 = true := by decide +kernel
theorem ssCert_18131 : SsCert 18131 780 14048 = true := by decide +kernel
theorem ssCert_18211 : SsCert 18211 5406 14286 = true := by decide +kernel
theorem ssCert_18251 : SsCert 18251 11073 6030 = true := by decide +kernel
theorem ssCert_18307 : SsCert 18307 1790 10432 = true := by decide +kernel
theorem ssCert_18371 : SsCert 18371 8404 17220 = true := by decide +kernel
theorem ssCert_18379 : SsCert 18379 17630 13568 = true := by decide +kernel
theorem ssCert_18427 : SsCert 18427 58 3022 = true := by decide +kernel
theorem ssCert_18443 : SsCert 18443 2898 12754 = true := by decide +kernel
theorem ssCert_18451 : SsCert 18451 14094 11144 = true := by decide +kernel
theorem ssCert_18523 : SsCert 18523 17828 768 = true := by decide +kernel
theorem ssCert_18539 : SsCert 18539 3459 9544 = true := by decide +kernel
theorem ssCert_18587 : SsCert 18587 5941 7022 = true := by decide +kernel
theorem ssCert_18691 : SsCert 18691 2963 13315 = true := by decide +kernel
theorem ssCert_18731 : SsCert 18731 8035 13184 = true := by decide +kernel
theorem ssCert_18787 : SsCert 18787 14957 2933 = true := by decide +kernel
theorem ssCert_18803 : SsCert 18803 17299 16075 = true := by decide +kernel
theorem ssCert_18859 : SsCert 18859 15374 3546 = true := by decide +kernel
theorem ssCert_18899 : SsCert 18899 1057 16675 = true := by decide +kernel
theorem ssCert_18947 : SsCert 18947 14842 4441 = true := by decide +kernel
theorem ssCert_18979 : SsCert 18979 8449 15635 = true := by decide +kernel
theorem ssCert_19051 : SsCert 19051 11030 14230 = true := by decide +kernel
theorem ssCert_19139 : SsCert 19139 5883 3779 = true := by decide +kernel
theorem ssCert_19163 : SsCert 19163 16893 17195 = true := by decide +kernel
theorem ssCert_19211 : SsCert 19211 3742 18659 = true := by decide +kernel
theorem ssCert_19219 : SsCert 19219 4103 12878 = true := by decide +kernel
theorem ssCert_19259 : SsCert 19259 19187 14138 = true := by decide +kernel
theorem ssCert_19267 : SsCert 19267 3409 9541 = true := by decide +kernel
theorem ssCert_19379 : SsCert 19379 8100 8294 = true := by decide +kernel
theorem ssCert_19387 : SsCert 19387 10318 1268 = true := by decide +kernel
theorem ssCert_19403 : SsCert 19403 16080 7904 = true := by decide +kernel
theorem ssCert_19427 : SsCert 19427 18735 1834 = true := by decide +kernel
theorem ssCert_19483 : SsCert 19483 18495 13729 = true := by decide +kernel
theorem ssCert_19507 : SsCert 19507 14658 14258 = true := by decide +kernel
theorem ssCert_19531 : SsCert 19531 11502 10035 = true := by decide +kernel
theorem ssCert_19571 : SsCert 19571 8419 11452 = true := by decide +kernel
theorem ssCert_19603 : SsCert 19603 6860 12980 = true := by decide +kernel
theorem ssCert_19699 : SsCert 19699 9396 18213 = true := by decide +kernel
theorem ssCert_19739 : SsCert 19739 17888 8276 = true := by decide +kernel
theorem ssCert_19763 : SsCert 19763 3415 19143 = true := by decide +kernel
theorem ssCert_19819 : SsCert 19819 9578 18754 = true := by decide +kernel
theorem ssCert_19843 : SsCert 19843 8196 8778 = true := by decide +kernel
theorem ssCert_19867 : SsCert 19867 17650 14002 = true := by decide +kernel
theorem ssCert_19891 : SsCert 19891 14793 13527 = true := by decide +kernel
theorem ssCert_19963 : SsCert 19963 11519 3062 = true := by decide +kernel
theorem ssCert_19979 : SsCert 19979 19379 5129 = true := by decide +kernel
theorem ssCert_20011 : SsCert 20011 3091 12151 = true := by decide +kernel
theorem ssCert_20051 : SsCert 20051 17607 10460 = true := by decide +kernel
theorem ssCert_20107 : SsCert 20107 18721 9991 = true := by decide +kernel
theorem ssCert_20123 : SsCert 20123 5791 13234 = true := by decide +kernel
theorem ssCert_20147 : SsCert 20147 99 13785 = true := by decide +kernel
theorem ssCert_20219 : SsCert 20219 10457 18775 = true := by decide +kernel
theorem ssCert_20323 : SsCert 20323 759 15117 = true := by decide +kernel
theorem ssCert_20347 : SsCert 20347 2974 15028 = true := by decide +kernel
theorem ssCert_20411 : SsCert 20411 19293 17954 = true := by decide +kernel
theorem ssCert_20443 : SsCert 20443 2148 19496 = true := by decide +kernel
theorem ssCert_20483 : SsCert 20483 11268 19661 = true := by decide +kernel
theorem ssCert_20507 : SsCert 20507 14630 10411 = true := by decide +kernel
theorem ssCert_20563 : SsCert 20563 10612 13351 = true := by decide +kernel
theorem ssCert_20611 : SsCert 20611 20321 20281 = true := by decide +kernel
theorem ssCert_20627 : SsCert 20627 14722 12756 = true := by decide +kernel
theorem ssCert_20707 : SsCert 20707 10497 15701 = true := by decide +kernel
theorem ssCert_20731 : SsCert 20731 8836 19638 = true := by decide +kernel
theorem ssCert_20747 : SsCert 20747 6780 17507 = true := by decide +kernel
theorem ssCert_20771 : SsCert 20771 2917 6750 = true := by decide +kernel
theorem ssCert_20899 : SsCert 20899 3442 222 = true := by decide +kernel
theorem ssCert_20939 : SsCert 20939 12784 11958 = true := by decide +kernel
theorem ssCert_20947 : SsCert 20947 14930 4182 = true := by decide +kernel
theorem ssCert_20963 : SsCert 20963 13635 6798 = true := by decide +kernel
theorem ssCert_21011 : SsCert 21011 6990 20399 = true := by decide +kernel
theorem ssCert_21019 : SsCert 21019 9314 10274 = true := by decide +kernel
theorem ssCert_21059 : SsCert 21059 11985 9788 = true := by decide +kernel
theorem ssCert_21067 : SsCert 21067 19554 4122 = true := by decide +kernel
theorem ssCert_21107 : SsCert 21107 14035 17834 = true := by decide +kernel
theorem ssCert_21139 : SsCert 21139 1465 4387 = true := by decide +kernel
theorem ssCert_21163 : SsCert 21163 7513 18565 = true := by decide +kernel
theorem ssCert_21179 : SsCert 21179 5376 12623 = true := by decide +kernel
theorem ssCert_21187 : SsCert 21187 6565 1510 = true := by decide +kernel
theorem ssCert_21211 : SsCert 21211 9661 5926 = true := by decide +kernel
theorem ssCert_21227 : SsCert 21227 8969 18967 = true := by decide +kernel
theorem ssCert_21283 : SsCert 21283 14940 2420 = true := by decide +kernel
theorem ssCert_21323 : SsCert 21323 8369 2466 = true := by decide +kernel
theorem ssCert_21347 : SsCert 21347 5782 9205 = true := by decide +kernel
theorem ssCert_21379 : SsCert 21379 662 17045 = true := by decide +kernel
theorem ssCert_21419 : SsCert 21419 2590 16051 = true := by decide +kernel
theorem ssCert_21467 : SsCert 21467 20176 4432 = true := by decide +kernel
theorem ssCert_21491 : SsCert 21491 10521 10281 = true := by decide +kernel
theorem ssCert_21499 : SsCert 21499 17094 8629 = true := by decide +kernel
theorem ssCert_21523 : SsCert 21523 13582 1018 = true := by decide +kernel
theorem ssCert_21563 : SsCert 21563 4442 15437 = true := by decide +kernel
theorem ssCert_21587 : SsCert 21587 18879 2348 = true := by decide +kernel
theorem ssCert_21611 : SsCert 21611 14431 13867 = true := by decide +kernel
theorem ssCert_21683 : SsCert 21683 10116 1187 = true := by decide +kernel
theorem ssCert_21739 : SsCert 21739 7546 4303 = true := by decide +kernel
theorem ssCert_21787 : SsCert 21787 18257 4324 = true := by decide +kernel
theorem ssCert_21803 : SsCert 21803 13208 1791 = true := by decide +kernel
theorem ssCert_21851 : SsCert 21851 4279 19858 = true := by decide +kernel
theorem ssCert_21859 : SsCert 21859 14251 19221 = true := by decide +kernel

/-- The rows of the primes `p ≡ 3 mod 8`, `16001 ≤ p < 22001`, in increasing order. -/
def certRows8_2 : List CertRow := [
  ⟨16067, 15447, 4197, ssCert_16067⟩, ⟨16091, 270, 7999, ssCert_16091⟩, ⟨16139, 10472, 7518, ssCert_16139⟩, ⟨16187, 5212, 4371, ssCert_16187⟩,
  ⟨16267, 4364, 7113, ssCert_16267⟩, ⟨16339, 4709, 1535, ssCert_16339⟩, ⟨16363, 781, 10908, ssCert_16363⟩, ⟨16411, 6089, 4025, ssCert_16411⟩,
  ⟨16427, 2155, 5322, ssCert_16427⟩, ⟨16451, 10297, 8654, ssCert_16451⟩, ⟨16547, 290, 1659, ssCert_16547⟩, ⟨16603, 5489, 14791, ssCert_16603⟩,
  ⟨16619, 13745, 9199, ssCert_16619⟩, ⟨16651, 3266, 3918, ssCert_16651⟩, ⟨16691, 10642, 3977, ssCert_16691⟩, ⟨16699, 4719, 16335, ssCert_16699⟩,
  ⟨16747, 15820, 6392, ssCert_16747⟩, ⟨16763, 13852, 15718, ssCert_16763⟩, ⟨16787, 5369, 7587, ssCert_16787⟩, ⟨16811, 7308, 1951, ssCert_16811⟩,
  ⟨16843, 10197, 6981, ssCert_16843⟩, ⟨16883, 4680, 292, ssCert_16883⟩, ⟨16931, 12784, 16751, ssCert_16931⟩, ⟨16963, 7164, 7682, ssCert_16963⟩,
  ⟨16979, 4261, 16854, ssCert_16979⟩, ⟨16987, 13037, 7078, ssCert_16987⟩, ⟨17011, 9719, 8915, ssCert_17011⟩, ⟨17027, 5032, 15727, ssCert_17027⟩,
  ⟨17099, 4913, 2753, ssCert_17099⟩, ⟨17107, 13095, 16406, ssCert_17107⟩, ⟨17123, 12017, 16880, ssCert_17123⟩, ⟨17203, 17129, 2662, ssCert_17203⟩,
  ⟨17291, 2511, 1631, ssCert_17291⟩, ⟨17299, 10561, 3269, ssCert_17299⟩, ⟨17387, 12177, 9481, ssCert_17387⟩, ⟨17419, 14464, 9577, ssCert_17419⟩,
  ⟨17443, 16183, 8492, ssCert_17443⟩, ⟨17467, 10482, 16439, ssCert_17467⟩, ⟨17483, 16068, 17110, ssCert_17483⟩, ⟨17491, 13658, 7650, ssCert_17491⟩,
  ⟨17539, 13824, 6054, ssCert_17539⟩, ⟨17579, 1484, 1693, ssCert_17579⟩, ⟨17627, 10203, 3171, ssCert_17627⟩, ⟨17659, 16577, 10639, ssCert_17659⟩,
  ⟨17683, 15304, 7663, ssCert_17683⟩, ⟨17707, 6992, 9147, ssCert_17707⟩, ⟨17747, 12854, 15481, ssCert_17747⟩, ⟨17827, 3399, 1603, ssCert_17827⟩,
  ⟨17851, 15014, 15185, ssCert_17851⟩, ⟨17891, 14756, 4903, ssCert_17891⟩, ⟨17923, 17208, 13434, ssCert_17923⟩, ⟨17939, 14110, 1830, ssCert_17939⟩,
  ⟨17971, 4101, 14649, ssCert_17971⟩, ⟨17987, 7626, 14472, ssCert_17987⟩, ⟨18043, 5368, 7426, ssCert_18043⟩, ⟨18059, 26, 4753, ssCert_18059⟩,
  ⟨18131, 780, 14048, ssCert_18131⟩, ⟨18211, 5406, 14286, ssCert_18211⟩, ⟨18251, 11073, 6030, ssCert_18251⟩, ⟨18307, 1790, 10432, ssCert_18307⟩,
  ⟨18371, 8404, 17220, ssCert_18371⟩, ⟨18379, 17630, 13568, ssCert_18379⟩, ⟨18427, 58, 3022, ssCert_18427⟩, ⟨18443, 2898, 12754, ssCert_18443⟩,
  ⟨18451, 14094, 11144, ssCert_18451⟩, ⟨18523, 17828, 768, ssCert_18523⟩, ⟨18539, 3459, 9544, ssCert_18539⟩, ⟨18587, 5941, 7022, ssCert_18587⟩,
  ⟨18691, 2963, 13315, ssCert_18691⟩, ⟨18731, 8035, 13184, ssCert_18731⟩, ⟨18787, 14957, 2933, ssCert_18787⟩, ⟨18803, 17299, 16075, ssCert_18803⟩,
  ⟨18859, 15374, 3546, ssCert_18859⟩, ⟨18899, 1057, 16675, ssCert_18899⟩, ⟨18947, 14842, 4441, ssCert_18947⟩, ⟨18979, 8449, 15635, ssCert_18979⟩,
  ⟨19051, 11030, 14230, ssCert_19051⟩, ⟨19139, 5883, 3779, ssCert_19139⟩, ⟨19163, 16893, 17195, ssCert_19163⟩, ⟨19211, 3742, 18659, ssCert_19211⟩,
  ⟨19219, 4103, 12878, ssCert_19219⟩, ⟨19259, 19187, 14138, ssCert_19259⟩, ⟨19267, 3409, 9541, ssCert_19267⟩, ⟨19379, 8100, 8294, ssCert_19379⟩,
  ⟨19387, 10318, 1268, ssCert_19387⟩, ⟨19403, 16080, 7904, ssCert_19403⟩, ⟨19427, 18735, 1834, ssCert_19427⟩, ⟨19483, 18495, 13729, ssCert_19483⟩,
  ⟨19507, 14658, 14258, ssCert_19507⟩, ⟨19531, 11502, 10035, ssCert_19531⟩, ⟨19571, 8419, 11452, ssCert_19571⟩, ⟨19603, 6860, 12980, ssCert_19603⟩,
  ⟨19699, 9396, 18213, ssCert_19699⟩, ⟨19739, 17888, 8276, ssCert_19739⟩, ⟨19763, 3415, 19143, ssCert_19763⟩, ⟨19819, 9578, 18754, ssCert_19819⟩,
  ⟨19843, 8196, 8778, ssCert_19843⟩, ⟨19867, 17650, 14002, ssCert_19867⟩, ⟨19891, 14793, 13527, ssCert_19891⟩, ⟨19963, 11519, 3062, ssCert_19963⟩,
  ⟨19979, 19379, 5129, ssCert_19979⟩, ⟨20011, 3091, 12151, ssCert_20011⟩, ⟨20051, 17607, 10460, ssCert_20051⟩, ⟨20107, 18721, 9991, ssCert_20107⟩,
  ⟨20123, 5791, 13234, ssCert_20123⟩, ⟨20147, 99, 13785, ssCert_20147⟩, ⟨20219, 10457, 18775, ssCert_20219⟩, ⟨20323, 759, 15117, ssCert_20323⟩,
  ⟨20347, 2974, 15028, ssCert_20347⟩, ⟨20411, 19293, 17954, ssCert_20411⟩, ⟨20443, 2148, 19496, ssCert_20443⟩, ⟨20483, 11268, 19661, ssCert_20483⟩,
  ⟨20507, 14630, 10411, ssCert_20507⟩, ⟨20563, 10612, 13351, ssCert_20563⟩, ⟨20611, 20321, 20281, ssCert_20611⟩, ⟨20627, 14722, 12756, ssCert_20627⟩,
  ⟨20707, 10497, 15701, ssCert_20707⟩, ⟨20731, 8836, 19638, ssCert_20731⟩, ⟨20747, 6780, 17507, ssCert_20747⟩, ⟨20771, 2917, 6750, ssCert_20771⟩,
  ⟨20899, 3442, 222, ssCert_20899⟩, ⟨20939, 12784, 11958, ssCert_20939⟩, ⟨20947, 14930, 4182, ssCert_20947⟩, ⟨20963, 13635, 6798, ssCert_20963⟩,
  ⟨21011, 6990, 20399, ssCert_21011⟩, ⟨21019, 9314, 10274, ssCert_21019⟩, ⟨21059, 11985, 9788, ssCert_21059⟩, ⟨21067, 19554, 4122, ssCert_21067⟩,
  ⟨21107, 14035, 17834, ssCert_21107⟩, ⟨21139, 1465, 4387, ssCert_21139⟩, ⟨21163, 7513, 18565, ssCert_21163⟩, ⟨21179, 5376, 12623, ssCert_21179⟩,
  ⟨21187, 6565, 1510, ssCert_21187⟩, ⟨21211, 9661, 5926, ssCert_21211⟩, ⟨21227, 8969, 18967, ssCert_21227⟩, ⟨21283, 14940, 2420, ssCert_21283⟩,
  ⟨21323, 8369, 2466, ssCert_21323⟩, ⟨21347, 5782, 9205, ssCert_21347⟩, ⟨21379, 662, 17045, ssCert_21379⟩, ⟨21419, 2590, 16051, ssCert_21419⟩,
  ⟨21467, 20176, 4432, ssCert_21467⟩, ⟨21491, 10521, 10281, ssCert_21491⟩, ⟨21499, 17094, 8629, ssCert_21499⟩, ⟨21523, 13582, 1018, ssCert_21523⟩,
  ⟨21563, 4442, 15437, ssCert_21563⟩, ⟨21587, 18879, 2348, ssCert_21587⟩, ⟨21611, 14431, 13867, ssCert_21611⟩, ⟨21683, 10116, 1187, ssCert_21683⟩,
  ⟨21739, 7546, 4303, ssCert_21739⟩, ⟨21787, 18257, 4324, ssCert_21787⟩, ⟨21803, 13208, 1791, ssCert_21803⟩, ⟨21851, 4279, 19858, ssCert_21851⟩,
  ⟨21859, 14251, 19221, ssCert_21859⟩
]

/-- **The scan over `16001 ≤ n < 22001` passes**, checked by the kernel. -/
theorem rowScan8_certRows8_2 : rowScan8 6000 16001 certRows8_2 = true := by
  decide +kernel

end RH.OggTheorem
