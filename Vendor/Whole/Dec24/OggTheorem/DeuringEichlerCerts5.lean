import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScanSeven
/-!
# Certificates at the primes `p ≡ 7 mod 8`, `10001 ≤ p < 16001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 163 primes `p ≡ 7 mod 8` with `10001 ≤ p < 16001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found in the `2`-isogeny graph from `j = 1728`. `rowScan87_certRows87_1`: every prime `p ≡ 7 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_10007 : SsCert 10007 5535 4206 = true := by decide +kernel
theorem ssCert_10039 : SsCert 10039 3238 3741 = true := by decide +kernel
theorem ssCert_10079 : SsCert 10079 9933 9035 = true := by decide +kernel
theorem ssCert_10103 : SsCert 10103 7597 5938 = true := by decide +kernel
theorem ssCert_10111 : SsCert 10111 3579 5111 = true := by decide +kernel
theorem ssCert_10151 : SsCert 10151 4020 5403 = true := by decide +kernel
theorem ssCert_10159 : SsCert 10159 7002 6880 = true := by decide +kernel
theorem ssCert_10223 : SsCert 10223 5331 4840 = true := by decide +kernel
theorem ssCert_10247 : SsCert 10247 6028 4169 = true := by decide +kernel
theorem ssCert_10271 : SsCert 10271 623 10108 = true := by decide +kernel
theorem ssCert_10303 : SsCert 10303 1024 8013 = true := by decide +kernel
theorem ssCert_10343 : SsCert 10343 3997 4415 = true := by decide +kernel
theorem ssCert_10391 : SsCert 10391 2973 3950 = true := by decide +kernel
theorem ssCert_10399 : SsCert 10399 789 9686 = true := by decide +kernel
theorem ssCert_10463 : SsCert 10463 4463 3474 = true := by decide +kernel
theorem ssCert_10487 : SsCert 10487 886 250 = true := by decide +kernel
theorem ssCert_10559 : SsCert 10559 5130 5313 = true := by decide +kernel
theorem ssCert_10567 : SsCert 10567 8974 3878 = true := by decide +kernel
theorem ssCert_10607 : SsCert 10607 3518 4333 = true := by decide +kernel
theorem ssCert_10631 : SsCert 10631 5992 5965 = true := by decide +kernel
theorem ssCert_10639 : SsCert 10639 7384 3515 = true := by decide +kernel
theorem ssCert_10663 : SsCert 10663 2268 2742 = true := by decide +kernel
theorem ssCert_10687 : SsCert 10687 8444 9204 = true := by decide +kernel
theorem ssCert_10711 : SsCert 10711 7074 9679 = true := by decide +kernel
theorem ssCert_10799 : SsCert 10799 8113 7753 = true := by decide +kernel
theorem ssCert_10831 : SsCert 10831 934 9220 = true := by decide +kernel
theorem ssCert_10847 : SsCert 10847 7007 9987 = true := by decide +kernel
theorem ssCert_10903 : SsCert 10903 2027 8760 = true := by decide +kernel
theorem ssCert_11047 : SsCert 11047 9881 7626 = true := by decide +kernel
theorem ssCert_11071 : SsCert 11071 3240 5078 = true := by decide +kernel
theorem ssCert_11087 : SsCert 11087 3103 7059 = true := by decide +kernel
theorem ssCert_11119 : SsCert 11119 3048 8278 = true := by decide +kernel
theorem ssCert_11159 : SsCert 11159 1287 84 = true := by decide +kernel
theorem ssCert_11239 : SsCert 11239 888 1996 = true := by decide +kernel
theorem ssCert_11279 : SsCert 11279 5741 1589 = true := by decide +kernel
theorem ssCert_11287 : SsCert 11287 4180 6578 = true := by decide +kernel
theorem ssCert_11311 : SsCert 11311 2261 1072 = true := by decide +kernel
theorem ssCert_11351 : SsCert 11351 7738 6708 = true := by decide +kernel
theorem ssCert_11383 : SsCert 11383 7769 5332 = true := by decide +kernel
theorem ssCert_11399 : SsCert 11399 4691 846 = true := by decide +kernel
theorem ssCert_11423 : SsCert 11423 10464 6823 = true := by decide +kernel
theorem ssCert_11447 : SsCert 11447 8193 1017 = true := by decide +kernel
theorem ssCert_11471 : SsCert 11471 9945 1194 = true := by decide +kernel
theorem ssCert_11503 : SsCert 11503 5784 6736 = true := by decide +kernel
theorem ssCert_11519 : SsCert 11519 7991 5307 = true := by decide +kernel
theorem ssCert_11527 : SsCert 11527 5870 3759 = true := by decide +kernel
theorem ssCert_11551 : SsCert 11551 2831 7963 = true := by decide +kernel
theorem ssCert_11719 : SsCert 11719 11167 10591 = true := by decide +kernel
theorem ssCert_11743 : SsCert 11743 2360 7672 = true := by decide +kernel
theorem ssCert_11783 : SsCert 11783 5597 3877 = true := by decide +kernel
theorem ssCert_11807 : SsCert 11807 9247 7794 = true := by decide +kernel
theorem ssCert_11831 : SsCert 11831 10932 5009 = true := by decide +kernel
theorem ssCert_11839 : SsCert 11839 8887 1557 = true := by decide +kernel
theorem ssCert_11863 : SsCert 11863 11353 3024 = true := by decide +kernel
theorem ssCert_11887 : SsCert 11887 11486 8525 = true := by decide +kernel
theorem ssCert_11903 : SsCert 11903 8022 11124 = true := by decide +kernel
theorem ssCert_11927 : SsCert 11927 1393 521 = true := by decide +kernel
theorem ssCert_11959 : SsCert 11959 6573 7119 = true := by decide +kernel
theorem ssCert_12007 : SsCert 12007 5402 6209 = true := by decide +kernel
theorem ssCert_12071 : SsCert 12071 10427 6565 = true := by decide +kernel
theorem ssCert_12119 : SsCert 12119 4442 7467 = true := by decide +kernel
theorem ssCert_12143 : SsCert 12143 1818 699 = true := by decide +kernel
theorem ssCert_12239 : SsCert 12239 10344 3550 = true := by decide +kernel
theorem ssCert_12263 : SsCert 12263 9590 849 = true := by decide +kernel
theorem ssCert_12343 : SsCert 12343 11489 1361 = true := by decide +kernel
theorem ssCert_12391 : SsCert 12391 10033 7042 = true := by decide +kernel
theorem ssCert_12479 : SsCert 12479 9567 710 = true := by decide +kernel
theorem ssCert_12487 : SsCert 12487 344 9299 = true := by decide +kernel
theorem ssCert_12503 : SsCert 12503 8600 12033 = true := by decide +kernel
theorem ssCert_12511 : SsCert 12511 1419 10256 = true := by decide +kernel
theorem ssCert_12527 : SsCert 12527 6023 4940 = true := by decide +kernel
theorem ssCert_12583 : SsCert 12583 5752 706 = true := by decide +kernel
theorem ssCert_12647 : SsCert 12647 938 12229 = true := by decide +kernel
theorem ssCert_12671 : SsCert 12671 10571 10331 = true := by decide +kernel
theorem ssCert_12703 : SsCert 12703 7211 12211 = true := by decide +kernel
theorem ssCert_12743 : SsCert 12743 11276 11682 = true := by decide +kernel
theorem ssCert_12791 : SsCert 12791 10477 747 = true := by decide +kernel
theorem ssCert_12799 : SsCert 12799 8782 1927 = true := by decide +kernel
theorem ssCert_12823 : SsCert 12823 3428 5521 = true := by decide +kernel
theorem ssCert_12911 : SsCert 12911 1186 4528 = true := by decide +kernel
theorem ssCert_12919 : SsCert 12919 6514 3573 = true := by decide +kernel
theorem ssCert_12959 : SsCert 12959 10084 11415 = true := by decide +kernel
theorem ssCert_12967 : SsCert 12967 11303 3183 = true := by decide +kernel
theorem ssCert_12983 : SsCert 12983 10894 8449 = true := by decide +kernel
theorem ssCert_13007 : SsCert 13007 6658 9343 = true := by decide +kernel
theorem ssCert_13063 : SsCert 13063 1504 4945 = true := by decide +kernel
theorem ssCert_13103 : SsCert 13103 6786 11667 = true := by decide +kernel
theorem ssCert_13127 : SsCert 13127 8376 12743 = true := by decide +kernel
theorem ssCert_13151 : SsCert 13151 10140 10118 = true := by decide +kernel
theorem ssCert_13159 : SsCert 13159 9740 11403 = true := by decide +kernel
theorem ssCert_13183 : SsCert 13183 3400 11028 = true := by decide +kernel
theorem ssCert_13327 : SsCert 13327 12404 9252 = true := by decide +kernel
theorem ssCert_13367 : SsCert 13367 11668 11586 = true := by decide +kernel
theorem ssCert_13399 : SsCert 13399 3160 8567 = true := by decide +kernel
theorem ssCert_13463 : SsCert 13463 11238 9755 = true := by decide +kernel
theorem ssCert_13487 : SsCert 13487 6558 4352 = true := by decide +kernel
theorem ssCert_13567 : SsCert 13567 5055 2449 = true := by decide +kernel
theorem ssCert_13591 : SsCert 13591 13181 12465 = true := by decide +kernel
theorem ssCert_13679 : SsCert 13679 9558 11549 = true := by decide +kernel
theorem ssCert_13687 : SsCert 13687 11911 8939 = true := by decide +kernel
theorem ssCert_13711 : SsCert 13711 4072 6403 = true := by decide +kernel
theorem ssCert_13751 : SsCert 13751 4707 3755 = true := by decide +kernel
theorem ssCert_13759 : SsCert 13759 13020 5252 = true := by decide +kernel
theorem ssCert_13799 : SsCert 13799 5904 12419 = true := by decide +kernel
theorem ssCert_13807 : SsCert 13807 6553 11130 = true := by decide +kernel
theorem ssCert_13831 : SsCert 13831 12459 6551 = true := by decide +kernel
theorem ssCert_13879 : SsCert 13879 11827 11639 = true := by decide +kernel
theorem ssCert_13903 : SsCert 13903 6303 11565 = true := by decide +kernel
theorem ssCert_13967 : SsCert 13967 12107 1389 = true := by decide +kernel
theorem ssCert_13999 : SsCert 13999 3563 3869 = true := by decide +kernel
theorem ssCert_14071 : SsCert 14071 13781 6697 = true := by decide +kernel
theorem ssCert_14087 : SsCert 14087 7546 4830 = true := by decide +kernel
theorem ssCert_14143 : SsCert 14143 8392 4852 = true := by decide +kernel
theorem ssCert_14159 : SsCert 14159 6131 12353 = true := by decide +kernel
theorem ssCert_14207 : SsCert 14207 2743 3031 = true := by decide +kernel
theorem ssCert_14303 : SsCert 14303 1270 12918 = true := by decide +kernel
theorem ssCert_14327 : SsCert 14327 14238 8065 = true := by decide +kernel
theorem ssCert_14407 : SsCert 14407 11024 2618 = true := by decide +kernel
theorem ssCert_14423 : SsCert 14423 12359 5771 = true := by decide +kernel
theorem ssCert_14431 : SsCert 14431 7331 4845 = true := by decide +kernel
theorem ssCert_14447 : SsCert 14447 11463 7992 = true := by decide +kernel
theorem ssCert_14479 : SsCert 14479 7329 3322 = true := by decide +kernel
theorem ssCert_14503 : SsCert 14503 14318 7192 = true := by decide +kernel
theorem ssCert_14519 : SsCert 14519 2894 10769 = true := by decide +kernel
theorem ssCert_14543 : SsCert 14543 68 10734 = true := by decide +kernel
theorem ssCert_14551 : SsCert 14551 1140 8991 = true := by decide +kernel
theorem ssCert_14591 : SsCert 14591 121 1720 = true := by decide +kernel
theorem ssCert_14639 : SsCert 14639 1543 5355 = true := by decide +kernel
theorem ssCert_14759 : SsCert 14759 4961 2409 = true := by decide +kernel
theorem ssCert_14767 : SsCert 14767 0 7768 = true := by decide +kernel
theorem ssCert_14783 : SsCert 14783 11806 7035 = true := by decide +kernel
theorem ssCert_14831 : SsCert 14831 900 4716 = true := by decide +kernel
theorem ssCert_14879 : SsCert 14879 10429 5396 = true := by decide +kernel
theorem ssCert_14887 : SsCert 14887 2189 5630 = true := by decide +kernel
theorem ssCert_14951 : SsCert 14951 921 8432 = true := by decide +kernel
theorem ssCert_14983 : SsCert 14983 11696 9640 = true := by decide +kernel
theorem ssCert_15031 : SsCert 15031 2976 561 = true := by decide +kernel
theorem ssCert_15199 : SsCert 15199 11148 2267 = true := by decide +kernel
theorem ssCert_15263 : SsCert 15263 14684 2054 = true := by decide +kernel
theorem ssCert_15271 : SsCert 15271 3231 3 = true := by decide +kernel
theorem ssCert_15287 : SsCert 15287 5596 9278 = true := by decide +kernel
theorem ssCert_15319 : SsCert 15319 2956 14966 = true := by decide +kernel
theorem ssCert_15359 : SsCert 15359 2180 427 = true := by decide +kernel
theorem ssCert_15383 : SsCert 15383 5635 4392 = true := by decide +kernel
theorem ssCert_15391 : SsCert 15391 11696 10293 = true := by decide +kernel
theorem ssCert_15439 : SsCert 15439 5612 7484 = true := by decide +kernel
theorem ssCert_15511 : SsCert 15511 12219 6502 = true := by decide +kernel
theorem ssCert_15527 : SsCert 15527 122 10160 = true := by decide +kernel
theorem ssCert_15551 : SsCert 15551 5101 14512 = true := by decide +kernel
theorem ssCert_15559 : SsCert 15559 15203 1168 = true := by decide +kernel
theorem ssCert_15583 : SsCert 15583 7046 2010 = true := by decide +kernel
theorem ssCert_15607 : SsCert 15607 6428 9895 = true := by decide +kernel
theorem ssCert_15647 : SsCert 15647 12330 2164 = true := by decide +kernel
theorem ssCert_15671 : SsCert 15671 189 7944 = true := by decide +kernel
theorem ssCert_15679 : SsCert 15679 961 14765 = true := by decide +kernel
theorem ssCert_15727 : SsCert 15727 15050 7967 = true := by decide +kernel
theorem ssCert_15767 : SsCert 15767 15497 15307 = true := by decide +kernel
theorem ssCert_15791 : SsCert 15791 8940 1837 = true := by decide +kernel
theorem ssCert_15823 : SsCert 15823 1872 6959 = true := by decide +kernel
theorem ssCert_15887 : SsCert 15887 1936 13653 = true := by decide +kernel
theorem ssCert_15919 : SsCert 15919 8570 10051 = true := by decide +kernel
theorem ssCert_15959 : SsCert 15959 6304 15362 = true := by decide +kernel
theorem ssCert_15991 : SsCert 15991 8707 9781 = true := by decide +kernel

/-- The rows of the primes `p ≡ 7 mod 8`, `10001 ≤ p < 16001`, in increasing order. -/
def certRows87_1 : List CertRow := [
  ⟨10007, 5535, 4206, ssCert_10007⟩, ⟨10039, 3238, 3741, ssCert_10039⟩, ⟨10079, 9933, 9035, ssCert_10079⟩, ⟨10103, 7597, 5938, ssCert_10103⟩,
  ⟨10111, 3579, 5111, ssCert_10111⟩, ⟨10151, 4020, 5403, ssCert_10151⟩, ⟨10159, 7002, 6880, ssCert_10159⟩, ⟨10223, 5331, 4840, ssCert_10223⟩,
  ⟨10247, 6028, 4169, ssCert_10247⟩, ⟨10271, 623, 10108, ssCert_10271⟩, ⟨10303, 1024, 8013, ssCert_10303⟩, ⟨10343, 3997, 4415, ssCert_10343⟩,
  ⟨10391, 2973, 3950, ssCert_10391⟩, ⟨10399, 789, 9686, ssCert_10399⟩, ⟨10463, 4463, 3474, ssCert_10463⟩, ⟨10487, 886, 250, ssCert_10487⟩,
  ⟨10559, 5130, 5313, ssCert_10559⟩, ⟨10567, 8974, 3878, ssCert_10567⟩, ⟨10607, 3518, 4333, ssCert_10607⟩, ⟨10631, 5992, 5965, ssCert_10631⟩,
  ⟨10639, 7384, 3515, ssCert_10639⟩, ⟨10663, 2268, 2742, ssCert_10663⟩, ⟨10687, 8444, 9204, ssCert_10687⟩, ⟨10711, 7074, 9679, ssCert_10711⟩,
  ⟨10799, 8113, 7753, ssCert_10799⟩, ⟨10831, 934, 9220, ssCert_10831⟩, ⟨10847, 7007, 9987, ssCert_10847⟩, ⟨10903, 2027, 8760, ssCert_10903⟩,
  ⟨11047, 9881, 7626, ssCert_11047⟩, ⟨11071, 3240, 5078, ssCert_11071⟩, ⟨11087, 3103, 7059, ssCert_11087⟩, ⟨11119, 3048, 8278, ssCert_11119⟩,
  ⟨11159, 1287, 84, ssCert_11159⟩, ⟨11239, 888, 1996, ssCert_11239⟩, ⟨11279, 5741, 1589, ssCert_11279⟩, ⟨11287, 4180, 6578, ssCert_11287⟩,
  ⟨11311, 2261, 1072, ssCert_11311⟩, ⟨11351, 7738, 6708, ssCert_11351⟩, ⟨11383, 7769, 5332, ssCert_11383⟩, ⟨11399, 4691, 846, ssCert_11399⟩,
  ⟨11423, 10464, 6823, ssCert_11423⟩, ⟨11447, 8193, 1017, ssCert_11447⟩, ⟨11471, 9945, 1194, ssCert_11471⟩, ⟨11503, 5784, 6736, ssCert_11503⟩,
  ⟨11519, 7991, 5307, ssCert_11519⟩, ⟨11527, 5870, 3759, ssCert_11527⟩, ⟨11551, 2831, 7963, ssCert_11551⟩, ⟨11719, 11167, 10591, ssCert_11719⟩,
  ⟨11743, 2360, 7672, ssCert_11743⟩, ⟨11783, 5597, 3877, ssCert_11783⟩, ⟨11807, 9247, 7794, ssCert_11807⟩, ⟨11831, 10932, 5009, ssCert_11831⟩,
  ⟨11839, 8887, 1557, ssCert_11839⟩, ⟨11863, 11353, 3024, ssCert_11863⟩, ⟨11887, 11486, 8525, ssCert_11887⟩, ⟨11903, 8022, 11124, ssCert_11903⟩,
  ⟨11927, 1393, 521, ssCert_11927⟩, ⟨11959, 6573, 7119, ssCert_11959⟩, ⟨12007, 5402, 6209, ssCert_12007⟩, ⟨12071, 10427, 6565, ssCert_12071⟩,
  ⟨12119, 4442, 7467, ssCert_12119⟩, ⟨12143, 1818, 699, ssCert_12143⟩, ⟨12239, 10344, 3550, ssCert_12239⟩, ⟨12263, 9590, 849, ssCert_12263⟩,
  ⟨12343, 11489, 1361, ssCert_12343⟩, ⟨12391, 10033, 7042, ssCert_12391⟩, ⟨12479, 9567, 710, ssCert_12479⟩, ⟨12487, 344, 9299, ssCert_12487⟩,
  ⟨12503, 8600, 12033, ssCert_12503⟩, ⟨12511, 1419, 10256, ssCert_12511⟩, ⟨12527, 6023, 4940, ssCert_12527⟩, ⟨12583, 5752, 706, ssCert_12583⟩,
  ⟨12647, 938, 12229, ssCert_12647⟩, ⟨12671, 10571, 10331, ssCert_12671⟩, ⟨12703, 7211, 12211, ssCert_12703⟩, ⟨12743, 11276, 11682, ssCert_12743⟩,
  ⟨12791, 10477, 747, ssCert_12791⟩, ⟨12799, 8782, 1927, ssCert_12799⟩, ⟨12823, 3428, 5521, ssCert_12823⟩, ⟨12911, 1186, 4528, ssCert_12911⟩,
  ⟨12919, 6514, 3573, ssCert_12919⟩, ⟨12959, 10084, 11415, ssCert_12959⟩, ⟨12967, 11303, 3183, ssCert_12967⟩, ⟨12983, 10894, 8449, ssCert_12983⟩,
  ⟨13007, 6658, 9343, ssCert_13007⟩, ⟨13063, 1504, 4945, ssCert_13063⟩, ⟨13103, 6786, 11667, ssCert_13103⟩, ⟨13127, 8376, 12743, ssCert_13127⟩,
  ⟨13151, 10140, 10118, ssCert_13151⟩, ⟨13159, 9740, 11403, ssCert_13159⟩, ⟨13183, 3400, 11028, ssCert_13183⟩, ⟨13327, 12404, 9252, ssCert_13327⟩,
  ⟨13367, 11668, 11586, ssCert_13367⟩, ⟨13399, 3160, 8567, ssCert_13399⟩, ⟨13463, 11238, 9755, ssCert_13463⟩, ⟨13487, 6558, 4352, ssCert_13487⟩,
  ⟨13567, 5055, 2449, ssCert_13567⟩, ⟨13591, 13181, 12465, ssCert_13591⟩, ⟨13679, 9558, 11549, ssCert_13679⟩, ⟨13687, 11911, 8939, ssCert_13687⟩,
  ⟨13711, 4072, 6403, ssCert_13711⟩, ⟨13751, 4707, 3755, ssCert_13751⟩, ⟨13759, 13020, 5252, ssCert_13759⟩, ⟨13799, 5904, 12419, ssCert_13799⟩,
  ⟨13807, 6553, 11130, ssCert_13807⟩, ⟨13831, 12459, 6551, ssCert_13831⟩, ⟨13879, 11827, 11639, ssCert_13879⟩, ⟨13903, 6303, 11565, ssCert_13903⟩,
  ⟨13967, 12107, 1389, ssCert_13967⟩, ⟨13999, 3563, 3869, ssCert_13999⟩, ⟨14071, 13781, 6697, ssCert_14071⟩, ⟨14087, 7546, 4830, ssCert_14087⟩,
  ⟨14143, 8392, 4852, ssCert_14143⟩, ⟨14159, 6131, 12353, ssCert_14159⟩, ⟨14207, 2743, 3031, ssCert_14207⟩, ⟨14303, 1270, 12918, ssCert_14303⟩,
  ⟨14327, 14238, 8065, ssCert_14327⟩, ⟨14407, 11024, 2618, ssCert_14407⟩, ⟨14423, 12359, 5771, ssCert_14423⟩, ⟨14431, 7331, 4845, ssCert_14431⟩,
  ⟨14447, 11463, 7992, ssCert_14447⟩, ⟨14479, 7329, 3322, ssCert_14479⟩, ⟨14503, 14318, 7192, ssCert_14503⟩, ⟨14519, 2894, 10769, ssCert_14519⟩,
  ⟨14543, 68, 10734, ssCert_14543⟩, ⟨14551, 1140, 8991, ssCert_14551⟩, ⟨14591, 121, 1720, ssCert_14591⟩, ⟨14639, 1543, 5355, ssCert_14639⟩,
  ⟨14759, 4961, 2409, ssCert_14759⟩, ⟨14767, 0, 7768, ssCert_14767⟩, ⟨14783, 11806, 7035, ssCert_14783⟩, ⟨14831, 900, 4716, ssCert_14831⟩,
  ⟨14879, 10429, 5396, ssCert_14879⟩, ⟨14887, 2189, 5630, ssCert_14887⟩, ⟨14951, 921, 8432, ssCert_14951⟩, ⟨14983, 11696, 9640, ssCert_14983⟩,
  ⟨15031, 2976, 561, ssCert_15031⟩, ⟨15199, 11148, 2267, ssCert_15199⟩, ⟨15263, 14684, 2054, ssCert_15263⟩, ⟨15271, 3231, 3, ssCert_15271⟩,
  ⟨15287, 5596, 9278, ssCert_15287⟩, ⟨15319, 2956, 14966, ssCert_15319⟩, ⟨15359, 2180, 427, ssCert_15359⟩, ⟨15383, 5635, 4392, ssCert_15383⟩,
  ⟨15391, 11696, 10293, ssCert_15391⟩, ⟨15439, 5612, 7484, ssCert_15439⟩, ⟨15511, 12219, 6502, ssCert_15511⟩, ⟨15527, 122, 10160, ssCert_15527⟩,
  ⟨15551, 5101, 14512, ssCert_15551⟩, ⟨15559, 15203, 1168, ssCert_15559⟩, ⟨15583, 7046, 2010, ssCert_15583⟩, ⟨15607, 6428, 9895, ssCert_15607⟩,
  ⟨15647, 12330, 2164, ssCert_15647⟩, ⟨15671, 189, 7944, ssCert_15671⟩, ⟨15679, 961, 14765, ssCert_15679⟩, ⟨15727, 15050, 7967, ssCert_15727⟩,
  ⟨15767, 15497, 15307, ssCert_15767⟩, ⟨15791, 8940, 1837, ssCert_15791⟩, ⟨15823, 1872, 6959, ssCert_15823⟩, ⟨15887, 1936, 13653, ssCert_15887⟩,
  ⟨15919, 8570, 10051, ssCert_15919⟩, ⟨15959, 6304, 15362, ssCert_15959⟩, ⟨15991, 8707, 9781, ssCert_15991⟩
]

/-- **The scan over `10001 ≤ n < 16001` passes**, checked by the kernel. -/
theorem rowScan87_certRows87_1 : rowScanMod8 7 6000 10001 certRows87_1 = true := by
  decide +kernel

end RH.OggTheorem
