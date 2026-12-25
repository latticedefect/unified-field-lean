import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScanSeven
/-!
# Certificates at the primes `p ≡ 7 mod 8`, `28001 ≤ p < 34001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 143 primes `p ≡ 7 mod 8` with `28001 ≤ p < 34001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found in the `2`-isogeny graph from `j = 1728`. `rowScan87_certRows87_4`: every prime `p ≡ 7 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_28031 : SsCert 28031 12172 18232 = true := by decide +kernel
theorem ssCert_28087 : SsCert 28087 16760 6707 = true := by decide +kernel
theorem ssCert_28111 : SsCert 28111 24401 3902 = true := by decide +kernel
theorem ssCert_28151 : SsCert 28151 8164 23607 = true := by decide +kernel
theorem ssCert_28183 : SsCert 28183 26199 9176 = true := by decide +kernel
theorem ssCert_28279 : SsCert 28279 15252 12085 = true := by decide +kernel
theorem ssCert_28319 : SsCert 28319 16382 20993 = true := by decide +kernel
theorem ssCert_28351 : SsCert 28351 1666 8997 = true := by decide +kernel
theorem ssCert_28439 : SsCert 28439 5661 24549 = true := by decide +kernel
theorem ssCert_28447 : SsCert 28447 8212 569 = true := by decide +kernel
theorem ssCert_28463 : SsCert 28463 18818 5342 = true := by decide +kernel
theorem ssCert_28559 : SsCert 28559 399 2323 = true := by decide +kernel
theorem ssCert_28591 : SsCert 28591 18555 5455 = true := by decide +kernel
theorem ssCert_28607 : SsCert 28607 14698 23002 = true := by decide +kernel
theorem ssCert_28631 : SsCert 28631 24045 16985 = true := by decide +kernel
theorem ssCert_28663 : SsCert 28663 4167 11450 = true := by decide +kernel
theorem ssCert_28687 : SsCert 28687 22220 25580 = true := by decide +kernel
theorem ssCert_28703 : SsCert 28703 4845 12885 = true := by decide +kernel
theorem ssCert_28711 : SsCert 28711 15391 8467 = true := by decide +kernel
theorem ssCert_28751 : SsCert 28751 382 26308 = true := by decide +kernel
theorem ssCert_28759 : SsCert 28759 13318 2488 = true := by decide +kernel
theorem ssCert_28807 : SsCert 28807 12332 14621 = true := by decide +kernel
theorem ssCert_28871 : SsCert 28871 14344 27692 = true := by decide +kernel
theorem ssCert_28879 : SsCert 28879 12445 25020 = true := by decide +kernel
theorem ssCert_28927 : SsCert 28927 15472 15602 = true := by decide +kernel
theorem ssCert_29023 : SsCert 29023 22884 18333 = true := by decide +kernel
theorem ssCert_29063 : SsCert 29063 9228 24975 = true := by decide +kernel
theorem ssCert_29167 : SsCert 29167 23741 1123 = true := by decide +kernel
theorem ssCert_29191 : SsCert 29191 24573 4468 = true := by decide +kernel
theorem ssCert_29207 : SsCert 29207 18495 1680 = true := by decide +kernel
theorem ssCert_29231 : SsCert 29231 29052 5965 = true := by decide +kernel
theorem ssCert_29287 : SsCert 29287 6037 9151 = true := by decide +kernel
theorem ssCert_29303 : SsCert 29303 611 10623 = true := by decide +kernel
theorem ssCert_29311 : SsCert 29311 2534 19639 = true := by decide +kernel
theorem ssCert_29327 : SsCert 29327 8804 6404 = true := by decide +kernel
theorem ssCert_29383 : SsCert 29383 3631 14377 = true := by decide +kernel
theorem ssCert_29399 : SsCert 29399 28965 91 = true := by decide +kernel
theorem ssCert_29423 : SsCert 29423 21192 395 = true := by decide +kernel
theorem ssCert_29527 : SsCert 29527 16718 19424 = true := by decide +kernel
theorem ssCert_29567 : SsCert 29567 11173 20902 = true := by decide +kernel
theorem ssCert_29599 : SsCert 29599 19386 21097 = true := by decide +kernel
theorem ssCert_29663 : SsCert 29663 11861 23333 = true := by decide +kernel
theorem ssCert_29671 : SsCert 29671 18751 16289 = true := by decide +kernel
theorem ssCert_29759 : SsCert 29759 11289 19978 = true := by decide +kernel
theorem ssCert_29863 : SsCert 29863 7495 111 = true := by decide +kernel
theorem ssCert_29879 : SsCert 29879 7909 29580 = true := by decide +kernel
theorem ssCert_29927 : SsCert 29927 15818 18174 = true := by decide +kernel
theorem ssCert_29959 : SsCert 29959 22839 5045 = true := by decide +kernel
theorem ssCert_29983 : SsCert 29983 16038 9737 = true := by decide +kernel
theorem ssCert_30047 : SsCert 30047 21231 10035 = true := by decide +kernel
theorem ssCert_30071 : SsCert 30071 18658 15249 = true := by decide +kernel
theorem ssCert_30103 : SsCert 30103 27912 23401 = true := by decide +kernel
theorem ssCert_30119 : SsCert 30119 2809 12355 = true := by decide +kernel
theorem ssCert_30223 : SsCert 30223 3008 2259 = true := by decide +kernel
theorem ssCert_30271 : SsCert 30271 21757 9029 = true := by decide +kernel
theorem ssCert_30319 : SsCert 30319 15954 11352 = true := by decide +kernel
theorem ssCert_30367 : SsCert 30367 19129 17383 = true := by decide +kernel
theorem ssCert_30391 : SsCert 30391 6908 27204 = true := by decide +kernel
theorem ssCert_30431 : SsCert 30431 21154 7869 = true := by decide +kernel
theorem ssCert_30559 : SsCert 30559 2118 4223 = true := by decide +kernel
theorem ssCert_30631 : SsCert 30631 12684 10390 = true := by decide +kernel
theorem ssCert_30671 : SsCert 30671 28767 25584 = true := by decide +kernel
theorem ssCert_30703 : SsCert 30703 12383 12118 = true := by decide +kernel
theorem ssCert_30727 : SsCert 30727 16944 22439 = true := by decide +kernel
theorem ssCert_30839 : SsCert 30839 4237 28875 = true := by decide +kernel
theorem ssCert_30871 : SsCert 30871 28949 22834 = true := by decide +kernel
theorem ssCert_30911 : SsCert 30911 24579 20985 = true := by decide +kernel
theorem ssCert_30983 : SsCert 30983 20642 27088 = true := by decide +kernel
theorem ssCert_31039 : SsCert 31039 785 12634 = true := by decide +kernel
theorem ssCert_31063 : SsCert 31063 21847 6153 = true := by decide +kernel
theorem ssCert_31079 : SsCert 31079 3556 20370 = true := by decide +kernel
theorem ssCert_31151 : SsCert 31151 9087 18207 = true := by decide +kernel
theorem ssCert_31159 : SsCert 31159 2350 29711 = true := by decide +kernel
theorem ssCert_31183 : SsCert 31183 30826 6363 = true := by decide +kernel
theorem ssCert_31223 : SsCert 31223 16784 15270 = true := by decide +kernel
theorem ssCert_31231 : SsCert 31231 1253 23875 = true := by decide +kernel
theorem ssCert_31247 : SsCert 31247 18432 7482 = true := by decide +kernel
theorem ssCert_31271 : SsCert 31271 2663 23908 = true := by decide +kernel
theorem ssCert_31319 : SsCert 31319 18594 10930 = true := by decide +kernel
theorem ssCert_31327 : SsCert 31327 11835 8994 = true := by decide +kernel
theorem ssCert_31391 : SsCert 31391 24675 2322 = true := by decide +kernel
theorem ssCert_31511 : SsCert 31511 6397 14348 = true := by decide +kernel
theorem ssCert_31543 : SsCert 31543 19737 15411 = true := by decide +kernel
theorem ssCert_31567 : SsCert 31567 17415 3960 = true := by decide +kernel
theorem ssCert_31583 : SsCert 31583 27413 30387 = true := by decide +kernel
theorem ssCert_31607 : SsCert 31607 18338 5770 = true := by decide +kernel
theorem ssCert_31663 : SsCert 31663 21294 26078 = true := by decide +kernel
theorem ssCert_31687 : SsCert 31687 30402 14991 = true := by decide +kernel
theorem ssCert_31727 : SsCert 31727 1074 31041 = true := by decide +kernel
theorem ssCert_31751 : SsCert 31751 13688 9453 = true := by decide +kernel
theorem ssCert_31799 : SsCert 31799 8834 24973 = true := by decide +kernel
theorem ssCert_31847 : SsCert 31847 23913 11711 = true := by decide +kernel
theorem ssCert_31991 : SsCert 31991 3240 25544 = true := by decide +kernel
theorem ssCert_32063 : SsCert 32063 26975 3292 = true := by decide +kernel
theorem ssCert_32119 : SsCert 32119 13 22759 = true := by decide +kernel
theorem ssCert_32143 : SsCert 32143 16881 8513 = true := by decide +kernel
theorem ssCert_32159 : SsCert 32159 13575 20976 = true := by decide +kernel
theorem ssCert_32183 : SsCert 32183 17572 11200 = true := by decide +kernel
theorem ssCert_32191 : SsCert 32191 6202 371 = true := by decide +kernel
theorem ssCert_32303 : SsCert 32303 5848 19227 = true := by decide +kernel
theorem ssCert_32327 : SsCert 32327 12375 11659 = true := by decide +kernel
theorem ssCert_32359 : SsCert 32359 15875 15614 = true := by decide +kernel
theorem ssCert_32423 : SsCert 32423 2302 29201 = true := by decide +kernel
theorem ssCert_32479 : SsCert 32479 4919 8950 = true := by decide +kernel
theorem ssCert_32503 : SsCert 32503 10142 13656 = true := by decide +kernel
theorem ssCert_32647 : SsCert 32647 20879 4920 = true := by decide +kernel
theorem ssCert_32687 : SsCert 32687 12019 17675 = true := by decide +kernel
theorem ssCert_32719 : SsCert 32719 17336 29032 = true := by decide +kernel
theorem ssCert_32783 : SsCert 32783 17535 20598 = true := by decide +kernel
theorem ssCert_32831 : SsCert 32831 18245 26195 = true := by decide +kernel
theorem ssCert_32839 : SsCert 32839 3790 5728 = true := by decide +kernel
theorem ssCert_32887 : SsCert 32887 28569 15792 = true := by decide +kernel
theorem ssCert_32911 : SsCert 32911 9905 18901 = true := by decide +kernel
theorem ssCert_32983 : SsCert 32983 32374 17235 = true := by decide +kernel
theorem ssCert_32999 : SsCert 32999 7987 6383 = true := by decide +kernel
theorem ssCert_33023 : SsCert 33023 20930 13144 = true := by decide +kernel
theorem ssCert_33071 : SsCert 33071 27786 4191 = true := by decide +kernel
theorem ssCert_33119 : SsCert 33119 28094 4207 = true := by decide +kernel
theorem ssCert_33151 : SsCert 33151 32289 25408 = true := by decide +kernel
theorem ssCert_33191 : SsCert 33191 15364 148 = true := by decide +kernel
theorem ssCert_33199 : SsCert 33199 13189 611 = true := by decide +kernel
theorem ssCert_33223 : SsCert 33223 20875 6826 = true := by decide +kernel
theorem ssCert_33247 : SsCert 33247 1145 7430 = true := by decide +kernel
theorem ssCert_33287 : SsCert 33287 8262 24570 = true := by decide +kernel
theorem ssCert_33311 : SsCert 33311 1144 13804 = true := by decide +kernel
theorem ssCert_33343 : SsCert 33343 11310 30185 = true := by decide +kernel
theorem ssCert_33359 : SsCert 33359 31133 24696 = true := by decide +kernel
theorem ssCert_33391 : SsCert 33391 4903 21156 = true := by decide +kernel
theorem ssCert_33479 : SsCert 33479 24972 16702 = true := by decide +kernel
theorem ssCert_33487 : SsCert 33487 11791 12883 = true := by decide +kernel
theorem ssCert_33503 : SsCert 33503 31246 32447 = true := by decide +kernel
theorem ssCert_33599 : SsCert 33599 12550 15642 = true := by decide +kernel
theorem ssCert_33623 : SsCert 33623 32941 7484 = true := by decide +kernel
theorem ssCert_33647 : SsCert 33647 55 16507 = true := by decide +kernel
theorem ssCert_33679 : SsCert 33679 15324 15598 = true := by decide +kernel
theorem ssCert_33703 : SsCert 33703 11772 2671 = true := by decide +kernel
theorem ssCert_33751 : SsCert 33751 1933 2644 = true := by decide +kernel
theorem ssCert_33767 : SsCert 33767 30539 1706 = true := by decide +kernel
theorem ssCert_33791 : SsCert 33791 26289 4844 = true := by decide +kernel
theorem ssCert_33863 : SsCert 33863 32546 28982 = true := by decide +kernel
theorem ssCert_33871 : SsCert 33871 15606 30067 = true := by decide +kernel
theorem ssCert_33911 : SsCert 33911 16870 28841 = true := by decide +kernel
theorem ssCert_33967 : SsCert 33967 27999 3634 = true := by decide +kernel

/-- The rows of the primes `p ≡ 7 mod 8`, `28001 ≤ p < 34001`, in increasing order. -/
def certRows87_4 : List CertRow := [
  ⟨28031, 12172, 18232, ssCert_28031⟩, ⟨28087, 16760, 6707, ssCert_28087⟩, ⟨28111, 24401, 3902, ssCert_28111⟩, ⟨28151, 8164, 23607, ssCert_28151⟩,
  ⟨28183, 26199, 9176, ssCert_28183⟩, ⟨28279, 15252, 12085, ssCert_28279⟩, ⟨28319, 16382, 20993, ssCert_28319⟩, ⟨28351, 1666, 8997, ssCert_28351⟩,
  ⟨28439, 5661, 24549, ssCert_28439⟩, ⟨28447, 8212, 569, ssCert_28447⟩, ⟨28463, 18818, 5342, ssCert_28463⟩, ⟨28559, 399, 2323, ssCert_28559⟩,
  ⟨28591, 18555, 5455, ssCert_28591⟩, ⟨28607, 14698, 23002, ssCert_28607⟩, ⟨28631, 24045, 16985, ssCert_28631⟩, ⟨28663, 4167, 11450, ssCert_28663⟩,
  ⟨28687, 22220, 25580, ssCert_28687⟩, ⟨28703, 4845, 12885, ssCert_28703⟩, ⟨28711, 15391, 8467, ssCert_28711⟩, ⟨28751, 382, 26308, ssCert_28751⟩,
  ⟨28759, 13318, 2488, ssCert_28759⟩, ⟨28807, 12332, 14621, ssCert_28807⟩, ⟨28871, 14344, 27692, ssCert_28871⟩, ⟨28879, 12445, 25020, ssCert_28879⟩,
  ⟨28927, 15472, 15602, ssCert_28927⟩, ⟨29023, 22884, 18333, ssCert_29023⟩, ⟨29063, 9228, 24975, ssCert_29063⟩, ⟨29167, 23741, 1123, ssCert_29167⟩,
  ⟨29191, 24573, 4468, ssCert_29191⟩, ⟨29207, 18495, 1680, ssCert_29207⟩, ⟨29231, 29052, 5965, ssCert_29231⟩, ⟨29287, 6037, 9151, ssCert_29287⟩,
  ⟨29303, 611, 10623, ssCert_29303⟩, ⟨29311, 2534, 19639, ssCert_29311⟩, ⟨29327, 8804, 6404, ssCert_29327⟩, ⟨29383, 3631, 14377, ssCert_29383⟩,
  ⟨29399, 28965, 91, ssCert_29399⟩, ⟨29423, 21192, 395, ssCert_29423⟩, ⟨29527, 16718, 19424, ssCert_29527⟩, ⟨29567, 11173, 20902, ssCert_29567⟩,
  ⟨29599, 19386, 21097, ssCert_29599⟩, ⟨29663, 11861, 23333, ssCert_29663⟩, ⟨29671, 18751, 16289, ssCert_29671⟩, ⟨29759, 11289, 19978, ssCert_29759⟩,
  ⟨29863, 7495, 111, ssCert_29863⟩, ⟨29879, 7909, 29580, ssCert_29879⟩, ⟨29927, 15818, 18174, ssCert_29927⟩, ⟨29959, 22839, 5045, ssCert_29959⟩,
  ⟨29983, 16038, 9737, ssCert_29983⟩, ⟨30047, 21231, 10035, ssCert_30047⟩, ⟨30071, 18658, 15249, ssCert_30071⟩, ⟨30103, 27912, 23401, ssCert_30103⟩,
  ⟨30119, 2809, 12355, ssCert_30119⟩, ⟨30223, 3008, 2259, ssCert_30223⟩, ⟨30271, 21757, 9029, ssCert_30271⟩, ⟨30319, 15954, 11352, ssCert_30319⟩,
  ⟨30367, 19129, 17383, ssCert_30367⟩, ⟨30391, 6908, 27204, ssCert_30391⟩, ⟨30431, 21154, 7869, ssCert_30431⟩, ⟨30559, 2118, 4223, ssCert_30559⟩,
  ⟨30631, 12684, 10390, ssCert_30631⟩, ⟨30671, 28767, 25584, ssCert_30671⟩, ⟨30703, 12383, 12118, ssCert_30703⟩, ⟨30727, 16944, 22439, ssCert_30727⟩,
  ⟨30839, 4237, 28875, ssCert_30839⟩, ⟨30871, 28949, 22834, ssCert_30871⟩, ⟨30911, 24579, 20985, ssCert_30911⟩, ⟨30983, 20642, 27088, ssCert_30983⟩,
  ⟨31039, 785, 12634, ssCert_31039⟩, ⟨31063, 21847, 6153, ssCert_31063⟩, ⟨31079, 3556, 20370, ssCert_31079⟩, ⟨31151, 9087, 18207, ssCert_31151⟩,
  ⟨31159, 2350, 29711, ssCert_31159⟩, ⟨31183, 30826, 6363, ssCert_31183⟩, ⟨31223, 16784, 15270, ssCert_31223⟩, ⟨31231, 1253, 23875, ssCert_31231⟩,
  ⟨31247, 18432, 7482, ssCert_31247⟩, ⟨31271, 2663, 23908, ssCert_31271⟩, ⟨31319, 18594, 10930, ssCert_31319⟩, ⟨31327, 11835, 8994, ssCert_31327⟩,
  ⟨31391, 24675, 2322, ssCert_31391⟩, ⟨31511, 6397, 14348, ssCert_31511⟩, ⟨31543, 19737, 15411, ssCert_31543⟩, ⟨31567, 17415, 3960, ssCert_31567⟩,
  ⟨31583, 27413, 30387, ssCert_31583⟩, ⟨31607, 18338, 5770, ssCert_31607⟩, ⟨31663, 21294, 26078, ssCert_31663⟩, ⟨31687, 30402, 14991, ssCert_31687⟩,
  ⟨31727, 1074, 31041, ssCert_31727⟩, ⟨31751, 13688, 9453, ssCert_31751⟩, ⟨31799, 8834, 24973, ssCert_31799⟩, ⟨31847, 23913, 11711, ssCert_31847⟩,
  ⟨31991, 3240, 25544, ssCert_31991⟩, ⟨32063, 26975, 3292, ssCert_32063⟩, ⟨32119, 13, 22759, ssCert_32119⟩, ⟨32143, 16881, 8513, ssCert_32143⟩,
  ⟨32159, 13575, 20976, ssCert_32159⟩, ⟨32183, 17572, 11200, ssCert_32183⟩, ⟨32191, 6202, 371, ssCert_32191⟩, ⟨32303, 5848, 19227, ssCert_32303⟩,
  ⟨32327, 12375, 11659, ssCert_32327⟩, ⟨32359, 15875, 15614, ssCert_32359⟩, ⟨32423, 2302, 29201, ssCert_32423⟩, ⟨32479, 4919, 8950, ssCert_32479⟩,
  ⟨32503, 10142, 13656, ssCert_32503⟩, ⟨32647, 20879, 4920, ssCert_32647⟩, ⟨32687, 12019, 17675, ssCert_32687⟩, ⟨32719, 17336, 29032, ssCert_32719⟩,
  ⟨32783, 17535, 20598, ssCert_32783⟩, ⟨32831, 18245, 26195, ssCert_32831⟩, ⟨32839, 3790, 5728, ssCert_32839⟩, ⟨32887, 28569, 15792, ssCert_32887⟩,
  ⟨32911, 9905, 18901, ssCert_32911⟩, ⟨32983, 32374, 17235, ssCert_32983⟩, ⟨32999, 7987, 6383, ssCert_32999⟩, ⟨33023, 20930, 13144, ssCert_33023⟩,
  ⟨33071, 27786, 4191, ssCert_33071⟩, ⟨33119, 28094, 4207, ssCert_33119⟩, ⟨33151, 32289, 25408, ssCert_33151⟩, ⟨33191, 15364, 148, ssCert_33191⟩,
  ⟨33199, 13189, 611, ssCert_33199⟩, ⟨33223, 20875, 6826, ssCert_33223⟩, ⟨33247, 1145, 7430, ssCert_33247⟩, ⟨33287, 8262, 24570, ssCert_33287⟩,
  ⟨33311, 1144, 13804, ssCert_33311⟩, ⟨33343, 11310, 30185, ssCert_33343⟩, ⟨33359, 31133, 24696, ssCert_33359⟩, ⟨33391, 4903, 21156, ssCert_33391⟩,
  ⟨33479, 24972, 16702, ssCert_33479⟩, ⟨33487, 11791, 12883, ssCert_33487⟩, ⟨33503, 31246, 32447, ssCert_33503⟩, ⟨33599, 12550, 15642, ssCert_33599⟩,
  ⟨33623, 32941, 7484, ssCert_33623⟩, ⟨33647, 55, 16507, ssCert_33647⟩, ⟨33679, 15324, 15598, ssCert_33679⟩, ⟨33703, 11772, 2671, ssCert_33703⟩,
  ⟨33751, 1933, 2644, ssCert_33751⟩, ⟨33767, 30539, 1706, ssCert_33767⟩, ⟨33791, 26289, 4844, ssCert_33791⟩, ⟨33863, 32546, 28982, ssCert_33863⟩,
  ⟨33871, 15606, 30067, ssCert_33871⟩, ⟨33911, 16870, 28841, ssCert_33911⟩, ⟨33967, 27999, 3634, ssCert_33967⟩
]

/-- **The scan over `28001 ≤ n < 34001` passes**, checked by the kernel. -/
theorem rowScan87_certRows87_4 : rowScanMod8 7 6000 28001 certRows87_4 = true := by
  decide +kernel

end RH.OggTheorem
