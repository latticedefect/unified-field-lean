import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScan
/-!
# Certificates at the primes `p ≡ 3 mod 8`, `22001 ≤ p < 28001`
`ssCert_p : SsCert p s t = true`, one theorem for each of the 141 primes `p ≡ 3 mod 8` with `22001 ≤ p < 28001`, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`; `s = u + u^p`, `t = −u^{p+1}`, computed with Sage from a supersingular
`j ∉ 𝔽_p` found among the `2`-isogeny neighbours of `j = 1728`. `rowScan8_certRows8_3`: every prime `p ≡ 3 mod 8` of the
range has its row.

On the proof path: the `→` direction of Ogg on the curves at those primes, where the Deuring–Eichler bound
`4 h(−p)` does not yet beat the count `⌊p/12⌋ + …` of supersingular `j`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

set_option Elab.async false

theorem ssCert_22003 : SsCert 22003 12320 19783 = true := by decide +kernel
theorem ssCert_22027 : SsCert 22027 15412 18612 = true := by decide +kernel
theorem ssCert_22051 : SsCert 22051 9145 647 = true := by decide +kernel
theorem ssCert_22067 : SsCert 22067 18125 7653 = true := by decide +kernel
theorem ssCert_22091 : SsCert 22091 16689 12937 = true := by decide +kernel
theorem ssCert_22123 : SsCert 22123 1431 714 = true := by decide +kernel
theorem ssCert_22147 : SsCert 22147 2039 4768 = true := by decide +kernel
theorem ssCert_22171 : SsCert 22171 14037 4963 = true := by decide +kernel
theorem ssCert_22259 : SsCert 22259 17092 17359 = true := by decide +kernel
theorem ssCert_22283 : SsCert 22283 9831 18728 = true := by decide +kernel
theorem ssCert_22291 : SsCert 22291 13033 17523 = true := by decide +kernel
theorem ssCert_22307 : SsCert 22307 10522 14572 = true := by decide +kernel
theorem ssCert_22483 : SsCert 22483 17966 12154 = true := by decide +kernel
theorem ssCert_22531 : SsCert 22531 7990 6690 = true := by decide +kernel
theorem ssCert_22571 : SsCert 22571 15506 591 = true := by decide +kernel
theorem ssCert_22619 : SsCert 22619 450 10666 = true := by decide +kernel
theorem ssCert_22643 : SsCert 22643 626 500 = true := by decide +kernel
theorem ssCert_22651 : SsCert 22651 6267 21601 = true := by decide +kernel
theorem ssCert_22691 : SsCert 22691 22070 11796 = true := by decide +kernel
theorem ssCert_22699 : SsCert 22699 6048 22586 = true := by decide +kernel
theorem ssCert_22739 : SsCert 22739 11047 19702 = true := by decide +kernel
theorem ssCert_22787 : SsCert 22787 3332 2667 = true := by decide +kernel
theorem ssCert_22811 : SsCert 22811 21793 991 = true := by decide +kernel
theorem ssCert_22859 : SsCert 22859 10857 5134 = true := by decide +kernel
theorem ssCert_22907 : SsCert 22907 16990 10440 = true := by decide +kernel
theorem ssCert_22963 : SsCert 22963 16953 21039 = true := by decide +kernel
theorem ssCert_23003 : SsCert 23003 18014 13929 = true := by decide +kernel
theorem ssCert_23011 : SsCert 23011 18156 17421 = true := by decide +kernel
theorem ssCert_23027 : SsCert 23027 1633 20791 = true := by decide +kernel
theorem ssCert_23059 : SsCert 23059 3181 4380 = true := by decide +kernel
theorem ssCert_23099 : SsCert 23099 6687 137 = true := by decide +kernel
theorem ssCert_23131 : SsCert 23131 14968 11965 = true := by decide +kernel
theorem ssCert_23203 : SsCert 23203 9077 8368 = true := by decide +kernel
theorem ssCert_23227 : SsCert 23227 4777 4768 = true := by decide +kernel
theorem ssCert_23251 : SsCert 23251 17075 1760 = true := by decide +kernel
theorem ssCert_23291 : SsCert 23291 21595 14535 = true := by decide +kernel
theorem ssCert_23339 : SsCert 23339 7960 766 = true := by decide +kernel
theorem ssCert_23371 : SsCert 23371 277 8531 = true := by decide +kernel
theorem ssCert_23459 : SsCert 23459 22958 18412 = true := by decide +kernel
theorem ssCert_23531 : SsCert 23531 789 1654 = true := by decide +kernel
theorem ssCert_23539 : SsCert 23539 14236 1361 = true := by decide +kernel
theorem ssCert_23563 : SsCert 23563 5669 20622 = true := by decide +kernel
theorem ssCert_23603 : SsCert 23603 17533 8054 = true := by decide +kernel
theorem ssCert_23627 : SsCert 23627 12763 3298 = true := by decide +kernel
theorem ssCert_23747 : SsCert 23747 5991 10428 = true := by decide +kernel
theorem ssCert_23819 : SsCert 23819 1746 7729 = true := by decide +kernel
theorem ssCert_23827 : SsCert 23827 3009 14251 = true := by decide +kernel
theorem ssCert_23899 : SsCert 23899 22261 14673 = true := by decide +kernel
theorem ssCert_23971 : SsCert 23971 8863 15274 = true := by decide +kernel
theorem ssCert_24019 : SsCert 24019 4374 8570 = true := by decide +kernel
theorem ssCert_24043 : SsCert 24043 345 18527 = true := by decide +kernel
theorem ssCert_24083 : SsCert 24083 286 20204 = true := by decide +kernel
theorem ssCert_24091 : SsCert 24091 10447 20254 = true := by decide +kernel
theorem ssCert_24107 : SsCert 24107 23135 23857 = true := by decide +kernel
theorem ssCert_24179 : SsCert 24179 19115 3134 = true := by decide +kernel
theorem ssCert_24203 : SsCert 24203 20924 10402 = true := by decide +kernel
theorem ssCert_24251 : SsCert 24251 5544 17559 = true := by decide +kernel
theorem ssCert_24371 : SsCert 24371 8034 19080 = true := by decide +kernel
theorem ssCert_24379 : SsCert 24379 9223 24265 = true := by decide +kernel
theorem ssCert_24419 : SsCert 24419 10740 1127 = true := by decide +kernel
theorem ssCert_24443 : SsCert 24443 18038 3160 = true := by decide +kernel
theorem ssCert_24499 : SsCert 24499 19423 14062 = true := by decide +kernel
theorem ssCert_24547 : SsCert 24547 3318 20938 = true := by decide +kernel
theorem ssCert_24571 : SsCert 24571 4061 6650 = true := by decide +kernel
theorem ssCert_24611 : SsCert 24611 19222 6196 = true := by decide +kernel
theorem ssCert_24659 : SsCert 24659 10028 23471 = true := by decide +kernel
theorem ssCert_24683 : SsCert 24683 16066 10588 = true := by decide +kernel
theorem ssCert_24691 : SsCert 24691 5739 16822 = true := by decide +kernel
theorem ssCert_24763 : SsCert 24763 865 17110 = true := by decide +kernel
theorem ssCert_24851 : SsCert 24851 9880 9477 = true := by decide +kernel
theorem ssCert_24859 : SsCert 24859 10673 20261 = true := by decide +kernel
theorem ssCert_24907 : SsCert 24907 15211 7540 = true := by decide +kernel
theorem ssCert_24923 : SsCert 24923 480 4202 = true := by decide +kernel
theorem ssCert_24971 : SsCert 24971 15508 1109 = true := by decide +kernel
theorem ssCert_24979 : SsCert 24979 13894 11837 = true := by decide +kernel
theorem ssCert_25147 : SsCert 25147 5293 21246 = true := by decide +kernel
theorem ssCert_25163 : SsCert 25163 5166 11240 = true := by decide +kernel
theorem ssCert_25171 : SsCert 25171 16762 11423 = true := by decide +kernel
theorem ssCert_25219 : SsCert 25219 15015 12112 = true := by decide +kernel
theorem ssCert_25243 : SsCert 25243 198 12770 = true := by decide +kernel
theorem ssCert_25307 : SsCert 25307 17702 23856 = true := by decide +kernel
theorem ssCert_25339 : SsCert 25339 13643 4931 = true := by decide +kernel
theorem ssCert_25411 : SsCert 25411 19306 24760 = true := by decide +kernel
theorem ssCert_25523 : SsCert 25523 18022 3653 = true := by decide +kernel
theorem ssCert_25579 : SsCert 25579 24098 12413 = true := by decide +kernel
theorem ssCert_25603 : SsCert 25603 15679 19841 = true := by decide +kernel
theorem ssCert_25643 : SsCert 25643 19591 1750 = true := by decide +kernel
theorem ssCert_25667 : SsCert 25667 7774 22876 = true := by decide +kernel
theorem ssCert_25747 : SsCert 25747 22344 21568 = true := by decide +kernel
theorem ssCert_25763 : SsCert 25763 1877 25377 = true := by decide +kernel
theorem ssCert_25771 : SsCert 25771 20083 12897 = true := by decide +kernel
theorem ssCert_25819 : SsCert 25819 24318 4381 = true := by decide +kernel
theorem ssCert_25867 : SsCert 25867 17104 20303 = true := by decide +kernel
theorem ssCert_25931 : SsCert 25931 21096 13152 = true := by decide +kernel
theorem ssCert_25939 : SsCert 25939 22351 10563 = true := by decide +kernel
theorem ssCert_26003 : SsCert 26003 4781 5407 = true := by decide +kernel
theorem ssCert_26083 : SsCert 26083 22514 14450 = true := by decide +kernel
theorem ssCert_26099 : SsCert 26099 4370 250 = true := by decide +kernel
theorem ssCert_26107 : SsCert 26107 23674 13147 = true := by decide +kernel
theorem ssCert_26171 : SsCert 26171 1918 14951 = true := by decide +kernel
theorem ssCert_26203 : SsCert 26203 5538 17272 = true := by decide +kernel
theorem ssCert_26227 : SsCert 26227 3308 20526 = true := by decide +kernel
theorem ssCert_26251 : SsCert 26251 8961 13110 = true := by decide +kernel
theorem ssCert_26267 : SsCert 26267 16498 26094 = true := by decide +kernel
theorem ssCert_26339 : SsCert 26339 748 11173 = true := by decide +kernel
theorem ssCert_26347 : SsCert 26347 14944 11899 = true := by decide +kernel
theorem ssCert_26371 : SsCert 26371 18880 8050 = true := by decide +kernel
theorem ssCert_26387 : SsCert 26387 7332 13422 = true := by decide +kernel
theorem ssCert_26459 : SsCert 26459 4166 6276 = true := by decide +kernel
theorem ssCert_26539 : SsCert 26539 12422 9505 = true := by decide +kernel
theorem ssCert_26627 : SsCert 26627 15304 7821 = true := by decide +kernel
theorem ssCert_26683 : SsCert 26683 13301 23340 = true := by decide +kernel
theorem ssCert_26699 : SsCert 26699 8957 3700 = true := by decide +kernel
theorem ssCert_26723 : SsCert 26723 8398 15918 = true := by decide +kernel
theorem ssCert_26731 : SsCert 26731 22979 8533 = true := by decide +kernel
theorem ssCert_26891 : SsCert 26891 21733 11184 = true := by decide +kernel
theorem ssCert_26947 : SsCert 26947 4866 18757 = true := by decide +kernel
theorem ssCert_26987 : SsCert 26987 2955 14948 = true := by decide +kernel
theorem ssCert_27011 : SsCert 27011 18081 20501 = true := by decide +kernel
theorem ssCert_27043 : SsCert 27043 739 10796 = true := by decide +kernel
theorem ssCert_27059 : SsCert 27059 22462 25940 = true := by decide +kernel
theorem ssCert_27067 : SsCert 27067 7782 6180 = true := by decide +kernel
theorem ssCert_27091 : SsCert 27091 20124 14767 = true := by decide +kernel
theorem ssCert_27107 : SsCert 27107 479 12970 = true := by decide +kernel
theorem ssCert_27179 : SsCert 27179 26219 19984 = true := by decide +kernel
theorem ssCert_27211 : SsCert 27211 15765 20559 = true := by decide +kernel
theorem ssCert_27259 : SsCert 27259 19832 13097 = true := by decide +kernel
theorem ssCert_27283 : SsCert 27283 23476 23243 = true := by decide +kernel
theorem ssCert_27299 : SsCert 27299 6061 8249 = true := by decide +kernel
theorem ssCert_27427 : SsCert 27427 22745 8753 = true := by decide +kernel
theorem ssCert_27539 : SsCert 27539 813 7987 = true := by decide +kernel
theorem ssCert_27611 : SsCert 27611 25500 1234 = true := by decide +kernel
theorem ssCert_27691 : SsCert 27691 16989 5194 = true := by decide +kernel
theorem ssCert_27739 : SsCert 27739 12428 21660 = true := by decide +kernel
theorem ssCert_27763 : SsCert 27763 11173 13994 = true := by decide +kernel
theorem ssCert_27779 : SsCert 27779 5486 17630 = true := by decide +kernel
theorem ssCert_27803 : SsCert 27803 5289 21866 = true := by decide +kernel
theorem ssCert_27827 : SsCert 27827 7542 18606 = true := by decide +kernel
theorem ssCert_27851 : SsCert 27851 24009 26372 = true := by decide +kernel
theorem ssCert_27883 : SsCert 27883 17641 10480 = true := by decide +kernel
theorem ssCert_27947 : SsCert 27947 2028 24438 = true := by decide +kernel

/-- The rows of the primes `p ≡ 3 mod 8`, `22001 ≤ p < 28001`, in increasing order. -/
def certRows8_3 : List CertRow := [
  ⟨22003, 12320, 19783, ssCert_22003⟩, ⟨22027, 15412, 18612, ssCert_22027⟩, ⟨22051, 9145, 647, ssCert_22051⟩, ⟨22067, 18125, 7653, ssCert_22067⟩,
  ⟨22091, 16689, 12937, ssCert_22091⟩, ⟨22123, 1431, 714, ssCert_22123⟩, ⟨22147, 2039, 4768, ssCert_22147⟩, ⟨22171, 14037, 4963, ssCert_22171⟩,
  ⟨22259, 17092, 17359, ssCert_22259⟩, ⟨22283, 9831, 18728, ssCert_22283⟩, ⟨22291, 13033, 17523, ssCert_22291⟩, ⟨22307, 10522, 14572, ssCert_22307⟩,
  ⟨22483, 17966, 12154, ssCert_22483⟩, ⟨22531, 7990, 6690, ssCert_22531⟩, ⟨22571, 15506, 591, ssCert_22571⟩, ⟨22619, 450, 10666, ssCert_22619⟩,
  ⟨22643, 626, 500, ssCert_22643⟩, ⟨22651, 6267, 21601, ssCert_22651⟩, ⟨22691, 22070, 11796, ssCert_22691⟩, ⟨22699, 6048, 22586, ssCert_22699⟩,
  ⟨22739, 11047, 19702, ssCert_22739⟩, ⟨22787, 3332, 2667, ssCert_22787⟩, ⟨22811, 21793, 991, ssCert_22811⟩, ⟨22859, 10857, 5134, ssCert_22859⟩,
  ⟨22907, 16990, 10440, ssCert_22907⟩, ⟨22963, 16953, 21039, ssCert_22963⟩, ⟨23003, 18014, 13929, ssCert_23003⟩, ⟨23011, 18156, 17421, ssCert_23011⟩,
  ⟨23027, 1633, 20791, ssCert_23027⟩, ⟨23059, 3181, 4380, ssCert_23059⟩, ⟨23099, 6687, 137, ssCert_23099⟩, ⟨23131, 14968, 11965, ssCert_23131⟩,
  ⟨23203, 9077, 8368, ssCert_23203⟩, ⟨23227, 4777, 4768, ssCert_23227⟩, ⟨23251, 17075, 1760, ssCert_23251⟩, ⟨23291, 21595, 14535, ssCert_23291⟩,
  ⟨23339, 7960, 766, ssCert_23339⟩, ⟨23371, 277, 8531, ssCert_23371⟩, ⟨23459, 22958, 18412, ssCert_23459⟩, ⟨23531, 789, 1654, ssCert_23531⟩,
  ⟨23539, 14236, 1361, ssCert_23539⟩, ⟨23563, 5669, 20622, ssCert_23563⟩, ⟨23603, 17533, 8054, ssCert_23603⟩, ⟨23627, 12763, 3298, ssCert_23627⟩,
  ⟨23747, 5991, 10428, ssCert_23747⟩, ⟨23819, 1746, 7729, ssCert_23819⟩, ⟨23827, 3009, 14251, ssCert_23827⟩, ⟨23899, 22261, 14673, ssCert_23899⟩,
  ⟨23971, 8863, 15274, ssCert_23971⟩, ⟨24019, 4374, 8570, ssCert_24019⟩, ⟨24043, 345, 18527, ssCert_24043⟩, ⟨24083, 286, 20204, ssCert_24083⟩,
  ⟨24091, 10447, 20254, ssCert_24091⟩, ⟨24107, 23135, 23857, ssCert_24107⟩, ⟨24179, 19115, 3134, ssCert_24179⟩, ⟨24203, 20924, 10402, ssCert_24203⟩,
  ⟨24251, 5544, 17559, ssCert_24251⟩, ⟨24371, 8034, 19080, ssCert_24371⟩, ⟨24379, 9223, 24265, ssCert_24379⟩, ⟨24419, 10740, 1127, ssCert_24419⟩,
  ⟨24443, 18038, 3160, ssCert_24443⟩, ⟨24499, 19423, 14062, ssCert_24499⟩, ⟨24547, 3318, 20938, ssCert_24547⟩, ⟨24571, 4061, 6650, ssCert_24571⟩,
  ⟨24611, 19222, 6196, ssCert_24611⟩, ⟨24659, 10028, 23471, ssCert_24659⟩, ⟨24683, 16066, 10588, ssCert_24683⟩, ⟨24691, 5739, 16822, ssCert_24691⟩,
  ⟨24763, 865, 17110, ssCert_24763⟩, ⟨24851, 9880, 9477, ssCert_24851⟩, ⟨24859, 10673, 20261, ssCert_24859⟩, ⟨24907, 15211, 7540, ssCert_24907⟩,
  ⟨24923, 480, 4202, ssCert_24923⟩, ⟨24971, 15508, 1109, ssCert_24971⟩, ⟨24979, 13894, 11837, ssCert_24979⟩, ⟨25147, 5293, 21246, ssCert_25147⟩,
  ⟨25163, 5166, 11240, ssCert_25163⟩, ⟨25171, 16762, 11423, ssCert_25171⟩, ⟨25219, 15015, 12112, ssCert_25219⟩, ⟨25243, 198, 12770, ssCert_25243⟩,
  ⟨25307, 17702, 23856, ssCert_25307⟩, ⟨25339, 13643, 4931, ssCert_25339⟩, ⟨25411, 19306, 24760, ssCert_25411⟩, ⟨25523, 18022, 3653, ssCert_25523⟩,
  ⟨25579, 24098, 12413, ssCert_25579⟩, ⟨25603, 15679, 19841, ssCert_25603⟩, ⟨25643, 19591, 1750, ssCert_25643⟩, ⟨25667, 7774, 22876, ssCert_25667⟩,
  ⟨25747, 22344, 21568, ssCert_25747⟩, ⟨25763, 1877, 25377, ssCert_25763⟩, ⟨25771, 20083, 12897, ssCert_25771⟩, ⟨25819, 24318, 4381, ssCert_25819⟩,
  ⟨25867, 17104, 20303, ssCert_25867⟩, ⟨25931, 21096, 13152, ssCert_25931⟩, ⟨25939, 22351, 10563, ssCert_25939⟩, ⟨26003, 4781, 5407, ssCert_26003⟩,
  ⟨26083, 22514, 14450, ssCert_26083⟩, ⟨26099, 4370, 250, ssCert_26099⟩, ⟨26107, 23674, 13147, ssCert_26107⟩, ⟨26171, 1918, 14951, ssCert_26171⟩,
  ⟨26203, 5538, 17272, ssCert_26203⟩, ⟨26227, 3308, 20526, ssCert_26227⟩, ⟨26251, 8961, 13110, ssCert_26251⟩, ⟨26267, 16498, 26094, ssCert_26267⟩,
  ⟨26339, 748, 11173, ssCert_26339⟩, ⟨26347, 14944, 11899, ssCert_26347⟩, ⟨26371, 18880, 8050, ssCert_26371⟩, ⟨26387, 7332, 13422, ssCert_26387⟩,
  ⟨26459, 4166, 6276, ssCert_26459⟩, ⟨26539, 12422, 9505, ssCert_26539⟩, ⟨26627, 15304, 7821, ssCert_26627⟩, ⟨26683, 13301, 23340, ssCert_26683⟩,
  ⟨26699, 8957, 3700, ssCert_26699⟩, ⟨26723, 8398, 15918, ssCert_26723⟩, ⟨26731, 22979, 8533, ssCert_26731⟩, ⟨26891, 21733, 11184, ssCert_26891⟩,
  ⟨26947, 4866, 18757, ssCert_26947⟩, ⟨26987, 2955, 14948, ssCert_26987⟩, ⟨27011, 18081, 20501, ssCert_27011⟩, ⟨27043, 739, 10796, ssCert_27043⟩,
  ⟨27059, 22462, 25940, ssCert_27059⟩, ⟨27067, 7782, 6180, ssCert_27067⟩, ⟨27091, 20124, 14767, ssCert_27091⟩, ⟨27107, 479, 12970, ssCert_27107⟩,
  ⟨27179, 26219, 19984, ssCert_27179⟩, ⟨27211, 15765, 20559, ssCert_27211⟩, ⟨27259, 19832, 13097, ssCert_27259⟩, ⟨27283, 23476, 23243, ssCert_27283⟩,
  ⟨27299, 6061, 8249, ssCert_27299⟩, ⟨27427, 22745, 8753, ssCert_27427⟩, ⟨27539, 813, 7987, ssCert_27539⟩, ⟨27611, 25500, 1234, ssCert_27611⟩,
  ⟨27691, 16989, 5194, ssCert_27691⟩, ⟨27739, 12428, 21660, ssCert_27739⟩, ⟨27763, 11173, 13994, ssCert_27763⟩, ⟨27779, 5486, 17630, ssCert_27779⟩,
  ⟨27803, 5289, 21866, ssCert_27803⟩, ⟨27827, 7542, 18606, ssCert_27827⟩, ⟨27851, 24009, 26372, ssCert_27851⟩, ⟨27883, 17641, 10480, ssCert_27883⟩,
  ⟨27947, 2028, 24438, ssCert_27947⟩
]

/-- **The scan over `22001 ≤ n < 28001` passes**, checked by the kernel. -/
theorem rowScan8_certRows8_3 : rowScan8 6000 22001 certRows8_3 = true := by
  decide +kernel

end RH.OggTheorem
