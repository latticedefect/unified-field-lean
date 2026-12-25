import Vendor.Whole.Dec24.SpectralShtuka.SpectralTau47Part6

/-!
# SpectralTau47: `∏_{k ≤ 47} (1 − X^k)^{24}` up to degree 47, and `τ` at the primes from 23 to 47

The 47 checked blocks of `SpectralTau47Part1`–`6` chained by `fastEta_eq_of_blocks` (`fastEta_47`); with
`tau_eq_fastEta` the tree's `τ(p)` for `p ≤ 47` is read off the last state (`tau_twentythree`, …, `tau_fortyseven`),
the values Sage's `CuspForms(1, 12)` gives.
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy

/-- The state after block `k` of the degree-47 certificate. -/
def etaState47 : ℕ → List ℤ
  | 0 => etaEnd47_0
  | 1 => etaEnd47_1
  | 2 => etaEnd47_2
  | 3 => etaEnd47_3
  | 4 => etaEnd47_4
  | 5 => etaEnd47_5
  | 6 => etaEnd47_6
  | 7 => etaEnd47_7
  | 8 => etaEnd47_8
  | 9 => etaEnd47_9
  | 10 => etaEnd47_10
  | 11 => etaEnd47_11
  | 12 => etaEnd47_12
  | 13 => etaEnd47_13
  | 14 => etaEnd47_14
  | 15 => etaEnd47_15
  | 16 => etaEnd47_16
  | 17 => etaEnd47_17
  | 18 => etaEnd47_18
  | 19 => etaEnd47_19
  | 20 => etaEnd47_20
  | 21 => etaEnd47_21
  | 22 => etaEnd47_22
  | 23 => etaEnd47_23
  | 24 => etaEnd47_24
  | 25 => etaEnd47_25
  | 26 => etaEnd47_26
  | 27 => etaEnd47_27
  | 28 => etaEnd47_28
  | 29 => etaEnd47_29
  | 30 => etaEnd47_30
  | 31 => etaEnd47_31
  | 32 => etaEnd47_32
  | 33 => etaEnd47_33
  | 34 => etaEnd47_34
  | 35 => etaEnd47_35
  | 36 => etaEnd47_36
  | 37 => etaEnd47_37
  | 38 => etaEnd47_38
  | 39 => etaEnd47_39
  | 40 => etaEnd47_40
  | 41 => etaEnd47_41
  | 42 => etaEnd47_42
  | 43 => etaEnd47_43
  | 44 => etaEnd47_44
  | 45 => etaEnd47_45
  | 46 => etaEnd47_46
  | 47 => etaEnd47_47
  | _ => []

/-- Block `k` of the degree-47 certificate. -/
def etaBlock47 : ℕ → List (List ℤ)
  | 1 => etaCert47_1
  | 2 => etaCert47_2
  | 3 => etaCert47_3
  | 4 => etaCert47_4
  | 5 => etaCert47_5
  | 6 => etaCert47_6
  | 7 => etaCert47_7
  | 8 => etaCert47_8
  | 9 => etaCert47_9
  | 10 => etaCert47_10
  | 11 => etaCert47_11
  | 12 => etaCert47_12
  | 13 => etaCert47_13
  | 14 => etaCert47_14
  | 15 => etaCert47_15
  | 16 => etaCert47_16
  | 17 => etaCert47_17
  | 18 => etaCert47_18
  | 19 => etaCert47_19
  | 20 => etaCert47_20
  | 21 => etaCert47_21
  | 22 => etaCert47_22
  | 23 => etaCert47_23
  | 24 => etaCert47_24
  | 25 => etaCert47_25
  | 26 => etaCert47_26
  | 27 => etaCert47_27
  | 28 => etaCert47_28
  | 29 => etaCert47_29
  | 30 => etaCert47_30
  | 31 => etaCert47_31
  | 32 => etaCert47_32
  | 33 => etaCert47_33
  | 34 => etaCert47_34
  | 35 => etaCert47_35
  | 36 => etaCert47_36
  | 37 => etaCert47_37
  | 38 => etaCert47_38
  | 39 => etaCert47_39
  | 40 => etaCert47_40
  | 41 => etaCert47_41
  | 42 => etaCert47_42
  | 43 => etaCert47_43
  | 44 => etaCert47_44
  | 45 => etaCert47_45
  | 46 => etaCert47_46
  | 47 => etaCert47_47
  | _ => []

/-- **`∏_{k ≤ 47} (1 − X^k)^{24}` up to degree 47**, the state after the 47 checked blocks. -/
theorem fastEta_47 : fastEta 47 = etaEnd47_47 := by
  refine fastEta_eq_of_blocks 47 etaState47 etaBlock47 rfl (fun k hk => ?_) (fun k hk => ?_)
  · interval_cases k
    · exact etaBlock47_check_1
    · exact etaBlock47_check_2
    · exact etaBlock47_check_3
    · exact etaBlock47_check_4
    · exact etaBlock47_check_5
    · exact etaBlock47_check_6
    · exact etaBlock47_check_7
    · exact etaBlock47_check_8
    · exact etaBlock47_check_9
    · exact etaBlock47_check_10
    · exact etaBlock47_check_11
    · exact etaBlock47_check_12
    · exact etaBlock47_check_13
    · exact etaBlock47_check_14
    · exact etaBlock47_check_15
    · exact etaBlock47_check_16
    · exact etaBlock47_check_17
    · exact etaBlock47_check_18
    · exact etaBlock47_check_19
    · exact etaBlock47_check_20
    · exact etaBlock47_check_21
    · exact etaBlock47_check_22
    · exact etaBlock47_check_23
    · exact etaBlock47_check_24
    · exact etaBlock47_check_25
    · exact etaBlock47_check_26
    · exact etaBlock47_check_27
    · exact etaBlock47_check_28
    · exact etaBlock47_check_29
    · exact etaBlock47_check_30
    · exact etaBlock47_check_31
    · exact etaBlock47_check_32
    · exact etaBlock47_check_33
    · exact etaBlock47_check_34
    · exact etaBlock47_check_35
    · exact etaBlock47_check_36
    · exact etaBlock47_check_37
    · exact etaBlock47_check_38
    · exact etaBlock47_check_39
    · exact etaBlock47_check_40
    · exact etaBlock47_check_41
    · exact etaBlock47_check_42
    · exact etaBlock47_check_43
    · exact etaBlock47_check_44
    · exact etaBlock47_check_45
    · exact etaBlock47_check_46
    · exact etaBlock47_check_47
  · interval_cases k
    · exact etaBlock47_last_1
    · exact etaBlock47_last_2
    · exact etaBlock47_last_3
    · exact etaBlock47_last_4
    · exact etaBlock47_last_5
    · exact etaBlock47_last_6
    · exact etaBlock47_last_7
    · exact etaBlock47_last_8
    · exact etaBlock47_last_9
    · exact etaBlock47_last_10
    · exact etaBlock47_last_11
    · exact etaBlock47_last_12
    · exact etaBlock47_last_13
    · exact etaBlock47_last_14
    · exact etaBlock47_last_15
    · exact etaBlock47_last_16
    · exact etaBlock47_last_17
    · exact etaBlock47_last_18
    · exact etaBlock47_last_19
    · exact etaBlock47_last_20
    · exact etaBlock47_last_21
    · exact etaBlock47_last_22
    · exact etaBlock47_last_23
    · exact etaBlock47_last_24
    · exact etaBlock47_last_25
    · exact etaBlock47_last_26
    · exact etaBlock47_last_27
    · exact etaBlock47_last_28
    · exact etaBlock47_last_29
    · exact etaBlock47_last_30
    · exact etaBlock47_last_31
    · exact etaBlock47_last_32
    · exact etaBlock47_last_33
    · exact etaBlock47_last_34
    · exact etaBlock47_last_35
    · exact etaBlock47_last_36
    · exact etaBlock47_last_37
    · exact etaBlock47_last_38
    · exact etaBlock47_last_39
    · exact etaBlock47_last_40
    · exact etaBlock47_last_41
    · exact etaBlock47_last_42
    · exact etaBlock47_last_43
    · exact etaBlock47_last_44
    · exact etaBlock47_last_45
    · exact etaBlock47_last_46
    · exact etaBlock47_last_47

theorem tau_twentythree : tau 23 = 18643272 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_twentynine : tau 29 = 128406630 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_thirtyone : tau 31 = -52843168 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_thirtyseven : tau 37 = -182213314 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_fortyone : tau 41 = 308120442 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_fortythree : tau 43 = -17125708 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

theorem tau_fortyseven : tau 47 = 2687348496 := by
  rw [tau_eq_fastEta (N := 47) (by norm_num), fastEta_47]
  decide +kernel

end RH.SpectralShtuka
