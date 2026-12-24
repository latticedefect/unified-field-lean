import Mathlib
import OAI.PortGCongr
example (k m : ℕ) (h : m ≤ k) : 2 ^ m ≤ 2 ^ k := by gcongr
example (a b : ℕ) (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := by gcongr
example (a b c : ℕ) (h : a ≤ b) (hc : 0 < c) : c ^ a ≤ c ^ b := by gcongr
example (a b : ℕ) (x : ℝ) (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b := by gcongr
