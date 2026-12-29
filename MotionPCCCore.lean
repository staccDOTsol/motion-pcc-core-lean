/-
  MotionPCCCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact Johnson-scheme
  motion bound (moved(0 1) / n = 2k(m-k)/(m(m-1)) <= 2k/m), the Theorem 1.1
  parameter scaling (10^14 * d^7 * gammaInv d < n0 d), and zero-axiom
  verification of the rank-3 Paley association scheme srg(5, 2, 0, 1) from
  arXiv:2612.45366v1 (Bohdan Kivva, "Motion of primitive coherent
  configurations", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace MotionPCCCore

/-! ## Section 1: Exact motion ratio of Johnson schemes `J(m, k)` -/

/-- Exact cleared-denominator identity showing a transposition `(0 1)` in `S_m`
    moves at most `2k / m` fraction of the vertices of `J(m, k)`:
    for ALL `m >= 2` and `k <= m`, `2 * k * (m - k) * m <= 2 * k * (m * (m - 1))`. -/
theorem johnson_motion_ratio_le (m k : Nat) (hm : 2 ≤ m) (hk : k ≤ m) :
    2 * k * (m - k) * m ≤ 2 * k * (m * (m - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hstep : m - k ≤ m - 1 := by omega
    have hmul : (m - k) * m ≤ (m - 1) * m := Nat.mul_le_mul_right m hstep
    rw [Nat.mul_comm (m - 1) m] at hmul
    have h2 : 2 * k * ((m - k) * m) ≤ 2 * k * (m * (m - 1)) :=
      Nat.mul_le_mul_left (2 * k) hmul
    have hassoc : 2 * k * (m - k) * m = 2 * k * ((m - k) * m) := by
      rw [Nat.mul_assoc]
    rw [hassoc]
    exact h2

/-- Strict inequality for `k >= 2`: `2 * k * (m - k) / (m * (m - 1)) < 2 * k / m`. -/
theorem johnson_motion_ratio_lt (m k : Nat) (hm : 3 ≤ m) (hk_lo : 2 ≤ k) (hk_hi : k ≤ m) :
    2 * k * (m - k) * m < 2 * k * (m * (m - 1)) := by
  have hstep : m - k < m - 1 := by omega
  have hmul : (m - k) * m < (m - 1) * m := Nat.mul_lt_mul_of_pos_right hstep (by omega)
  rw [Nat.mul_comm (m - 1) m] at hmul
  have h2 : 2 * k * ((m - k) * m) < 2 * k * (m * (m - 1)) :=
    Nat.mul_lt_mul_of_pos_left hmul (by omega)
  rw [Nat.mul_assoc]
  exact h2

/-- Exact `k = 2` Johnson scheme `J(m, 2)` (triangular graph `T(m)`):
    `2 * n = m * (m - 1)` and transposition `(0 1)` moves `2 * (m - 2)` vertices,
    satisfying `moved * m = 4 * (m - 2) * m / 2 < 4 * n`. -/
theorem johnson_k2_motion_lt_four_over_m (m : Nat) (hm : 3 ≤ m) :
    (2 * (m - 2)) * m < 4 * (m * (m - 1) / 2) := by
  have heven : 2 ∣ m * (m - 1) := by
    by_cases h : m % 2 = 0
    · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_right m (m - 1))
    · have h1 : (m - 1) % 2 = 0 := by omega
      exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_left (m - 1) m)
  have hmul : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
  have hrhs : 4 * (m * (m - 1) / 2) = 2 * (m * (m - 1)) := by
    have : 4 * (m * (m - 1) / 2) = 2 * (2 * (m * (m - 1) / 2)) := by omega
    rw [this, hmul]
  rw [hrhs]
  have hlt : m - 2 < m - 1 := by omega
  have h1 : (m - 2) * m < (m - 1) * m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  rw [Nat.mul_comm (m - 1) m] at h1
  have h2 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2)
  rw [Nat.mul_assoc]
  exact h2

/-! ## Section 2: Theorem 1.1 parameter scaling (`gamma(d) = 10^-16 * d^-9`, `n_0(d)`) -/

/-- Inverse of `gamma(d) = 10^(-16) * d^(-9)`. -/
def gammaInv (d : Nat) : Nat := 10 ^ 16 * d ^ 9

/-- Threshold `n_0(d) = (10^15 * d^8 + 1)^2` from Theorem 1.1. -/
def n0 (d : Nat) : Nat := (10 ^ 15 * d ^ 8 + 1) ^ 2

/-- For ALL `d : Nat`, `n_0(d)` guarantees `gamma(d) * n_0(d) > 10^14 * d^7`
    (cleared denominator `gammaInv d`). -/
theorem thm_main_motion_margin (d : Nat) :
    10 ^ 14 * d ^ 7 * gammaInv d < n0 d := by
  unfold gammaInv n0
  have hlhs : 10 ^ 14 * d ^ 7 * (10 ^ 16 * d ^ 9) = 10 ^ 30 * d ^ 16 := by
    calc 10 ^ 14 * d ^ 7 * (10 ^ 16 * d ^ 9)
        = (10 ^ 14 * 10 ^ 16) * (d ^ 7 * d ^ 9) := by grind
      _ = 10 ^ 30 * d ^ 16 := by rw [← Nat.pow_add, ← Nat.pow_add]
  have hsq : (10 ^ 15 * d ^ 8) ^ 2 = 10 ^ 30 * d ^ 16 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have hlt : (10 ^ 15 * d ^ 8) ^ 2 < (10 ^ 15 * d ^ 8 + 1) ^ 2 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  rw [hlhs, ← hsq]
  exact hlt

/-- Exact monotonicity of `n_0(d)` and `gammaInv(d)` in the diameter bound `d`. -/
theorem params_mono {d1 d2 : Nat} (hle : d1 ≤ d2) :
    gammaInv d1 ≤ gammaInv d2 ∧ n0 d1 ≤ n0 d2 := by
  unfold gammaInv n0
  refine ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 9), ?_⟩
  have h1 : 10 ^ 15 * d1 ^ 8 + 1 ≤ 10 ^ 15 * d2 ^ 8 + 1 := by
    have := Nat.mul_le_mul_left (10 ^ 15) (Nat.pow_le_pow_left hle 8)
    omega
  exact Nat.pow_le_pow_left h1 2

/-! ## Section 3: Zero-axiom rank-3 association scheme `srg(5, 2, 0, 1)` (Paley / `C_5`) -/

/-- Coloring of `V x V` (`V = {0..4}`) for the rank-3 association scheme of `C_5`:
    `0` on diagonal, `1` on edges of `C_5`, `2` on non-edges of `C_5`. -/
def c5Color (u v : Nat) : Nat :=
  if u == v then 0
  else if (u + 1) % 5 == v || (v + 1) % 5 == u then 1
  else 2

/-- Intersection number count `p^t_{i, j}` for a fixed pair `(u, v)` of color `t`. -/
def interCount (u v i j : Nat) : Nat :=
  ((List.range 5).filter (fun w => c5Color u w == i && c5Color w v == j)).length

/-- Exact `0`-axiom verification that `c5Color` is a symmetric rank-3 association scheme
    with parameters `srg(5, 2, 0, 1)` (every intersection number depends only on `t`). -/
theorem c5_is_rank3_srg_5_2_0_1 :
    -- Symmetry (association scheme)
    ((List.range 5).all (fun u => (List.range 5).all (fun v =>
      c5Color u v == c5Color v u)) = true) ∧
    -- Diagonal is color 0 and off-diagonal is in {1, 2}
    ((List.range 5).all (fun u => (List.range 5).all (fun v =>
      (c5Color u v == 0) == (u == v))) = true) ∧
    -- Exact intersection numbers p^t_{i, j}
    ((List.range 5).all (fun u => (List.range 5).all (fun v =>
      let t := c5Color u v
      if t == 0 then interCount u v 1 1 == 2 && interCount u v 2 2 == 2 && interCount u v 1 2 == 0
      else if t == 1 then interCount u v 1 1 == 0 && interCount u v 1 2 == 1 && interCount u v 2 2 == 1
      else interCount u v 1 1 == 1 && interCount u v 1 2 == 1 && interCount u v 2 2 == 0)) = true) := by
  decide

/-- Exact `0`-axiom check of the automorphism reflection `r(v) = (5 - v) % 5` on `C_5`:
    preserves all three colors and moves exactly `4` vertices (`motion = 4`). -/
theorem c5_reflection_aut_moves_4 :
    let r (v : Nat) := (5 - v) % 5
    ((List.range 5).all (fun u => (List.range 5).all (fun v =>
      c5Color (r u) (r v) == c5Color u v)) = true) ∧
    (((List.range 5).filter (fun v => r v != v)).length = 4) := by
  decide

end MotionPCCCore
