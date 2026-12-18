module

public import Papers.arxiv_2209_15331.E6BasicCases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 Vít Tuček. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vít Tuček
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Pandžić, Ana Prlić, Vladimír Souček,
   Vít Tuček, "Dirac inequality for highest weight Harish-Chandra modules II", arXiv:2209.15331
   (v1), https://arxiv.org/abs/2209.15331, DOI: https://doi.org/10.7153/mia-2023-26-44. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

/-!
# Case 1 for `e₆` (Theorem `first five zero e6` of arXiv:2209.15331)

Let `λ = (0, 0, 0, 0, 0, λ₆, λ₆, -λ₆)`:
1. If `λ₆ > 2`, then `‖(λ - s_{a,b})⁺ + ρ‖² > ‖λ + ρ‖²` for all `a, b ∈ ℕ`, `a + b ≠ 0`.
2. If `0 < λ₆ < 2`, then `‖(λ - s₂)⁺ + ρ‖² < ‖λ + ρ‖²` and the strict Dirac inequality holds
   for every Schmid module of strictly lower level than `s₂`.
3. If `λ₆ < 0`, then the basic Dirac inequality fails (`‖(λ - s₁)⁺ + ρ‖² < ‖λ + ρ‖²`).
-/

namespace Papers.arxiv_2209_15331.E6

public section

/-- Highest weight `(0, 0, 0, 0, 0, λ₆, λ₆, -λ₆)` for Case 1 of `e₆`. -/
lemma isHighestWeight_case1 (lam : Vec8)
    (h0 : lam 0 = 0) (h1 : lam 1 = 0) (h2 : lam 2 = 0) (h3 : lam 3 = 0) (h4 : lam 4 = 0)
    (h67 : lam 6 = lam 5) (h8 : lam 7 = -lam 5) :
    IsHighestWeight lam := by
  refine ⟨h67, h8, (isDominant_iff _).mpr ?_, ?_, ?_⟩
  · simp [h0, h1, h2, h3, h4]
  · intro i j
    fin_cases i <;> fin_cases j <;> exact ⟨0, by simp [h0, h1, h2, h3, h4]⟩
  · intro i
    fin_cases i <;> exact ⟨0, by simp [h0, h1, h2, h3, h4]⟩

/-- Explicit dominant conjugate `(λ - s_{a,b})⁺` in Case 1 of `e₆`. -/
lemma dom_sub_schmid_case1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam) (a b : ℕ) :
    D5.dom (lam - schmid a b) =
      lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2 - b,
        -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hsub : lam - schmid a b =
      ![-(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2 - b,
        lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b, -lam 5 - (a : ℝ) / 2 - b] := by
    rw [schmid_vec]
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] <;> ring
  have horb : InOrbit (lam - schmid a b)
      (lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2 - b,
        -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b]) := by
    rw [hsub]
    have h1 := inOrbit_neg1234 (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2)
      (-(a : ℝ) / 2 - b) (lam 5 + (a : ℝ) / 2 + b) (lam 5 + (a : ℝ) / 2 + b)
      (-lam 5 - (a : ℝ) / 2 - b)
    have heq : ![-(a : ℝ) / 2, -(-(a : ℝ) / 2), -(-(a : ℝ) / 2), -(-(a : ℝ) / 2),
        -(-(a : ℝ) / 2 - b), lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b,
        -lam 5 - (a : ℝ) / 2 - b] =
        lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2 - b,
          -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] <;> ring
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2]⟩

/-- **Theorem (Case 1, Part 1)** (`first five zero e6` (1)):
If `λ = (0, 0, 0, 0, 0, λ₆, λ₆, -λ₆)` with `λ₆ > 2`, then the strict Dirac inequality holds
for all Schmid modules `s_{a,b}` with `a + b ≠ 0`. -/
theorem case1_part1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam)
    (hlam6 : 2 < lam 5) {a b : ℕ} (hab : a + b ≠ 0) :
    normSq8 (D5.dom (lam - schmid a b) + ρ) > normSq8 (lam + ρ) := by
  rw [dom_sub_schmid_case1 h hc a b, gt_iff_lt, strict_dirac_ineq_iff]
  simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
    vec8_7, Pi.add_apply, h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hab_pos : (0 : ℝ) < (a : ℝ) + 2 * (b : ℝ) := by
    have : 0 < a + 2 * b := by omega
    exact_mod_cast this
  have h1 : -6 * ((a : ℝ) + 2 * (b : ℝ)) < 3 * (lam 5 - 4) * ((a : ℝ) + 2 * (b : ℝ)) := by
    nlinarith
  have h2 : (a : ℝ) * (a : ℝ) ≥ 0 := mul_self_nonneg _
  have h3 : (b : ℝ) * ((b : ℝ) - 1) ≥ 0 := by
    rcases b with _ | b'
    · simp
    · have : (0 : ℝ) ≤ (b' : ℝ) := Nat.cast_nonneg b'
      push_cast
      nlinarith
  nlinarith

/-- **Theorem (Case 1, Part 2)** (`first five zero e6` (2)):
If `λ = (0, 0, 0, 0, 0, λ₆, λ₆, -λ₆)` with `0 < λ₆ < 2`, then the Dirac inequality fails
strictly for `s₂`, while the strict Dirac inequality holds for every Schmid module of strictly
lower level than `s₂`. -/
theorem case1_part2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam)
    (hpos : 0 < lam 5) (hlt : lam 5 < 2) :
    normSq8 (D5.dom (lam - s2) + ρ) < normSq8 (lam + ρ) ∧
    ∀ a b : ℕ, a + b ≠ 0 → level a b < level 0 1 →
      normSq8 (D5.dom (lam - schmid a b) + ρ) > normSq8 (lam + ρ) := by
  constructor
  · have h27 : Case2_7 lam := hc
    have hd2 := dirac_diff_s2_case2_7 h h27
    linarith
  · intro a b hab hlev
    unfold level at hlev
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    subst ha1; subst hb0
    rw [schmid_1_0]
    have hd1 := dirac_diff_s1_case1_8 h hc
    linarith

/-- **Theorem (Case 1, Part 3)** (`first five zero e6` (3)):
If `λ = (0, 0, 0, 0, 0, λ₆, λ₆, -λ₆)` with `λ₆ < 0`, then the basic Dirac inequality fails. -/
theorem case1_part3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam)
    (hneg : lam 5 < 0) :
    normSq8 (D5.dom (lam - s1) + ρ) < normSq8 (lam + ρ) := by
  have hd1 := dirac_diff_s1_case1_8 h hc
  linarith

/-- Joint-hypothesis non-vacuity witnesses for `case1_part1`, `case1_part2`, and `case1_part3`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_8 lam ∧ 2 < lam 5 :=
  ⟨![0, 0, 0, 0, 0, 3, 3, -3],
    isHighestWeight_case1 _ rfl rfl rfl rfl rfl rfl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_8 lam ∧ 0 < lam 5 ∧ lam 5 < 2 :=
  ⟨![0, 0, 0, 0, 0, 1, 1, -1],
    isHighestWeight_case1 _ rfl rfl rfl rfl rfl rfl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, by norm_num, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_8 lam ∧ lam 5 < 0 :=
  ⟨![0, 0, 0, 0, 0, -1, -1, 1],
    isHighestWeight_case1 _ rfl rfl rfl rfl rfl rfl (by norm_num),
    ⟨rfl, rfl, rfl, rfl, rfl⟩, by norm_num⟩

end

end Papers.arxiv_2209_15331.E6
