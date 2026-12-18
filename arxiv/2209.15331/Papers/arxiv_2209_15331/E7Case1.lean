module

public import Papers.arxiv_2209_15331.E7BasicCases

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
# Case 1 for `e₇` (Theorem `first five zero e7` of arXiv:2209.15331)

Let `λ = (0, 0, 0, 0, 0, -2λ₇, λ₇, -λ₇)` (i.e. `Case1_2_8 lam`):
1. If `λ₇ > 4`, then `‖(λ - s_{a,b,c})⁺ + ρ‖² > ‖λ + ρ‖²` for all `(a, b, c) ≠ (0, 0, 0)`.
2. If `2 < λ₇ < 4`, then `‖(λ - s₃)⁺ + ρ‖² < ‖λ + ρ‖²` and the strict Dirac inequality holds
   for every Schmid module of strictly lower level than `s₃`.
3. If `0 < λ₇ < 2`, then `‖(λ - s₂)⁺ + ρ‖² < ‖λ + ρ‖²` and the strict Dirac inequality holds
   for every Schmid module of strictly lower level than `s₂`.
4. If `λ₇ < 0`, then the basic Dirac inequality fails.
-/

namespace Papers.arxiv_2209_15331.E7

public section

/-- Explicit dominant conjugate `(λ - s_{a,b,c})⁺` in Case 1 of `e₇`. -/
lemma dom_sub_schmid_case1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam)
    (a b c : ℕ) :
    E6k.dom (lam - schmid a b c) =
      lam - ![0, 0, 0, 0, -(a : ℝ), (a : ℝ) + 2 * b + 2 * c, -(c : ℝ), (c : ℝ)] := by
  have ha1 := h.alpha1_eq
  have h5 : lam 5 = -2 * lam 6 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hsub : lam - schmid a b c =
      ![0, 0, 0, 0, -(b : ℝ), -2 * lam 6 - b - 2 * c,
        lam 6 + a + b + c, -(lam 6 + a + b + c)] := by
    rw [schmid_vec]
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] <;> ring
  have horb : InOrbit (lam - schmid a b c)
      (lam - ![0, 0, 0, 0, -(a : ℝ), (a : ℝ) + 2 * b + 2 * c, -(c : ℝ), (c : ℝ)]) := by
    rw [hsub]
    have s1 := inOrbit_neg34 0 0 0 0 (-(b : ℝ)) (-2 * lam 6 - b - 2 * c)
      (lam 6 + a + b + c) (-(lam 6 + a + b + c))
    have hfix1 : ![0, 0, 0, -(0 : ℝ), -(-(b : ℝ)), -2 * lam 6 - b - 2 * c,
        lam 6 + a + b + c, -(lam 6 + a + b + c)] =
        ![0, 0, 0, 0, (b : ℝ), -2 * lam 6 - b - 2 * c,
          lam 6 + a + b + c, -(lam 6 + a + b + c)] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> ring
    rw [hfix1] at s1
    have s2 := E6k.mem_orbit_trans s1
      (inOrbit_e7_fourstep (b : ℝ) (-2 * lam 6 - b - 2 * c) (lam 6 + a + b + c))
    have s3 := E6k.mem_orbit_trans s2 (inOrbit_neg34 _ _ _ _ _ _ _ _)
    convert s3 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] <;> ring
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2],
    by linarith [h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]⟩

/-- **Theorem (Case 1, Part 1)** (`first five zero e7` (1)):
If `λ = (0, 0, 0, 0, 0, -2λ₇, λ₇, -λ₇)` with `λ₇ > 4`, then the strict Dirac inequality holds
for all Schmid modules `s_{a,b,c}` with `a + b + c ≠ 0`. -/
theorem case1_part1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam)
    (hlam7 : 4 < lam 6) {a b c : ℕ} (habc : a + b + c ≠ 0) :
    normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  have ha1 := h.alpha1_eq
  have h5 : lam 5 = -2 * lam 6 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  rw [dom_sub_schmid_case1 h hc a b c, gt_iff_lt, strict_dirac_ineq_iff]
  simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
    vec8_7, Pi.add_apply, h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hlev : (0 : ℝ) < (a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ) := by
    have : 0 < a + 2 * b + 3 * c := by omega
    exact_mod_cast this
  have hc_quad : (0 : ℝ) ≤ (c : ℝ) * ((c : ℝ) - 1) := by
    rcases c with _ | c'
    · simp
    · have : (0 : ℝ) ≤ (c' : ℝ) := Nat.cast_nonneg c'
      push_cast; nlinarith
  have hlt : -2 * lam 6 * ((a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ)) <
      -8 * ((a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ)) := by nlinarith
  nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (b : ℝ), mul_nonneg ha hb,
    mul_nonneg ha hc_nn, mul_nonneg hb hc_nn]

/-- **Theorem (Case 1, Part 2)** (`first five zero e7` (2)):
If `2 < λ₇ < 4`, then the Dirac inequality fails strictly for `s₃`, while the strict Dirac
inequality holds for every Schmid module of strictly lower level than `s₃`. -/
theorem case1_part2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam)
    (hlo : 2 < lam 6) (hhi : lam 6 < 4) :
    normSq8 (E6k.dom (lam - s3) + ρ) < normSq8 (lam + ρ) ∧
    ∀ a b c : ℕ, a + b + c ≠ 0 → level a b c < level 0 0 1 →
      normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  have ha1 := h.alpha1_eq
  have h5 : lam 5 = -2 * lam 6 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  constructor
  · have hd3 := dirac_diff_s3 h
    linarith
  · intro a b c habc hlev
    unfold level at hlev
    have hc0 : c = 0 := by omega
    subst hc0
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [schmid_1_0_0]
      have hd1 := dirac_diff_s1_case1_2_8 h hc
      linarith
    · rw [schmid_0_1_0]
      have h272 : Case2_7_2 lam := ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hc.1⟩
      have hd2 := dirac_diff_s2_case2_7_2 h h272
      linarith
    · rw [dom_sub_schmid_case1 h hc 2 0 0, gt_iff_lt, strict_dirac_ineq_iff]
      simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
        vec8_7, Pi.add_apply, h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
        hc.2.2.2.2.2]
      norm_num
      linarith

/-- **Theorem (Case 1, Part 3)** (`first five zero e7` (3)):
If `0 < λ₇ < 2`, then the Dirac inequality fails strictly for `s₂`, while the strict Dirac
inequality holds for every Schmid module of strictly lower level than `s₂`. -/
theorem case1_part3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam)
    (hlo : 0 < lam 6) (hhi : lam 6 < 2) :
    normSq8 (E6k.dom (lam - s2) + ρ) < normSq8 (lam + ρ) ∧
    ∀ a b c : ℕ, a + b + c ≠ 0 → level a b c < level 0 1 0 →
      normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  constructor
  · have h272 : Case2_7_2 lam := ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hc.1⟩
    have hd2 := dirac_diff_s2_case2_7_2 h h272
    linarith
  · intro a b c habc hlev
    unfold level at hlev
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha1; subst hb0; subst hc0
    rw [schmid_1_0_0]
    have hd1 := dirac_diff_s1_case1_2_8 h hc
    linarith

/-- **Theorem (Case 1, Part 4)** (`first five zero e7` (4)):
If `λ₇ < 0`, then the basic Dirac inequality fails. -/
theorem case1_part4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam)
    (hneg : lam 6 < 0) :
    normSq8 (E6k.dom (lam - s1) + ρ) < normSq8 (lam + ρ) := by
  have hd1 := dirac_diff_s1_case1_2_8 h hc
  linarith

private lemma isHighestWeight_case1_witness (c : ℝ) :
    IsHighestWeight ![0, 0, 0, 0, 0, -2 * c, c, -c] ∧
    Case1_2_8 ![0, 0, 0, 0, 0, -2 * c, c, -c] := by
  have ha1 : inner8 ![0, 0, 0, 0, 0, -2 * c, c, -c] α1 = 0 := by
    rw [inner8_α1]; simp; ring
  refine ⟨⟨rfl, (isDominant_iff _).mpr ?_, ?_, ?_, ⟨0, by simpa using ha1⟩⟩,
    ⟨ha1, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp; ring_nf; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> exact ⟨0, by norm_num⟩
  · intro i; fin_cases i <;> exact ⟨0, by norm_num⟩

/-- Joint-hypothesis non-vacuity witnesses for `case1_part1` through `case1_part4`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_8 lam ∧ 4 < lam 6 :=
  let hw := isHighestWeight_case1_witness 5
  ⟨_, hw.1, hw.2, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_8 lam ∧ 2 < lam 6 ∧ lam 6 < 4 :=
  let hw := isHighestWeight_case1_witness 3
  ⟨_, hw.1, hw.2, by norm_num, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_8 lam ∧ 0 < lam 6 ∧ lam 6 < 2 :=
  let hw := isHighestWeight_case1_witness 1
  ⟨_, hw.1, hw.2, by norm_num, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_8 lam ∧ lam 6 < 0 :=
  let hw := isHighestWeight_case1_witness (-1)
  ⟨_, hw.1, hw.2, by norm_num⟩

end

end Papers.arxiv_2209_15331.E7
