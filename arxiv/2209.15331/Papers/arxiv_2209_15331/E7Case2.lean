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
# Case 2 for `e₇` (Theorem `first four zero e7` of arXiv:2209.15331)

Let `λ = (0, 0, 0, 0, λ₅, λ₆, λ₇, -λ₇)` with `λ₅ > 0` and `-λ₅ - λ₆ - 2λ₇ = 0`
(i.e. `Case1_2_6 lam`):
1. If `λ₇ > 6`, then `‖(λ - s_{a,b,c})⁺ + ρ‖² > ‖λ + ρ‖²` for all `(a, b, c) ≠ (0, 0, 0)`.
2. If `4 < λ₇ < 6`, then `‖(λ - s₂)⁺ + ρ‖² < ‖λ + ρ‖²` and the strict Dirac inequality holds
   for every Schmid module of strictly lower level than `s₂`.
3. If `λ₇ < 4`, then the basic Dirac inequality fails.
-/

namespace Papers.arxiv_2209_15331.E7

public section

private lemma case2_fourstep_orbit {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    (a b c : ℕ) :
    InOrbit (lam - schmid a b c)
      ![0, 0, 0, 0, lam 4 - a - b, lam 5 - a - b - 2 * c,
        lam 6 + b + c, -(lam 6 + b + c)] := by
  have ha1 := h.alpha1_eq
  have hsum : lam 4 + lam 5 + 2 * lam 6 = 0 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  have hsub : lam - schmid a b c =
      ![0, 0, 0, 0, lam 4 - b, lam 5 - b - 2 * c,
        lam 6 + a + b + c, -(lam 6 + a + b + c)] := by
    rw [schmid_vec]
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1] <;> ring
  rw [hsub]
  have s1 := inOrbit_e7_fourstep (lam 4 - b) (lam 5 - b - 2 * c) (lam 6 + a + b + c)
  convert s1 using 1
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> linarith

lemma dom_sub_schmid_case2_gt {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    {a b c : ℕ} (hgt : (a : ℝ) + b < lam 4) :
    E6k.dom (lam - schmid a b c) =
      lam - ![0, 0, 0, 0, (a : ℝ) + b, (a : ℝ) + b + 2 * c, -(b : ℝ) - c, (b : ℝ) + c] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha1 := h.alpha1_eq
  have horb := case2_fourstep_orbit h hc a b c
  have heq : ![0, 0, 0, 0, lam 4 - a - b, lam 5 - a - b - 2 * c,
      lam 6 + b + c, -(lam 6 + b + c)] =
      lam - ![0, 0, 0, 0, (a : ℝ) + b, (a : ℝ) + b + 2 * c, -(b : ℝ) - c, (b : ℝ) + c] := by
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1] <;> ring
  rw [heq] at horb
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1],
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]⟩

lemma dom_sub_schmid_case2_mid {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    {a b c : ℕ} (hlo : (b : ℝ) ≤ lam 4) (hhi : lam 4 ≤ (a : ℝ) + b) :
    E6k.dom (lam - schmid a b c) =
      lam - ![0, 0, 0, 0, 2 * lam 4 - a - b, (a : ℝ) + b + 2 * c, -(b : ℝ) - c, (b : ℝ) + c] := by
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - schmid a b c)
      (lam - ![0, 0, 0, 0, 2 * lam 4 - a - b, (a : ℝ) + b + 2 * c,
        -(b : ℝ) - c, (b : ℝ) + c]) := by
    have s1 := case2_fourstep_orbit h hc a b c
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_neg34 _ _ _ _ _ _ _ _)
    convert s2 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1] <;> ring
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1],
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]⟩

lemma dom_sub_schmid_case2_lt {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    {a b c : ℕ} (hlt : lam 4 < (b : ℝ)) :
    E6k.dom (lam - schmid a b c) =
      lam - ![0, 0, 0, 0, lam 4 - a, -lam 4 + a + 2 * b + 2 * c, -lam 4 - c, lam 4 + c] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha1 := h.alpha1_eq
  have hsum : lam 4 + lam 5 + 2 * lam 6 = 0 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  have horb : InOrbit (lam - schmid a b c)
      (lam - ![0, 0, 0, 0, lam 4 - a, -lam 4 + a + 2 * b + 2 * c, -lam 4 - c, lam 4 + c]) := by
    have s1 := case2_fourstep_orbit h hc a b c
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_neg34 _ _ _ _ _ _ _ _)
    have hfix : ![0, 0, 0, -(0 : ℝ), -(lam 4 - a - b), lam 5 - a - b - 2 * c,
        lam 6 + b + c, -(lam 6 + b + c)] =
        ![0, 0, 0, 0, -lam 4 + a + b, lam 5 - a - b - 2 * c,
          lam 6 + b + c, -(lam 6 + b + c)] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> ring
    rw [hfix] at s2
    have s3 := E6k.mem_orbit_trans s2
      (inOrbit_e7_fourstep (-lam 4 + a + b) (lam 5 - a - b - 2 * c) (lam 6 + b + c))
    convert s3 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1] <;> linarith
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1],
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]⟩

/-- **Theorem (Case 2, Part 1)** (`first four zero e7` (1)):
If `λ` is in Case 2 (`Case1_2_6 lam`) and `λ₇ > 6`, then the strict Dirac inequality holds for
every Schmid module `s_{a,b,c}` with `a + b + c ≠ 0`. -/
theorem case2_part1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    (hlam7 : 6 < lam 6) {a b c : ℕ} (habc : a + b + c ≠ 0) :
    normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  have ha1 := h.alpha1_eq
  have h5 : lam 5 = -lam 4 - 2 * lam 6 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h4pos : 0 < lam 4 := hc.2.2.2.2.2
  have hlev : (0 : ℝ) < (a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ) := by
    have : 0 < a + 2 * b + 3 * c := by omega
    exact_mod_cast this
  have hlam7_mul : 6 * ((a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ)) <
      lam 6 * ((a : ℝ) + 2 * (b : ℝ) + 3 * (c : ℝ)) := by nlinarith
  have hb_quad : (0 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 1) := by
    rcases b with _ | b'
    · simp
    · have : (0 : ℝ) ≤ (b' : ℝ) := Nat.cast_nonneg b'
      push_cast; nlinarith
  have h4c : 0 ≤ lam 4 * (c : ℝ) := mul_nonneg (le_of_lt h4pos) hc_nn
  by_cases hgt : (a : ℝ) + b < lam 4
  · rw [dom_sub_schmid_case2_gt h hc hgt, gt_iff_lt, strict_dirac_ineq_iff]
    simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7, Pi.add_apply, h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
    nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (c : ℝ), mul_nonneg ha hb,
      mul_nonneg ha hc_nn, mul_nonneg hb hc_nn]
  · push Not at hgt
    by_cases hlo : (b : ℝ) ≤ lam 4
    · rw [dom_sub_schmid_case2_mid h hc hlo hgt, gt_iff_lt, strict_dirac_ineq_iff]
      simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
        vec8_7, Pi.add_apply, h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
      nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (c : ℝ), mul_nonneg ha hb,
        mul_nonneg ha hc_nn, mul_nonneg hb hc_nn]
    · push Not at hlo
      rw [dom_sub_schmid_case2_lt h hc hlo, gt_iff_lt, strict_dirac_ineq_iff]
      simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
        vec8_7, Pi.add_apply, h.coord8, h5, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
      nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (c : ℝ), mul_nonneg ha hb,
        mul_nonneg ha hc_nn, mul_nonneg hb hc_nn]

/-- **Theorem (Case 2, Part 2)** (`first four zero e7` (2)):
If `4 < λ₇ < 6`, then the Dirac inequality fails strictly for `s₂`, while the strict Dirac
inequality holds for every Schmid module of strictly lower level than `s₂`. -/
theorem case2_part2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    (hlo : 4 < lam 6) (hhi : lam 6 < 6) :
    normSq8 (E6k.dom (lam - s2) + ρ) < normSq8 (lam + ρ) ∧
    ∀ a b c : ℕ, a + b + c ≠ 0 → level a b c < level 0 1 0 →
      normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  have ha1 := h.alpha1_eq
  have h5 : lam 5 = -lam 4 - 2 * lam 6 := by
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  constructor
  · have h21 : Case2_1 lam := by unfold Case2_1; linarith [hc.2.2.2.2.1, hc.2.2.2.2.2]
    have hd2 := dirac_diff_s2_case2_1 h h21
    linarith
  · intro a b c habc hlev
    unfold level at hlev
    have ha1' : a = 1 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha1'; subst hb0; subst hc0
    rw [schmid_1_0_0]
    have hd1 := dirac_diff_s1_case1_2_6 h hc
    linarith

/-- **Theorem (Case 2, Part 3)** (`first four zero e7` (3)):
If `λ₇ < 4`, then the basic Dirac inequality fails. -/
theorem case2_part3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam)
    (hlt : lam 6 < 4) :
    normSq8 (E6k.dom (lam - s1) + ρ) < normSq8 (lam + ρ) := by
  have hd1 := dirac_diff_s1_case1_2_6 h hc
  linarith

private lemma isHighestWeight_case2_witness (c : ℝ) :
    IsHighestWeight ![0, 0, 0, 0, 1, -1 - 2 * c, c, -c] ∧
    Case1_2_6 ![0, 0, 0, 0, 1, -1 - 2 * c, c, -c] := by
  have ha1 : inner8 ![0, 0, 0, 0, 1, -1 - 2 * c, c, -c] α1 = 0 := by
    rw [inner8_α1]; simp; ring
  have hint : ∀ i : Fin 5, ∃ z : ℤ,
      (![0, 0, 0, 0, 1, -1 - 2 * c, c, -c] : Vec8) ⟨i.1, by omega⟩ = z := by
    intro i; fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  refine ⟨⟨rfl, (isDominant_iff _).mpr ?_, ?_, ?_, ⟨0, by simpa using ha1⟩⟩,
    ⟨ha1, rfl, rfl, rfl, rfl, by norm_num⟩⟩
  · simp; ring_nf; norm_num
  · intro i j
    obtain ⟨zi, hi⟩ := hint i
    obtain ⟨zj, hj⟩ := hint j
    exact ⟨zi - zj, by rw [hi, hj]; push_cast; ring⟩
  · intro i
    obtain ⟨zi, hi⟩ := hint i
    exact ⟨2 * zi, by rw [hi]; push_cast; ring⟩

/-- Joint-hypothesis non-vacuity witnesses for `case2_part1`, `case2_part2`, and `case2_part3`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_6 lam ∧ 6 < lam 6 :=
  let hw := isHighestWeight_case2_witness 7
  ⟨_, hw.1, hw.2, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_6 lam ∧ 4 < lam 6 ∧ lam 6 < 6 :=
  let hw := isHighestWeight_case2_witness 5
  ⟨_, hw.1, hw.2, by norm_num, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_2_6 lam ∧ lam 6 < 4 :=
  let hw := isHighestWeight_case2_witness 3
  ⟨_, hw.1, hw.2, by norm_num⟩

end

end Papers.arxiv_2209_15331.E7
