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
# Case 2 for `e₆` (Theorem `first four zero e6` of arXiv:2209.15331)

Let `λ = (0, 0, 0, 0, λ₅, λ₆, λ₆, -λ₆)` with `λ₅ ≠ 0` (so `λ₅ ≥ 1` since `λ` is `k`-dominant
integral):
1. If `3λ₆ - λ₅ > 14`, then `‖(λ - s_{a,b})⁺ + ρ‖² > ‖λ + ρ‖²` for all `a, b ∈ ℕ`, `a + b ≠ 0`.
2. If `8 < 3λ₆ - λ₅ < 14`, then `‖(λ - s₂)⁺ + ρ‖² < ‖λ + ρ‖²` and the strict Dirac inequality
   holds for every Schmid module of strictly lower level than `s₂`.
3. If `3λ₆ - λ₅ < 8`, then the basic Dirac inequality fails (`‖(λ - s₁)⁺ + ρ‖² < ‖λ + ρ‖²`).
-/

namespace Papers.arxiv_2209_15331.E6

public section

private lemma sub_schmid_case2_vec {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    (a b : ℕ) :
    lam - schmid a b =
      ![-(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, lam 4 - (a : ℝ) / 2 - b,
        lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b, -lam 5 - (a : ℝ) / 2 - b] := by
  rw [schmid_vec]
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
      h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1] <;> ring

lemma dom_sub_schmid_case2_gt {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    {a b : ℕ} (hgt : (a : ℝ) + b < lam 4) :
    D5.dom (lam - schmid a b) =
      lam - ![-(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, (a : ℝ) / 2 + b,
        -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have horb : InOrbit (lam - schmid a b)
      (lam - ![-(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, (a : ℝ) / 2 + b,
        -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b]) := by
    rw [sub_schmid_case2_vec h hc]
    have h1 := inOrbit_neg0123 (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2)
      (lam 4 - (a : ℝ) / 2 - b) (lam 5 + (a : ℝ) / 2 + b) (lam 5 + (a : ℝ) / 2 + b)
      (-lam 5 - (a : ℝ) / 2 - b)
    have heq : ![ -(-(a : ℝ) / 2), -(-(a : ℝ) / 2), -(-(a : ℝ) / 2), -(-(a : ℝ) / 2),
        lam 4 - (a : ℝ) / 2 - b, lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b,
        -lam 5 - (a : ℝ) / 2 - b] =
        lam - ![-(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, (a : ℝ) / 2 + b,
          -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1] <;> ring
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1]⟩

lemma dom_sub_schmid_case2_mid {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    {a b : ℕ} (hlo : (b : ℝ) ≤ lam 4) (hhi : lam 4 ≤ (a : ℝ) + b) :
    D5.dom (lam - schmid a b) =
      lam - ![-lam 4 + (a : ℝ) / 2 + b, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
        lam 4 - (a : ℝ) / 2, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have horb : InOrbit (lam - schmid a b)
      (lam - ![-lam 4 + (a : ℝ) / 2 + b, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
        lam 4 - (a : ℝ) / 2, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b]) := by
    rw [sub_schmid_case2_vec h hc]
    have s1 := inOrbit_neg0123 (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2)
      (lam 4 - (a : ℝ) / 2 - b) (lam 5 + (a : ℝ) / 2 + b) (lam 5 + (a : ℝ) / 2 + b)
      (-lam 5 - (a : ℝ) / 2 - b)
    have s2 := D5.mem_orbit_trans s1 (inOrbit_swap34 _ _ _ _ _ _ _ _)
    have s3 := D5.mem_orbit_trans s2 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s4 := D5.mem_orbit_trans s3 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s5 := D5.mem_orbit_trans s4 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have heq : ![lam 4 - (a : ℝ) / 2 - b, -(-(a : ℝ) / 2), -(-(a : ℝ) / 2), -(-(a : ℝ) / 2),
        -(-(a : ℝ) / 2), lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b,
        -lam 5 - (a : ℝ) / 2 - b] =
        lam - ![-lam 4 + (a : ℝ) / 2 + b, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
          lam 4 - (a : ℝ) / 2, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1] <;> ring
    rwa [heq] at s5
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1]⟩

lemma dom_sub_schmid_case2_lt {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    {a b : ℕ} (hlt : lam 4 < (b : ℝ)) :
    D5.dom (lam - schmid a b) =
      lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
        2 * lam 4 - (a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have horb : InOrbit (lam - schmid a b)
      (lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
        2 * lam 4 - (a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b]) := by
    rw [sub_schmid_case2_vec h hc]
    have s1 := inOrbit_neg1234 (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2) (-(a : ℝ) / 2)
      (lam 4 - (a : ℝ) / 2 - b) (lam 5 + (a : ℝ) / 2 + b) (lam 5 + (a : ℝ) / 2 + b)
      (-lam 5 - (a : ℝ) / 2 - b)
    have heq : ![-(a : ℝ) / 2, -(-(a : ℝ) / 2), -(-(a : ℝ) / 2), -(-(a : ℝ) / 2),
        -(lam 4 - (a : ℝ) / 2 - b), lam 5 + (a : ℝ) / 2 + b, lam 5 + (a : ℝ) / 2 + b,
        -lam 5 - (a : ℝ) / 2 - b] =
        lam - ![(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2, -(a : ℝ) / 2,
          2 * lam 4 - (a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1] <;> ring
    rwa [heq] at s1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1]⟩

/-- **Theorem (Case 2, Part 1)** (`first four zero e6` (1)):
If `λ = (0, 0, 0, 0, λ₅, λ₆, λ₆, -λ₆)` (`λ₅ ≥ 1`) satisfies `3λ₆ - λ₅ > 14`, then the strict
Dirac inequality holds for every Schmid module `s_{a,b}` with `a + b ≠ 0`. -/
theorem case2_part1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    (hineq : 14 < 3 * lam 5 - lam 4) {a b : ℕ} (hab : a + b ≠ 0) :
    normSq8 (D5.dom (lam - schmid a b) + ρ) > normSq8 (lam + ρ) := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hab_pos : (0 : ℝ) < (a : ℝ) + 2 * (b : ℝ) := by
    have : 0 < a + 2 * b := by omega
    exact_mod_cast this
  have h14 : 14 * ((a : ℝ) + 2 * (b : ℝ)) < (3 * lam 5 - lam 4) * ((a : ℝ) + 2 * (b : ℝ)) := by
    nlinarith
  have ha2 : (0 : ℝ) ≤ (a : ℝ) * (a : ℝ) := mul_self_nonneg _
  have hb_quad : (0 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 1) := by
    rcases b with _ | b'
    · simp
    · have : (0 : ℝ) ≤ (b' : ℝ) := Nat.cast_nonneg b'
      push_cast; nlinarith
  by_cases hgt : (a : ℝ) + b < lam 4
  · rw [dom_sub_schmid_case2_gt h hc hgt, gt_iff_lt, strict_dirac_ineq_iff]
    simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7, Pi.add_apply, h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    nlinarith
  · push Not at hgt
    by_cases hlo : (b : ℝ) ≤ lam 4
    · rw [dom_sub_schmid_case2_mid h hc hlo hgt, gt_iff_lt, strict_dirac_ineq_iff]
      simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
        vec8_7, Pi.add_apply, h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
      nlinarith
    · push Not at hlo
      rw [dom_sub_schmid_case2_lt h hc hlo, gt_iff_lt, strict_dirac_ineq_iff]
      simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
        vec8_7, Pi.add_apply, h.coord67, h.coord8, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
      nlinarith

/-- **Theorem (Case 2, Part 2)** (`first four zero e6` (2)):
If `8 < 3λ₆ - λ₅ < 14`, then the Dirac inequality fails strictly for `s₂`, while the strict
Dirac inequality holds for every Schmid module of strictly lower level than `s₂`. -/
theorem case2_part2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    (hlo : 8 < 3 * lam 5 - lam 4) (hhi : 3 * lam 5 - lam 4 < 14) :
    normSq8 (D5.dom (lam - s2) + ρ) < normSq8 (lam + ρ) ∧
    ∀ a b : ℕ, a + b ≠ 0 → level a b < level 0 1 →
      normSq8 (D5.dom (lam - schmid a b) + ρ) > normSq8 (lam + ρ) := by
  constructor
  · have h21 : Case2_1 lam := ne_of_gt (by linarith [hc.2.2.2.1, hc.2.2.2.2])
    have hd2 := dirac_diff_s2_case2_1 h h21
    linarith
  · intro a b hab hlev
    unfold level at hlev
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    subst ha1; subst hb0
    rw [schmid_1_0]
    have hd1 := dirac_diff_s1_case1_6 h hc
    unfold sum5 at hd1
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

/-- **Theorem (Case 2, Part 3)** (`first four zero e6` (3)):
If `3λ₆ - λ₅ < 8`, then the basic Dirac inequality fails. -/
theorem case2_part3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam)
    (hlt : 3 * lam 5 - lam 4 < 8) :
    normSq8 (D5.dom (lam - s1) + ρ) < normSq8 (lam + ρ) := by
  have hd1 := dirac_diff_s1_case1_6 h hc
  unfold sum5 at hd1
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

private lemma isHighestWeight_case2_witness (c : ℝ) :
    IsHighestWeight ![0, 0, 0, 0, 1, c, c, -c] := by
  have hint : ∀ i : Fin 5, ∃ z : ℤ,
      (![0, 0, 0, 0, 1, c, c, -c] : Vec8) ⟨i.1, by omega⟩ = z := by
    intro i; fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  refine ⟨rfl, rfl, (isDominant_iff _).mpr (by norm_num), ?_, ?_⟩
  · intro i j
    obtain ⟨zi, hi⟩ := hint i
    obtain ⟨zj, hj⟩ := hint j
    exact ⟨zi - zj, by rw [hi, hj]; push_cast; ring⟩
  · intro i
    obtain ⟨zi, hi⟩ := hint i
    exact ⟨2 * zi, by rw [hi]; push_cast; ring⟩

/-- Joint-hypothesis non-vacuity witnesses for `case2_part1`, `case2_part2`, and `case2_part3`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_6 lam ∧ 14 < 3 * lam 5 - lam 4 :=
  ⟨![0, 0, 0, 0, 1, 6, 6, -6], isHighestWeight_case2_witness 6,
    ⟨rfl, rfl, rfl, rfl, le_rfl⟩, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_6 lam ∧
    8 < 3 * lam 5 - lam 4 ∧ 3 * lam 5 - lam 4 < 14 :=
  ⟨![0, 0, 0, 0, 1, 4, 4, -4], isHighestWeight_case2_witness 4,
    ⟨rfl, rfl, rfl, rfl, le_rfl⟩, by norm_num, by norm_num⟩

example : ∃ lam : Vec8, IsHighestWeight lam ∧ Case1_6 lam ∧ 3 * lam 5 - lam 4 < 8 :=
  ⟨![0, 0, 0, 0, 1, 2, 2, -2], isHighestWeight_case2_witness 2,
    ⟨rfl, rfl, rfl, rfl, le_rfl⟩, by norm_num⟩

end

end Papers.arxiv_2209_15331.E6
