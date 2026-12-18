module

public import Papers.arxiv_2209_15331.E6Setup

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
# Basic Dirac Inequality Cases for `e₆` (Section 2.1 of arXiv:2209.15331)

This module proves the explicit dominant representatives `(λ - s₁)⁺` (Cases 1.1–1.8),
`(λ - s₂)⁺` (Cases 2.1–2.7), the exact linear formulas for `‖(λ - sᵢ)⁺ + ρ‖² - ‖λ + ρ‖²`,
and the Case 3 implication that the Dirac inequality for `s₁` implies the Dirac inequality
for `s₂`.
-/

namespace Papers.arxiv_2209_15331.E6

public section

/-- Sum of the first five coordinates `∑_{i=1}^5 λ_i`. -/
@[expose] def sum5 (lam : Vec8) : ℝ :=
  lam 0 + lam 1 + lam 2 + lam 3 + lam 4

/-! ### Cases 1.1 – 1.8 for the First Basic Schmid Module `s₁` -/

@[expose] def Case1_1 (lam : Vec8) : Prop := 1 ≤ lam 0 + lam 1
@[expose] def Case1_2 (lam : Vec8) : Prop := lam 1 = -lam 0 ∧ 1 ≤ lam 2 - lam 1
@[expose] def Case1_3 (lam : Vec8) : Prop :=
  lam 2 = lam 1 ∧ lam 1 = -lam 0 ∧ 0 < lam 1 ∧ 1 ≤ lam 3 - lam 1
@[expose] def Case1_4 (lam : Vec8) : Prop := lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ 1 ≤ lam 3
@[expose] def Case1_5 (lam : Vec8) : Prop :=
  lam 3 = lam 1 ∧ lam 2 = lam 1 ∧ lam 1 = -lam 0 ∧ 0 < lam 1 ∧ 1 ≤ lam 4 - lam 1
@[expose] def Case1_6 (lam : Vec8) : Prop :=
  lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ 1 ≤ lam 4
@[expose] def Case1_7 (lam : Vec8) : Prop :=
  lam 4 = lam 1 ∧ lam 3 = lam 1 ∧ lam 2 = lam 1 ∧ lam 1 = -lam 0 ∧ 0 < lam 1
@[expose] def Case1_8 (lam : Vec8) : Prop :=
  lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0

/-- Exhaustiveness of Cases 1.1 – 1.8 for any `e₆` highest weight. -/
lemma cases_s1 {lam : Vec8} (h : IsHighestWeight lam) :
    Case1_1 lam ∨ Case1_2 lam ∨ Case1_3 lam ∨ Case1_4 lam ∨
    Case1_5 lam ∨ Case1_6 lam ∨ Case1_7 lam ∨ Case1_8 lam := by
  have ⟨h01, h12, h23, h34⟩ := h.dom_coords
  have h01l : -lam 1 ≤ lam 0 := (abs_le.mp h01).1
  have h01r : lam 0 ≤ lam 1 := (abs_le.mp h01).2
  by_cases hsum : lam 0 + lam 1 ≠ 0
  · exact Or.inl (h.sum01_ge_one_of_ne_zero hsum)
  · push Not at hsum
    have h10 : lam 1 = -lam 0 := by linarith
    by_cases h2 : lam 1 < lam 2
    · exact Or.inr (Or.inl ⟨h10,
        h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) h2⟩)
    · have h2eq : lam 2 = lam 1 := le_antisymm (le_of_not_gt h2) h12
      by_cases h3 : lam 1 < lam 3
      · have h31 : 1 ≤ lam 3 - lam 1 :=
          h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩) h3
        by_cases h1pos : 0 < lam 1
        · exact Or.inr (Or.inr (Or.inl ⟨h2eq, h10, h1pos, h31⟩))
        · have h1z : lam 1 = 0 := by linarith
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h1z, by linarith, by linarith⟩)))
      · have h3eq : lam 3 = lam 1 := le_antisymm (le_of_not_gt h3) (by linarith)
        by_cases h4 : lam 1 < lam 4
        · have h41 : 1 ≤ lam 4 - lam 1 :=
            h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨4, by omega⟩) h4
          by_cases h1pos : 0 < lam 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3eq, h2eq, h10, h1pos, h41⟩))))
          · have h1z : lam 1 = 0 := by linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by linarith, h1z, by linarith, by linarith, by linarith⟩)))))
        · have h4eq : lam 4 = lam 1 := le_antisymm (le_of_not_gt h4) (by linarith)
          by_cases h1pos : 0 < lam 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨h4eq, h3eq, h2eq, h10, h1pos⟩))))))
          · have h1z : lam 1 = 0 := by linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by linarith, h1z, by linarith, by linarith, by linarith⟩))))))

private lemma sub_s1_vec {lam : Vec8} (h : IsHighestWeight lam) :
    lam - s1 = ![lam 0 - 1/2, lam 1 - 1/2, lam 2 - 1/2, lam 3 - 1/2, lam 4 - 1/2,
      lam 5 + 1/2, lam 5 + 1/2, -lam 5 - 1/2] := by
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, s1, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
      h.coord67, h.coord8] <;> ring

lemma dom_sub_s1_case1_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_1 lam) :
    D5.dom (lam - s1) = lam - ![1/2, 1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
  have ⟨h01, h12, h23, h34⟩ := h.dom_coords
  have h01r : lam 0 ≤ lam 1 := (abs_le.mp h01).2
  have hsum : 1 ≤ lam 0 + lam 1 := hc
  have hsub : lam - ![1/2, 1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2] = lam - s1 := rfl
  rw [hsub]
  apply dom_eq_self_of_isDominant
  rw [sub_s1_vec h, isDominant_iff]
  simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

lemma dirac_diff_s1_case1_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_1 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 20 := by
  rw [dom_sub_s1_case1_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  ring

lemma dom_sub_s1_case1_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2 lam) :
    D5.dom (lam - s1) = lam - ![-1/2, -1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
  have ⟨h01, h12, h23, h34⟩ := h.dom_coords
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  have horb : InOrbit (lam - s1) (lam - ![-1/2, -1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α2 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have heq : ![-(lam 1 - 1 / 2), -(lam 0 - 1 / 2), lam 2 - 1 / 2, lam 3 - 1 / 2, lam 4 - 1 / 2,
        lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![-1/2, -1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1]
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.1]⟩,
    by linarith [hc.2], by linarith, by linarith⟩

lemma dirac_diff_s1_case1_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 18 := by
  rw [dom_sub_s1_case1_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1]

lemma dom_sub_s1_case1_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_3 lam) :
    D5.dom (lam - s1) = lam - ![-1/2, 1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
  have ⟨_, _, _, h34⟩ := h.dom_coords
  have h1half : (1 : ℝ) / 2 ≤ lam 1 := h.ge_half_of_pos (i := ⟨1, by omega⟩) hc.2.2.1
  have horb : InOrbit (lam - s1) (lam - ![-1/2, 1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α2 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have h2 := D5.mem_orbit_trans h1 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have heq : ![-(lam 1 - 1 / 2), lam 2 - 1 / 2, -(lam 0 - 1 / 2), lam 3 - 1 / 2, lam 4 - 1 / 2,
        lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![-1/2, 1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1]
    rwa [heq] at h2
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.2.1], by linarith [hc.2.1]⟩,
    by linarith [hc.1], by linarith [hc.1, hc.2.2.2], by linarith⟩

lemma dirac_diff_s1_case1_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_3 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 16 := by
  rw [dom_sub_s1_case1_3 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1]

lemma dom_sub_s1_case1_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_4 lam) :
    D5.dom (lam - s1) = lam - ![1/2, -1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
  have ⟨_, _, _, h34⟩ := h.dom_coords
  have horb : InOrbit (lam - s1) (lam - ![1/2, -1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_neg12 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have heq : ![lam 0 - 1 / 2, -(lam 1 - 1 / 2), -(lam 2 - 1 / 2), lam 3 - 1 / 2, lam 4 - 1 / 2,
        lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![1/2, -1/2, -1/2, 1/2, 1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1]
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2], by linarith⟩

lemma dirac_diff_s1_case1_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_4 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 14 := by
  rw [dom_sub_s1_case1_4 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1]

lemma dom_sub_s1_case1_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_5 lam) :
    D5.dom (lam - s1) = lam - ![-1/2, 1/2, 1/2, -1/2, 1/2, -1/2, -1/2, 1/2] := by
  have h1half : (1 : ℝ) / 2 ≤ lam 1 := h.ge_half_of_pos (i := ⟨1, by omega⟩) hc.2.2.2.1
  have horb : InOrbit (lam - s1) (lam - ![-1/2, 1/2, 1/2, -1/2, 1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α2 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have h2 := D5.mem_orbit_trans h1 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have h3 := D5.mem_orbit_trans h2 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have heq : ![-(lam 1 - 1 / 2), lam 2 - 1 / 2, lam 3 - 1 / 2, -(lam 0 - 1 / 2), lam 4 - 1 / 2,
        lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![-1/2, 1/2, 1/2, -1/2, 1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1]
    rwa [heq] at h3
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.1]⟩,
    by linarith [hc.2.1], by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.2.2.2]⟩

lemma dirac_diff_s1_case1_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_5 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 14 := by
  rw [dom_sub_s1_case1_5 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1]

lemma dom_sub_s1_case1_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam) :
    D5.dom (lam - s1) = lam - ![-1/2, -1/2, -1/2, -1/2, 1/2, -1/2, -1/2, 1/2] := by
  have horb : InOrbit (lam - s1) (lam - ![-1/2, -1/2, -1/2, -1/2, 1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_neg0123 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have heq : ![-(lam 0 - 1 / 2), -(lam 1 - 1 / 2), -(lam 2 - 1 / 2), -(lam 3 - 1 / 2),
        lam 4 - 1 / 2, lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![-1/2, -1/2, -1/2, -1/2, 1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2]⟩

lemma dirac_diff_s1_case1_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_6 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 8 := by
  rw [dom_sub_s1_case1_6 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s1_case1_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_7 lam) :
    D5.dom (lam - s1) = lam - ![-1/2, 1/2, 1/2, 1/2, -1/2, -1/2, -1/2, 1/2] := by
  have h1half : (1 : ℝ) / 2 ≤ lam 1 := h.ge_half_of_pos (i := ⟨1, by omega⟩) hc.2.2.2.2
  have horb : InOrbit (lam - s1) (lam - ![-1/2, 1/2, 1/2, 1/2, -1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α2 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have h2 := D5.mem_orbit_trans h1 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have h3 := D5.mem_orbit_trans h2 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have h4 := D5.mem_orbit_trans h3 (inOrbit_swap34 _ _ _ _ _ _ _ _)
    have heq : ![-(lam 1 - 1 / 2), lam 2 - 1 / 2, lam 3 - 1 / 2, lam 4 - 1 / 2, -(lam 0 - 1 / 2),
        lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![-1/2, 1/2, 1/2, 1/2, -1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    rwa [heq] at h4
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1, hc.2.2.1], by linarith [hc.1, hc.2.1]⟩

lemma dirac_diff_s1_case1_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_7 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 - sum5 lam - 12 := by
  rw [dom_sub_s1_case1_7 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, sum5, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s1_case1_8 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam) :
    D5.dom (lam - s1) = lam - ![1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2] := by
  have horb : InOrbit (lam - s1) (lam - ![1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_neg1234 (lam 0 - 1/2) (lam 1 - 1/2) (lam 2 - 1/2) (lam 3 - 1/2)
      (lam 4 - 1/2) (lam 5 + 1/2) (lam 5 + 1/2) (-lam 5 - 1/2)
    have heq : ![lam 0 - 1 / 2, -(lam 1 - 1 / 2), -(lam 2 - 1 / 2), -(lam 3 - 1 / 2),
        -(lam 4 - 1 / 2), lam 5 + 1 / 2, lam 5 + 1 / 2, -lam 5 - 1 / 2] =
        lam - ![1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  refine ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2]⟩

lemma dirac_diff_s1_case1_8 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_8 lam) :
    normSq8 (D5.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 3 * lam 5 := by
  rw [dom_sub_s1_case1_8 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]

/-! ### Cases 2.1 – 2.7 for the Second Basic Schmid Module `s₂` -/

@[expose] def Case2_1 (lam : Vec8) : Prop := lam 4 ≠ lam 3
@[expose] def Case2_2 (lam : Vec8) : Prop := lam 4 = lam 3 ∧ lam 2 < lam 3
@[expose] def Case2_3 (lam : Vec8) : Prop := lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 1 < lam 2
@[expose] def Case2_4 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ |lam 0| < lam 1
@[expose] def Case2_5 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ lam 1 = lam 0 ∧ 0 < lam 0
@[expose] def Case2_6 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ lam 1 = -lam 0 ∧ 0 < lam 1
@[expose] def Case2_7 (lam : Vec8) : Prop :=
  lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0

/-- Exhaustiveness of Cases 2.1 – 2.7 for any `e₆` highest weight. -/
lemma cases_s2 {lam : Vec8} (h : IsHighestWeight lam) :
    Case2_1 lam ∨ Case2_2 lam ∨ Case2_3 lam ∨ Case2_4 lam ∨
    Case2_5 lam ∨ Case2_6 lam ∨ Case2_7 lam := by
  have ⟨h01, h12, h23, h34⟩ := h.dom_coords
  by_cases h43 : lam 4 ≠ lam 3
  · exact Or.inl h43
  · push Not at h43
    by_cases h32 : lam 2 < lam 3
    · exact Or.inr (Or.inl ⟨h43, h32⟩)
    · have h32eq : lam 3 = lam 2 := le_antisymm (le_of_not_gt h32) h23
      by_cases h21 : lam 1 < lam 2
      · exact Or.inr (Or.inr (Or.inl ⟨h43, h32eq, h21⟩))
      · have h21eq : lam 2 = lam 1 := le_antisymm (le_of_not_gt h21) h12
        by_cases h10 : |lam 0| < lam 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h43, h32eq, h21eq, h10⟩)))
        · have h10eq : |lam 0| = lam 1 := le_antisymm h01 (le_of_not_gt h10)
          by_cases h1pos : 0 < lam 1
          · rcases eq_or_eq_neg_of_abs_eq h10eq with hpos | hneg
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h43, h32eq, h21eq, hpos.symm, by linarith⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h43, h32eq, h21eq, by linarith, h1pos⟩)))))
          · have h1z : lam 1 = 0 :=
              le_antisymm (le_of_not_gt h1pos) (le_trans (abs_nonneg _) h01)
            have h0z : lam 0 = 0 := abs_eq_zero.mp (by linarith)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h0z, h1z, by linarith, by linarith, by linarith⟩)))))

private lemma sub_s2_vec {lam : Vec8} (h : IsHighestWeight lam) :
    lam - s2 = ![lam 0, lam 1, lam 2, lam 3, lam 4 - 1, lam 5 + 1, lam 5 + 1, -lam 5 - 1] := by
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, s2, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
      h.coord67, h.coord8] <;> ring

lemma dom_sub_s2_case2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_1 lam) :
    D5.dom (lam - s2) = lam - ![0, 0, 0, 0, 1, -1, -1, 1] := by
  have ⟨h01, h12, h23, h34⟩ := h.dom_coords
  have hlt : lam 3 < lam 4 := lt_of_le_of_ne h34 (Ne.symm hc)
  have hdiff : 1 ≤ lam 4 - lam 3 :=
    h.diff_ge_one_of_lt (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) hlt
  have hsub : lam - ![0, 0, 0, 0, 1, -1, -1, 1] = lam - s2 := rfl
  rw [hsub]
  apply dom_eq_self_of_isDominant
  rw [sub_s2_vec h, isDominant_iff]
  simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨h01, h12, h23, by linarith⟩

lemma dirac_diff_s2_case2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_1 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 14) := by
  rw [dom_sub_s2_case2_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  ring

lemma dom_sub_s2_case2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_2 lam) :
    D5.dom (lam - s2) = lam - ![0, 0, 0, 1, 0, -1, -1, 1] := by
  have ⟨h01, h12, _, _⟩ := h.dom_coords
  have hdiff : 1 ≤ lam 3 - lam 2 :=
    h.diff_ge_one_of_lt (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) hc.2
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 0, 1, 0, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have h1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have heq : ![lam 0, lam 1, lam 2, lam 4 - 1, lam 3, lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![0, 0, 0, 1, 0, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1]
    rwa [heq] at h1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨by simpa using h01, by linarith, by linarith, by linarith [hc.1]⟩

lemma dirac_diff_s2_case2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_2 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 13) := by
  rw [dom_sub_s2_case2_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1]

lemma dom_sub_s2_case2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_3 lam) :
    D5.dom (lam - s2) = lam - ![0, 0, 1, 0, 0, -1, -1, 1] := by
  have ⟨h01, _, _, _⟩ := h.dom_coords
  have hdiff : 1 ≤ lam 2 - lam 1 :=
    h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) hc.2.2
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 1, 0, 0, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have h1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have h2 := D5.mem_orbit_trans h1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have heq : ![lam 0, lam 1, lam 4 - 1, lam 2, lam 3, lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![0, 0, 1, 0, 0, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1]
    rwa [heq] at h2
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨by simpa using h01, by linarith, by linarith [hc.2.1], by linarith [hc.1]⟩

lemma dirac_diff_s2_case2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_3 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 12) := by
  rw [dom_sub_s2_case2_3 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1]

lemma dom_sub_s2_case2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_4 lam) :
    D5.dom (lam - s2) = lam - ![0, 1, 0, 0, 0, -1, -1, 1] := by
  have h1 : 1 ≤ lam 1 - lam 0 :=
    h.diff_ge_one_of_lt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (lt_of_le_of_lt (le_abs_self _) hc.2.2.2)
  have h2 : 1 ≤ lam 0 + lam 1 :=
    h.sum01_ge_one_of_ne_zero (by have := (abs_lt.mp hc.2.2.2).1; linarith)
  have horb : InOrbit (lam - s2) (lam - ![0, 1, 0, 0, 0, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have s2 := D5.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := D5.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have heq : ![lam 0, lam 4 - 1, lam 1, lam 2, lam 3, lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![0, 1, 0, 0, 0, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1]
    rwa [heq] at s3
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith [hc.2.2.1],
    by linarith [hc.2.1], by linarith [hc.1]⟩

lemma dirac_diff_s2_case2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_4 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 11) := by
  rw [dom_sub_s2_case2_4 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1]

lemma dom_sub_s2_case2_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5 lam) :
    D5.dom (lam - s2) = lam - ![1, 0, 0, 0, 0, -1, -1, 1] := by
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.2.2.2
  have horb : InOrbit (lam - s2) (lam - ![1, 0, 0, 0, 0, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have s2 := D5.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := D5.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s4 := D5.mem_orbit_trans s3 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have heq : ![lam 4 - 1, lam 0, lam 1, lam 2, lam 3, lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![1, 0, 0, 0, 0, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    rwa [heq] at s4
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1], by linarith [hc.1]⟩

lemma dirac_diff_s2_case2_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 10) := by
  rw [dom_sub_s2_case2_5 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s2_case2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_6 lam) :
    D5.dom (lam - s2) = lam - ![-1, 0, 0, 0, 0, -1, -1, 1] := by
  have h1half : (1 : ℝ) / 2 ≤ lam 1 := h.ge_half_of_pos (i := ⟨1, by omega⟩) hc.2.2.2.2
  have horb : InOrbit (lam - s2) (lam - ![-1, 0, 0, 0, 0, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have s2 := D5.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := D5.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s4 := D5.mem_orbit_trans s3 (inOrbit_reflect_α2 _ _ _ _ _ _ _ _)
    have heq : ![-(lam 4 - 1), -lam 0, lam 1, lam 2, lam 3, lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![-1, 0, 0, 0, 0, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    rwa [heq] at s4
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1], by linarith [hc.1]⟩

lemma dirac_diff_s2_case2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_6 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - lam 4 - 10) := by
  rw [dom_sub_s2_case2_6 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s2_case2_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7 lam) :
    D5.dom (lam - s2) = lam - ![0, 0, 0, 0, -1, -1, -1, 1] := by
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 0, 0, -1, -1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_neg34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 + 1) (lam 5 + 1) (-lam 5 - 1)
    have heq : ![lam 0, lam 1, lam 2, -lam 3, -(lam 4 - 1), lam 5 + 1, lam 5 + 1, -lam 5 - 1] =
        lam - ![0, 0, 0, 0, -1, -1, -1, 1] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord67, h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
    rwa [heq] at s1
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4]
  exact ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2]⟩

lemma dirac_diff_s2_case2_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7 lam) :
    normSq8 (D5.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 2 * (3 * lam 5 - 6) := by
  rw [dom_sub_s2_case2_7 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord67, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]

/-! ### Case 3 Implication: Basic Dirac Inequality Implies `s₂` Dirac Inequality -/

/-- Case 3 for `e₆`: `(λ₁, λ₂, λ₃, λ₄) ≠ (0, 0, 0, 0)`. -/
@[expose] def IsCase3 (lam : Vec8) : Prop :=
  ¬(lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0)

lemma lam4_le_sum5 {lam : Vec8} (h : IsHighestWeight lam) : lam 4 ≤ sum5 lam := by
  have ⟨h01, h12, h23, _⟩ := h.dom_coords
  have h01l : -lam 1 ≤ lam 0 := (abs_le.mp h01).1
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  unfold sum5
  linarith

/-- In Case 3, the strict basic Dirac inequality implies the strict Dirac inequality for `s₂`. -/
lemma strict_s2_of_strict_s1_case3 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (D5.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    normSq8 (D5.dom (lam - s2) + ρ) > normSq8 (lam + ρ) := by
  have hsum : lam 4 ≤ sum5 lam := lam4_le_sum5 h
  rcases cases_s1 h with h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have hd1 := dirac_diff_s1_case1_1 h h11
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_2 h h12
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_3 h h13
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_4 h h14
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_5 h h15
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · exact absurd ⟨h16.1, h16.2.1, h16.2.2.1, h16.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_7 h h17
    have h26 : Case2_6 lam :=
      ⟨by linarith [h17.1, h17.2.1], by linarith [h17.2.1, h17.2.2.1],
       h17.2.2.1, h17.2.2.2.1, h17.2.2.2.2⟩
    have hd2 := dirac_diff_s2_case2_6 h h26
    linarith
  · exact absurd ⟨h18.1, h18.2.1, h18.2.2.1, h18.2.2.2.1⟩ hc3

/-- Non-strict version of the Case 3 implication (`s₁` DI ⇒ `s₂` DI). -/
lemma nonstrict_s2_of_nonstrict_s1_case3 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (D5.dom (lam - s1) + ρ) ≥ normSq8 (lam + ρ)) :
    normSq8 (D5.dom (lam - s2) + ρ) ≥ normSq8 (lam + ρ) := by
  have hsum : lam 4 ≤ sum5 lam := lam4_le_sum5 h
  rcases cases_s1 h with h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have hd1 := dirac_diff_s1_case1_1 h h11
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_2 h h12
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_3 h h13
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_4 h h14
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_5 h h15
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hd2 := dirac_diff_s2_case2_1 h h21; linarith
    · have hd2 := dirac_diff_s2_case2_2 h h22; linarith
    · have hd2 := dirac_diff_s2_case2_3 h h23; linarith
    · have hd2 := dirac_diff_s2_case2_4 h h24; linarith
    · have hd2 := dirac_diff_s2_case2_5 h h25; linarith
    · have hd2 := dirac_diff_s2_case2_6 h h26; linarith
    · exact absurd ⟨h27.1, h27.2.1, h27.2.2.1, h27.2.2.2.1⟩ hc3
  · exact absurd ⟨h16.1, h16.2.1, h16.2.2.1, h16.2.2.2.1⟩ hc3
  · have hd1 := dirac_diff_s1_case1_7 h h17
    have h26 : Case2_6 lam :=
      ⟨by linarith [h17.1, h17.2.1], by linarith [h17.2.1, h17.2.2.1],
       h17.2.2.1, h17.2.2.2.1, h17.2.2.2.2⟩
    have hd2 := dirac_diff_s2_case2_6 h h26
    linarith
  · exact absurd ⟨h18.1, h18.2.1, h18.2.2.1, h18.2.2.2.1⟩ hc3

end

end Papers.arxiv_2209_15331.E6
