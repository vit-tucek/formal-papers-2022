module

public import Papers.arxiv_2209_15331.E7Setup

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
# Basic Dirac Inequality Cases for `e₇` (Section 2.2 of arXiv:2209.15331)

This module proves:
- Exhaustive classification of `(λ - s₁)⁺` (Case 1.1 and Cases 1.2.1–1.2.8)
- Exhaustive classification of `(λ - s₂)⁺` (Cases 2.1–2.4, 2.5.1, 2.5.2, 2.6, 2.7.1, 2.7.2)
- `(λ - s₃)⁺ = λ - s₃` and its Dirac inequality
- Case 3 implications: the Dirac inequality for `s₁` implies those for `s₂` and `s₃`.
-/

namespace Papers.arxiv_2209_15331.E7

public section

/-! ### Cases for the First Basic Schmid Module `s₁` -/

@[expose] def Case1_1 (lam : Vec8) : Prop := 1 ≤ inner8 lam α1
@[expose] def Case1_2_1 (lam : Vec8) : Prop := inner8 lam α1 = 0 ∧ lam 0 < lam 1
@[expose] def Case1_2_2 (lam : Vec8) : Prop := inner8 lam α1 = 0 ∧ lam 0 = lam 1 ∧ lam 1 < lam 2
@[expose] def Case1_2_3 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ 0 < lam 0 ∧ lam 0 = lam 1 ∧ lam 1 = lam 2 ∧ lam 2 < lam 3
@[expose] def Case1_2_4 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ 0 < lam 3
@[expose] def Case1_2_5 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ 0 < lam 0 ∧ lam 0 = lam 1 ∧ lam 1 = lam 2 ∧ lam 2 = lam 3 ∧ lam 3 < lam 4
@[expose] def Case1_2_6 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ 0 < lam 4
@[expose] def Case1_2_7 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ 0 < lam 0 ∧ lam 0 = lam 1 ∧ lam 1 = lam 2 ∧ lam 2 = lam 3 ∧ lam 3 = lam 4
@[expose] def Case1_2_8 (lam : Vec8) : Prop :=
  inner8 lam α1 = 0 ∧ lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0

/-- Exhaustiveness of Cases 1.1 and 1.2.1 – 1.2.8 for any `e₇` highest weight. -/
lemma cases_s1 {lam : Vec8} (h : IsHighestWeight lam) :
    Case1_1 lam ∨ Case1_2_1 lam ∨ Case1_2_2 lam ∨ Case1_2_3 lam ∨ Case1_2_4 lam ∨
    Case1_2_5 lam ∨ Case1_2_6 lam ∨ Case1_2_7 lam ∨ Case1_2_8 lam := by
  have ⟨h01, h12, h23, h34, _⟩ := h.dom_coords
  have h01r : lam 0 ≤ lam 1 := (abs_le.mp h01).2
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  by_cases ha1 : inner8 lam α1 ≠ 0
  · exact Or.inl (h.alpha1_ge_one_of_ne_zero ha1)
  · push Not at ha1
    by_cases h0lt1 : lam 0 < lam 1
    · exact Or.inr (Or.inl ⟨ha1, h0lt1⟩)
    · have h0eq1 : lam 0 = lam 1 := le_antisymm h01r (le_of_not_gt h0lt1)
      by_cases h1lt2 : lam 1 < lam 2
      · exact Or.inr (Or.inr (Or.inl ⟨ha1, h0eq1, h1lt2⟩))
      · have h1eq2 : lam 1 = lam 2 := le_antisymm h12 (le_of_not_gt h1lt2)
        by_cases h2lt3 : lam 2 < lam 3
        · by_cases h0pos : 0 < lam 0
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, h0pos, h0eq1, h1eq2, h2lt3⟩)))
          · have h0z : lam 0 = 0 := by linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨ha1, h0z, by linarith, by linarith, by linarith⟩))))
        · have h2eq3 : lam 2 = lam 3 := le_antisymm h23 (le_of_not_gt h2lt3)
          by_cases h3lt4 : lam 3 < lam 4
          · by_cases h0pos : 0 < lam 0
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha1, h0pos, h0eq1, h1eq2, h2eq3, h3lt4⟩)))))
            · have h0z : lam 0 = 0 := by linarith
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha1, h0z, by linarith, by linarith, by linarith, by linarith⟩))))))
          · have h3eq4 : lam 3 = lam 4 := le_antisymm h34 (le_of_not_gt h3lt4)
            by_cases h0pos : 0 < lam 0
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha1, h0pos, h0eq1, h1eq2, h2eq3, h3eq4⟩)))))))
            · have h0z : lam 0 = 0 := by linarith
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨ha1, h0z, by linarith, by linarith, by linarith, by linarith⟩)))))))

private lemma sub_s1_vec {lam : Vec8} (h : IsHighestWeight lam) :
    lam - s1 = ![lam 0, lam 1, lam 2, lam 3, lam 4, lam 5, lam 6 + 1, -lam 6 - 1] := by
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, s1, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
      h.coord8] <;> ring

lemma dom_sub_s1_case1_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_1 lam) :
    E6k.dom (lam - s1) = lam - s1 := by
  have ⟨h01, h12, h23, h34, _⟩ := h.dom_coords
  have ha1 := h.alpha1_eq
  apply dom_eq_self_of_isDominant
  rw [sub_s1_vec h, isDominant_iff]
  simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  exact ⟨h01, h12, h23, h34, by linarith [show 1 ≤ inner8 lam α1 from hc]⟩

lemma dirac_diff_s1_case1_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_1 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 8) := by
  rw [dom_sub_s1_case1_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, s1, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]; ring

lemma dom_sub_s1_case1_2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_1 lam) :
    E6k.dom (lam - s1) = lam - ![-1/2, 1/2, 1/2, 1/2, 1/2, 1/2, -1/2, 1/2] := by
  have ⟨h01, h12, h23, h34, _⟩ := h.dom_coords
  have h01l : -lam 1 ≤ lam 0 := (abs_le.mp h01).1
  have hdiff : 1 ≤ lam 1 - lam 0 :=
    h.diff_ge_one_of_lt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) hc.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![-1/2, 1/2, 1/2, 1/2, 1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    dsimp only at h1
    convert h1 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith,
    by linarith [hc.1]⟩

lemma dirac_diff_s1_case1_2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_1 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 15 / 2) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1]

lemma dom_sub_s1_case1_2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_2 lam) :
    E6k.dom (lam - s1) = lam - ![1/2, -1/2, 1/2, 1/2, 1/2, 1/2, -1/2, 1/2] := by
  have ⟨h01, _, h23, h34, _⟩ := h.dom_coords
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  have hdiff : 1 ≤ lam 2 - lam 1 :=
    h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) hc.2.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![1/2, -1/2, 1/2, 1/2, 1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    convert h2 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1], by linarith [hc.2.1]⟩,
    by linarith, by linarith, by linarith, by linarith [hc.1, hc.2.1]⟩

lemma dirac_diff_s1_case1_2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_2 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 7) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1]

lemma dom_sub_s1_case1_2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_3 lam) :
    E6k.dom (lam - s1) = lam - ![1/2, 1/2, -1/2, 1/2, 1/2, 1/2, -1/2, 1/2] := by
  have ⟨_, _, _, h34, _⟩ := h.dom_coords
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.1
  have hdiff : 1 ≤ lam 3 - lam 2 :=
    h.diff_ge_one_of_lt (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) hc.2.2.2.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![1/2, 1/2, -1/2, 1/2, 1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have h3 := E6k.mem_orbit_trans h2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    convert h3 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.2.1, hc.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.1]⟩,
    by linarith [hc.2.2.2.1], by linarith, by linarith,
    by linarith [hc.1, hc.2.2.1, hc.2.2.2.1]⟩

lemma dirac_diff_s1_case1_2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_3 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 13 / 2) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_3 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s1_case1_2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_4 lam) :
    E6k.dom (lam - s1) = lam - ![-1/2, -1/2, -1/2, 1/2, 1/2, 1/2, -1/2, 1/2] := by
  have ⟨_, _, _, h34, _⟩ := h.dom_coords
  have h3ge1 : 1 ≤ lam 3 :=
    h.ge_one_of_zero_lt (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) hc.2.2.2.1 hc.2.2.2.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![-1/2, -1/2, -1/2, 1/2, 1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_neg12 _ _ _ _ _ _ _ _)
    convert h2 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1], by linarith,
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]⟩

lemma dirac_diff_s1_case1_2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_4 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 6) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_4 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s1_case1_2_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_5 lam) :
    E6k.dom (lam - s1) = lam - ![1/2, 1/2, 1/2, -1/2, 1/2, 1/2, -1/2, 1/2] := by
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.1
  have hdiff : 1 ≤ lam 4 - lam 3 :=
    h.diff_ge_one_of_lt (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) hc.2.2.2.2.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![1/2, 1/2, 1/2, -1/2, 1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have h3 := E6k.mem_orbit_trans h2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have h4 := E6k.mem_orbit_trans h3 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    convert h4 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.1]⟩,
    by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.2.1], by linarith,
    by linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]⟩

lemma dirac_diff_s1_case1_2_5 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_5 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 6) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_5 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]

lemma dom_sub_s1_case1_2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam) :
    E6k.dom (lam - s1) = lam - ![0, 0, 0, 0, 1, 1, 0, 0] := by
  have h4ge1 : 1 ≤ lam 4 :=
    h.ge_one_of_zero_lt (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) hc.2.2.2.2.1 hc.2.2.2.2.2
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![0, 0, 0, 0, 1, 1, 0, 0]) := by
    have hsub : lam - s1 = ![0, 0, 0, 0, lam 4, lam 5, lam 6 + 1, -(lam 6 + 1)] := by
      rw [sub_s1_vec h]
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
      ring
    rw [hsub]
    have h1 := inOrbit_e7_fourstep (lam 4) (lam 5) (lam 6 + 1)
    convert h1 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1], by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]⟩

lemma dirac_diff_s1_case1_2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_6 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 4) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_6 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]

lemma dom_sub_s1_case1_2_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_7 lam) :
    E6k.dom (lam - s1) = lam - ![1/2, 1/2, 1/2, 1/2, -1/2, 1/2, -1/2, 1/2] := by
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.1
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![1/2, 1/2, 1/2, 1/2, -1/2, 1/2, -1/2, 1/2]) := by
    rw [sub_s1_vec h]
    have h1 := inOrbit_reflect_α1 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (lam 6 + 1) (-lam 6 - 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have h3 := E6k.mem_orbit_trans h2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have h4 := E6k.mem_orbit_trans h3 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have h5 := E6k.mem_orbit_trans h4 (inOrbit_swap34 _ _ _ _ _ _ _ _)
    convert h5 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.1]⟩,
    by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.2.1], by linarith [hc.2.2.2.2.2],
    by linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]⟩

lemma dirac_diff_s1_case1_2_7 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_7 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * (lam 6 - 11 / 2) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_7 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]

lemma dom_sub_s1_case1_2_8 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam) :
    E6k.dom (lam - s1) = lam - ![0, 0, 0, 0, -1, 1, 0, 0] := by
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s1) (lam - ![0, 0, 0, 0, -1, 1, 0, 0]) := by
    have hsub : lam - s1 = ![0, 0, 0, 0, 0, lam 5, lam 6 + 1, -(lam 6 + 1)] := by
      rw [sub_s1_vec h]
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
      ring
    rw [hsub]
    have h1 := inOrbit_e7_fourstep 0 (lam 5) (lam 6 + 1)
    have h2 := E6k.mem_orbit_trans h1 (inOrbit_neg34 _ _ _ _ _ _ _ _)
    convert h2 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.1, hc.2.2.1]⟩,
    by linarith [hc.2.2.1, hc.2.2.2.1], by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2],
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]⟩

lemma dirac_diff_s1_case1_2_8 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case1_2_8 lam) :
    normSq8 (E6k.dom (lam - s1) + ρ) - normSq8 (lam + ρ) = 4 * lam 6 := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s1_case1_2_8 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]

/-! ### Cases for the Second Basic Schmid Module `s₂` -/

@[expose] def Case2_1 (lam : Vec8) : Prop := lam 3 < lam 4
@[expose] def Case2_2 (lam : Vec8) : Prop := lam 4 = lam 3 ∧ lam 2 < lam 3
@[expose] def Case2_3 (lam : Vec8) : Prop := lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 1 < lam 2
@[expose] def Case2_4 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ |lam 0| < lam 1
@[expose] def Case2_5_1 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ lam 1 = lam 0 ∧ 0 < lam 0 ∧ 1 ≤ inner8 lam α1
@[expose] def Case2_5_2 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ lam 1 = lam 0 ∧ 0 < lam 0 ∧ inner8 lam α1 = 0
@[expose] def Case2_6 (lam : Vec8) : Prop :=
  lam 4 = lam 3 ∧ lam 3 = lam 2 ∧ lam 2 = lam 1 ∧ lam 1 = -lam 0 ∧ 0 < lam 1
@[expose] def Case2_7_1 (lam : Vec8) : Prop :=
  lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0 ∧ 1 ≤ inner8 lam α1
@[expose] def Case2_7_2 (lam : Vec8) : Prop :=
  lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0 ∧ inner8 lam α1 = 0

/-- Exhaustiveness of Cases 2.1 – 2.7.2 for any `e₇` highest weight. -/
lemma cases_s2 {lam : Vec8} (h : IsHighestWeight lam) :
    Case2_1 lam ∨ Case2_2 lam ∨ Case2_3 lam ∨ Case2_4 lam ∨
    Case2_5_1 lam ∨ Case2_5_2 lam ∨ Case2_6 lam ∨ Case2_7_1 lam ∨ Case2_7_2 lam := by
  have ⟨h01, h12, h23, h34, _⟩ := h.dom_coords
  by_cases h3lt4 : lam 3 < lam 4
  · exact Or.inl h3lt4
  · have h43 : lam 4 = lam 3 := le_antisymm (le_of_not_gt h3lt4) h34
    by_cases h2lt3 : lam 2 < lam 3
    · exact Or.inr (Or.inl ⟨h43, h2lt3⟩)
    · have h32 : lam 3 = lam 2 := le_antisymm (le_of_not_gt h2lt3) h23
      by_cases h1lt2 : lam 1 < lam 2
      · exact Or.inr (Or.inr (Or.inl ⟨h43, h32, h1lt2⟩))
      · have h21 : lam 2 = lam 1 := le_antisymm (le_of_not_gt h1lt2) h12
        by_cases h0lt1 : |lam 0| < lam 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h43, h32, h21, h0lt1⟩)))
        · have h0eq1 : |lam 0| = lam 1 := le_antisymm h01 (le_of_not_gt h0lt1)
          by_cases h1pos : 0 < lam 1
          · rcases eq_or_eq_neg_of_abs_eq h0eq1 with hpos | hneg
            · by_cases ha1 : inner8 lam α1 ≠ 0
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨h43, h32, h21, hpos.symm, by linarith, h.alpha1_ge_one_of_ne_zero ha1⟩))))
              · push Not at ha1
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨h43, h32, h21, hpos.symm, by linarith, ha1⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h43, h32, h21, by linarith, h1pos⟩))))))
          · have h1z : lam 1 = 0 :=
              le_antisymm (le_of_not_gt h1pos) (le_trans (abs_nonneg _) h01)
            have h0z : lam 0 = 0 := abs_eq_zero.mp (by linarith)
            by_cases ha1 : inner8 lam α1 ≠ 0
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h0z, h1z, by linarith, by linarith, by linarith,
                  h.alpha1_ge_one_of_ne_zero ha1⟩)))))))
            · push Not at ha1
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨h0z, h1z, by linarith, by linarith, by linarith, ha1⟩)))))))

private lemma sub_s2_vec {lam : Vec8} (h : IsHighestWeight lam) :
    lam - s2 = ![lam 0, lam 1, lam 2, lam 3, lam 4 - 1, lam 5 - 1, lam 6 + 1, -lam 6 - 1] := by
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, s2, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
      h.coord8] <;> ring

lemma dom_sub_s2_case2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_1 lam) :
    E6k.dom (lam - s2) = lam - s2 := by
  have ⟨h01, h12, h23, _, hdom1⟩ := h.dom_coords
  have hdiff : 1 ≤ lam 4 - lam 3 :=
    h.diff_ge_one_of_lt (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) hc
  apply dom_eq_self_of_isDominant
  rw [sub_s2_vec h, isDominant_iff]
  simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  exact ⟨h01, h12, h23, by linarith, by linarith [h.coord8]⟩

lemma dirac_diff_s2_case2_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_1 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 24) := by
  rw [dom_sub_s2_case2_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, s2, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]; ring

lemma dom_sub_s2_case2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_2 lam) :
    E6k.dom (lam - s2) = lam - ![0, 0, 0, 1, 0, 1, -1, 1] := by
  have ⟨h01, h12, _, _, hdom1⟩ := h.dom_coords
  have hdiff : 1 ≤ lam 3 - lam 2 :=
    h.diff_ge_one_of_lt (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) hc.2
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 0, 1, 0, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have h1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    convert h1 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨by simpa using h01, by linarith, by linarith, by linarith [hc.1], by linarith [h.coord8]⟩

lemma dirac_diff_s2_case2_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_2 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 23) := by
  rw [dom_sub_s2_case2_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1]

lemma dom_sub_s2_case2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_3 lam) :
    E6k.dom (lam - s2) = lam - ![0, 0, 1, 0, 0, 1, -1, 1] := by
  have ⟨h01, _, _, _, hdom1⟩ := h.dom_coords
  have hdiff : 1 ≤ lam 2 - lam 1 :=
    h.diff_ge_one_of_lt (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) hc.2.2
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 1, 0, 0, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    convert s2 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨by simpa using h01, by linarith, by linarith [hc.2.1], by linarith [hc.1],
    by linarith [h.coord8]⟩

lemma dirac_diff_s2_case2_3 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_3 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 22) := by
  rw [dom_sub_s2_case2_3 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1]

lemma dom_sub_s2_case2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_4 lam) :
    E6k.dom (lam - s2) = lam - ![0, 1, 0, 0, 0, 1, -1, 1] := by
  have ⟨_, _, _, _, hdom1⟩ := h.dom_coords
  have h1 : 1 ≤ lam 1 - lam 0 :=
    h.diff_ge_one_of_lt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (lt_of_le_of_lt (le_abs_self _) hc.2.2.2)
  have h2 : 1 ≤ lam 0 + lam 1 :=
    h.sum01_ge_one_of_ne_zero (by have := (abs_lt.mp hc.2.2.2).1; linarith)
  have horb : InOrbit (lam - s2) (lam - ![0, 1, 0, 0, 0, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := E6k.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    convert s3 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith [hc.2.2.1],
    by linarith [hc.2.1], by linarith [hc.1], by linarith [h.coord8]⟩

lemma dirac_diff_s2_case2_4 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_4 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 21) := by
  rw [dom_sub_s2_case2_4 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1]

lemma dom_sub_s2_case2_5_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5_1 lam) :
    E6k.dom (lam - s2) = lam - ![1, 0, 0, 0, 0, 1, -1, 1] := by
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.2.2.2.1
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s2) (lam - ![1, 0, 0, 0, 0, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := E6k.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s4 := E6k.mem_orbit_trans s3 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    convert s4 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1], by linarith [hc.1],
    by linarith [hc.2.2.2.2.2]⟩

lemma dirac_diff_s2_case2_5_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5_1 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 20) := by
  rw [dom_sub_s2_case2_5_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s2_case2_5_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5_2 lam) :
    E6k.dom (lam - s2) = lam - ![1/2, 1/2, 1/2, 1/2, 1/2, 3/2, -1/2, 1/2] := by
  have h0half : (1 : ℝ) / 2 ≤ lam 0 := h.ge_half_of_pos (i := ⟨0, by omega⟩) hc.2.2.2.2.1
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s2) (lam - ![1/2, 1/2, 1/2, 1/2, 1/2, 3/2, -1/2, 1/2]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := E6k.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s4 := E6k.mem_orbit_trans s3 (inOrbit_swap01 _ _ _ _ _ _ _ _)
    have s5 := E6k.mem_orbit_trans s4 (inOrbit_reflect_α1 _ _ _ _ _ _ _ _)
    convert s5 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1], by linarith [hc.1],
    by linarith [hc.2.2.2.2.2]⟩

lemma dirac_diff_s2_case2_5_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_5_2 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 19) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s2_case2_5_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2]

lemma dom_sub_s2_case2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_6 lam) :
    E6k.dom (lam - s2) = lam - ![-1, 0, 0, 0, 0, 1, -1, 1] := by
  have h1half : (1 : ℝ) / 2 ≤ lam 1 := h.ge_half_of_pos (i := ⟨1, by omega⟩) hc.2.2.2.2
  have ⟨_, _, _, _, hdom1⟩ := h.dom_coords
  have horb : InOrbit (lam - s2) (lam - ![-1, 0, 0, 0, 0, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_swap34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    have s2 := E6k.mem_orbit_trans s1 (inOrbit_swap23 _ _ _ _ _ _ _ _)
    have s3 := E6k.mem_orbit_trans s2 (inOrbit_swap12 _ _ _ _ _ _ _ _)
    have s4 := E6k.mem_orbit_trans s3 (inOrbit_reflect_α2 _ _ _ _ _ _ _ _)
    convert s4 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.1]⟩,
    by linarith [hc.2.2.1], by linarith [hc.2.1], by linarith [hc.1],
    by linarith [h.coord8]⟩

lemma dirac_diff_s2_case2_6 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_6 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 20) := by
  rw [dom_sub_s2_case2_6 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]

lemma dom_sub_s2_case2_7_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7_1 lam) :
    E6k.dom (lam - s2) = lam - ![0, 0, 0, 0, -1, 1, -1, 1] := by
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 0, 0, -1, 1, -1, 1]) := by
    rw [sub_s2_vec h]
    have s1 := inOrbit_neg34 (lam 0) (lam 1) (lam 2) (lam 3) (lam 4 - 1)
      (lam 5 - 1) (lam 6 + 1) (-lam 6 - 1)
    convert s1 using 1
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2.1], by linarith [hc.2.2.2.2.2]⟩

lemma dirac_diff_s2_case2_7_1 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7_1 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) =
      -2 * (lam 4 + lam 5 - 2 * lam 6 + 16) := by
  rw [dom_sub_s2_case2_7_1 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]

lemma dom_sub_s2_case2_7_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7_2 lam) :
    E6k.dom (lam - s2) = lam - ![0, 0, 0, 0, 0, 2, 0, 0] := by
  have ha1 := h.alpha1_eq
  have horb : InOrbit (lam - s2) (lam - ![0, 0, 0, 0, 0, 2, 0, 0]) := by
    have hsub : lam - s2 = ![0, 0, 0, 0, -1, lam 5 - 1, lam 6 + 1, -(lam 6 + 1)] := by
      rw [sub_s2_vec h]
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1] <;> ring
    rw [hsub]
    have s1 := inOrbit_neg34 0 0 0 0 (-1) (lam 5 - 1) (lam 6 + 1) (-(lam 6 + 1))
    have s2 : InOrbit ![0, 0, 0, 0, 1, lam 5 - 1, lam 6 + 1, -(lam 6 + 1)]
        (lam - ![0, 0, 0, 0, 0, 2, 0, 0]) := by
      have h4 := inOrbit_e7_fourstep 1 (lam 5 - 1) (lam 6 + 1)
      convert h4 using 1
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord8] <;> linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    have hfix : ![0, 0, 0, -(0 : ℝ), -(-1), lam 5 - 1, lam 6 + 1, -(lam 6 + 1)] =
        ![0, 0, 0, 0, 1, lam 5 - 1, lam 6 + 1, -(lam 6 + 1)] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> ring
    rw [hfix] at s1
    exact E6k.mem_orbit_trans s1 s2
  apply dom_eq_of_mem_orbit_of_isDominant horb
  rw [isDominant_iff]
  simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  exact ⟨abs_le.mpr ⟨by linarith [hc.1, hc.2.1], by linarith [hc.1, hc.2.1]⟩,
    by linarith [hc.2.1, hc.2.2.1], by linarith [hc.2.2.1, hc.2.2.2.1],
    by linarith [hc.2.2.2.1, hc.2.2.2.2.1],
    by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]⟩

lemma dirac_diff_s2_case2_7_2 {lam : Vec8} (h : IsHighestWeight lam) (hc : Case2_7_2 lam) :
    normSq8 (E6k.dom (lam - s2) + ρ) - normSq8 (lam + ρ) = 8 * (lam 6 - 2) := by
  have ha1 := h.alpha1_eq
  rw [dom_sub_s2_case2_7_2 h hc, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]
  linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]

/-! ### Third Basic Schmid Module `s₃` -/

lemma dom_sub_s3 {lam : Vec8} (h : IsHighestWeight lam) :
    E6k.dom (lam - s3) = lam - s3 := by
  have ⟨h01, h12, h23, h34, hdom1⟩ := h.dom_coords
  apply dom_eq_self_of_isDominant
  rw [isDominant_iff]
  simp only [Pi.sub_apply, s3, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  exact ⟨by simpa using h01, by linarith, by linarith, by linarith, by linarith [h.coord8]⟩

lemma dirac_diff_s3 {lam : Vec8} (h : IsHighestWeight lam) :
    normSq8 (E6k.dom (lam - s3) + ρ) - normSq8 (lam + ρ) = -4 * (lam 5 - lam 6 + 12) := by
  rw [dom_sub_s3 h, dirac_diff_eq]
  simp only [normSq8_eq, inner8_eq, s3, ρ, Pi.add_apply,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, h.coord8]; ring

/-! ### Case 3 Implications (`s₁` DI ⇒ `s₂` DI and `s₃` DI) -/

/-- Case 3 for `e₇`: `λ` is neither in Case 1 (`Case1_2_8`) nor in Case 2 (`Case1_2_6`). -/
@[expose] def IsCase3 (lam : Vec8) : Prop :=
  ¬Case1_2_8 lam ∧ ¬Case1_2_6 lam

lemma lam4_add_lam5_le {lam : Vec8} (h : IsHighestWeight lam) :
    lam 4 + lam 5 ≤ -2 * lam 6 := by
  have ⟨h01, h12, h23, _, _⟩ := h.dom_coords
  have h01r : lam 0 ≤ lam 1 := (abs_le.mp h01).2
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  have ha1 := h.alpha1_eq
  linarith [h.alpha1_nonneg]

lemma lam5_le {lam : Vec8} (h : IsHighestWeight lam) :
    lam 5 ≤ -2 * lam 6 := by
  have ⟨h01, h12, h23, h34, _⟩ := h.dom_coords
  have h1nonneg : 0 ≤ lam 1 := le_trans (abs_nonneg _) h01
  have h45 := lam4_add_lam5_le h
  linarith

/-- In Case 3, strict basic Dirac inequality implies `lam 6 > 11/2`, and even `lam 6 > 6`
unless `Case1_2_7 lam`. -/
lemma lam6_gt_of_strict_s1_case3 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    11 / 2 < lam 6 ∧ (¬Case1_2_7 lam → 6 < lam 6) := by
  rcases cases_s1 h with h11 | h121 | h122 | h123 | h124 | h125 | h126 | h127 | h128
  · have := dirac_diff_s1_case1_1 h h11; exact ⟨by linarith, fun _ => by linarith⟩
  · have := dirac_diff_s1_case1_2_1 h h121; exact ⟨by linarith, fun _ => by linarith⟩
  · have := dirac_diff_s1_case1_2_2 h h122; exact ⟨by linarith, fun _ => by linarith⟩
  · have := dirac_diff_s1_case1_2_3 h h123; exact ⟨by linarith, fun _ => by linarith⟩
  · have := dirac_diff_s1_case1_2_4 h h124; exact ⟨by linarith, fun _ => by linarith⟩
  · have := dirac_diff_s1_case1_2_5 h h125; exact ⟨by linarith, fun _ => by linarith⟩
  · exact absurd h126 hc3.2
  · have := dirac_diff_s1_case1_2_7 h h127; exact ⟨by linarith, fun hn => absurd h127 hn⟩
  · exact absurd h128 hc3.1

/-- In Case 3, the strict basic Dirac inequality implies the strict Dirac inequality for `s₂`. -/
lemma strict_s2_of_strict_s1_case3 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ) := by
  have ⟨hgt11, hgt6⟩ := lam6_gt_of_strict_s1_case3 h hc3 hs1
  have h45 := lam4_add_lam5_le h
  rcases cases_s2 h with h21 | h22 | h23 | h24 | h251 | h252 | h26 | h271 | h272
  · have hnot127 : ¬Case1_2_7 lam := fun c => by
      unfold Case2_1 at h21; linarith [h21, c.2.2.2.2.2]
    have := hgt6 hnot127; have := dirac_diff_s2_case2_1 h h21; linarith
  · have hnot127 : ¬Case1_2_7 lam := fun c => by linarith [h22.2, c.2.2.2.2.1]
    have := hgt6 hnot127; have := dirac_diff_s2_case2_2 h h22; linarith
  · have := dirac_diff_s2_case2_3 h h23; linarith
  · have := dirac_diff_s2_case2_4 h h24; linarith
  · have := dirac_diff_s2_case2_5_1 h h251; linarith
  · have := dirac_diff_s2_case2_5_2 h h252; linarith
  · have := dirac_diff_s2_case2_6 h h26; linarith
  · have := dirac_diff_s2_case2_7_1 h h271; linarith
  · exact absurd ⟨h272.2.2.2.2.2, h272.1, h272.2.1, h272.2.2.1, h272.2.2.2.1, h272.2.2.2.2.1⟩ hc3.1

/-- In Case 3, the strict basic Dirac inequality implies the strict Dirac inequality for `s₃`. -/
lemma strict_s3_of_strict_s1_case3 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    normSq8 (E6k.dom (lam - s3) + ρ) > normSq8 (lam + ρ) := by
  have ⟨hgt11, _⟩ := lam6_gt_of_strict_s1_case3 h hc3 hs1
  have h5 := lam5_le h
  have hd3 := dirac_diff_s3 h
  linarith

end

end Papers.arxiv_2209_15331.E7
