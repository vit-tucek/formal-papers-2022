module

public import Papers.arxiv_2209_15331.E7Case1
public import Papers.arxiv_2209_15331.E7Case2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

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
# Case 3 for `e₇` (Lemmas `third Schmid e7`, `bs20`, `second Schmid e7`, `first Schmid e7`,
and Theorem Case 3)

This module proves unconditionally (using our proved Lemma 1.2 `E7.gen_prv`):
- `third_schmid_e7`: Lemma `third Schmid e7` of arXiv:2209.15331.
- `bs20`: Lemma `bs20` of arXiv:2209.15331.
- `second_schmid_e7`: Lemma `second Schmid e7` of arXiv:2209.15331.
- `first_schmid_e7`: Lemma `first Schmid e7` of arXiv:2209.15331.
- `case3_e7`: Theorem (Case 3) of arXiv:2209.15331.
-/

namespace Papers.arxiv_2209_15331.E7

public section

/-- **Lemma (`third Schmid e7`)**:
If `λ` satisfies the strict Dirac inequality for `s₃`, then `λ' = (λ - s₃)⁺` also satisfies the
strict Dirac inequality for `s₃`. -/
theorem third_schmid_e7 {lam : Vec8} (h : IsHighestWeight lam)
    (hs3 : normSq8 (E6k.dom (lam - s3) + ρ) > normSq8 (lam + ρ)) :
    let lam' := E6k.dom (lam - s3)
    normSq8 (E6k.dom (lam' - s3) + ρ) > normSq8 (lam' + ρ) := by
  intro lam'
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 0 0 1
    rwa [schmid_0_0_1] at this
  have hdom : lam' = lam - s3 := dom_sub_s3 h
  have hd := dirac_diff_s3 h
  have hd' := dirac_diff_s3 h'
  have h56 : lam' 5 = lam 5 - 2 ∧ lam' 6 = lam 6 + 1 :=
    ⟨by simp only [hdom, s3, Pi.sub_apply, vec8_5],
     by simp only [hdom, s3, Pi.sub_apply, vec8_6]; ring⟩
  linarith

/-- **Lemma (`bs20`)**:
Let `λ` be an `e₇` highest weight with `λ₁ = λ₂ = λ₃ = λ₄ = λ₅ = 0` such that the strict Dirac
inequality holds for `s₂`. Then the strict Dirac inequality holds for `s_{0,b,0}` for all
`b ≥ 1`. -/
theorem bs20 {lam : Vec8} (h : IsHighestWeight lam)
    (hz : lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0)
    (hs2 : normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ))
    {b : ℕ} (hb : 0 < b) :
    normSq8 (E6k.dom (lam - schmid 0 b 0) + ρ) > normSq8 (lam + ρ) := by
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha1 := h.alpha1_eq
  have hsub : lam - schmid 0 b 0 =
      ![0, 0, 0, 0, -(b : ℝ), lam 5 - b, lam 6 + b, -(lam 6 + b)] := by
    rw [schmid_vec]
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] <;> ring
  have hu_orb : InOrbit (lam - schmid 0 b 0)
      ![0, 0, 0, 0, (b : ℝ), lam 5 - b, lam 6 + b, -(lam 6 + b)] := by
    rw [hsub]
    have s1 := inOrbit_neg34 0 0 0 0 (-(b : ℝ)) (lam 5 - b) (lam 6 + b) (-(lam 6 + b))
    have hfix : ![0, 0, 0, -(0 : ℝ), -(-(b : ℝ)), lam 5 - b, lam 6 + b, -(lam 6 + b)] =
        ![0, 0, 0, 0, (b : ℝ), lam 5 - b, lam 6 + b, -(lam 6 + b)] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> ring
    rwa [hfix] at s1
  by_cases hcase1 : 0 ≤ -lam 5 - 2 * lam 6 - 2 * (b : ℝ)
  · have heq : ![0, 0, 0, 0, (b : ℝ), lam 5 - b, lam 6 + b, -(lam 6 + b)] =
        lam - ![0, 0, 0, 0, -(b : ℝ), (b : ℝ), -(b : ℝ), (b : ℝ)] := by
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord8, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] <;> ring
    have hdom : E6k.dom (lam - schmid 0 b 0) =
        lam - ![0, 0, 0, 0, -(b : ℝ), (b : ℝ), -(b : ℝ), (b : ℝ)] := by
      rw [heq] at hu_orb
      apply dom_eq_of_mem_orbit_of_isDominant hu_orb
      rw [isDominant_iff]
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8]
      exact ⟨abs_le.mpr ⟨by linarith [hz.1, hz.2.1], by linarith [hz.1, hz.2.1]⟩,
        by linarith [hz.2.1, hz.2.2.1], by linarith [hz.2.2.1, hz.2.2.2.1],
        by linarith [hz.2.2.2.1, hz.2.2.2.2],
        by linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]⟩
    have h271 : Case2_7_1 lam :=
      ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, by linarith⟩
    have hd2 := dirac_diff_s2_case2_7_1 h h271
    rw [hdom, gt_iff_lt, strict_dirac_ineq_iff]
    simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7, Pi.add_apply, h.coord8, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    nlinarith
  · push Not at hcase1
    have hdom_a1 : 0 ≤ inner8 lam α1 := h.alpha1_nonneg
    have hu'_orb : InOrbit (lam - schmid 0 b 0)
        (lam - ![0, 0, 0, 0, lam 5 / 2 + lam 6, lam 5 / 2 + lam 6 + 2 * b,
          lam 6 + lam 5 / 2, -(lam 6 + lam 5 / 2)]) := by
      have s2 := E6k.mem_orbit_trans hu_orb (inOrbit_e7_fourstep (b : ℝ) (lam 5 - b) (lam 6 + b))
      convert s2 using 1
      refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
          h.coord8, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] <;> ring
    have hdom : E6k.dom (lam - schmid 0 b 0) =
        lam - ![0, 0, 0, 0, lam 5 / 2 + lam 6, lam 5 / 2 + lam 6 + 2 * b,
          lam 6 + lam 5 / 2, -(lam 6 + lam 5 / 2)] := by
      apply dom_eq_of_mem_orbit_of_isDominant hu'_orb
      rw [isDominant_iff]
      simp only [Pi.sub_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7,
        h.coord8]
      exact ⟨abs_le.mpr ⟨by linarith [hz.1, hz.2.1], by linarith [hz.1, hz.2.1]⟩,
        by linarith [hz.2.1, hz.2.2.1], by linarith [hz.2.2.1, hz.2.2.2.1],
        by linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2],
        by linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]⟩
    rw [hdom, gt_iff_lt, strict_dirac_ineq_iff]
    simp only [normSq8_eq, inner8_eq, ρ, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7, Pi.add_apply, h.coord8, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    by_cases ha1z : inner8 lam α1 = 0
    · have h272 : Case2_7_2 lam := ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, ha1z⟩
      have hd2 := dirac_diff_s2_case2_7_2 h h272
      have h56 : lam 5 + 2 * lam 6 = 0 := by
        linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
      nlinarith
    · have h271 : Case2_7_1 lam :=
        ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, h.alpha1_ge_one_of_ne_zero ha1z⟩
      have hd2 := dirac_diff_s2_case2_7_1 h h271
      nlinarith

/-- **Lemma (`second Schmid e7`)**:
Let `λ` be an `e₇` highest weight with `(λ₁, …, λ₅) ≠ 0` such that the strict Dirac inequality
holds for `s₂`. Then `λ' = (λ - s₂)⁺` also satisfies the strict Dirac inequality for `s₂`, and
if `λ'₁ = … = λ'₅ = 0`, then `λ'` satisfies the strict Dirac inequality for all `s_{0,b,0}`
(`b ≥ 1`). -/
theorem second_schmid_e7 {lam : Vec8} (h : IsHighestWeight lam)
    (hne : ¬(lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0))
    (hs2 : normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ)) :
    let lam' := E6k.dom (lam - s2)
    normSq8 (E6k.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) ∧
    ((lam' 0 = 0 ∧ lam' 1 = 0 ∧ lam' 2 = 0 ∧ lam' 3 = 0 ∧ lam' 4 = 0) →
      ∀ b : ℕ, 0 < b → normSq8 (E6k.dom (lam' - schmid 0 b 0) + ρ) > normSq8 (lam' + ρ)) := by
  intro lam'
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 0 1 0
    rwa [schmid_0_1_0] at this
  have hstep : ∀ (c : ℝ),
      (Case2_1 lam' → c ≤ -24) →
      (Case2_2 lam' → c ≤ -23) →
      (Case2_3 lam' → c ≤ -22) →
      (Case2_4 lam' → c ≤ -21) →
      (Case2_5_1 lam' → c ≤ -20) →
      (Case2_5_2 lam' → c ≤ -19) →
      (Case2_6 lam' → c ≤ -20) →
      (Case2_7_1 lam' → c ≤ -16) →
      (Case2_7_2 lam' → c ≤ -8) →
      lam' 4 + lam' 5 - 2 * lam' 6 < c →
      normSq8 (E6k.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) := by
    intro c hc1 hc2 hc3 hc4 hc51 hc52 hc6 hc71 hc72 hbound
    rcases cases_s2 h' with h'1 | h'2 | h'3 | h'4 | h'51 | h'52 | h'6 | h'71 | h'72
    · have := dirac_diff_s2_case2_1 h' h'1; have := hc1 h'1; linarith
    · have := dirac_diff_s2_case2_2 h' h'2; have := hc2 h'2; linarith
    · have := dirac_diff_s2_case2_3 h' h'3; have := hc3 h'3; linarith
    · have := dirac_diff_s2_case2_4 h' h'4; have := hc4 h'4; linarith
    · have := dirac_diff_s2_case2_5_1 h' h'51; have := hc51 h'51; linarith
    · have := dirac_diff_s2_case2_5_2 h' h'52; have := hc52 h'52; linarith
    · have := dirac_diff_s2_case2_6 h' h'6; have := hc6 h'6; linarith
    · have := dirac_diff_s2_case2_7_1 h' h'71; have := hc71 h'71; linarith
    · have ha1' := h'.alpha1_eq
      have := dirac_diff_s2_case2_7_2 h' h'72
      have := hc72 h'72
      linarith [h'72.1, h'72.2.1, h'72.2.2.1, h'72.2.2.2.1, h'72.2.2.2.2.1, h'72.2.2.2.2.2]
  have hpart1 : normSq8 (E6k.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) := by
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h251 | h252 | h26 | h271 | h272
    · have hdom := dom_sub_s2_case2_1 h h21
      have hd := dirac_diff_s2_case2_1 h h21
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 4 := by
        simp only [lam', hdom, s2, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      exact hstep (-28) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_2 h h22
      have hd := dirac_diff_s2_case2_2 h h22
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      exact hstep (-26) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_3 h h23
      have hd := dirac_diff_s2_case2_3 h h23
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      exact hstep (-25) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_4 h h24
      have hd := dirac_diff_s2_case2_4 h h24
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      exact hstep (-24) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_5_1 h h251
      have hd := dirac_diff_s2_case2_5_1 h h251
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      have h34' : lam' 3 = lam' 4 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4]; linarith [h251.1]
      exact hstep (-23) (fun hc1 => by unfold Case2_1 at hc1; linarith [hc1])
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_5_2 h h252
      have hd := dirac_diff_s2_case2_5_2 h h252
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      have h34' : lam' 3 = lam' 4 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4]; linarith [h252.1]
      have h23' : lam' 2 = lam' 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_2, vec8_3]; linarith [h252.2.1]
      exact hstep (-22) (fun hc1 => by unfold Case2_1 at hc1; linarith [hc1])
        (fun hc2 => by linarith [hc2.2]) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_6 h h26
      have hd := dirac_diff_s2_case2_6 h h26
      have hcalc : lam' 4 + lam' 5 - 2 * lam' 6 = lam 4 + lam 5 - 2 * lam 6 - 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5, vec8_6]; ring
      have h34' : lam' 3 = lam' 4 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4]; linarith [h26.1]
      exact hstep (-23) (fun hc1 => by unfold Case2_1 at hc1; linarith [hc1])
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · exact absurd ⟨h271.1, h271.2.1, h271.2.2.1, h271.2.2.2.1, h271.2.2.2.2.1⟩ hne
    · exact absurd ⟨h272.1, h272.2.1, h272.2.2.1, h272.2.2.2.1, h272.2.2.2.2.1⟩ hne
  exact ⟨hpart1, fun hz' b hb => bs20 h' hz' hpart1 hb⟩

/-- **Lemma (`first Schmid e7`)**:
Let `λ` be an `e₇` highest weight in Case 3 such that the strict basic Dirac inequality holds.
Then `λ' = (λ - s₁)⁺` also satisfies the strict basic Dirac inequality, and if `λ'` is in Case 1
or Case 2, then `λ'` satisfies the strict Dirac inequality for all `s_{a,b,c}` (`a + b + c ≠ 0`). -/
theorem first_schmid_e7 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    let lam' := E6k.dom (lam - s1)
    normSq8 (E6k.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) ∧
    (¬IsCase3 lam' → ∀ a b c : ℕ, a + b + c ≠ 0 →
      normSq8 (E6k.dom (lam' - schmid a b c) + ρ) > normSq8 (lam' + ρ)) := by
  intro lam'
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 1 0 0
    rwa [schmid_1_0_0] at this
  have ha1 := h.alpha1_eq
  have ha1' := h'.alpha1_eq
  have hstep : ∀ (c : ℝ),
      (Case1_1 lam' → c ≥ 8) →
      (Case1_2_1 lam' → c ≥ 15 / 2) →
      (Case1_2_2 lam' → c ≥ 7) →
      (Case1_2_3 lam' → c ≥ 13 / 2) →
      (Case1_2_4 lam' → c ≥ 6) →
      (Case1_2_5 lam' → c ≥ 6) →
      (Case1_2_6 lam' → c ≥ 4) →
      (Case1_2_7 lam' → c ≥ 11 / 2) →
      (Case1_2_8 lam' → c ≥ 0) →
      c < lam' 6 →
      normSq8 (E6k.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) := by
    intro c h1 h21 h22 h23 h24 h25 h26 h27 h28 hbound
    rcases cases_s1 h' with c1 | c21 | c22 | c23 | c24 | c25 | c26 | c27 | c28
    · have := dirac_diff_s1_case1_1 h' c1; have := h1 c1; linarith
    · have := dirac_diff_s1_case1_2_1 h' c21; have := h21 c21; linarith
    · have := dirac_diff_s1_case1_2_2 h' c22; have := h22 c22; linarith
    · have := dirac_diff_s1_case1_2_3 h' c23; have := h23 c23; linarith
    · have := dirac_diff_s1_case1_2_4 h' c24; have := h24 c24; linarith
    · have := dirac_diff_s1_case1_2_5 h' c25; have := h25 c25; linarith
    · have := dirac_diff_s1_case1_2_6 h' c26; have := h26 c26; linarith
    · have := dirac_diff_s1_case1_2_7 h' c27; have := h27 c27; linarith
    · have := dirac_diff_s1_case1_2_8 h' c28; have := h28 c28; linarith
  have hgt6_and_s1 : 6 < lam' 6 ∧ normSq8 (E6k.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) := by
    rcases cases_s1 h with h11 | h121 | h122 | h123 | h124 | h125 | h126 | h127 | h128
    · have hdom := dom_sub_s1_case1_1 h h11
      have hd := dirac_diff_s1_case1_1 h h11
      have h6' : lam' 6 = lam 6 + 1 := by
        simp only [lam', hdom, s1, Pi.sub_apply, vec8_6]; ring
      exact ⟨by linarith, hstep 9 (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)⟩
    · have hdom := dom_sub_s1_case1_2_1 h h121
      have hd := dirac_diff_s1_case1_2_1 h h121
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      exact ⟨by linarith, hstep 8 (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)⟩
    · have hdom := dom_sub_s1_case1_2_2 h h122
      have hd := dirac_diff_s1_case1_2_2 h h122
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      have ha1'_z : inner8 lam' α1 = 0 := by
        rw [ha1']
        simp only [lam', hdom, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]
        linarith [h122.1, h122.2.1]
      exact ⟨by linarith, hstep (15 / 2) (fun c1 => by unfold Case1_1 at c1; linarith [c1])
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)⟩
    · have hdom := dom_sub_s1_case1_2_3 h h123
      have hd := dirac_diff_s1_case1_2_3 h h123
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      have ha1'_z : inner8 lam' α1 = 0 := by
        rw [ha1']
        simp only [lam', hdom, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]
        linarith [h123.1, h123.2.2.1, h123.2.2.2.1]
      have h01' : lam' 0 = lam' 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_0, vec8_1]; linarith [h123.2.2.1]
      exact ⟨by linarith, hstep 7 (fun c1 => by unfold Case1_1 at c1; linarith [c1])
        (fun c21 => by linarith [c21.2]) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)⟩
    · have hdom := dom_sub_s1_case1_2_4 h h124
      have hd := dirac_diff_s1_case1_2_4 h h124
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      have ha1'_z : inner8 lam' α1 = 0 := by
        rw [ha1']
        simp only [lam', hdom, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]
        linarith [h124.1, h124.2.1, h124.2.2.1, h124.2.2.2.1]
      have h01' : lam' 0 = lam' 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_0, vec8_1]; linarith [h124.2.1, h124.2.2.1]
      have h12' : lam' 1 = lam' 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2]; linarith [h124.2.2.1, h124.2.2.2.1]
      exact ⟨by linarith, hstep (13 / 2) (fun c1 => by unfold Case1_1 at c1; linarith [c1])
        (fun c21 => by linarith [c21.2]) (fun c22 => by linarith [c22.2.2])
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)⟩
    · have hdom := dom_sub_s1_case1_2_5 h h125
      have hd := dirac_diff_s1_case1_2_5 h h125
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      have ha1'_z : inner8 lam' α1 = 0 := by
        rw [ha1']
        simp only [lam', hdom, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]
        linarith [h125.1, h125.2.2.1, h125.2.2.2.1, h125.2.2.2.2.1]
      have h01' : lam' 0 = lam' 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_0, vec8_1]; linarith [h125.2.2.1]
      have h12' : lam' 1 = lam' 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2]; linarith [h125.2.2.2.1]
      exact ⟨by linarith, hstep (13 / 2) (fun c1 => by unfold Case1_1 at c1; linarith [c1])
        (fun c21 => by linarith [c21.2]) (fun c22 => by linarith [c22.2.2])
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)⟩
    · exact absurd h126 hc3.2
    · have hdom := dom_sub_s1_case1_2_7 h h127
      have hd := dirac_diff_s1_case1_2_7 h h127
      have h6' : lam' 6 = lam 6 + 1 / 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_6]; ring
      have ha1'_z : inner8 lam' α1 = 0 := by
        rw [ha1']
        simp only [lam', hdom, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]
        linarith [h127.1, h127.2.2.1, h127.2.2.2.1, h127.2.2.2.2.1, h127.2.2.2.2.2]
      have h01' : lam' 0 = lam' 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_0, vec8_1]; linarith [h127.2.2.1]
      have h12' : lam' 1 = lam' 2 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2]; linarith [h127.2.2.2.1]
      have h23' : lam' 2 = lam' 3 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_2, vec8_3]; linarith [h127.2.2.2.2.1]
      exact ⟨by linarith, hstep 6 (fun c1 => by unfold Case1_1 at c1; linarith [c1])
        (fun c21 => by linarith [c21.2]) (fun c22 => by linarith [c22.2.2])
        (fun c23 => by linarith [c23.2.2.2.2]) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)⟩
    · exact absurd h128 hc3.1
  refine ⟨hgt6_and_s1.2, ?_⟩
  intro hnotc3 a b c habc
  have h1or2 : Case1_2_8 lam' ∨ Case1_2_6 lam' := by
    unfold IsCase3 at hnotc3
    tauto
  rcases h1or2 with h128' | h126'
  · exact case1_part1 h' h128' (by linarith [hgt6_and_s1.1]) habc
  · exact case2_part1 h' h126' hgt6_and_s1.1 habc

/-! ### Unconditional PRV Induction Steps and Theorem Case 3 for `e₇` -/

private lemma prv_step_s2 {lam : Vec8} (h : IsHighestWeight lam) (b : ℕ) :
    normSq8 (E6k.dom (E6k.dom (lam - s2) - schmid 0 b 0) + ρ) ≤
      normSq8 (E6k.dom (lam - schmid 0 (b + 1) 0) + ρ) := by
  let lam' := E6k.dom (lam - s2)
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 0 1 0; rwa [schmid_0_1_0] at this
  rcases E6k.dom_mem_orbit (lam - s2) with ⟨w, hw⟩
  dsimp only at hw
  have hsplit : lam - schmid 0 (b + 1) 0 =
      w⁻¹ • lam' - (1 : E6k.toRootPairing.weylGroup) • schmid 0 b 0 := by
    dsimp only [lam']
    rw [← hw, inv_smul_smul, one_smul, show b + 1 = 1 + b by omega,
      schmid_add 0 1 0 0 b 0, schmid_0_1_0]
    abel
  rw [hsplit]
  exact gen_prv h'.dom (isHighestWeight_schmid 0 b 0).dom w⁻¹ 1

private lemma prv_step_s1 {lam : Vec8} (h : IsHighestWeight lam) (a b c : ℕ) :
    normSq8 (E6k.dom (E6k.dom (lam - s1) - schmid a b c) + ρ) ≤
      normSq8 (E6k.dom (lam - schmid (a + 1) b c) + ρ) := by
  let lam' := E6k.dom (lam - s1)
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 1 0 0; rwa [schmid_1_0_0] at this
  rcases E6k.dom_mem_orbit (lam - s1) with ⟨w, hw⟩
  dsimp only at hw
  have hsplit : lam - schmid (a + 1) b c =
      w⁻¹ • lam' - (1 : E6k.toRootPairing.weylGroup) • schmid a b c := by
    dsimp only [lam']
    rw [← hw, inv_smul_smul, one_smul, show a + 1 = 1 + a by omega,
      show b = 0 + b by omega, show c = 0 + c by omega,
      schmid_add 1 0 0 a b c, schmid_1_0_0]
    abel
  rw [hsplit]
  exact gen_prv h'.dom (isHighestWeight_schmid a b c).dom w⁻¹ 1

/-- Equation `(be7)` in the proof of Case 3 for `e₇`:
If the strict Dirac inequality holds for `s₂`, then it holds for `s_{0,b,0}` for all `b ≥ 1`. -/
lemma strict_schmid_0_b_0 :
    ∀ (b : ℕ) (lam : Vec8), IsHighestWeight lam →
      normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ) →
      normSq8 (E6k.dom (lam - schmid 0 (b + 1) 0) + ρ) > normSq8 (lam + ρ) := by
  intro b
  induction b with
  | zero =>
    intro lam _ hs2
    simpa [schmid_0_1_0] using hs2
  | succ b ih =>
    intro lam h hs2
    by_cases hz : lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0
    · exact bs20 h hz hs2 (by omega)
    · let lam' := E6k.dom (lam - s2)
      have h' : IsHighestWeight lam' := by
        have := isHighestWeight_dom_sub_schmid h 0 1 0; rwa [schmid_0_1_0] at this
      have ⟨hstep, _⟩ := second_schmid_e7 h hz hs2
      have hprv := prv_step_s2 h (b + 1)
      have hind := ih lam' h' hstep
      linarith

/-- Equation `(bc7)` in the proof of Case 3 for `e₇`:
If `λ` is in Case 3 and satisfies the strict basic Dirac inequality, then the strict Dirac
inequality holds for `s_{0,b,c}` for all `b + c ≠ 0`. -/
lemma strict_schmid_0_b_c :
    ∀ (c : ℕ) (lam : Vec8), IsHighestWeight lam → IsCase3 lam →
      normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ) →
      ∀ b : ℕ, b + c ≠ 0 →
        normSq8 (E6k.dom (lam - schmid 0 b c) + ρ) > normSq8 (lam + ρ) := by
  intro c
  induction c with
  | zero =>
    intro lam h hc3 hs1 b hbc
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact strict_schmid_0_b_0 b' lam h (strict_s2_of_strict_s1_case3 h hc3 hs1)
  | succ c ih =>
    intro lam h hc3 hs1 b _
    have hs3 := strict_s3_of_strict_s1_case3 h hc3 hs1
    by_cases hbc0 : b + c = 0
    · have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hb0; subst hc0
      simpa [schmid_0_0_1] using hs3
    · let lam' := E6k.dom (lam - s3)
      have hdom3 : lam' = lam - s3 := dom_sub_s3 h
      have h' : IsHighestWeight lam' := by
        have := isHighestWeight_dom_sub_schmid h 0 0 1; rwa [schmid_0_0_1] at this
      have ha1_eq : inner8 lam' α1 = inner8 lam α1 := by
        rw [h'.alpha1_eq, h.alpha1_eq, hdom3]
        simp only [Pi.sub_apply, s3, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6]; ring
      have h0' : lam' 0 = lam 0 := by simp only [hdom3, s3, Pi.sub_apply, vec8_0]; ring
      have h1' : lam' 1 = lam 1 := by simp only [hdom3, s3, Pi.sub_apply, vec8_1]; ring
      have h2' : lam' 2 = lam 2 := by simp only [hdom3, s3, Pi.sub_apply, vec8_2]; ring
      have h3' : lam' 3 = lam 3 := by simp only [hdom3, s3, Pi.sub_apply, vec8_3]; ring
      have h4' : lam' 4 = lam 4 := by simp only [hdom3, s3, Pi.sub_apply, vec8_4]; ring
      have h6' : lam' 6 = lam 6 + 1 := by simp only [hdom3, s3, Pi.sub_apply, vec8_6]; ring
      have hc3' : IsCase3 lam' := by
        constructor
        · intro h128'
          exact hc3.1 ⟨by linarith [h128'.1], by linarith [h128'.2.1], by linarith [h128'.2.2.1],
            by linarith [h128'.2.2.2.1], by linarith [h128'.2.2.2.2.1],
            by linarith [h128'.2.2.2.2.2]⟩
        · intro h126'
          exact hc3.2 ⟨by linarith [h126'.1], by linarith [h126'.2.1], by linarith [h126'.2.2.1],
            by linarith [h126'.2.2.2.1], by linarith [h126'.2.2.2.2.1],
            by linarith [h126'.2.2.2.2.2]⟩
      have hs1' : normSq8 (E6k.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) := by
        rcases cases_s1 h with h11 | h121 | h122 | h123 | h124 | h125 | h126 | h127 | h128
        · have := dirac_diff_s1_case1_1 h h11
          have := dirac_diff_s1_case1_1 h' (by unfold Case1_1 at h11 ⊢; linarith)
          linarith
        · have := dirac_diff_s1_case1_2_1 h h121
          have := dirac_diff_s1_case1_2_1 h' ⟨by linarith [h121.1], by linarith [h121.2]⟩
          linarith
        · have := dirac_diff_s1_case1_2_2 h h122
          have := dirac_diff_s1_case1_2_2 h'
            ⟨by linarith [h122.1], by linarith [h122.2.1], by linarith [h122.2.2]⟩
          linarith
        · have := dirac_diff_s1_case1_2_3 h h123
          have := dirac_diff_s1_case1_2_3 h'
            ⟨by linarith [h123.1], by linarith [h123.2.1], by linarith [h123.2.2.1],
             by linarith [h123.2.2.2.1], by linarith [h123.2.2.2.2]⟩
          linarith
        · have := dirac_diff_s1_case1_2_4 h h124
          have := dirac_diff_s1_case1_2_4 h'
            ⟨by linarith [h124.1], by linarith [h124.2.1], by linarith [h124.2.2.1],
             by linarith [h124.2.2.2.1], by linarith [h124.2.2.2.2]⟩
          linarith
        · have := dirac_diff_s1_case1_2_5 h h125
          have := dirac_diff_s1_case1_2_5 h'
            ⟨by linarith [h125.1], by linarith [h125.2.1], by linarith [h125.2.2.1],
             by linarith [h125.2.2.2.1], by linarith [h125.2.2.2.2.1],
             by linarith [h125.2.2.2.2.2]⟩
          linarith
        · exact absurd h126 hc3.2
        · have := dirac_diff_s1_case1_2_7 h h127
          have := dirac_diff_s1_case1_2_7 h'
            ⟨by linarith [h127.1], by linarith [h127.2.1], by linarith [h127.2.2.1],
             by linarith [h127.2.2.2.1], by linarith [h127.2.2.2.2.1],
             by linarith [h127.2.2.2.2.2]⟩
          linarith
        · exact absurd h128 hc3.1
      have hsplit : lam - schmid 0 b (c + 1) = lam' - schmid 0 b c := by
        rw [hdom3, show b = 0 + b by omega, show c + 1 = 1 + c by omega,
            schmid_add 0 0 1 0 b c, schmid_0_0_1]
        abel
      have hind := ih lam' h' hc3' hs1' b hbc0
      rw [hsplit]
      linarith

/-- **Theorem (Case 3 for `e₇`)** (arXiv:2209.15331, Section 2.2):
Let `λ` be an `e₇` highest weight in Case 3 such that the strict basic Dirac inequality holds.
Then the strict Dirac inequality holds unconditionally for every Schmid module `s_{a,b,c}` with
`(a, b, c) ≠ (0, 0, 0)`. -/
theorem case3_e7 :
    ∀ (a : ℕ) (lam : Vec8), IsHighestWeight lam → IsCase3 lam →
      normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ) →
      ∀ b c : ℕ, a + b + c ≠ 0 →
        normSq8 (E6k.dom (lam - schmid a b c) + ρ) > normSq8 (lam + ρ) := by
  intro a
  induction a with
  | zero =>
    intro lam h hc3 hs1 b c habc
    exact strict_schmid_0_b_c c lam h hc3 hs1 b (by omega)
  | succ a ih =>
    intro lam h hc3 hs1 b c _
    by_cases habc0 : a + b + c = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0; subst hb0; subst hc0
      simpa [schmid_1_0_0] using hs1
    · let lam' := E6k.dom (lam - s1)
      have h' : IsHighestWeight lam' := by
        have := isHighestWeight_dom_sub_schmid h 1 0 0; rwa [schmid_1_0_0] at this
      have ⟨hs1', hfall⟩ := first_schmid_e7 h hc3 hs1
      have hprv := prv_step_s1 h a b c
      by_cases hc3' : IsCase3 lam'
      · have hind := ih lam' h' hc3' hs1' b c habc0
        linarith
      · have hbase := hfall hc3' a b c habc0
        linarith

/-- Joint-hypothesis non-vacuity witness for `case3_e7`, `first_schmid_e7`, `bs20`, and
`third_schmid_e7`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ IsCase3 lam ∧
    normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ) := by
  let lam : Vec8 := ![0, 0, 0, 0, 0, -22, 10, -10]
  have ha1 : inner8 lam α1 = 1 := by
    rw [inner8_α1]; norm_num [lam]
  have hhw : IsHighestWeight lam := by
    refine ⟨rfl, (isDominant_iff _).mpr (by norm_num [lam]), ?_, ?_, ⟨1, by simpa using ha1⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> exact ⟨0, by norm_num [lam]⟩
    · intro i; fin_cases i <;> exact ⟨0, by norm_num [lam]⟩
  have hc3 : IsCase3 lam := ⟨fun h128 => by linarith [h128.1], fun h126 => by linarith [h126.1]⟩
  have hc11 : Case1_1 lam := by unfold Case1_1; linarith
  have hd := dirac_diff_s1_case1_1 hhw hc11
  have hs1 : normSq8 (E6k.dom (lam - s1) + ρ) > normSq8 (lam + ρ) := by
    have h6 : lam 6 = 10 := rfl
    linarith
  exact ⟨lam, hhw, hc3, hs1⟩

/-- Joint-hypothesis non-vacuity witness for `second_schmid_e7`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧
    ¬(lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0) ∧
    normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ) := by
  let lam : Vec8 := ![0, 0, 0, 0, 1, -23, 10, -10]
  have ha1 : inner8 lam α1 = 1 := by
    rw [inner8_α1]; norm_num [lam]
  have hhw : IsHighestWeight lam := by
    have hint : ∀ i : Fin 5, ∃ z : ℤ, lam ⟨i.1, by omega⟩ = z := by
      intro i; fin_cases i
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨1, by simp [lam]⟩
    refine ⟨rfl, (isDominant_iff _).mpr (by norm_num [lam]), ?_, ?_, ⟨1, by simpa using ha1⟩⟩
    · intro i j
      obtain ⟨zi, hi⟩ := hint i
      obtain ⟨zj, hj⟩ := hint j
      exact ⟨zi - zj, by rw [hi, hj]; push_cast; ring⟩
    · intro i
      obtain ⟨zi, hi⟩ := hint i
      exact ⟨2 * zi, by rw [hi]; push_cast; ring⟩
  have hne : ¬(lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧ lam 4 = 0) := by
    intro h0; have h4 := h0.2.2.2.2; norm_num [lam] at h4
  have hc21 : Case2_1 lam := by unfold Case2_1; norm_num [lam]
  have hd := dirac_diff_s2_case2_1 hhw hc21
  have hs2 : normSq8 (E6k.dom (lam - s2) + ρ) > normSq8 (lam + ρ) := by
    have h4 : lam 4 = 1 := rfl
    have h5 : lam 5 = -23 := rfl
    have h6 : lam 6 = 10 := rfl
    linarith
  exact ⟨lam, hhw, hne, hs2⟩

end

end Papers.arxiv_2209_15331.E7
