module

public import Papers.arxiv_2209_15331.E6Case1
public import Papers.arxiv_2209_15331.E6Case2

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
# Case 3 for `e₆` (Lemmas `second Schmid e6`, `first Schmid e6`, and Theorem Case 3)

This module proves unconditionally (using our proved Lemma 1.2 `E6.gen_prv`):
- `second_schmid_e6`: Lemma `second Schmid e6` of arXiv:2209.15331.
- `first_schmid_e6`: Lemma `first Schmid e6` of arXiv:2209.15331.
- `case3_e6`: Theorem (Case 3) of arXiv:2209.15331.
-/

namespace Papers.arxiv_2209_15331.E6

public section

/-- **Lemma (`second Schmid e6`)**:
Let `λ` be an `e₆` highest weight with `(λ₁, …, λ₅) ≠ 0` such that the strict Dirac inequality
holds for `s₂`. Then `λ' = (λ - s₂)⁺` also satisfies the strict Dirac inequality for `s₂`, and
if `λ'₁ = … = λ'₅ = 0`, then `λ'` satisfies the strict Dirac inequality for all `s_{a,b}`
(`a + b ≠ 0`). -/
theorem second_schmid_e6 {lam : Vec8} (h : IsHighestWeight lam) (hne : ¬Case2_7 lam)
    (hs2 : normSq8 (D5.dom (lam - s2) + ρ) > normSq8 (lam + ρ)) :
    let lam' := D5.dom (lam - s2)
    normSq8 (D5.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) ∧
    (Case2_7 lam' → ∀ a b : ℕ, a + b ≠ 0 →
      normSq8 (D5.dom (lam' - schmid a b) + ρ) > normSq8 (lam' + ρ)) := by
  intro lam'
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 0 1; rwa [schmid_0_1] at this
  have hpart1 : normSq8 (D5.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) := by
    have hstep : ∀ (c : ℝ),
        (Case2_1 lam' → c ≥ 14) →
        (Case2_2 lam' → c ≥ 13) →
        (Case2_3 lam' → c ≥ 12) →
        (Case2_4 lam' → c ≥ 11) →
        (Case2_5 lam' → c ≥ 10) →
        (Case2_6 lam' → c ≥ 10) →
        (Case2_7 lam' → c ≥ 6) →
        c < 3 * lam' 5 - lam' 4 →
        normSq8 (D5.dom (lam' - s2) + ρ) > normSq8 (lam' + ρ) := by
      intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hbound
      rcases cases_s2 h' with h'1 | h'2 | h'3 | h'4 | h'5 | h'6 | h'7
      · have := dirac_diff_s2_case2_1 h' h'1; have := hc1 h'1; linarith
      · have := dirac_diff_s2_case2_2 h' h'2; have := hc2 h'2; linarith
      · have := dirac_diff_s2_case2_3 h' h'3; have := hc3 h'3; linarith
      · have := dirac_diff_s2_case2_4 h' h'4; have := hc4 h'4; linarith
      · have := dirac_diff_s2_case2_5 h' h'5; have := hc5 h'5; linarith
      · have := dirac_diff_s2_case2_6 h' h'6; have := hc6 h'6; linarith
      · have := dirac_diff_s2_case2_7 h' h'7; have := hc7 h'7; linarith [h'7.2.2.2.2]
    rcases cases_s2 h with h21 | h22 | h23 | h24 | h25 | h26 | h27
    · have hdom := dom_sub_s2_case2_1 h h21
      have hd := dirac_diff_s2_case2_1 h h21
      have hlam' : lam' 4 = lam 4 - 1 ∧ lam' 5 = lam 5 + 1 :=
        ⟨by simp only [lam', hdom, Pi.sub_apply, vec8_4],
         by simp only [lam', hdom, Pi.sub_apply, vec8_5]; ring⟩
      exact hstep 18 (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_2 h h22
      have hd := dirac_diff_s2_case2_2 h h22
      have hlam' : lam' 4 = lam 4 ∧ lam' 5 = lam 5 + 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5]; constructor <;> ring
      exact hstep 16 (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_3 h h23
      have hd := dirac_diff_s2_case2_3 h h23
      have hlam' : lam' 3 = lam 3 ∧ lam' 4 = lam 4 ∧ lam' 5 = lam 5 + 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4, vec8_5]
        refine ⟨by ring, by ring, by ring⟩
      exact hstep 15 (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_4 h h24
      have hd := dirac_diff_s2_case2_4 h h24
      have hlam' : lam' 4 = lam 4 ∧ lam' 5 = lam 5 + 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_4, vec8_5]; constructor <;> ring
      exact hstep 14 (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_5 h h25
      have hd := dirac_diff_s2_case2_5 h h25
      have hlam' : lam' 3 = lam 3 ∧ lam' 4 = lam 4 ∧ lam' 5 = lam 5 + 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4, vec8_5]
        refine ⟨by ring, by ring, by ring⟩
      exact hstep 13 (fun h'1 => absurd (by linarith [h25.1, hlam'.1, hlam'.2.1]) h'1)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · have hdom := dom_sub_s2_case2_6 h h26
      have hd := dirac_diff_s2_case2_6 h h26
      have hlam' : lam' 3 = lam 3 ∧ lam' 4 = lam 4 ∧ lam' 5 = lam 5 + 1 := by
        simp only [lam', hdom, Pi.sub_apply, vec8_3, vec8_4, vec8_5]
        refine ⟨by ring, by ring, by ring⟩
      exact hstep 13 (fun h'1 => absurd (by linarith [h26.1, hlam'.1, hlam'.2.1]) h'1)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by linarith)
    · exact absurd h27 hne
  refine ⟨hpart1, ?_⟩
  intro h27' a b hab
  have hd2' := dirac_diff_s2_case2_7 h' h27'
  have hlam'6 : 2 < lam' 5 := by linarith
  exact case1_part1 h' h27' hlam'6 hab

/-- **Lemma (`first Schmid e6`)**:
Let `λ` be an `e₆` highest weight in Case 3 (`(λ₁, λ₂, λ₃, λ₄) ≠ 0`) such that the strict basic
Dirac inequality holds. Then `λ' = (λ - s₁)⁺` satisfies the strict basic Dirac inequality, and
if `λ'₁ = λ'₂ = λ'₃ = λ'₄ = 0`, then `λ'` satisfies the strict Dirac inequality for all `s_{a,b}`
(`a + b ≠ 0`). -/
theorem first_schmid_e6 {lam : Vec8} (h : IsHighestWeight lam) (hc3 : IsCase3 lam)
    (hs1 : normSq8 (D5.dom (lam - s1) + ρ) > normSq8 (lam + ρ)) :
    let lam' := D5.dom (lam - s1)
    normSq8 (D5.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) ∧
    (¬IsCase3 lam' → ∀ a b : ℕ, a + b ≠ 0 →
      normSq8 (D5.dom (lam' - schmid a b) + ρ) > normSq8 (lam' + ρ)) := by
  intro lam'
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 1 0
    rwa [schmid_1_0] at this
  have hbound :
      (3 * lam' 5 - sum5 lam' > 24) ∨
      (3 * lam' 5 - sum5 lam' > 20 ∧ ¬Case1_1 lam' ∧ True) ∨
      (3 * lam' 5 - sum5 lam' > 20) ∨
      (3 * lam' 5 - sum5 lam' > 18 ∧ ¬Case1_1 lam') ∨
      (3 * lam' 5 - sum5 lam' > 16 ∧ ¬Case1_1 lam' ∧ ¬Case1_2 lam') ∨
      (3 * lam' 5 - sum5 lam' > 14 ∧ ¬Case1_1 lam' ∧ ¬Case1_2 lam' ∧
        ¬Case1_3 lam' ∧ ¬Case1_4 lam') := by
    rcases cases_s1 h with h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
    · have hdom := dom_sub_s1_case1_1 h h11
      have hd := dirac_diff_s1_case1_1 h h11
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 4 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      exact Or.inl (by linarith)
    · have hdom := dom_sub_s1_case1_2 h h12
      have hd := dirac_diff_s1_case1_2 h h12
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 2 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have hdom := dom_sub_s1_case1_3 h h13
      have hd := dirac_diff_s1_case1_3 h h13
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 2 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      have hnot11 : ¬Case1_1 lam' := by
        simp only [Case1_1, lam', hdom, Pi.sub_apply, vec8_0, vec8_1]
        linarith [h13.2.1]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hnot11⟩)))
    · have hdom := dom_sub_s1_case1_4 h h14
      have hd := dirac_diff_s1_case1_4 h h14
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 2 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      have hnot11 : ¬Case1_1 lam' := by
        simp only [Case1_1, lam', hdom, Pi.sub_apply, vec8_0, vec8_1]
        linarith [h14.1, h14.2.1]
      have hnot12 : ¬Case1_2 lam' := by
        intro hc12
        have h21 := hc12.2
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2] at h21
        linarith [h14.2.1, h14.2.2.1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hnot11, hnot12⟩))))
    · have hdom := dom_sub_s1_case1_5 h h15
      have hd := dirac_diff_s1_case1_5 h h15
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 2 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      have hnot11 : ¬Case1_1 lam' := by
        simp only [Case1_1, lam', hdom, Pi.sub_apply, vec8_0, vec8_1]
        linarith [h15.2.2.1]
      have hnot12 : ¬Case1_2 lam' := by
        intro hc12
        have h21 := hc12.2
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2] at h21
        linarith [h15.2.1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hnot11, hnot12⟩))))
    · exact absurd ⟨h16.1, h16.2.1, h16.2.2.1, h16.2.2.2.1⟩ hc3
    · have hdom := dom_sub_s1_case1_7 h h17
      have hd := dirac_diff_s1_case1_7 h h17
      have hcalc : 3 * lam' 5 - sum5 lam' = 3 * lam 5 - sum5 lam + 2 := by
        simp only [lam', hdom, sum5, Pi.sub_apply,
          vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5]
        ring
      have hnot11 : ¬Case1_1 lam' := by
        simp only [Case1_1, lam', hdom, Pi.sub_apply, vec8_0, vec8_1]
        linarith [h17.2.2.2.1]
      have hnot12 : ¬Case1_2 lam' := by
        intro hc12
        have h21 := hc12.2
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_2] at h21
        linarith [h17.2.2.1]
      have hnot13 : ¬Case1_3 lam' := by
        intro hc13
        have h31 := hc13.2.2.2
        simp only [lam', hdom, Pi.sub_apply, vec8_1, vec8_3] at h31
        linarith [h17.2.1]
      have hnot14 : ¬Case1_4 lam' := by
        intro hc14
        have h0z := hc14.1
        have h3ge := hc14.2.2.2
        simp only [lam', hdom, Pi.sub_apply, vec8_0, vec8_3] at h0z h3ge
        linarith [h17.2.1, h17.2.2.2.1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, hnot11, hnot12, hnot13, hnot14⟩))))
    · exact absurd ⟨h18.1, h18.2.1, h18.2.2.1, h18.2.2.2.1⟩ hc3
  have hgt14 : 14 < 3 * lam' 5 - sum5 lam' := by
    rcases hbound with h1 | h2 | h3 | h4 | h5 | h6 <;> linarith
  have hpart1 : normSq8 (D5.dom (lam' - s1) + ρ) > normSq8 (lam' + ρ) := by
    rcases cases_s1 h' with h'1 | h'2 | h'3 | h'4 | h'5 | h'6 | h'7 | h'8
    · have := dirac_diff_s1_case1_1 h' h'1
      rcases hbound with h1 | ⟨h2, hn, _⟩ | h3 | ⟨h4, hn⟩ | ⟨h5, hn, _⟩ | ⟨h6, hn, _, _, _⟩
      · linarith
      · exact absurd h'1 hn
      · linarith
      · exact absurd h'1 hn
      · exact absurd h'1 hn
      · exact absurd h'1 hn
    · have := dirac_diff_s1_case1_2 h' h'2
      rcases hbound with h1 | ⟨h2, _, _⟩ | h3 | ⟨h4, _⟩ | ⟨h5, _, hn⟩ | ⟨h6, _, hn, _, _⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · exact absurd h'2 hn
      · exact absurd h'2 hn
    · have := dirac_diff_s1_case1_3 h' h'3
      rcases hbound with h1 | ⟨h2, _, _⟩ | h3 | ⟨h4, _⟩ | ⟨h5, _, _⟩ | ⟨h6, _, _, hn, _⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · exact absurd h'3 hn
    · have := dirac_diff_s1_case1_4 h' h'4
      linarith
    · have := dirac_diff_s1_case1_5 h' h'5
      linarith
    · have := dirac_diff_s1_case1_6 h' h'6
      linarith
    · have := dirac_diff_s1_case1_7 h' h'7
      linarith
    · have := dirac_diff_s1_case1_8 h' h'8
      unfold sum5 at hgt14
      linarith [h'8.1, h'8.2.1, h'8.2.2.1, h'8.2.2.2.1, h'8.2.2.2.2]
  refine ⟨hpart1, ?_⟩
  intro hnotc3 a b hab
  simp only [IsCase3, not_not] at hnotc3
  rcases hnotc3 with ⟨hz0, hz1, hz2, hz3⟩
  have ⟨_, _, _, h34⟩ := h'.dom_coords
  by_cases h4pos : 0 < lam' 4
  · have hc16 : Case1_6 lam' :=
      ⟨hz0, hz1, hz2, hz3,
        h'.ge_one_of_zero_lt (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) hz3 h4pos⟩
    have hineq : 14 < 3 * lam' 5 - lam' 4 := by
      unfold sum5 at hgt14; linarith
    exact case2_part1 h' hc16 hineq hab
  · have hz4 : lam' 4 = 0 := le_antisymm (le_of_not_gt h4pos) (by linarith)
    have hc18 : Case1_8 lam' := ⟨hz0, hz1, hz2, hz3, hz4⟩
    have hlam'6 : 2 < lam' 5 := by
      unfold sum5 at hgt14; linarith
    exact case1_part1 h' hc18 hlam'6 hab

/-- Unconditional PRV step for subtracting `s₂` from `λ - s_{0, b+1}`. -/
private lemma prv_step_s2 {lam : Vec8} (h : IsHighestWeight lam) (b : ℕ) :
    normSq8 (D5.dom (D5.dom (lam - s2) - schmid 0 b) + ρ) ≤
      normSq8 (D5.dom (lam - schmid 0 (b + 1)) + ρ) := by
  let lam' := D5.dom (lam - s2)
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 0 1; rwa [schmid_0_1] at this
  rcases D5.dom_mem_orbit (lam - s2) with ⟨w, hw⟩
  dsimp only at hw
  have hsplit : lam - schmid 0 (b + 1) =
      w⁻¹ • lam' - (1 : D5.toRootPairing.weylGroup) • schmid 0 b := by
    dsimp only [lam']
    rw [← hw, inv_smul_smul, one_smul, show b + 1 = 1 + b by omega, schmid_add 0 1 0 b, schmid_0_1]
    abel
  rw [hsplit]
  exact gen_prv h'.dom (isHighestWeight_schmid 0 b).dom w⁻¹ 1

/-- Unconditional PRV step for subtracting `s₁` from `λ - s_{a+1, b}`. -/
private lemma prv_step_s1 {lam : Vec8} (h : IsHighestWeight lam) (a b : ℕ) :
    normSq8 (D5.dom (D5.dom (lam - s1) - schmid a b) + ρ) ≤
      normSq8 (D5.dom (lam - schmid (a + 1) b) + ρ) := by
  let lam' := D5.dom (lam - s1)
  have h' : IsHighestWeight lam' := by
    have := isHighestWeight_dom_sub_schmid h 1 0; rwa [schmid_1_0] at this
  rcases D5.dom_mem_orbit (lam - s1) with ⟨w, hw⟩
  dsimp only at hw
  have hsplit : lam - schmid (a + 1) b =
      w⁻¹ • lam' - (1 : D5.toRootPairing.weylGroup) • schmid a b := by
    dsimp only [lam']
    rw [← hw, inv_smul_smul, one_smul, show a + 1 = 1 + a by omega,
      show b = 0 + b by omega, schmid_add 1 0 a b, schmid_1_0]
    abel
  rw [hsplit]
  exact gen_prv h'.dom (isHighestWeight_schmid a b).dom w⁻¹ 1

/-- Equation `(b)` in the proof of Case 3 for `e₆`:
If the strict Dirac inequality holds for `s₂`, then it holds for `s_{0,b}` for all `b ≥ 1`. -/
lemma strict_schmid_0_b :
    ∀ (b : ℕ) (lam : Vec8), IsHighestWeight lam →
      normSq8 (D5.dom (lam - s2) + ρ) > normSq8 (lam + ρ) →
      normSq8 (D5.dom (lam - schmid 0 (b + 1)) + ρ) > normSq8 (lam + ρ) := by
  intro b
  induction b with
  | zero =>
    intro lam _ hs2
    simpa [schmid_0_1] using hs2
  | succ b ih =>
    intro lam h hs2
    by_cases h27 : Case2_7 lam
    · have hd2 := dirac_diff_s2_case2_7 h h27
      exact case1_part1 h h27 (by linarith) (by omega)
    · let lam' := D5.dom (lam - s2)
      have h' : IsHighestWeight lam' := by
        have := isHighestWeight_dom_sub_schmid h 0 1; rwa [schmid_0_1] at this
      have ⟨hstep, _⟩ := second_schmid_e6 h h27 hs2
      have hprv := prv_step_s2 h (b + 1)
      have hind := ih lam' h' hstep
      linarith

/-- **Theorem (Case 3 for `e₆`)** (arXiv:2209.15331, Section 2.1):
Let `λ` be an `e₆` highest weight in Case 3 (`(λ₁, λ₂, λ₃, λ₄) ≠ (0, 0, 0, 0)`) such that the
strict basic Dirac inequality holds. Then the strict Dirac inequality holds unconditionally for
every Schmid module `s_{a,b}` with `(a, b) ≠ (0, 0)`. -/
theorem case3_e6 :
    ∀ (a : ℕ) (lam : Vec8), IsHighestWeight lam → IsCase3 lam →
      normSq8 (D5.dom (lam - s1) + ρ) > normSq8 (lam + ρ) →
      ∀ b : ℕ, a + b ≠ 0 →
        normSq8 (D5.dom (lam - schmid a b) + ρ) > normSq8 (lam + ρ) := by
  intro a
  induction a with
  | zero =>
    intro lam h hc3 hs1 b hab
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact strict_schmid_0_b b' lam h (strict_s2_of_strict_s1_case3 h hc3 hs1)
  | succ a ih =>
    intro lam h hc3 hs1 b _
    by_cases hab0 : a + b = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simpa [schmid_1_0] using hs1
    · let lam' := D5.dom (lam - s1)
      have h' : IsHighestWeight lam' := by
        have := isHighestWeight_dom_sub_schmid h 1 0; rwa [schmid_1_0] at this
      have ⟨hs1', hfall⟩ := first_schmid_e6 h hc3 hs1
      have hprv := prv_step_s1 h a b
      by_cases hc3' : IsCase3 lam'
      · have hind := ih lam' h' hc3' hs1' b hab0
        linarith
      · have hbase := hfall hc3' a b hab0
        linarith

/-- Joint-hypothesis non-vacuity witness for `case3_e6`, `first_schmid_e6`, and
`second_schmid_e6`. -/
example : ∃ lam : Vec8, IsHighestWeight lam ∧ IsCase3 lam ∧
    normSq8 (D5.dom (lam - s1) + ρ) > normSq8 (lam + ρ) := by
  let lam : Vec8 := ![0, 0, 0, 1, 1, 10, 10, -10]
  have hhw : IsHighestWeight lam := by
    have hint : ∀ i : Fin 5, ∃ z : ℤ, lam ⟨i.1, by omega⟩ = z := by
      intro i; fin_cases i
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨0, by simp [lam]⟩
      · exact ⟨1, by simp [lam]⟩
      · exact ⟨1, by simp [lam]⟩
    refine ⟨rfl, rfl, (isDominant_iff _).mpr (by norm_num [lam]), ?_, ?_⟩
    · intro i j
      obtain ⟨zi, hi⟩ := hint i
      obtain ⟨zj, hj⟩ := hint j
      exact ⟨zi - zj, by rw [hi, hj]; push_cast; ring⟩
    · intro i
      obtain ⟨zi, hi⟩ := hint i
      exact ⟨2 * zi, by rw [hi]; push_cast; ring⟩
  have hc3 : IsCase3 lam := by
    intro h0
    have h3 : lam 3 = 0 := h0.2.2.2
    norm_num [lam] at h3
  have hc14 : Case1_4 lam := ⟨rfl, rfl, rfl, le_rfl⟩
  have hd := dirac_diff_s1_case1_4 hhw hc14
  have hs1 : normSq8 (D5.dom (lam - s1) + ρ) > normSq8 (lam + ρ) := by
    have h5 : lam 5 = 10 := rfl
    have hs : sum5 lam = 2 := by simp [sum5, lam]; norm_num
    linarith
  exact ⟨lam, hhw, hc3, hs1⟩

end

end Papers.arxiv_2209_15331.E6
