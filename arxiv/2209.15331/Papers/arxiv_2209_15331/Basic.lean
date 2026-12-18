module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.Inversions.Exchange
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic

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
# Core Euclidean and Root-System Infrastructure for arXiv:2209.15331

This module provides:
1. Ambient Euclidean space `Vec8 := Fin 8 → ℝ` with standard inner product `inner8`, squared norm
   `normSq8`, and algebraic equivalences for the Dirac inequality.
2. The unique dominant Weyl-orbit representative `dominantRep` for any crystallographic reduced
   `RootPairing` with finite Weyl group, built directly on
   `TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup`.
3. An unconditional, purely geometric proof of **Lemma 1.2** (`gen_prv_general`, the generalized
   PRV norm inequality `‖(w₁ μ - w₂ ν)⁺ + ρ‖² ≥ ‖(μ - ν)⁺ + ρ‖²`) via Weyl-group inversion
   induction and convexity.
4. A verified constructor `SimplyLacedPosVec8` turning doubled-integer positive root data in `ℝ⁸`
   into genuine Mathlib `RootPairing (Bool × Fin m) ℝ Vec8 Vec8`, `Base`, `InvariantForm`,
   `Finite weylGroup`, and `TauCeti.weylVector` formulas.
-/

namespace Papers.arxiv_2209_15331

public section

/-! ### Ambient Euclidean Space `ℝ⁸` -/

/-- Ambient Euclidean space `ℝ⁸` used for Bourbaki coordinates of `e₆` and `e₇`. -/
abbrev Vec8 : Type := Fin 8 → ℝ

/-- Integer-coordinate vectors in `ℤ⁸` used for doubled simply-laced roots. -/
abbrev Vec8Z : Type := Fin 8 → ℤ

/-- Explicit 8-term integer dot product on `ℤ⁸` for fast kernel `decide` checks. -/
@[expose] def dot8Z (u v : Vec8Z) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
    u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7

lemma dot8Z_eq_sum (u v : Vec8Z) : dot8Z u v = ∑ m : Fin 8, u m * v m := by
  unfold dot8Z
  simp [Fin.sum_univ_eight]

lemma dot8Z_comm (u v : Vec8Z) : dot8Z u v = dot8Z v u := by
  unfold dot8Z; ring

/-- Convert an 8-tuple of integers to `Vec8Z`. -/
@[expose] def tupToVec8Z (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Vec8Z
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2.1
  | ⟨5, _⟩ => t.2.2.2.2.2.1
  | ⟨6, _⟩ => t.2.2.2.2.2.2.1
  | ⟨7, _⟩ => t.2.2.2.2.2.2.2

lemma vec8_0 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 0 = a0 := rfl
lemma vec8_1 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 1 = a1 := rfl
lemma vec8_2 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 2 = a2 := rfl
lemma vec8_3 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 3 = a3 := rfl
lemma vec8_4 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 4 = a4 := rfl
lemma vec8_5 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 5 = a5 := rfl
lemma vec8_6 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 6 = a6 := rfl
lemma vec8_7 (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    (![a0, a1, a2, a3, a4, a5, a6, a7] : Vec8) 7 = a7 := rfl

/-- Coordinatewise extensionality for `Vec8`. -/
lemma vec8_ext {u v : Vec8}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3)
    (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) (h7 : u 7 = v 7) : u = v := by
  ext i
  fin_cases i <;> assumption

/-- Standard Euclidean inner product on `ℝ⁸`. -/
def inner8 (u v : Vec8) : ℝ := ∑ i : Fin 8, u i * v i

/-- Standard squared Euclidean norm on `ℝ⁸`. -/
def normSq8 (v : Vec8) : ℝ := inner8 v v

lemma inner8_def (u v : Vec8) : inner8 u v = ∑ i : Fin 8, u i * v i := by
  unfold inner8; rfl

lemma inner8_eq (u v : Vec8) :
    inner8 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
      u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7 := by
  unfold inner8
  simp [Fin.sum_univ_eight]

lemma normSq8_eq (v : Vec8) :
    normSq8 v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 +
      v 4 * v 4 + v 5 * v 5 + v 6 * v 6 + v 7 * v 7 :=
  inner8_eq v v

lemma inner8_comm (u v : Vec8) : inner8 u v = inner8 v u := by
  simp only [inner8_eq]; ring

lemma inner8_add_left (u v w : Vec8) : inner8 (u + v) w = inner8 u w + inner8 v w := by
  simp only [inner8_eq, Pi.add_apply]; ring

lemma inner8_sub_left (u v w : Vec8) : inner8 (u - v) w = inner8 u w - inner8 v w := by
  simp only [inner8_eq, Pi.sub_apply]; ring

lemma inner8_smul_left (c : ℝ) (u v : Vec8) : inner8 (c • u) v = c * inner8 u v := by
  simp only [inner8_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma inner8_smul_right (c : ℝ) (u v : Vec8) : inner8 u (c • v) = c * inner8 u v := by
  simp only [inner8_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma inner8_neg_left (u v : Vec8) : inner8 (-u) v = -inner8 u v := by
  simp only [inner8_eq, Pi.neg_apply]; ring

lemma inner8_neg_right (u v : Vec8) : inner8 u (-v) = -inner8 u v := by
  simp only [inner8_eq, Pi.neg_apply]; ring

lemma normSq8_nonneg (v : Vec8) : 0 ≤ normSq8 v := by
  rw [normSq8_eq]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6), sq_nonneg (v 7)]

lemma normSq8_eq_zero_iff (v : Vec8) : normSq8 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [normSq8_eq] at h
    refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
          sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6), sq_nonneg (v 7)]
  · rintro rfl
    simp [normSq8_eq]

/-- Algebraic expansion of `‖(λ - γ) + ρ‖² - ‖λ + ρ‖² = ‖γ‖² - 2 ⟨γ, λ + ρ⟩`. -/
lemma dirac_diff_eq (lam γ ρ : Vec8) :
    normSq8 (lam - γ + ρ) - normSq8 (lam + ρ) = normSq8 γ - 2 * inner8 γ (lam + ρ) := by
  simp only [normSq8_eq, inner8_eq, Pi.add_apply, Pi.sub_apply]; ring

/-- The Dirac inequality `‖(λ - γ) + ρ‖² ≥ ‖λ + ρ‖²` is equivalent to
`2 ⟨γ, λ + ρ⟩ ≤ ‖γ‖²`. -/
lemma dirac_ineq_iff (lam γ ρ : Vec8) :
    normSq8 (lam + ρ) ≤ normSq8 (lam - γ + ρ) ↔ 2 * inner8 γ (lam + ρ) ≤ normSq8 γ := by
  have h := dirac_diff_eq lam γ ρ
  constructor <;> intro h' <;> linarith

/-- The strict Dirac inequality `‖(λ - γ) + ρ‖² > ‖λ + ρ‖²` is equivalent to
`2 ⟨γ, λ + ρ⟩ < ‖γ‖²`. -/
lemma strict_dirac_ineq_iff (lam γ ρ : Vec8) :
    normSq8 (lam + ρ) < normSq8 (lam - γ + ρ) ↔ 2 * inner8 γ (lam + ρ) < normSq8 γ := by
  have h := dirac_diff_eq lam γ ρ
  constructor <;> intro h' <;> linarith

/-- Standard Euclidean bilinear form on `Vec8`. -/
def dotBilin8 : LinearMap.BilinForm ℝ Vec8 :=
  LinearMap.mk₂ ℝ inner8
    inner8_add_left
    inner8_smul_left
    (fun u v w => by rw [inner8_comm, inner8_add_left, inner8_comm u v, inner8_comm u w])
    (fun c u v => inner8_smul_right c u v)

@[simp] lemma dotBilin8_apply (u v : Vec8) : dotBilin8 u v = inner8 u v := by
  unfold dotBilin8
  rfl

lemma dotBilin8_isPerfPair : dotBilin8.IsPerfPair := by
  have hbij : Function.Bijective (⇑dotBilin8) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun f i => f (Pi.single i 1), ?_, ?_⟩
    · intro u
      ext i
      simp only [dotBilin8_apply, inner8]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro f
      apply LinearMap.ext
      intro v
      simp only [dotBilin8_apply, inner8]
      have hv : v = ∑ i : Fin 8, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  have hflip : LinearMap.flip dotBilin8 = dotBilin8 := by
    apply LinearMap.ext; intro u
    apply LinearMap.ext; intro v
    simp [inner8_comm]
  exact ⟨hbij, by rw [hflip]; exact hbij⟩

/-! ### Dominant Weyl-Orbit Representative & Unconditional Proof of Lemma 1.2 -/

section RootSystemGenPRV

variable {ι M N : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) (b : P.Base)
  [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] [Finite P.weylGroup]

/-- The unique dominant representative `x⁺` in the Weyl-group orbit of `x`, constructed from
`TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup`. -/
noncomputable def dominantRep (x : M) : M :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose

lemma dominantRep_mem_orbit (x : M) :
    dominantRep P b x ∈ MulAction.orbit (↥P.weylGroup) x :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose_spec.1.1

lemma dominantRep_mem_dominantChamber (x : M) :
    dominantRep P b x ∈ P.dominantChamber b :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose_spec.1.2

lemma dominantRep_eq_of_mem_orbit_of_mem_dominantChamber {x y : M}
    (horb : y ∈ MulAction.orbit (↥P.weylGroup) x) (hdom : y ∈ P.dominantChamber b) :
    dominantRep P b x = y := by
  exact ((TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b
    x).choose_spec.2 y ⟨horb, hdom⟩).symm

lemma dominantRep_eq_self_of_mem_dominantChamber {x : M} (hx : x ∈ P.dominantChamber b) :
    dominantRep P b x = x :=
  dominantRep_eq_of_mem_orbit_of_mem_dominantChamber P b (MulAction.mem_orbit_self x) hx

lemma dominantRep_smul (w : P.weylGroup) (x : M) :
    dominantRep P b (w • x) = dominantRep P b x := by
  apply dominantRep_eq_of_mem_orbit_of_mem_dominantChamber P b
  · rcases dominantRep_mem_orbit P b x with ⟨u, hu⟩
    dsimp only at hu
    exact ⟨u * w⁻¹, by simp [mul_smul, hu]⟩
  · exact dominantRep_mem_dominantChamber P b x

lemma invariantForm_dominantRep_self (B : P.InvariantForm) (x : M) :
    B.form (dominantRep P b x) (dominantRep P b x) = B.form x x := by
  rcases dominantRep_mem_orbit P b x with ⟨w, hw⟩
  dsimp only at hw
  rw [← hw]
  exact RootPairing.InvariantForm.apply_weylGroup_smul P w x x

/-- Every Weyl conjugate of a dominant weight `d` has smaller or equal inner product with any
dominant weight `y`. -/
omit [Finite P.weylGroup] in
lemma invariantForm_smul_le_of_mem_dominantChamber (B : P.InvariantForm)
    (hroot_pos : ∀ i : ι, 0 < B.form (P.root i) (P.root i))
    {d y : M} (hd : d ∈ P.dominantChamber b) (hy : y ∈ P.dominantChamber b)
    (w : P.weylGroup) : B.form (w • d) y ≤ B.form d y := by
  have hmain : ∀ n : ℕ, ∀ u : P.weylGroup,
      (TauCeti.inversions P b u⁻¹).ncard = n → B.form (u • d) y ≤ B.form d y := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hempty : TauCeti.inversions P b u⁻¹ = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hu
      have hu1 : u⁻¹ = 1 := TauCeti.eq_one_of_inversions_eq_empty hempty
      have : u = 1 := inv_eq_one.mp hu1
      simp [this]
    | succ n ih =>
      intro u hu
      have hne : u⁻¹ ≠ 1 := by
        intro h1
        rw [h1, TauCeti.ncard_inversions_one] at hu
        exact Nat.succ_ne_zero n hu.symm
      rcases TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne with ⟨i, hi_supp, hi_inv⟩
      set s : P.weylGroup := RootPairing.weylGroup.ofIdx P i
      set u' : P.weylGroup := s * u
      have hu'_inv : u'⁻¹ = u⁻¹ * s := by
        simp [u', s, mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq]
      have hcard : (TauCeti.inversions P b u'⁻¹).ncard = n := by
        have hstep := TauCeti.ncard_inversions_mul_ofIdx_of_mem P u⁻¹ b hi_supp hi_inv
        rw [← hu'_inv] at hstep
        omega
      have hi_not_inv : i ∉ TauCeti.inversions P b u'⁻¹ := by
        rw [hu'_inv, TauCeti.mem_inversions_mul_ofIdx_iff_not_mem P u⁻¹ b
          (b.isPos_of_mem_support hi_supp)]
        exact not_not.mpr hi_inv
      have hpos_perm : P.weylGroupToPerm u'⁻¹ i ∈ TauCeti.posRoots P b := by
        have hbi : b.IsPos i := b.isPos_of_mem_support hi_supp
        rw [TauCeti.mem_inversions] at hi_not_inv
        push Not at hi_not_inv
        exact (TauCeti.mem_posRoots P b _).mpr (hi_not_inv hbi)
      have hcoroot_nonneg : 0 ≤ P.coroot' i (u' • d) := by
        have hcor : P.coroot' i (u' • d) = P.coroot' (P.weylGroupToPerm u'⁻¹ i) d := by
          have h := P.coroot'_weylGroupToPerm_smul u' (P.weylGroupToPerm u'⁻¹ i) d
          have hperm : (P.weylGroupToPerm u') ((P.weylGroupToPerm u'⁻¹) i) = i := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rwa [hperm] at h
        rw [hcor]
        exact P.coroot'_nonneg_of_mem_posRoots b hd hpos_perm
      have hy_coroot : 0 ≤ P.coroot' i y := (P.mem_dominantChamber b y).mp hy i hi_supp
      have hform_root_y : 0 ≤ B.form (P.root i) y := by
        have h2 := B.two_mul_apply_root y i
        have hsymm : B.form (P.root i) y = B.form y (P.root i) := B.symm.eq _ _
        rw [hsymm]
        have hprod : 0 ≤ P.coroot' i y * B.form (P.root i) (P.root i) :=
          mul_nonneg hy_coroot (le_of_lt (hroot_pos i))
        linarith
      have hu_eq : u • d = u' • d - (P.coroot' i (u' • d)) • P.root i := by
        have hsu : s * u' = u := by
          simp [u', s, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self]
        rw [← hsu, mul_smul, RootPairing.weylGroup.ofIdx_smul]
        change P.reflection i (u' • d) = _
        rw [RootPairing.reflection_apply]
      have hle_step : B.form (u • d) y ≤ B.form (u' • d) y := by
        rw [hu_eq, LinearMap.map_sub, LinearMap.sub_apply,
          LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        have : 0 ≤ P.coroot' i (u' • d) * B.form (P.root i) y :=
          mul_nonneg hcoroot_nonneg hform_root_y
        linarith
      exact le_trans hle_step (ih u' hcard)
  exact hmain (TauCeti.inversions P b w⁻¹).ncard w rfl

/-- For any vector `x` and dominant `y`, `⟨u • x, y⟩ ≤ ⟨x⁺, y⟩` for all `u ∈ W`. -/
lemma invariantForm_smul_le_dominantRep (B : P.InvariantForm)
    (hroot_pos : ∀ i : ι, 0 < B.form (P.root i) (P.root i))
    (x : M) {y : M} (hy : y ∈ P.dominantChamber b) (u : P.weylGroup) :
    B.form (u • x) y ≤ B.form (dominantRep P b x) y := by
  rcases dominantRep_mem_orbit P b x with ⟨v, hv⟩
  dsimp only at hv
  have hux : u • x = (u * v⁻¹) • dominantRep P b x := by
    rw [← hv, mul_smul, inv_smul_smul]
  rw [hux]
  exact invariantForm_smul_le_of_mem_dominantChamber P b B hroot_pos
    (dominantRep_mem_dominantChamber P b x) hy (u * v⁻¹)

/-- Any element orthogonal to all roots is invariant under the entire Weyl group. -/
omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] [Finite P.weylGroup] in
lemma invariantForm_smul_eq_of_orth (B : P.InvariantForm)
    {z : M} (hz : ∀ i : ι, B.form (P.root i) z = 0) (w : P.weylGroup) (x : M) :
    B.form (w • x) z = B.form x z := by
  have hfix : ∀ g : P.weylGroup, g • z = z := by
    intro ⟨g, hg⟩
    change g • z = z
    refine RootPairing.weylGroup.induction (P := P) (pred := fun g _ => g • z = z) ?_ ?_ ?_ hg
    · intro i
      change P.reflection i z = z
      rw [RootPairing.reflection_apply]
      have hcor : P.coroot' i z = 0 := by
        have h2 := B.two_mul_apply_root z i
        have hsymm : B.form z (P.root i) = 0 := by
          have := B.symm.eq (P.root i) z
          simpa [hz i] using this.symm
        rw [hsymm, mul_zero] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_right (B.ne_zero i)
      simp [hcor]
    · exact one_smul _ _
    · intro a c _ _ ha hc
      rw [mul_smul, hc, ha]
  have hinv := RootPairing.InvariantForm.apply_weylGroup_smul P (B := B) w⁻¹ (w • x) z
  rw [inv_smul_smul, hfix w⁻¹] at hinv
  exact hinv.symm

/-- **Lemma 1.2 (Generalized PRV Norm Inequality, arXiv:2209.15331)** proved unconditionally for any
crystallographic reduced `RootPairing` with finite Weyl group and positive-semidefinite invariant
form: for any dominant weights `μ, ν`, any `w₁, w₂ ∈ W`, and any `ρ = ρ_k + ρ_n` with `ρ_k`
dominant and `ρ_n` orthogonal to all roots,
`‖(μ - ν)⁺ + ρ‖² ≤ ‖(w₁ μ - w₂ ν)⁺ + ρ‖²`. -/
theorem gen_prv_general (B : P.InvariantForm)
    (hpos : ∀ v : M, 0 ≤ B.form v v)
    (hroot_pos : ∀ i : ι, 0 < B.form (P.root i) (P.root i))
    {ρ ρ_k ρ_n : M} (hρ : ρ = ρ_k + ρ_n)
    (hρk : ρ_k ∈ P.dominantChamber b)
    (hρn : ∀ i : ι, B.form (P.root i) ρ_n = 0)
    {μ ν : M} (hμ : μ ∈ P.dominantChamber b) (hν : ν ∈ P.dominantChamber b)
    (w₁ w₂ : P.weylGroup) :
    B.form (dominantRep P b (μ - ν) + ρ) (dominantRep P b (μ - ν) + ρ) ≤
      B.form (dominantRep P b (w₁ • μ - w₂ • ν) + ρ)
        (dominantRep P b (w₁ • μ - w₂ • ν) + ρ) := by
  have hred : dominantRep P b (w₁ • μ - w₂ • ν) = dominantRep P b (μ - (w₁⁻¹ * w₂) • ν) := by
    have hsmul : w₁ • μ - w₂ • ν = w₁ • (μ - (w₁⁻¹ * w₂) • ν) := by
      rw [smul_sub, mul_smul, smul_inv_smul]
    rw [hsmul, dominantRep_smul]
  rw [hred]
  have hconvex_step : ∀ (A : M) (s : P.weylGroup) (t : ℝ), 0 ≤ t → t ≤ 1 →
      B.form (dominantRep P b (t • A + (1 - t) • (s • A)) + ρ)
          (dominantRep P b (t • A + (1 - t) • (s • A)) + ρ) ≤
        B.form (dominantRep P b A + ρ) (dominantRep P b A + ρ) := by
    intro A s t ht0 ht1
    set v₀ : M := t • A + (1 - t) • (s • A)
    have h1t : 0 ≤ 1 - t := by linarith
    have hquad : B.form (dominantRep P b v₀) (dominantRep P b v₀) ≤
        B.form (dominantRep P b A) (dominantRep P b A) := by
      rw [invariantForm_dominantRep_self P b B v₀, invariantForm_dominantRep_self P b B A]
      have hss : B.form (s • A) (s • A) = B.form A A :=
        RootPairing.InvariantForm.apply_weylGroup_smul P (B := B) s A A
      have hsymm : B.form (s • A) A = B.form A (s • A) := by
        simpa using B.symm.eq (s • A) A
      have hdiff_nonneg : 0 ≤ B.form (A - s • A) (A - s • A) := hpos (A - s • A)
      have hdiff_exp : B.form (A - s • A) (A - s • A) = 2 * B.form A A - 2 * B.form A (s • A) := by
        simp only [map_sub, LinearMap.sub_apply, hss, hsymm]; ring
      have hAB : B.form A (s • A) ≤ B.form A A := by linarith
      have hexp : B.form v₀ v₀ =
          t * t * B.form A A + 2 * t * (1 - t) * B.form A (s • A) +
            (1 - t) * (1 - t) * B.form A A := by
        simp only [v₀, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hss, hsymm]
        ring
      have ht1t : 0 ≤ 2 * t * (1 - t) := by positivity
      nlinarith
    have hlin_k : B.form (dominantRep P b v₀) ρ_k ≤ B.form (dominantRep P b A) ρ_k := by
      rcases dominantRep_mem_orbit P b v₀ with ⟨u, hu⟩
      dsimp only at hu
      rw [← hu]
      have huv : u • v₀ = t • (u • A) + (1 - t) • ((u * s) • A) := by
        show u • (t • A + (1 - t) • (s • A)) = _
        rw [smul_add, smul_comm u t A, smul_comm u (1 - t) (s • A), mul_smul]
      rw [huv, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 := invariantForm_smul_le_dominantRep P b B hroot_pos A hρk u
      have h2 := invariantForm_smul_le_dominantRep P b B hroot_pos A hρk (u * s)
      nlinarith
    have hlin_n : B.form (dominantRep P b v₀) ρ_n = B.form (dominantRep P b A) ρ_n := by
      rcases dominantRep_mem_orbit P b v₀ with ⟨u₀, hu₀⟩
      rcases dominantRep_mem_orbit P b A with ⟨u₁, hu₁⟩
      dsimp only at hu₀ hu₁
      rw [← hu₀, ← hu₁, invariantForm_smul_eq_of_orth P B hρn u₀ v₀,
        invariantForm_smul_eq_of_orth P B hρn u₁ A]
      show B.form (t • A + (1 - t) • (s • A)) ρ_n = B.form A ρ_n
      rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        invariantForm_smul_eq_of_orth P B hρn s A]
      ring
    have hexpand : ∀ z : M, B.form (z + ρ) (z + ρ) =
        B.form z z + 2 * B.form z ρ_k + 2 * B.form z ρ_n + B.form ρ ρ := by
      intro z
      have hsymm : B.form ρ z = B.form z ρ := by simpa using B.symm.eq ρ z
      have hadd : B.form z ρ = B.form z ρ_k + B.form z ρ_n := by
        rw [hρ, map_add]
      simp only [map_add, LinearMap.add_apply, hsymm, hadd]
      ring
    rw [hexpand, hexpand]
    linarith
  have hind : ∀ n : ℕ, ∀ w : P.weylGroup,
      (TauCeti.inversions P b w⁻¹).ncard = n →
      B.form (dominantRep P b (μ - ν) + ρ) (dominantRep P b (μ - ν) + ρ) ≤
        B.form (dominantRep P b (μ - w • ν) + ρ) (dominantRep P b (μ - w • ν) + ρ) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hempty : TauCeti.inversions P b w⁻¹ = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hw
      have hw1 : w = 1 := inv_eq_one.mp (TauCeti.eq_one_of_inversions_eq_empty hempty)
      simp [hw1]
    | succ n ih =>
      intro w hw
      have hne : w⁻¹ ≠ 1 := by
        intro h1
        rw [h1, TauCeti.ncard_inversions_one] at hw
        exact Nat.succ_ne_zero n hw.symm
      rcases TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne with ⟨i, hi_supp, hi_inv⟩
      set s : P.weylGroup := RootPairing.weylGroup.ofIdx P i
      set w' : P.weylGroup := s * w
      have hw'_inv : w'⁻¹ = w⁻¹ * s := by
        simp [w', s, mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq]
      have hcard : (TauCeti.inversions P b w'⁻¹).ncard = n := by
        have hstep := TauCeti.ncard_inversions_mul_ofIdx_of_mem P w⁻¹ b hi_supp hi_inv
        rw [← hw'_inv] at hstep
        omega
      have hi_not_inv : i ∉ TauCeti.inversions P b w'⁻¹ := by
        rw [hw'_inv, TauCeti.mem_inversions_mul_ofIdx_iff_not_mem P w⁻¹ b
          (b.isPos_of_mem_support hi_supp)]
        exact not_not.mpr hi_inv
      have hpos_perm : P.weylGroupToPerm w'⁻¹ i ∈ TauCeti.posRoots P b := by
        have hbi : b.IsPos i := b.isPos_of_mem_support hi_supp
        rw [TauCeti.mem_inversions] at hi_not_inv
        push Not at hi_not_inv
        exact (TauCeti.mem_posRoots P b _).mpr (hi_not_inv hbi)
      set a : ℝ := P.coroot' i μ
      set c : ℝ := P.coroot' i (w' • ν)
      have ha : 0 ≤ a := (P.mem_dominantChamber b μ).mp hμ i hi_supp
      have hc : 0 ≤ c := by
        have hcor : P.coroot' i (w' • ν) = P.coroot' (P.weylGroupToPerm w'⁻¹ i) ν := by
          have h := P.coroot'_weylGroupToPerm_smul w' (P.weylGroupToPerm w'⁻¹ i) ν
          have hperm : (P.weylGroupToPerm w') ((P.weylGroupToPerm w'⁻¹) i) = i := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rwa [hperm] at h
        rw [show c = P.coroot' i (w' • ν) from rfl, hcor]
        exact P.coroot'_nonneg_of_mem_posRoots b hν hpos_perm
      set A : M := μ - w • ν
      have hsw' : s * w' = w := by
        simp [w', s, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self]
      have hA_eq : A = (μ - w' • ν) + c • P.root i := by
        have hw_eq : w • ν = w' • ν - c • P.root i := by
          rw [← hsw', mul_smul, RootPairing.weylGroup.ofIdx_smul]
          change P.reflection i (w' • ν) = _
          rw [RootPairing.reflection_apply]
        simp only [A, hw_eq]
        abel
      have hsA_eq : s • A = (μ - w' • ν) - a • P.root i := by
        have hsmu : s • μ = μ - a • P.root i := by
          rw [RootPairing.weylGroup.ofIdx_smul]
          change P.reflection i μ = _
          rw [RootPairing.reflection_apply]
        have hsw : s • (w • ν) = w' • ν := by rw [← mul_smul]
        rw [show s • A = s • μ - s • (w • ν) from smul_sub s μ (w • ν), hsmu, hsw]
        abel
      have hstep_le :
          B.form (dominantRep P b (μ - w' • ν) + ρ) (dominantRep P b (μ - w' • ν) + ρ) ≤
            B.form (dominantRep P b A + ρ) (dominantRep P b A + ρ) := by
        by_cases hab : a + c = 0
        · have ha0 : a = 0 := by linarith
          have hc0 : c = 0 := by linarith
          have hEq : μ - w' • ν = A := by rw [hA_eq, hc0, zero_smul, add_zero]
          rw [hEq]
        · have hab_pos : 0 < a + c := lt_of_le_of_ne (by linarith) (Ne.symm hab)
          set t : ℝ := a / (a + c)
          have ht0 : 0 ≤ t := div_nonneg ha (le_of_lt hab_pos)
          have ht1 : t ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
          have h1t : 1 - t = c / (a + c) := by
            simp only [t]; field_simp; ring
          have hcomb : t • A + (1 - t) • (s • A) = μ - w' • ν := by
            set d : M := μ - w' • ν
            have hA' : A = d + c • P.root i := hA_eq
            have hsA' : s • A = d - a • P.root i := hsA_eq
            rw [hsA', hA', smul_add t d, smul_sub (1 - t) d, smul_smul, smul_smul]
            have hcoeff : t * c - (1 - t) * a = 0 := by
              rw [h1t]; simp only [t]; field_simp; ring
            have hsum : t + (1 - t) = 1 := by ring
            calc
              t • d + (t * c) • P.root i + ((1 - t) • d - ((1 - t) * a) • P.root i)
                = (t + (1 - t)) • d + (t * c - (1 - t) * a) • P.root i := by
                    rw [add_smul t (1 - t) d, sub_smul (t * c) ((1 - t) * a) (P.root i)]; abel
              _ = d := by rw [hsum, hcoeff, one_smul, zero_smul, add_zero]
          rw [← hcomb]
          exact hconvex_step A s t ht0 ht1
      exact le_trans (ih w' hcard) hstep_le
  exact hind (TauCeti.inversions P b (w₁⁻¹ * w₂)⁻¹).ncard (w₁⁻¹ * w₂) rfl

end RootSystemGenPRV

/-! ### Verified Builder for Simply-Laced Positive Root Systems in `ℝ⁸` -/

/-- Decidable doubled-integer data for the positive roots of a simply-laced root system in `ℝ⁸`
(every root has squared norm `2`, so `2 * α ∈ ℤ⁸` has squared norm `8`). The full root system is
indexed by `Bool × Fin m`, where `(false, i)` is `+α_i` and `(true, i)` is `-α_i`. -/
structure SimplyLacedPosVec8 (m k : ℕ) where
  /-- Doubled positive root vectors `2 α_i ∈ ℤ⁸`. -/
  posRoots2 : Fin m → Vec8Z
  /-- Reflection table on positive roots: `s_{α_i}(α_j) = (-1)^{b} α_{l}`. -/
  posRefl : Fin m → Fin m → Bool × Fin m
  /-- Indices of the `k` simple roots among the `m` positive roots. -/
  simple : Fin k → Fin m
  /-- Nonnegative integer expansion of every positive root in the simple root basis. -/
  posCoords : Fin m → Fin k → ℕ
  /-- Dual vectors `dual a ∈ ℤ⁸` witnessing linear independence of simple roots. -/
  dual : Fin k → Vec8Z
  /-- Nonzero integer scale `dot8Z (dual a) (posRoots2 (simple a)) = dualScale`. -/
  dualScale : ℤ
  dualScale_ne : dualScale ≠ 0
  posRoots2_inj : ∀ i j : Fin m, (∀ r : Fin 8, posRoots2 i r = posRoots2 j r) → i = j
  posRoots2_ne_neg : ∀ i j : Fin m, ¬ ∀ r : Fin 8, posRoots2 i r = -posRoots2 j r
  normSq_eq : ∀ i : Fin m, dot8Z (posRoots2 i) (posRoots2 i) = 8
  pair_div4 : ∀ i j : Fin m, dot8Z (posRoots2 j) (posRoots2 i) % 4 = 0
  refl_spec : ∀ i j : Fin m, ∀ r : Fin 8,
    posRoots2 j r - (dot8Z (posRoots2 j) (posRoots2 i) / 4) * posRoots2 i r =
      if (posRefl i j).1 then -posRoots2 (posRefl i j).2 r else posRoots2 (posRefl i j).2 r
  simple_inj : ∀ a b : Fin k, simple a = simple b → a = b
  dual_spec : ∀ a b : Fin k,
    dot8Z (dual a) (posRoots2 (simple b)) = if a = b then dualScale else 0
  coords_spec : ∀ i : Fin m, ∀ r : Fin 8,
    posRoots2 i r = ∑ a : Fin k, (posCoords i a : ℤ) * posRoots2 (simple a) r

namespace SimplyLacedPosVec8

variable {m k : ℕ} (D : SimplyLacedPosVec8 m k)

/-- Doubled root vector for `(sgn, i) : Bool × Fin m`. -/
def roots2 (p : Bool × Fin m) : Vec8Z :=
  fun r => if p.1 then -D.posRoots2 p.2 r else D.posRoots2 p.2 r

/-- Real positive root vector `α_i = (1/2) • posRoots2 i ∈ ℝ⁸`. -/
noncomputable def posRootVec (i : Fin m) : Vec8 := fun r => (D.posRoots2 i r : ℝ) / 2

/-- Real root vector for `(sgn, i) : Bool × Fin m`. -/
noncomputable def rootVec (p : Bool × Fin m) : Vec8 :=
  if p.1 then -D.posRootVec p.2 else D.posRootVec p.2

lemma posRootVec_apply (i : Fin m) (r : Fin 8) :
    D.posRootVec i r = (D.posRoots2 i r : ℝ) / 2 := by
  unfold posRootVec; rfl

lemma rootVec_false (i : Fin m) : D.rootVec (false, i) = D.posRootVec i := by
  unfold rootVec; rfl

lemma rootVec_true (i : Fin m) : D.rootVec (true, i) = -D.posRootVec i := by
  unfold rootVec; rfl

lemma rootVec_apply (p : Bool × Fin m) (r : Fin 8) :
    D.rootVec p r = (D.roots2 p r : ℝ) / 2 := by
  cases p with
  | mk b i =>
    cases b
    · rw [rootVec_false, posRootVec_apply]; unfold roots2; rfl
    · rw [rootVec_true, Pi.neg_apply, posRootVec_apply]; unfold roots2; simp [neg_div]

lemma roots2_inj : Function.Injective D.roots2 := by
  rintro ⟨b1, i⟩ ⟨b2, j⟩ h
  cases b1 <;> cases b2
  · have hij : i = j := D.posRoots2_inj i j fun r => by
      have hr := congr_fun h r; simpa [roots2] using hr
    subst hij; rfl
  · exfalso
    exact D.posRoots2_ne_neg i j fun r => by
      have hr := congr_fun h r; simpa [roots2] using hr
  · exfalso
    exact D.posRoots2_ne_neg j i fun r => by
      have hr := congr_fun h r; simpa [roots2] using hr.symm
  · have hij : i = j := D.posRoots2_inj i j fun r => by
      have hr := congr_fun h r
      have hneg : -D.posRoots2 i r = -D.posRoots2 j r := by simpa [roots2] using hr
      exact neg_inj.mp hneg
    subst hij; rfl

lemma rootVec_inj : Function.Injective D.rootVec := by
  intro p q hpq
  apply D.roots2_inj
  ext r
  have hr := congr_fun hpq r
  rw [rootVec_apply, rootVec_apply] at hr
  have hcast : (D.roots2 p r : ℝ) = (D.roots2 q r : ℝ) := by linarith
  exact_mod_cast hcast

lemma inner8_posRootVec_eq (i j : Fin m) :
    inner8 (D.posRootVec j) (D.posRootVec i) =
      ((dot8Z (D.posRoots2 j) (D.posRoots2 i) / 4 : ℤ) : ℝ) := by
  have hdiv : 4 ∣ dot8Z (D.posRoots2 j) (D.posRoots2 i) :=
    Int.dvd_of_emod_eq_zero (D.pair_div4 i j)
  have hmul : (4 : ℤ) * (dot8Z (D.posRoots2 j) (D.posRoots2 i) / 4) =
      dot8Z (D.posRoots2 j) (D.posRoots2 i) := Int.mul_ediv_cancel' hdiv
  have hmulR : (4 : ℝ) * ((dot8Z (D.posRoots2 j) (D.posRoots2 i) / 4 : ℤ) : ℝ) =
      ∑ r : Fin 8, (D.posRoots2 j r : ℝ) * (D.posRoots2 i r : ℝ) := by
    have hmul' : (4 : ℤ) * (dot8Z (D.posRoots2 j) (D.posRoots2 i) / 4) =
        ∑ r : Fin 8, D.posRoots2 j r * D.posRoots2 i r := hmul.trans (dot8Z_eq_sum _ _)
    have := congr_arg (Int.cast (R := ℝ)) hmul'
    push_cast at this
    exact this
  have hsum : inner8 (D.posRootVec j) (D.posRootVec i) =
      (∑ r : Fin 8, (D.posRoots2 j r : ℝ) * (D.posRoots2 i r : ℝ)) / 4 := by
    unfold inner8
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [posRootVec_apply, posRootVec_apply]; ring
  linarith

lemma inner8_posRootVec_self (i : Fin m) : inner8 (D.posRootVec i) (D.posRootVec i) = 2 := by
  rw [D.inner8_posRootVec_eq, D.normSq_eq i]
  norm_num

lemma inner8_rootVec_self (p : Bool × Fin m) : inner8 (D.rootVec p) (D.rootVec p) = 2 := by
  cases p with
  | mk b i =>
    cases b
    · rw [rootVec_false]; exact D.inner8_posRootVec_self i
    · rw [rootVec_true, inner8_neg_left, inner8_neg_right, neg_neg]
      exact D.inner8_posRootVec_self i

/-- Reflection index function on `Bool × Fin m`. -/
def reflFun (p q : Bool × Fin m) : Bool × Fin m :=
  let r := D.posRefl p.2 q.2
  (q.1 ^^ r.1, r.2)

lemma reflFun_spec (p q : Bool × Fin m) :
    D.rootVec q - inner8 (D.rootVec q) (D.rootVec p) • D.rootVec p =
      D.rootVec (D.reflFun p q) := by
  cases p with
  | mk bp i =>
    cases q with
    | mk bq j =>
      have hpos_step : D.posRootVec j - inner8 (D.posRootVec j) (D.posRootVec i) • D.posRootVec i =
          D.rootVec (D.posRefl i j) := by
        ext r
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [D.inner8_posRootVec_eq i j, rootVec_apply, posRootVec_apply, posRootVec_apply]
        have hsp := congr_arg (Int.cast (R := ℝ)) (D.refl_spec i j r)
        push_cast at hsp
        change (D.posRoots2 j r : ℝ) / 2 -
            ((dot8Z (D.posRoots2 j) (D.posRoots2 i) / 4 : ℤ) : ℝ) *
              ((D.posRoots2 i r : ℝ) / 2) =
          ((if (D.posRefl i j).1 then -D.posRoots2 (D.posRefl i j).2 r
            else D.posRoots2 (D.posRefl i j).2 r : ℤ) : ℝ) / 2
        cases h1 : (D.posRefl i j).1
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
          linarith
        · simp only [h1, ↓reduceIte, Int.cast_neg] at hsp ⊢
          linarith
      have hbp : inner8 (D.rootVec (bq, j)) (D.rootVec (bp, i)) • D.rootVec (bp, i) =
          inner8 (D.rootVec (bq, j)) (D.posRootVec i) • D.posRootVec i := by
        cases bp
        · rw [rootVec_false]
        · rw [rootVec_true, inner8_neg_right, neg_smul, smul_neg, neg_neg]
      rw [hbp]
      cases bq
      · rw [rootVec_false, hpos_step]
        unfold reflFun
        simp
      · rw [rootVec_true, inner8_neg_left, neg_smul, sub_neg_eq_add]
        have hneg : -D.posRootVec j + inner8 (D.posRootVec j) (D.posRootVec i) • D.posRootVec i =
            -(D.posRootVec j - inner8 (D.posRootVec j) (D.posRootVec i) • D.posRootVec i) := by
          abel
        rw [hneg, hpos_step]
        unfold reflFun
        rcases D.posRefl i j with ⟨br, l⟩
        cases br
        · simp [rootVec_false, rootVec_true]
        · simp [rootVec_false, rootVec_true]

lemma reflFun_invol (p q : Bool × Fin m) : D.reflFun p (D.reflFun p q) = q := by
  apply D.rootVec_inj
  rw [← D.reflFun_spec p (D.reflFun p q), ← D.reflFun_spec p q]
  have hself : inner8 (D.rootVec p) (D.rootVec p) = 2 := D.inner8_rootVec_self p
  rw [inner8_sub_left, inner8_smul_left, hself]
  ext r
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Genuine Mathlib `RootPairing (Bool × Fin m) ℝ Vec8 Vec8` constructed from `D`. -/
noncomputable def toRootPairing : RootPairing (Bool × Fin m) ℝ Vec8 Vec8 where
  toLinearMap := dotBilin8
  isPerfPair_toLinearMap := dotBilin8_isPerfPair
  root := ⟨D.rootVec, D.rootVec_inj⟩
  coroot := ⟨D.rootVec, D.rootVec_inj⟩
  root_coroot_two := fun p => D.inner8_rootVec_self p
  reflectionPerm := fun p =>
    { toFun := D.reflFun p
      invFun := D.reflFun p
      left_inv := D.reflFun_invol p
      right_inv := D.reflFun_invol p }
  reflectionPerm_root := fun p q => D.reflFun_spec p q
  reflectionPerm_coroot := fun p q => by
    change D.rootVec q - inner8 (D.rootVec p) (D.rootVec q) • D.rootVec p =
      D.rootVec (D.reflFun p q)
    rw [inner8_comm]
    exact D.reflFun_spec p q

@[simp] lemma toRootPairing_root (p : Bool × Fin m) : D.toRootPairing.root p = D.rootVec p := by
  unfold toRootPairing; rfl

@[simp] lemma toRootPairing_coroot (p : Bool × Fin m) :
    D.toRootPairing.coroot p = D.rootVec p := by
  unfold toRootPairing; rfl

lemma toRootPairing_coroot' (p : Bool × Fin m) (v : Vec8) :
    D.toRootPairing.coroot' p v = inner8 v (D.rootVec p) := by
  unfold toRootPairing RootPairing.coroot'
  simp [dotBilin8_apply]

lemma toRootPairing_reflection_apply (p : Bool × Fin m) (v : Vec8) :
    D.toRootPairing.reflection p v = v - inner8 v (D.rootVec p) • D.rootVec p := by
  rw [RootPairing.reflection_apply, toRootPairing_coroot', toRootPairing_root]

lemma toRootPairing_isCrystallographic : D.toRootPairing.IsCrystallographic := by
  refine ⟨fun p q => ?_⟩
  have hlin : D.toRootPairing.pairing p q = inner8 (D.rootVec p) (D.rootVec q) := by
    unfold RootPairing.pairing RootPairing.root' toRootPairing
    simp [dotBilin8_apply]
  rw [hlin]
  cases p with
  | mk bp i =>
    cases q with
    | mk bq j =>
      cases bp <;> cases bq
      · refine ⟨dot8Z (D.posRoots2 i) (D.posRoots2 j) / 4, ?_⟩
        rw [rootVec_false, rootVec_false, D.inner8_posRootVec_eq j i]; rfl
      · refine ⟨-(dot8Z (D.posRoots2 i) (D.posRoots2 j) / 4), ?_⟩
        rw [rootVec_false, rootVec_true, inner8_neg_right, D.inner8_posRootVec_eq j i]
        simp
      · refine ⟨-(dot8Z (D.posRoots2 i) (D.posRoots2 j) / 4), ?_⟩
        rw [rootVec_true, rootVec_false, inner8_neg_left, D.inner8_posRootVec_eq j i]
        simp
      · refine ⟨dot8Z (D.posRoots2 i) (D.posRoots2 j) / 4, ?_⟩
        rw [rootVec_true, rootVec_true, inner8_neg_left, inner8_neg_right, neg_neg,
          D.inner8_posRootVec_eq j i]; rfl

private lemma eq_or_eq_neg_of_not_linIndep {u v : Vec8}
    (hu : inner8 u u = 2) (hv : inner8 v v = 2)
    (h : ¬ LinearIndependent ℝ ![u, v]) : u = v ∨ u = -v := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  rcases h with ⟨g, hsum, idx, hidx⟩
  have hlin : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hsum
  have hg0 : g 0 ≠ 0 := by
    intro h0
    have h1 : g 1 • v = 0 := by simpa [h0] using hlin
    have hg1 : g 1 = 0 := by
      rcases smul_eq_zero.mp h1 with hg1 | hv0
      · exact hg1
      · rw [hv0] at hv; simp [inner8] at hv
    fin_cases idx
    · exact hidx h0
    · exact hidx hg1
  have huv : u = (-(g 1 / g 0)) • v := by
    ext r
    have hr := congr_fun hlin r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hg0]
    linarith
  set c : ℝ := -(g 1 / g 0)
  have hnorm : inner8 u u = c * c * inner8 v v := by
    rw [huv, inner8_smul_left, inner8_smul_right]; ring
  rw [hu, hv] at hnorm
  have hc : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  rcases hc with hc | hc
  · left; simpa [hc] using huv
  · right; simpa [hc] using huv

lemma toRootPairing_isReduced : D.toRootPairing.IsReduced := by
  refine ⟨fun p q h => ?_⟩
  rw [toRootPairing_root, toRootPairing_root] at h ⊢
  exact eq_or_eq_neg_of_not_linIndep (D.inner8_rootVec_self p) (D.inner8_rootVec_self q) h

lemma toRootPairing_flip_isReduced : D.toRootPairing.flip.IsReduced := by
  refine ⟨fun p q h => ?_⟩
  have hr : ∀ x, D.toRootPairing.flip.root x = D.rootVec x := fun x => D.toRootPairing_coroot x
  rw [hr p, hr q] at h ⊢
  exact eq_or_eq_neg_of_not_linIndep (D.inner8_rootVec_self p) (D.inner8_rootVec_self q) h

/-- Standard Euclidean `InvariantForm` for `D.toRootPairing`. -/
noncomputable def toInvariantForm : D.toRootPairing.InvariantForm where
  form := dotBilin8
  symm := ⟨fun u v => by simpa using inner8_comm u v⟩
  ne_zero := fun p => by
    rw [toRootPairing_root, dotBilin8_apply, D.inner8_rootVec_self p]
    norm_num
  isOrthogonal_reflection := fun p u v => by
    rw [dotBilin8_apply, dotBilin8_apply, toRootPairing_reflection_apply,
      toRootPairing_reflection_apply]
    have hα : inner8 (D.rootVec p) (D.rootVec p) = 2 := D.inner8_rootVec_self p
    have h1 : inner8 (u - inner8 u (D.rootVec p) • D.rootVec p)
        (v - inner8 v (D.rootVec p) • D.rootVec p) =
        inner8 u (v - inner8 v (D.rootVec p) • D.rootVec p) -
          inner8 u (D.rootVec p) *
            inner8 (D.rootVec p) (v - inner8 v (D.rootVec p) • D.rootVec p) := by
      rw [inner8_sub_left, inner8_smul_left]
    have h2 : ∀ w : Vec8,
        inner8 w (v - inner8 v (D.rootVec p) • D.rootVec p) =
          inner8 w v - inner8 v (D.rootVec p) * inner8 w (D.rootVec p) := by
      intro w
      rw [inner8_comm, inner8_sub_left, inner8_smul_left, inner8_comm v w,
        inner8_comm (D.rootVec p) w]
    rw [h1, h2 u, h2 (D.rootVec p), hα, inner8_comm (D.rootVec p) v]
    ring

@[simp] lemma toInvariantForm_apply (u v : Vec8) : D.toInvariantForm.form u v = inner8 u v := by
  unfold toInvariantForm
  exact dotBilin8_apply u v

/-- `weylGroupToPerm` is injective because every Weyl group element fixes the orthogonal
complement of `span ℝ (range root)`. -/
lemma toRootPairing_weylGroupToPerm_injective :
    Function.Injective D.toRootPairing.weylGroupToPerm := by
  intro w₁ w₂ hw
  have h1 : ∀ w : D.toRootPairing.weylGroup, D.toRootPairing.weylGroupToPerm w = 1 → w = 1 := by
    intro w hw1
    have horth : ∀ y : Vec8, (∀ p : Bool × Fin m, inner8 y (D.rootVec p) = 0) → w • y = y := by
      intro y hy
      rcases w with ⟨g, hg⟩
      change g • y = y
      refine RootPairing.weylGroup.induction (P := D.toRootPairing)
        (pred := fun g _ => g • y = y) ?_ ?_ ?_ hg
      · intro p
        change D.toRootPairing.reflection p y = y
        rw [D.toRootPairing_reflection_apply, hy p, zero_smul, sub_zero]
      · exact one_smul _ _
      · intro a c _ _ ha hc
        rw [mul_smul, hc, ha]
    have hspan : ∀ x ∈ Submodule.span ℝ (Set.range D.rootVec), w • x = x := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨p, rfl⟩
        have hperm := Equiv.Perm.congr_fun hw1 p
        have hroot := RootPairing.weylGroup_apply_root D.toRootPairing w p
        rw [toRootPairing_root, toRootPairing_root, hperm, Equiv.Perm.one_apply] at hroot
        exact hroot
      · simp
      · intro a b _ _ ha hb; rw [smul_add, ha, hb]
      · intro c a _ ha; rw [smul_comm, ha]
    have hact : ∀ v : Vec8, w • v = v := by
      intro v
      let e := (EuclideanSpace.equiv (Fin 8) ℝ).symm
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) :=
        Submodule.span ℝ (Set.range (fun p => e (D.rootVec p)))
      have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
      let xE : EuclideanSpace ℝ (Fin 8) := S.starProjection (e v)
      let yE : EuclideanSpace ℝ (Fin 8) := e v - xE
      have hv_eq : v = xE.ofLp + yE.ofLp := by
        ext r
        change v r = xE.ofLp r + (v r - xE.ofLp r)
        ring
      have hx_mem : xE.ofLp ∈ Submodule.span ℝ (Set.range D.rootVec) := by
        have hxS : xE ∈ S := S.starProjection_apply_mem (e v)
        have hmap := Submodule.apply_mem_span_image_of_mem_span
          (EuclideanSpace.equiv (Fin 8) ℝ).toLinearMap hxS
        have himg : (EuclideanSpace.equiv (Fin 8) ℝ).toLinearMap ''
            Set.range (fun p => e (D.rootVec p)) = Set.range D.rootVec := by
          ext u
          constructor
          · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
            exact ⟨p, rfl⟩
          · rintro ⟨p, rfl⟩
            exact ⟨e (D.rootVec p), ⟨p, rfl⟩, rfl⟩
        rwa [himg] at hmap
      have hy_orth : ∀ p : Bool × Fin m, inner8 yE.ofLp (D.rootVec p) = 0 := by
        intro p
        have hyS : yE ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal (e v)
        have hrp : e (D.rootVec p) ∈ S := Submodule.subset_span ⟨p, rfl⟩
        have hinner : @inner ℝ _ _ (e (D.rootVec p)) yE = 0 := hyS (e (D.rootVec p)) hrp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simp only [star_trivial, dotProduct] at hinner
        change ∑ r : Fin 8, yE.ofLp r * D.rootVec p r = 0
        simpa [e] using hinner
      rw [hv_eq, smul_add, hspan xE.ofLp hx_mem, horth yE.ofLp hy_orth]
    exact RootPairing.weylGroup.eq_one_of_smul_eq_self hact
  have hquot : D.toRootPairing.weylGroupToPerm (w₁⁻¹ * w₂) = 1 := by
    rw [map_mul, map_inv, hw, inv_mul_cancel]
  exact inv_mul_eq_one.mp (h1 (w₁⁻¹ * w₂) hquot)

lemma toRootPairing_finite_weylGroup : Finite D.toRootPairing.weylGroup :=
  Finite.of_injective D.toRootPairing.weylGroupToPerm D.toRootPairing_weylGroupToPerm_injective

/-- Simple-root base `P.Base` with support `{(false, simple a) | a : Fin k}`. -/
noncomputable def toBase : D.toRootPairing.Base := by
  let simpIdx : Fin k → Bool × Fin m := fun a => (false, D.simple a)
  have hsimp_inj : Function.Injective simpIdx := by
    intro a b hab
    exact D.simple_inj a b (Prod.mk.inj hab).2
  have hlin : LinearIndepOn ℝ (⇑D.toRootPairing.root)
      ((Finset.univ.image simpIdx : Finset (Bool × Fin m)) : Set (Bool × Fin m)) := by
    rw [linearIndepOn_iff]
    intro l hl hsum
    ext p
    simp only [Finsupp.zero_apply]
    by_cases hp : p ∈ (Finset.univ.image simpIdx : Finset (Bool × Fin m))
    · rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      have hdual : inner8 (fun r => (D.dual a r : ℝ))
          (Finsupp.linearCombination ℝ (⇑D.toRootPairing.root) l) = 0 := by
        rw [hsum]; simp [inner8]
      rw [Finsupp.linearCombination_apply] at hdual
      have hcalc : inner8 (fun r => (D.dual a r : ℝ))
          (l.sum fun q c => c • D.toRootPairing.root q) =
          l (simpIdx a) * ((D.dualScale : ℝ) / 2) := by
        unfold Finsupp.sum
        have hlin_in : ∀ s : Finset (Bool × Fin m),
            inner8 (fun r => (D.dual a r : ℝ)) (∑ q ∈ s, l q • D.rootVec q) =
              ∑ q ∈ s, l q * inner8 (fun r => (D.dual a r : ℝ)) (D.rootVec q) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [inner8]
          | cons q s hqs ih =>
            rw [Finset.sum_cons, Finset.sum_cons, inner8_comm, inner8_add_left,
              inner8_comm (l q • D.rootVec q), inner8_comm (∑ x ∈ s, l x • D.rootVec x),
              ih, inner8_smul_right]
        have hroot_eq : (∑ q ∈ l.support, l q • D.toRootPairing.root q) =
            ∑ q ∈ l.support, l q • D.rootVec q :=
          Finset.sum_congr rfl fun q _ => by rw [toRootPairing_root]
        rw [hroot_eq, hlin_in]
        have hterm : ∀ q ∈ l.support,
            l q * inner8 (fun r => (D.dual a r : ℝ)) (D.rootVec q) =
              if q = simpIdx a then l (simpIdx a) * ((D.dualScale : ℝ) / 2) else 0 := by
          intro q hq
          have hq_img : q ∈ (Finset.univ.image simpIdx : Finset (Bool × Fin m)) := hl hq
          rcases Finset.mem_image.mp hq_img with ⟨b, _, rfl⟩
          have hpair : inner8 (fun r => (D.dual a r : ℝ)) (D.rootVec (simpIdx b)) =
              if a = b then (D.dualScale : ℝ) / 2 else 0 := by
            have hds := D.dual_spec a b
            rw [dot8Z_eq_sum] at hds
            have hdsR := congr_arg (Int.cast (R := ℝ)) hds
            push_cast at hdsR
            have hsum8 : inner8 (fun r => (D.dual a r : ℝ)) (D.rootVec (simpIdx b)) =
                (∑ r : Fin 8, (D.dual a r : ℝ) * (D.posRoots2 (D.simple b) r : ℝ)) / 2 := by
              unfold inner8
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [simpIdx, rootVec_false, posRootVec_apply]; ring
            rw [hsum8]
            by_cases hab : a = b
            · subst hab; simp [hdsR]
            · simp [hab, hdsR]
          rw [hpair]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : simpIdx b ≠ simpIdx a := fun h => hab (hsimp_inj h).symm
            simp [hab, hne]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : simpIdx a ∈ l.support
        · rw [Finset.sum_ite_eq' l.support (simpIdx a)]; simp [hmem]
        · rw [Finset.sum_ite_eq' l.support (simpIdx a)]
          simp only [hmem, ↓reduceIte]
          have h0 : l (simpIdx a) = 0 := Finsupp.notMem_support_iff.mp hmem
          simp [h0]
      rw [hcalc] at hdual
      have hsc : (D.dualScale : ℝ) / 2 ≠ 0 := by
        have hne : (D.dualScale : ℝ) ≠ 0 := by exact_mod_cast D.dualScale_ne
        exact div_ne_zero hne (by norm_num)
      exact (mul_eq_zero.mp hdual).resolve_right hsc
    · exact Finsupp.notMem_support_iff.mp (fun h => hp (hl h))
  have hpos_mem : ∀ i : Fin m,
      D.toRootPairing.root (false, i) ∈
        AddSubmonoid.closure (⇑D.toRootPairing.root ''
          ((Finset.univ.image simpIdx : Finset (Bool × Fin m)) : Set (Bool × Fin m))) := by
    intro i
    have heq : D.toRootPairing.root (false, i) =
        ∑ a : Fin k, D.posCoords i a • D.toRootPairing.root (simpIdx a) := by
      ext r
      simp only [Finset.sum_apply, nsmul_eq_mul, toRootPairing_root, rootVec_false,
        posRootVec_apply, Pi.mul_apply, Pi.natCast_apply, simpIdx]
      have hsp := congr_arg (Int.cast (R := ℝ)) (D.coords_spec i r)
      push_cast at hsp
      rw [hsp, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq]
    refine AddSubmonoid.sum_mem _ fun a _ => nsmul_mem ?_ _
    exact AddSubmonoid.subset_closure ⟨simpIdx a, by simp, rfl⟩
  have hposneg : ∀ p : Bool × Fin m,
      D.toRootPairing.root p ∈
          AddSubmonoid.closure (⇑D.toRootPairing.root ''
            ((Finset.univ.image simpIdx : Finset (Bool × Fin m)) : Set (Bool × Fin m))) ∨
      -D.toRootPairing.root p ∈
          AddSubmonoid.closure (⇑D.toRootPairing.root ''
            ((Finset.univ.image simpIdx : Finset (Bool × Fin m)) : Set (Bool × Fin m))) := by
    rintro ⟨b, i⟩
    cases b
    · left; exact hpos_mem i
    · right
      have hneg : -D.toRootPairing.root (true, i) = D.toRootPairing.root (false, i) := by
        simp [toRootPairing_root, rootVec_true, rootVec_false]
      rw [hneg]
      exact hpos_mem i
  have hco : (⇑D.toRootPairing.coroot : Bool × Fin m → Vec8) = ⇑D.toRootPairing.root := by
    ext p r; simp [toRootPairing_coroot, toRootPairing_root]
  exact
    { support := Finset.univ.image simpIdx
      linearIndepOn_root := hlin
      linearIndepOn_coroot := by rwa [hco]
      root_mem_or_neg_mem := hposneg
      coroot_mem_or_neg_mem := by simpa only [hco] using hposneg }

/-- Dominant Weyl-orbit representative for `D`. -/
noncomputable def dom (v : Vec8) : Vec8 :=
  letI := D.toRootPairing_isCrystallographic
  letI := D.toRootPairing_isReduced
  letI := D.toRootPairing_flip_isReduced
  letI := D.toRootPairing_finite_weylGroup
  dominantRep D.toRootPairing D.toBase v

lemma mem_dominantChamber_iff (v : Vec8) :
    v ∈ D.toRootPairing.dominantChamber D.toBase ↔
      ∀ a : Fin k, 0 ≤ inner8 v (D.posRootVec (D.simple a)) := by
  rw [RootPairing.mem_dominantChamber]
  have hsupp : D.toBase.support = Finset.univ.image (fun a => (false, D.simple a)) := by
    unfold toBase; rfl
  rw [hsupp]
  constructor
  · intro h a
    have ha := h (false, D.simple a)
      (Finset.mem_image_of_mem (fun a => (false, D.simple a)) (Finset.mem_univ a))
    rw [D.toRootPairing_coroot', D.rootVec_false] at ha
    exact ha
  · intro h p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    rw [D.toRootPairing_coroot', D.rootVec_false]
    exact h a

lemma dom_mem_orbit (v : Vec8) :
    D.dom v ∈ MulAction.orbit (↥D.toRootPairing.weylGroup) v := by
  have := D.toRootPairing_isCrystallographic
  have := D.toRootPairing_isReduced
  have := D.toRootPairing_flip_isReduced
  have := D.toRootPairing_finite_weylGroup
  exact dominantRep_mem_orbit D.toRootPairing D.toBase v

lemma dom_mem_dominantChamber (v : Vec8) :
    D.dom v ∈ D.toRootPairing.dominantChamber D.toBase := by
  have := D.toRootPairing_isCrystallographic
  have := D.toRootPairing_isReduced
  have := D.toRootPairing_flip_isReduced
  have := D.toRootPairing_finite_weylGroup
  exact dominantRep_mem_dominantChamber D.toRootPairing D.toBase v

lemma dom_eq_of_mem_orbit_of_mem_dominantChamber {v u : Vec8}
    (horb : u ∈ MulAction.orbit (↥D.toRootPairing.weylGroup) v)
    (hdom : u ∈ D.toRootPairing.dominantChamber D.toBase) :
    D.dom v = u := by
  have := D.toRootPairing_isCrystallographic
  have := D.toRootPairing_isReduced
  have := D.toRootPairing_flip_isReduced
  have := D.toRootPairing_finite_weylGroup
  exact dominantRep_eq_of_mem_orbit_of_mem_dominantChamber D.toRootPairing D.toBase horb hdom

lemma dom_eq_self_of_mem_dominantChamber {v : Vec8}
    (hdom : v ∈ D.toRootPairing.dominantChamber D.toBase) : D.dom v = v :=
  D.dom_eq_of_mem_orbit_of_mem_dominantChamber (MulAction.mem_orbit_self v) hdom

lemma dom_smul (w : D.toRootPairing.weylGroup) (v : Vec8) : D.dom (w • v) = D.dom v := by
  have := D.toRootPairing_isCrystallographic
  have := D.toRootPairing_isReduced
  have := D.toRootPairing_flip_isReduced
  have := D.toRootPairing_finite_weylGroup
  exact dominantRep_smul D.toRootPairing D.toBase w v

lemma ofPosIdx_smul (i : Fin m) (v : Vec8) :
    RootPairing.weylGroup.ofIdx D.toRootPairing (false, i) • v =
      v - inner8 v (D.posRootVec i) • D.posRootVec i := by
  rw [RootPairing.weylGroup.ofIdx_smul]
  change D.toRootPairing.reflection (false, i) v = _
  rw [D.toRootPairing_reflection_apply, D.rootVec_false]

lemma mem_orbit_of_posRefl (i : Fin m) (v : Vec8) :
    v - inner8 v (D.posRootVec i) • D.posRootVec i ∈
      MulAction.orbit (↥D.toRootPairing.weylGroup) v :=
  ⟨RootPairing.weylGroup.ofIdx D.toRootPairing (false, i), D.ofPosIdx_smul i v⟩

lemma mem_orbit_trans {u v w : Vec8}
    (h1 : v ∈ MulAction.orbit (↥D.toRootPairing.weylGroup) u)
    (h2 : w ∈ MulAction.orbit (↥D.toRootPairing.weylGroup) v) :
    w ∈ MulAction.orbit (↥D.toRootPairing.weylGroup) u := by
  rcases h1 with ⟨g1, rfl⟩
  rcases h2 with ⟨g2, rfl⟩
  exact ⟨g2 * g1, mul_smul g2 g1 u⟩

/-- Specialization of **Lemma 1.2** (`gen_prv_general`) to any `SimplyLacedPosVec8` system. -/
theorem gen_prv {ρ ρ_k ρ_n : Vec8} (hρ : ρ = ρ_k + ρ_n)
    (hρk : ρ_k ∈ D.toRootPairing.dominantChamber D.toBase)
    (hρn : ∀ i : Fin m, inner8 (D.posRootVec i) ρ_n = 0)
    {μ ν : Vec8}
    (hμ : μ ∈ D.toRootPairing.dominantChamber D.toBase)
    (hν : ν ∈ D.toRootPairing.dominantChamber D.toBase)
    (w₁ w₂ : D.toRootPairing.weylGroup) :
    normSq8 (D.dom (μ - ν) + ρ) ≤ normSq8 (D.dom (w₁ • μ - w₂ • ν) + ρ) := by
  have := D.toRootPairing_isCrystallographic
  have := D.toRootPairing_isReduced
  have := D.toRootPairing_flip_isReduced
  have := D.toRootPairing_finite_weylGroup
  have h := gen_prv_general D.toRootPairing D.toBase D.toInvariantForm
    (fun v => by simpa [normSq8] using normSq8_nonneg v)
    (fun p => by rw [toInvariantForm_apply, toRootPairing_root, D.inner8_rootVec_self p]; norm_num)
    hρ hρk
    (fun p => by
      rw [toInvariantForm_apply, toRootPairing_root]
      cases p with
      | mk b i =>
        cases b
        · rw [rootVec_false]; exact hρn i
        · rw [rootVec_true, inner8_neg_left, hρn i, neg_zero])
    hμ hν w₁ w₂
  rw [toInvariantForm_apply, toInvariantForm_apply] at h
  exact h

/-- Positive roots of `D.toBase` are precisely `{(false, i) | i : Fin m}`. -/
lemma isPos_toBase_iff (p : Bool × Fin m) : D.toBase.IsPos p ↔ p.1 = false := by
  have := D.toRootPairing_isCrystallographic
  have hpos : ∀ i : Fin m, D.toBase.IsPos (false, i) := by
    intro i
    rw [RootPairing.Base.isPos_iff_root_mem_closure]
    have hsupp : D.toBase.support = Finset.univ.image (fun a => (false, D.simple a)) := by
      unfold toBase; rfl
    rw [hsupp]
    have heq : D.toRootPairing.root (false, i) =
        ∑ a : Fin k, D.posCoords i a • D.toRootPairing.root (false, D.simple a) := by
      ext r
      simp only [Finset.sum_apply, nsmul_eq_mul, toRootPairing_root, rootVec_false,
        posRootVec_apply, Pi.mul_apply, Pi.natCast_apply]
      have hsp := congr_arg (Int.cast (R := ℝ)) (D.coords_spec i r)
      push_cast at hsp
      rw [hsp, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq]
    refine AddSubmonoid.sum_mem _ fun a _ => nsmul_mem ?_ _
    exact AddSubmonoid.subset_closure ⟨(false, D.simple a), by simp, rfl⟩
  cases p with
  | mk b i =>
    cases b
    · exact iff_of_true (hpos i) rfl
    · refine iff_of_false ?_ Bool.noConfusion
      intro htrue
      let _ := D.toRootPairing.indexNeg
      have hneg_idx : D.toRootPairing.reflectionPerm (false, i) (false, i) = (true, i) := by
        apply D.toRootPairing.root.injective
        have hperm : D.toRootPairing.reflectionPerm (false, i) (false, i) =
            D.reflFun (false, i) (false, i) := by
          unfold toRootPairing; rfl
        rw [hperm, toRootPairing_root, toRootPairing_root, ← D.reflFun_spec, rootVec_false,
          rootVec_true, D.inner8_posRootVec_self i]
        ext r
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
        ring
      have hnot := (RootPairing.Base.IsPos.neg_iff_not (b := D.toBase) (false, i)).mp
      have hneg_eq : (-((false, i) : Bool × Fin m)) = (true, i) := hneg_idx
      rw [hneg_eq] at hnot
      exact hnot htrue (hpos i)

/-- `TauCeti.weylVector` of `D.toRootPairing` equals `(1/2) • ∑ i : Fin m, D.posRootVec i`. -/
lemma weylVector_eq :
    TauCeti.weylVector D.toRootPairing D.toBase = (1 / 2 : ℝ) • ∑ i : Fin m, D.posRootVec i := by
  rw [TauCeti.weylVector_def, TauCeti.twoWeylVector_def]
  have hfin : TauCeti.posRootsFinset D.toRootPairing D.toBase =
      Finset.univ.map ⟨fun i : Fin m => (false, i), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨b, i⟩
    rw [TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots, D.isPos_toBase_iff]
    cases b
    · exact iff_of_true rfl (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · refine iff_of_false Bool.noConfusion ?_
      rintro hmem
      rcases Finset.mem_map.mp hmem with ⟨_, _, h⟩
      exact Bool.noConfusion (Prod.mk.inj h).1
  rw [hfin, Finset.sum_map]
  have hinv : (⅟(2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hinv]
  congr 1

end SimplyLacedPosVec8

end

end Papers.arxiv_2209_15331
