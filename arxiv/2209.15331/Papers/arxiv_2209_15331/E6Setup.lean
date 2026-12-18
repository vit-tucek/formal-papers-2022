module

public import Papers.arxiv_2209_15331.Basic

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
# Setup for `e₆` (Tables 1 and 2 of arXiv:2209.15331)

This module constructs the compact root system `D₅` inside `ℝ⁸` as a genuine Mathlib `RootPairing`,
proves that `TauCeti.weylVector D5.toRootPairing D5.toBase = (0, 1, 2, 3, 4, 0, 0, 0)`, proves
**Lemma 1.2** (`gen_prv`) unconditionally for `e₆`, and defines `k`-dominant integral highest
weights `IsHighestWeight`, basic Schmid modules `s1, s2`, and general Schmid modules
`schmid a b = a • s1 + b • s2`.
-/

namespace Papers.arxiv_2209_15331.E6

public section

/-! ### Compact Root System `D₅` of `e₆` -/

private def d5PosArr : Array (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := #[
  (-2,  2,  0,  0,  0,  0,  0,  0),
  ( 2,  2,  0,  0,  0,  0,  0,  0),
  ( 0, -2,  2,  0,  0,  0,  0,  0),
  ( 0,  0, -2,  2,  0,  0,  0,  0),
  ( 0,  0,  0, -2,  2,  0,  0,  0),
  (-2,  0,  2,  0,  0,  0,  0,  0),
  ( 2,  0,  2,  0,  0,  0,  0,  0),
  ( 0,  2,  2,  0,  0,  0,  0,  0),
  (-2,  0,  0,  2,  0,  0,  0,  0),
  ( 2,  0,  0,  2,  0,  0,  0,  0),
  ( 0, -2,  0,  2,  0,  0,  0,  0),
  ( 0,  2,  0,  2,  0,  0,  0,  0),
  ( 0,  0,  2,  2,  0,  0,  0,  0),
  (-2,  0,  0,  0,  2,  0,  0,  0),
  ( 2,  0,  0,  0,  2,  0,  0,  0),
  ( 0, -2,  0,  0,  2,  0,  0,  0),
  ( 0,  2,  0,  0,  2,  0,  0,  0),
  ( 0,  0, -2,  0,  2,  0,  0,  0),
  ( 0,  0,  2,  0,  2,  0,  0,  0),
  ( 0,  0,  0,  2,  2,  0,  0,  0)
]

private def d5Pos (i : Fin 20) : Vec8Z := tupToVec8Z (d5PosArr[i.1]!)

private def d5ReflArr : Array (Array Nat) := #[
  #[20,  1,  5,  3,  4,  2,  7,  6, 10, 11,  8,  9, 12, 15, 16, 13, 14, 17, 18, 19],
  #[ 0, 21,  6,  3,  4,  7,  2,  5, 11, 10,  9,  8, 12, 16, 15, 14, 13, 17, 18, 19],
  #[ 5,  6, 22, 10,  4,  0,  1,  7,  8,  9,  3, 12, 11, 13, 14, 17, 18, 15, 16, 19],
  #[ 0,  1, 10, 23, 17,  8,  9, 11,  5,  6,  2,  7, 12, 13, 14, 15, 16,  4, 19, 18],
  #[ 0,  1,  2, 17, 24,  5,  6,  7, 13, 14, 15, 16, 18,  8,  9, 10, 11,  3, 12, 19],
  #[22,  7, 20,  8,  4, 25,  6,  1,  3, 12, 10, 11,  9, 17, 18, 15, 16, 13, 14, 19],
  #[ 7, 22, 21,  9,  4,  5, 26,  0, 12,  3, 10, 11,  8, 18, 17, 15, 16, 14, 13, 19],
  #[26, 25,  2, 11,  4, 21, 20, 27,  8,  9, 12,  3, 10, 13, 14, 18, 17, 16, 15, 19],
  #[30, 11,  2, 25, 13, 23, 12,  7, 28,  9, 20,  1,  6,  4, 19, 15, 16, 17, 18, 14],
  #[11, 30,  2, 26, 14, 12, 23,  7,  8, 29, 21,  0,  5, 19,  4, 15, 16, 17, 18, 13],
  #[ 8,  9, 23, 22, 15,  5,  6, 12,  0,  1, 30, 11,  7, 13, 14,  4, 19, 17, 18, 16],
  #[29, 28, 12, 27, 16,  5,  6, 23, 21, 20, 10, 31,  2, 13, 14, 19,  4, 17, 18, 15],
  #[ 0,  1, 31,  3, 18, 29, 28, 30, 26, 25, 27, 22, 32, 13, 14, 15, 16, 19,  4, 17],
  #[35, 16,  2,  3, 28, 37, 18,  7, 24, 19, 10, 11, 12, 33, 14, 20,  1, 25,  6,  9],
  #[16, 35,  2,  3, 29, 18, 37,  7, 19, 24, 10, 11, 12, 13, 34, 21,  0, 26,  5,  8],
  #[13, 14, 37,  3, 30,  5,  6, 18,  8,  9, 24, 19, 12,  0,  1, 35, 16, 22,  7, 11],
  #[34, 33, 18,  3, 31,  5,  6, 37,  8,  9, 19, 24, 12, 21, 20, 15, 36, 27,  2, 10],
  #[ 0,  1, 15, 24, 23, 13, 14, 16,  8,  9, 10, 11, 19,  5,  6,  2,  7, 37, 18, 12],
  #[ 0,  1, 36, 19, 32, 34, 33, 35,  8,  9, 10, 11, 24, 26, 25, 27, 22, 17, 38,  3],
  #[ 0,  1,  2, 38,  4,  5,  6,  7, 34, 33, 36, 35, 37, 29, 28, 31, 30, 32, 23, 39]
]

private def d5Refl (i j : Fin 20) : Bool × Fin 20 :=
  let v := (d5ReflArr[i.1]!)[j.1]!
  if h : v < 20 then (false, ⟨v, h⟩)
  else if h2 : v - 20 < 20 then (true, ⟨v - 20, h2⟩)
  else (false, ⟨0, by decide⟩)

private def d5DualArr : Array (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := #[
  (-1,  1,  1,  1,  1,  0,  0,  0),
  ( 1,  1,  1,  1,  1,  0,  0,  0),
  ( 0,  0,  2,  2,  2,  0,  0,  0),
  ( 0,  0,  0,  2,  2,  0,  0,  0),
  ( 0,  0,  0,  0,  2,  0,  0,  0)
]

private def d5Dual (a : Fin 5) : Vec8Z := tupToVec8Z (d5DualArr[a.1]!)

private def d5Coords (i : Fin 20) (a : Fin 5) : ℕ :=
  (dot8Z (d5Dual a) (d5Pos i) / 4).toNat

/-- Verified simply-laced positive root system `D₅` (compact subalgebra of `e₆`). -/
def D5 : SimplyLacedPosVec8 20 5 where
  posRoots2 := d5Pos
  posRefl := d5Refl
  simple := fun a => ⟨a.1, by omega⟩
  posCoords := d5Coords
  dual := d5Dual
  dualScale := 4
  dualScale_ne := by decide
  posRoots2_inj := by decide
  posRoots2_ne_neg := by decide
  normSq_eq := by decide
  pair_div4 := by decide
  refl_spec := by decide
  simple_inj := by decide
  dual_spec := by decide
  coords_spec := by decide

/-- Dominance for `D₅` (`v ∈ D5.toRootPairing.dominantChamber D5.toBase`). -/
abbrev IsDominant (v : Vec8) : Prop := v ∈ D5.toRootPairing.dominantChamber D5.toBase

/-- Weyl-orbit membership for `W(D₅)`. -/
abbrev InOrbit (u v : Vec8) : Prop := v ∈ MulAction.orbit (↥D5.toRootPairing.weylGroup) u

lemma dom_eq_of_mem_orbit_of_isDominant {v u : Vec8} (horb : InOrbit v u) (hdom : IsDominant u) :
    D5.dom v = u :=
  D5.dom_eq_of_mem_orbit_of_mem_dominantChamber horb hdom

lemma dom_eq_self_of_isDominant {v : Vec8} (hdom : IsDominant v) :
    D5.dom v = v :=
  D5.dom_eq_self_of_mem_dominantChamber hdom

/-- Half-sum of positive roots `ρ` for `e₆` (Table 1). -/
@[expose] def ρ : Vec8 := ![0, 1, 2, 3, 4, -4, -4, 4]

/-- Half-sum of compact positive roots `ρ_k` for `D₅ ⊂ e₆`. -/
@[expose] def ρ_k : Vec8 := ![0, 1, 2, 3, 4, 0, 0, 0]

/-- Half-sum of noncompact positive roots `ρ_n` for `e₆`. -/
@[expose] def ρ_n : Vec8 := ![0, 0, 0, 0, 0, -4, -4, 4]

/-- The 5 simple roots of `D₅` as vectors in `ℝ⁸`. -/
@[expose] def α2 : Vec8 := ![ 1,  1,  0,  0,  0, 0, 0, 0]
@[expose] def α3 : Vec8 := ![-1,  1,  0,  0,  0, 0, 0, 0]
@[expose] def α4 : Vec8 := ![ 0, -1,  1,  0,  0, 0, 0, 0]
@[expose] def α5 : Vec8 := ![ 0,  0, -1,  1,  0, 0, 0, 0]
@[expose] def α6 : Vec8 := ![ 0,  0,  0, -1,  1, 0, 0, 0]

lemma posRootVec_0 : D5.posRootVec 0 = α3 := by
  ext r; rw [D5.posRootVec_apply]; fin_cases r <;> norm_num [D5, d5Pos, d5PosArr, tupToVec8Z, α3]

lemma posRootVec_1 : D5.posRootVec 1 = α2 := by
  ext r; rw [D5.posRootVec_apply]; fin_cases r <;> norm_num [D5, d5Pos, d5PosArr, tupToVec8Z, α2]

lemma posRootVec_2 : D5.posRootVec 2 = α4 := by
  ext r; rw [D5.posRootVec_apply]; fin_cases r <;> norm_num [D5, d5Pos, d5PosArr, tupToVec8Z, α4]

lemma posRootVec_3 : D5.posRootVec 3 = α5 := by
  ext r; rw [D5.posRootVec_apply]; fin_cases r <;> norm_num [D5, d5Pos, d5PosArr, tupToVec8Z, α5]

lemma posRootVec_4 : D5.posRootVec 4 = α6 := by
  ext r; rw [D5.posRootVec_apply]; fin_cases r <;> norm_num [D5, d5Pos, d5PosArr, tupToVec8Z, α6]

lemma inner8_α2 (v : Vec8) : inner8 v α2 = v 0 + v 1 := by
  simp [inner8_eq, α2]
lemma inner8_α3 (v : Vec8) : inner8 v α3 = v 1 - v 0 := by
  simp [inner8_eq, α3]; ring
lemma inner8_α4 (v : Vec8) : inner8 v α4 = v 2 - v 1 := by
  simp [inner8_eq, α4]; ring
lemma inner8_α5 (v : Vec8) : inner8 v α5 = v 3 - v 2 := by
  simp [inner8_eq, α5]; ring
lemma inner8_α6 (v : Vec8) : inner8 v α6 = v 4 - v 3 := by
  simp [inner8_eq, α6]; ring

/-- Characterization of `D₅`-dominance: `|v₀| ≤ v₁ ≤ v₂ ≤ v₃ ≤ v₄`. -/
lemma isDominant_iff (v : Vec8) :
    IsDominant v ↔ |v 0| ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3 ∧ v 3 ≤ v 4 := by
  rw [IsDominant, D5.mem_dominantChamber_iff]
  have hs0 : D5.simple 0 = 0 := rfl
  have hs1 : D5.simple 1 = 1 := rfl
  have hs2 : D5.simple 2 = 2 := rfl
  have hs3 : D5.simple 3 = 3 := rfl
  have hs4 : D5.simple 4 = 4 := rfl
  have hsimp : (∀ a : Fin 5, 0 ≤ inner8 v (D5.posRootVec (D5.simple a))) ↔
      0 ≤ inner8 v α3 ∧ 0 ≤ inner8 v α2 ∧ 0 ≤ inner8 v α4 ∧
        0 ≤ inner8 v α5 ∧ 0 ≤ inner8 v α6 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [hs0, posRootVec_0] using h 0
      · simpa [hs1, posRootVec_1] using h 1
      · simpa [hs2, posRootVec_2] using h 2
      · simpa [hs3, posRootVec_3] using h 3
      · simpa [hs4, posRootVec_4] using h 4
    · rintro ⟨h3, h2, h4, h5, h6⟩ a
      fin_cases a
      · simpa [hs0, posRootVec_0] using h3
      · simpa [hs1, posRootVec_1] using h2
      · simpa [hs2, posRootVec_2] using h4
      · simpa [hs3, posRootVec_3] using h5
      · simpa [hs4, posRootVec_4] using h6
  rw [hsimp, inner8_α3, inner8_α2, inner8_α4, inner8_α5, inner8_α6]
  constructor
  · rintro ⟨h3, h2, h4, h5, h6⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨hl, hr⟩ := abs_le.mp h1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Weyl Vector and Unconditional Lemma 1.2 for `e₆` -/

private lemma sum_d5Pos_eq :
    ∀ r : Fin 8, (∑ i : Fin 20, d5Pos i r) = tupToVec8Z (0, 4, 8, 12, 16, 0, 0, 0) r := by
  decide

private lemma d5Pos_orth_ρn :
    ∀ i : Fin 20, dot8Z (d5Pos i) (tupToVec8Z (0, 0, 0, 0, 0, -4, -4, 4)) = 0 := by
  decide

/-- The upstream `TauCeti.weylVector` of `D₅` equals `ρ_k = (0, 1, 2, 3, 4, 0, 0, 0)`. -/
lemma weylVector_D5 : TauCeti.weylVector D5.toRootPairing D5.toBase = ρ_k := by
  rw [D5.weylVector_eq]
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, D5.posRootVec_apply]
  have hsum : (∑ i : Fin 20, (D5.posRoots2 i r : ℝ) / 2) =
      ((∑ i : Fin 20, d5Pos i r : ℤ) : ℝ) / 2 := by
    rw [← Finset.sum_div]; push_cast; rfl
  rw [hsum, sum_d5Pos_eq r]
  fin_cases r <;> norm_num [tupToVec8Z, ρ_k]

lemma ρ_eq_add : ρ = ρ_k + ρ_n := by
  ext r; fin_cases r <;> norm_num [ρ, ρ_k, ρ_n]

lemma ρ_k_isDominant : IsDominant ρ_k := by
  rw [isDominant_iff]
  norm_num [ρ_k]

lemma inner8_posRootVec_ρ_n (i : Fin 20) : inner8 (D5.posRootVec i) ρ_n = 0 := by
  have hdot := congr_arg (Int.cast (R := ℝ)) (d5Pos_orth_ρn i)
  rw [dot8Z_eq_sum] at hdot
  push_cast at hdot
  have hsum : inner8 (D5.posRootVec i) ρ_n =
      (∑ r : Fin 8, (d5Pos i r : ℝ) * (tupToVec8Z (0, 0, 0, 0, 0, -4, -4, 4) r : ℝ)) / 2 := by
    rw [inner8_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [D5.posRootVec_apply]
    have hr : ρ_n r = (tupToVec8Z (0, 0, 0, 0, 0, -4, -4, 4) r : ℝ) := by
      fin_cases r <;> norm_num [ρ_n, tupToVec8Z]
    change (d5Pos i r : ℝ) / 2 * ρ_n r = _
    rw [hr]; ring
  rw [hsum, hdot, zero_div]

/-- **Lemma 1.2 (`gen prv`, arXiv:2209.15331)** proved unconditionally for `e₆`:
for any `D₅`-dominant weights `μ, ν` and any `w₁, w₂ ∈ W(D₅)`,
`‖(μ - ν)⁺ + ρ‖² ≤ ‖(w₁ μ - w₂ ν)⁺ + ρ‖²`. -/
theorem gen_prv {μ ν : Vec8} (hμ : IsDominant μ) (hν : IsDominant ν)
    (w₁ w₂ : D5.toRootPairing.weylGroup) :
    normSq8 (D5.dom (μ - ν) + ρ) ≤ normSq8 (D5.dom (w₁ • μ - w₂ • ν) + ρ) :=
  D5.gen_prv ρ_eq_add ρ_k_isDominant inner8_posRootVec_ρ_n hμ hν w₁ w₂

/-! ### Explicit Action of Simple Reflections and Orbit Helpers -/

lemma inOrbit_reflect_α2 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![-b, -a, c, d, e, f, g, h] := by
  have h1 := D5.mem_orbit_of_posRefl 1 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_1, inner8_α2] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α2]

lemma inOrbit_swap01 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![b, a, c, d, e, f, g, h] := by
  have h1 := D5.mem_orbit_of_posRefl 0 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_0, inner8_α3] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α3]

lemma inOrbit_swap12 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, c, b, d, e, f, g, h] := by
  have h1 := D5.mem_orbit_of_posRefl 2 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_2, inner8_α4] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α4]

lemma inOrbit_swap23 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, d, c, e, f, g, h] := by
  have h1 := D5.mem_orbit_of_posRefl 3 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_3, inner8_α5] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α5]

lemma inOrbit_swap34 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, c, e, d, f, g, h] := by
  have h1 := D5.mem_orbit_of_posRefl 4 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_4, inner8_α6] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α6]

lemma inOrbit_neg01 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![-a, -b, c, d, e, f, g, h] :=
  D5.mem_orbit_trans (inOrbit_swap01 a b c d e f g h) (inOrbit_reflect_α2 b a c d e f g h)

lemma inOrbit_neg12 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, -b, -c, d, e, f, g, h] := by
  refine D5.mem_orbit_trans (inOrbit_swap01 a b c d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap12 b a c d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_neg01 b c a d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap12 (-b) (-c) a d e f g h) ?_
  exact inOrbit_swap01 (-b) a (-c) d e f g h

lemma inOrbit_neg23 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, -c, -d, e, f, g, h] := by
  refine D5.mem_orbit_trans (inOrbit_swap12 a b c d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap23 a c b d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_neg12 a c d b e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap23 a (-c) (-d) b e f g h) ?_
  exact inOrbit_swap12 a (-c) b (-d) e f g h

lemma inOrbit_neg34 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, c, -d, -e, f, g, h] := by
  refine D5.mem_orbit_trans (inOrbit_swap23 a b c d e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap34 a b d c e f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_neg23 a b d e c f g h) ?_
  refine D5.mem_orbit_trans (inOrbit_swap34 a b (-d) (-e) c f g h) ?_
  exact inOrbit_swap23 a b (-d) c (-e) f g h

lemma inOrbit_neg0123 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![-a, -b, -c, -d, e, f, g, h] :=
  D5.mem_orbit_trans (inOrbit_neg01 a b c d e f g h) (inOrbit_neg23 (-a) (-b) c d e f g h)

lemma inOrbit_neg1234 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, -b, -c, -d, -e, f, g, h] :=
  D5.mem_orbit_trans (inOrbit_neg12 a b c d e f g h) (inOrbit_neg34 a (-b) (-c) d e f g h)

/-! ### Highest Weights and Schmid Modules for `e₆` (Table 2) -/

/-- `k`-dominant integral highest weights `λ` for `e₆` (Table 2). -/
structure IsHighestWeight (lam : Vec8) : Prop where
  coord67 : lam 6 = lam 5
  coord8 : lam 7 = -lam 5
  dom : IsDominant lam
  diff_int : ∀ i j : Fin 5, ∃ z : ℤ, lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩ = z
  half_int : ∀ i : Fin 5, ∃ z : ℤ, 2 * lam ⟨i.1, by omega⟩ = z

lemma IsHighestWeight.vec_eq {lam : Vec8} (h : IsHighestWeight lam) :
    lam = ![lam 0, lam 1, lam 2, lam 3, lam 4, lam 5, lam 5, -lam 5] := by
  ext i
  fin_cases i <;> simp [h.coord67, h.coord8]

lemma IsHighestWeight.dom_coords {lam : Vec8} (h : IsHighestWeight lam) :
    |lam 0| ≤ lam 1 ∧ lam 1 ≤ lam 2 ∧ lam 2 ≤ lam 3 ∧ lam 3 ≤ lam 4 :=
  (isDominant_iff lam).mp h.dom

lemma IsHighestWeight.sum01_int {lam : Vec8} (h : IsHighestWeight lam) :
    ∃ z : ℤ, lam 0 + lam 1 = z := by
  obtain ⟨z1, hz1⟩ := h.diff_int ⟨1, by omega⟩ ⟨0, by omega⟩
  obtain ⟨z2, hz2⟩ := h.half_int ⟨0, by omega⟩
  change lam 1 - lam 0 = z1 at hz1
  change 2 * lam 0 = z2 at hz2
  refine ⟨z1 + z2, ?_⟩
  push_cast
  linarith

lemma IsHighestWeight.sum01_ge_one_of_ne_zero {lam : Vec8} (h : IsHighestWeight lam)
    (hne : lam 0 + lam 1 ≠ 0) : 1 ≤ lam 0 + lam 1 := by
  have hge0 : 0 ≤ lam 0 + lam 1 := by
    have := (_root_.abs_le.mp h.dom_coords.1).1; linarith
  obtain ⟨z, hz⟩ := h.sum01_int
  have hz_pos : (0 : ℤ) < z := by
    have hgt : (0 : ℝ) < (z : ℝ) := by
      rw [← hz]; exact lt_of_le_of_ne hge0 (Ne.symm hne)
    exact Int.cast_pos.mp hgt
  have hz_ge1 : (1 : ℤ) ≤ z := by omega
  have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
  linarith

lemma IsHighestWeight.diff_ge_one_of_lt {lam : Vec8} (h : IsHighestWeight lam)
    {i j : Fin 5} (hlt : lam ⟨i.1, by omega⟩ < lam ⟨j.1, by omega⟩) :
    1 ≤ lam ⟨j.1, by omega⟩ - lam ⟨i.1, by omega⟩ := by
  obtain ⟨z, hz⟩ := h.diff_int j i
  have hz_pos : (0 : ℤ) < z := by
    have : (0 : ℝ) < (z : ℝ) := by linarith
    exact Int.cast_pos.mp this
  have hz_ge1 : (1 : ℤ) ≤ z := by omega
  have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
  linarith

lemma IsHighestWeight.ge_half_of_pos {lam : Vec8} (h : IsHighestWeight lam)
    {i : Fin 5} (hpos : 0 < lam ⟨i.1, by omega⟩) :
    (1 : ℝ) / 2 ≤ lam ⟨i.1, by omega⟩ := by
  obtain ⟨z, hz⟩ := h.half_int i
  have hz_pos : (0 : ℤ) < z := by
    have : (0 : ℝ) < (z : ℝ) := by linarith
    exact Int.cast_pos.mp this
  have hz_ge1 : (1 : ℤ) ≤ z := by omega
  have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
  linarith

lemma IsHighestWeight.ge_one_of_zero_lt {lam : Vec8} (h : IsHighestWeight lam)
    {i j : Fin 5} (hzero : lam ⟨i.1, by omega⟩ = 0) (hpos : 0 < lam ⟨j.1, by omega⟩) :
    1 ≤ lam ⟨j.1, by omega⟩ := by
  have := h.diff_ge_one_of_lt (i := i) (j := j) (by linarith)
  linarith

/-- Basic Schmid modules `s₁` and `s₂` for `e₆` (Table 2). -/
@[expose] noncomputable def s1 : Vec8 := ![1/2, 1/2, 1/2, 1/2, 1/2, -1/2, -1/2, 1/2]
@[expose] def s2 : Vec8 := ![0, 0, 0, 0, 1, -1, -1, 1]

/-- General Schmid module `s_{a,b} = a s₁ + b s₂` for `e₆`. -/
@[expose] noncomputable def schmid (a b : ℕ) : Vec8 := (a : ℝ) • s1 + (b : ℝ) • s2

/-- Level of a Schmid module `s_{a,b}`: `a + 2b`. -/
@[expose] def level (a b : ℕ) : ℕ := a + 2 * b

lemma schmid_1_0 : schmid 1 0 = s1 := by ext i; simp [schmid]

lemma schmid_0_1 : schmid 0 1 = s2 := by ext i; simp [schmid]

lemma schmid_add (a₁ b₁ a₂ b₂ : ℕ) :
    schmid (a₁ + a₂) (b₁ + b₂) = schmid a₁ b₁ + schmid a₂ b₂ := by
  ext i; simp [schmid, Nat.cast_add]; ring

lemma schmid_vec (a b : ℕ) :
    schmid a b = ![(a : ℝ) / 2, (a : ℝ) / 2, (a : ℝ) / 2, (a : ℝ) / 2,
      (a : ℝ) / 2 + b, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b] := by
  ext i; fin_cases i <;> simp [schmid, s1, s2] <;> ring

lemma isHighestWeight_schmid (a b : ℕ) : IsHighestWeight (schmid a b) := by
  rw [schmid_vec]
  refine
    { coord67 := by simp
      coord8 := by simp; ring
      dom := (isDominant_iff _).mpr ?_
      diff_int := ?_
      half_int := ?_ }
  · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    rw [abs_of_nonneg (by linarith)]
  · intro i j
    have h0 : ∀ k : Fin 5, ∃ z : ℤ,
        ![(a : ℝ) / 2, (a : ℝ) / 2, (a : ℝ) / 2, (a : ℝ) / 2,
          (a : ℝ) / 2 + b, -(a : ℝ) / 2 - b, -(a : ℝ) / 2 - b, (a : ℝ) / 2 + b]
          ⟨k.1, by omega⟩ - (a : ℝ) / 2 = z := by
      intro k
      fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨(b : ℤ), by simp⟩
    obtain ⟨zi, hzi⟩ := h0 i
    obtain ⟨zj, hzj⟩ := h0 j
    exact ⟨zi - zj, by push_cast; linarith⟩
  · intro i
    fin_cases i
    · exact ⟨(a : ℤ), by simp; ring⟩
    · exact ⟨(a : ℤ), by simp; ring⟩
    · exact ⟨(a : ℤ), by simp; ring⟩
    · exact ⟨(a : ℤ), by simp; ring⟩
    · exact ⟨(a : ℤ) + 2 * (b : ℤ), by simp; ring⟩

/-- Non-vacuity witness for `E6.IsHighestWeight`. -/
example : IsHighestWeight (schmid 1 1) := isHighestWeight_schmid 1 1

/-! ### Preservation of `IsHighestWeight` under `(λ - s_{a,b})⁺` -/

private def InLattice (v : Vec8) : Prop :=
  v 6 = v 5 ∧ v 7 = -v 5 ∧ ∀ a : Fin 5, ∃ z : ℤ, inner8 v (D5.posRootVec (D5.simple a)) = z

private lemma d5Pos_tail_zero :
    ∀ i : Fin 20, d5Pos i 5 = 0 ∧ d5Pos i 6 = 0 ∧ d5Pos i 7 = 0 := by
  decide

private lemma inner8_inLattice_posRoot {v : Vec8} (hv : InLattice v) (i : Fin 20) :
    ∃ z : ℤ, inner8 v (D5.posRootVec i) = z := by
  have heq : D5.posRootVec i =
      ∑ a : Fin 5, (D5.posCoords i a : ℝ) • D5.posRootVec (D5.simple a) := by
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, D5.posRootVec_apply]
    have hsp := congr_arg (Int.cast (R := ℝ)) (D5.coords_spec i r)
    push_cast at hsp
    rw [hsp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [heq]
  have hlin : ∀ s : Finset (Fin 5),
      inner8 v (∑ a ∈ s, (D5.posCoords i a : ℝ) • D5.posRootVec (D5.simple a)) =
        ∑ a ∈ s, (D5.posCoords i a : ℝ) * inner8 v (D5.posRootVec (D5.simple a)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [inner8_def]
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, inner8_comm, inner8_add_left,
        inner8_comm _ v, inner8_comm _ v, ih, inner8_smul_right]
  rw [hlin]
  choose z hz using hv.2.2
  refine ⟨∑ a : Fin 5, (D5.posCoords i a : ℤ) * z a, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun a _ => by rw [hz a]

private lemma inLattice_weylGroup_smul (w : D5.toRootPairing.weylGroup) {v : Vec8}
    (hv : InLattice v) : InLattice (w • v) := by
  rcases w with ⟨g, hg⟩
  change InLattice (g • v)
  refine RootPairing.weylGroup.induction (P := D5.toRootPairing)
    (pred := fun g _ => ∀ v, InLattice v → InLattice (g • v)) ?_ ?_ ?_ hg v hv
  · intro p v hv
    change InLattice (D5.toRootPairing.reflection p v)
    rw [D5.toRootPairing_reflection_apply]
    have htail : D5.rootVec p 5 = 0 ∧ D5.rootVec p 6 = 0 ∧ D5.rootVec p 7 = 0 := by
      rcases p with ⟨b, i⟩
      have ht := d5Pos_tail_zero i
      cases b
      · rw [D5.rootVec_false, D5.posRootVec_apply, D5.posRootVec_apply, D5.posRootVec_apply]
        change (d5Pos i 5 : ℝ) / 2 = 0 ∧ (d5Pos i 6 : ℝ) / 2 = 0 ∧ (d5Pos i 7 : ℝ) / 2 = 0
        simp [ht.1, ht.2.1, ht.2.2]
      · rw [D5.rootVec_true, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
          D5.posRootVec_apply, D5.posRootVec_apply, D5.posRootVec_apply]
        change -((d5Pos i 5 : ℝ) / 2) = 0 ∧ -((d5Pos i 6 : ℝ) / 2) = 0 ∧
          -((d5Pos i 7 : ℝ) / 2) = 0
        simp [ht.1, ht.2.1, ht.2.2]
    refine ⟨?_, ?_, ?_⟩
    · simp [htail.1, htail.2.1, hv.1]
    · simp [htail.1, htail.2.2, hv.2.1]
    · intro a
      rw [inner8_sub_left, inner8_smul_left]
      obtain ⟨z1, hz1⟩ := hv.2.2 a
      rcases p with ⟨b, i⟩
      obtain ⟨z2, hz2⟩ := inner8_inLattice_posRoot hv i
      cases b
      · rw [D5.rootVec_false, D5.inner8_posRootVec_eq (D5.simple a) i]
        refine ⟨z1 - z2 * (dot8Z (D5.posRoots2 i) (D5.posRoots2 (D5.simple a)) / 4), ?_⟩
        rw [hz1, hz2]; push_cast; ring
      · rw [D5.rootVec_true, inner8_neg_right, inner8_neg_left,
          D5.inner8_posRootVec_eq (D5.simple a) i]
        refine ⟨z1 - z2 * (dot8Z (D5.posRoots2 i) (D5.posRoots2 (D5.simple a)) / 4), ?_⟩
        rw [hz1, hz2]; push_cast; ring
  · intro v hv; rwa [one_smul]
  · intro a c _ _ ha hc v hv
    rw [mul_smul]
    exact ha _ (hc _ hv)

private lemma inLattice_of_isHighestWeight {lam : Vec8} (h : IsHighestWeight lam) :
    InLattice lam := by
  refine ⟨h.coord67, h.coord8, ?_⟩
  intro a
  fin_cases a
  · change ∃ z : ℤ, inner8 lam (D5.posRootVec 0) = z
    rw [posRootVec_0, inner8_α3]; exact h.diff_int ⟨1, by omega⟩ ⟨0, by omega⟩
  · change ∃ z : ℤ, inner8 lam (D5.posRootVec 1) = z
    rw [posRootVec_1, inner8_α2]; exact h.sum01_int
  · change ∃ z : ℤ, inner8 lam (D5.posRootVec 2) = z
    rw [posRootVec_2, inner8_α4]; exact h.diff_int ⟨2, by omega⟩ ⟨1, by omega⟩
  · change ∃ z : ℤ, inner8 lam (D5.posRootVec 3) = z
    rw [posRootVec_3, inner8_α5]; exact h.diff_int ⟨3, by omega⟩ ⟨2, by omega⟩
  · change ∃ z : ℤ, inner8 lam (D5.posRootVec 4) = z
    rw [posRootVec_4, inner8_α6]; exact h.diff_int ⟨4, by omega⟩ ⟨3, by omega⟩

private lemma isHighestWeight_of_inLattice_of_dom {v : Vec8}
    (hlat : InLattice v) (hdom : IsDominant v) : IsHighestWeight v := by
  have hs0 : D5.simple 0 = 0 := rfl
  have hs1 : D5.simple 1 = 1 := rfl
  have hs2 : D5.simple 2 = 2 := rfl
  have hs3 : D5.simple 3 = 3 := rfl
  have hs4 : D5.simple 4 = 4 := rfl
  have hz3 : ∃ z : ℤ, v 1 - v 0 = z := by
    simpa [hs0, posRootVec_0, inner8_α3] using hlat.2.2 0
  have hz2 : ∃ z : ℤ, v 0 + v 1 = z := by
    simpa [hs1, posRootVec_1, inner8_α2] using hlat.2.2 1
  have hz4 : ∃ z : ℤ, v 2 - v 1 = z := by
    simpa [hs2, posRootVec_2, inner8_α4] using hlat.2.2 2
  have hz5 : ∃ z : ℤ, v 3 - v 2 = z := by
    simpa [hs3, posRootVec_3, inner8_α5] using hlat.2.2 3
  have hz6 : ∃ z : ℤ, v 4 - v 3 = z := by
    simpa [hs4, posRootVec_4, inner8_α6] using hlat.2.2 4
  obtain ⟨z2, hz2⟩ := hz2; obtain ⟨z3, hz3⟩ := hz3; obtain ⟨z4, hz4⟩ := hz4
  obtain ⟨z5, hz5⟩ := hz5; obtain ⟨z6, hz6⟩ := hz6
  refine ⟨hlat.1, hlat.2.1, hdom, ?_, ?_⟩
  · intro i j
    have h0 : ∀ k : Fin 5, ∃ z : ℤ, v ⟨k.1, by omega⟩ - v 0 = z := by
      intro k
      fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨z3, by simpa using hz3⟩
      · exact ⟨z3 + z4, by simp; linarith⟩
      · exact ⟨z3 + z4 + z5, by simp; linarith⟩
      · exact ⟨z3 + z4 + z5 + z6, by simp; linarith⟩
    obtain ⟨zi, hzi⟩ := h0 i
    obtain ⟨zj, hzj⟩ := h0 j
    exact ⟨zi - zj, by push_cast; linarith⟩
  · intro i
    fin_cases i
    · exact ⟨z2 - z3, by simp; linarith⟩
    · exact ⟨z2 + z3, by simp; linarith⟩
    · exact ⟨z2 + z3 + 2 * z4, by simp; linarith⟩
    · exact ⟨z2 + z3 + 2 * z4 + 2 * z5, by simp; linarith⟩
    · exact ⟨z2 + z3 + 2 * z4 + 2 * z5 + 2 * z6, by simp; linarith⟩

/-- If `λ` is an `e₆` highest weight, then `(λ - s_{a,b})⁺` is also an `e₆` highest weight. -/
lemma isHighestWeight_dom_sub_schmid {lam : Vec8} (h : IsHighestWeight lam) (a b : ℕ) :
    IsHighestWeight (D5.dom (lam - schmid a b)) := by
  have hl1 := inLattice_of_isHighestWeight h
  have hl2 := inLattice_of_isHighestWeight (isHighestWeight_schmid a b)
  have hlat : InLattice (lam - schmid a b) := by
    refine ⟨by simp [hl1.1, hl2.1], by simp [hl1.2.1, hl2.2.1]; ring, ?_⟩
    intro idx
    obtain ⟨z1, hz1⟩ := hl1.2.2 idx
    obtain ⟨z2, hz2⟩ := hl2.2.2 idx
    exact ⟨z1 - z2, by rw [inner8_sub_left]; push_cast; linarith⟩
  rcases D5.dom_mem_orbit (lam - schmid a b) with ⟨w, hw⟩
  dsimp only at hw
  have hlat' : InLattice (D5.dom (lam - schmid a b)) := by
    rw [← hw]
    exact inLattice_weylGroup_smul w hlat
  exact isHighestWeight_of_inLattice_of_dom hlat' (D5.dom_mem_dominantChamber _)

end

end Papers.arxiv_2209_15331.E6
