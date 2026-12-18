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
# Setup for `e₇` (Tables 1 and 2 of arXiv:2209.15331)

This module constructs the compact root system `E₆ ⊂ e₇` inside `ℝ⁸` as a genuine Mathlib
`RootPairing`, proves that
`TauCeti.weylVector E6k.toRootPairing E6k.toBase = (0, 1, 2, 3, 4, -4, -4, 4)`, proves
**Lemma 1.2** (`gen_prv`) unconditionally for `e₇`, and defines `k`-dominant integral highest
weights `IsHighestWeight`, basic Schmid modules `s1, s2, s3`, and general Schmid modules
`schmid a b c = a • s1 + b • s2 + c • s3`.
-/

namespace Papers.arxiv_2209_15331.E7

public section

/-! ### Compact Root System `E₆` of `e₇` -/

private def e6kPosArr : Array (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := #[
  ( 1, -1, -1, -1, -1, -1, -1,  1),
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
  ( 0,  0,  0,  2,  2,  0,  0,  0),
  (-1, -1, -1, -1,  1, -1, -1,  1),
  (-1, -1, -1,  1, -1, -1, -1,  1),
  (-1, -1,  1, -1, -1, -1, -1,  1),
  (-1, -1,  1,  1,  1, -1, -1,  1),
  (-1,  1, -1, -1, -1, -1, -1,  1),
  (-1,  1, -1,  1,  1, -1, -1,  1),
  (-1,  1,  1, -1,  1, -1, -1,  1),
  (-1,  1,  1,  1, -1, -1, -1,  1),
  ( 1, -1, -1,  1,  1, -1, -1,  1),
  ( 1, -1,  1, -1,  1, -1, -1,  1),
  ( 1, -1,  1,  1, -1, -1, -1,  1),
  ( 1,  1, -1, -1,  1, -1, -1,  1),
  ( 1,  1, -1,  1, -1, -1, -1,  1),
  ( 1,  1,  1, -1, -1, -1, -1,  1),
  ( 1,  1,  1,  1,  1, -1, -1,  1)
]

private def e6kPos (i : Fin 36) : Vec8Z := tupToVec8Z (e6kPosArr[i.1]!)

private def e6kReflArr : Array (Array Nat) := #[
  #[36, 25,  2,  3,  4,  5, 23,  7, 34, 22, 10, 11, 33, 31, 21, 15, 16, 32,
    18, 30, 29, 14,  9,  6, 24,  1, 26, 27, 28, 20, 19, 13, 17, 12,  8, 35],
  #[25, 37,  2,  6,  4,  5,  3,  8,  7, 11, 12,  9, 10, 13, 16, 17, 14, 15,
    18, 19, 20, 21, 22, 23, 24,  0, 29, 30, 31, 26, 27, 28, 32, 33, 34, 35],
  #[ 0,  1, 38,  7,  4,  5,  8,  3,  6, 12, 11, 10,  9, 13, 17, 16, 15, 14,
    18, 19, 20, 32, 33, 34, 35, 25, 26, 27, 28, 29, 30, 31, 21, 22, 23, 24],
  #[ 0,  6,  7, 39, 11,  5,  1,  2,  8,  9, 10,  4, 13, 12, 14, 15, 18, 19,
    16, 17, 20, 21, 22, 25, 26, 23, 24, 27, 28, 29, 32, 33, 30, 31, 34, 35],
  #[ 0,  1,  2, 11, 40, 18,  9, 10, 12,  6,  7,  3,  8, 13, 14, 15, 16, 17,
     5, 20, 19, 21, 23, 22, 24, 25, 27, 26, 28, 30, 29, 31, 32, 34, 33, 35],
  #[ 0,  1,  2,  3, 18, 41,  6,  7,  8, 14, 15, 16, 17, 19,  9, 10, 11, 12,
     4, 13, 20, 22, 21, 23, 24, 25, 26, 28, 27, 29, 31, 30, 33, 32, 34, 35],
  #[23, 39,  8, 37,  9,  5, 42,  7,  2,  4, 13, 11, 12, 10, 18, 19, 16, 17,
    14, 15, 20, 21, 22,  0, 29, 25, 26, 32, 33, 24, 30, 31, 27, 28, 34, 35],
  #[ 0,  8, 39, 38, 10,  5,  6, 43,  1, 13,  4, 11, 12,  9, 19, 18, 16, 17,
    15, 14, 20, 30, 31, 23, 24, 34, 35, 27, 28, 29, 21, 22, 32, 33, 25, 26],
  #[34, 43, 42,  3, 12,  5, 38, 37, 44,  9, 10, 13,  4, 11, 14, 15, 19, 18,
    17, 16, 20, 27, 28, 23, 24, 25, 26, 21, 22, 35, 30, 31, 32, 33,  0, 29],
  #[22, 47, 12,  3, 42, 14, 40, 13,  8, 45, 10, 37,  2,  7,  5, 20, 16, 17,
    18, 19, 15, 21,  0, 23, 30, 25, 32, 27, 34, 29, 24, 31, 26, 33, 28, 35],
  #[ 0, 12, 47,  3, 43, 15, 13, 40,  8,  9, 46, 38,  1,  6, 20,  5, 16, 17,
    18, 19, 14, 29, 22, 31, 24, 33, 26, 35, 28, 21, 30, 23, 32, 25, 34, 27],
  #[ 0,  9, 10, 40, 39, 16,  6,  7, 13,  1,  2, 47, 12,  8, 14, 15,  5, 20,
    18, 19, 17, 21, 25, 23, 27, 22, 26, 24, 28, 32, 30, 34, 29, 33, 31, 35],
  #[33, 46, 45, 13, 44, 17,  6,  7, 40, 38, 37, 11, 48,  3, 14, 15, 20,  5,
    18, 19, 16, 26, 22, 28, 24, 25, 21, 27, 23, 29, 35, 31, 32,  0, 34, 30],
  #[31,  1,  2, 48,  4, 19, 46, 45, 47, 43, 42, 44, 39, 49, 14, 15, 16, 17,
    20,  5, 18, 24, 22, 23, 21, 28, 26, 27, 25, 29, 30,  0, 35, 33, 34, 32],
  #[21, 52, 17,  3,  4, 45, 54, 19,  8, 41, 20, 11, 12, 13, 50, 15, 37,  2,
    42,  7, 10,  0, 22, 23, 31, 25, 33, 34, 28, 29, 30, 24, 32, 26, 27, 35],
  #[ 0, 17, 52,  3,  4, 46, 19, 54,  8, 20, 41, 11, 12, 13, 14, 51, 38,  1,
    43,  6,  9, 21, 29, 30, 24, 32, 26, 27, 35, 22, 23, 31, 25, 33, 34, 28],
  #[ 0, 14, 15, 54,  4, 47,  6,  7, 19,  9, 10, 41, 20, 13,  1,  2, 52, 17,
    39,  8, 12, 25, 22, 23, 28, 21, 26, 27, 24, 33, 34, 31, 32, 29, 30, 35],
  #[32, 51, 50, 19,  4, 48,  6,  7, 54,  9, 10, 20, 41, 13, 38, 37, 16, 53,
    44,  3, 11, 21, 26, 27, 24, 25, 22, 23, 28, 29, 30, 35,  0, 33, 34, 31],
  #[ 0,  1,  2, 16, 41, 40, 14, 15, 17,  9, 10, 11, 12, 20,  6,  7,  3,  8,
    54, 19, 13, 23, 22, 21, 24, 25, 28, 27, 26, 31, 30, 29, 34, 33, 32, 35],
  #[30,  1,  2, 53, 20, 49, 51, 50, 52,  9, 10, 11, 12, 41, 43, 42, 44, 39,
    18, 55,  4, 21, 24, 23, 22, 27, 26, 25, 28, 29,  0, 31, 32, 35, 34, 33],
  #[29,  1,  2,  3, 55,  5,  6,  7,  8, 51, 50, 53, 52, 54, 46, 45, 48, 47,
    49, 40, 56, 21, 22, 24, 23, 26, 25, 27, 28,  0, 30, 31, 32, 33, 35, 34],
  #[50,  1, 32,  3,  4, 58,  6, 30, 27,  9, 29, 11, 26, 24, 36, 15, 61, 17,
    59, 19, 20, 57, 41, 54, 13, 52, 12,  8, 28, 10,  7, 31,  2, 33, 34, 35],
  #[45,  1, 33,  3, 59, 21,  6, 31, 28, 36, 10, 61, 12, 13, 14, 29, 16, 26,
    18, 24, 20,  5, 58, 40, 19, 47, 17, 27,  8, 15, 30,  7, 32,  2, 34, 35],
  #[42,  1, 34, 61, 22,  5, 36,  7,  8,  9, 31, 11, 28, 13, 14, 30, 16, 27,
    21, 19, 24, 18,  4, 59, 20, 39, 26, 17, 12, 29, 15, 10, 32, 33,  2, 35],
  #[ 0,  1, 35, 62,  4,  5, 65,  7,  8, 66, 10, 63, 12, 57, 67, 15, 64, 17,
    18, 58, 59, 49, 55, 56, 60, 25, 39, 47, 52, 42, 45, 50, 32, 33, 34,  2],
  #[37, 36,  2, 23,  4,  5,  6, 34,  8,  9, 33, 22, 12, 28, 14, 32, 21, 17,
    18, 27, 26, 16, 11,  3, 24, 61, 20, 19, 13, 29, 30, 31, 15, 10,  7, 35],
  #[ 0, 65,  2, 24, 63,  5,  6, 35,  8, 68, 10, 11, 57, 13, 69, 15, 16, 58,
    64, 19, 61, 48, 53, 23,  3, 56, 62, 40, 54, 37, 30, 31, 45, 50, 34,  7],
  #[ 0, 66,  2,  3, 26, 64, 68,  7, 57,  9, 35, 24, 12, 13, 70, 15, 16, 59,
    18, 61, 20, 44, 22, 53, 11, 55,  4, 63, 41, 29, 37, 31, 42, 33, 50, 10],
  #[ 0, 67,  2,  3,  4, 27, 69,  7, 58, 70, 10, 11, 59, 61, 14, 35, 24, 17,
    26, 19, 20, 21, 44, 48, 16, 49, 18,  5, 64, 29, 30, 37, 32, 42, 45, 15],
  #[56, 26,  2,  3, 66,  5, 24,  7, 35,  9, 57, 68, 12, 13, 14, 58, 69, 17,
    67, 19, 36, 46, 51, 23,  6, 25,  1, 27, 28, 65, 40, 54, 47, 52, 34,  8],
  #[55, 27,  2, 68, 29, 67,  6, 57,  8, 24, 10, 11, 35, 13, 14, 59, 70, 17,
    18, 36, 20, 43, 22, 51,  9, 25, 26,  1, 28,  4, 66, 41, 39, 33, 52, 12],
  #[49, 28,  2, 69,  4, 30,  6, 58,  8,  9, 59, 70, 12, 36, 24, 15, 16, 35,
    29, 19, 20, 21, 43, 46, 14, 25, 26, 27,  1, 18,  5, 67, 32, 39, 47, 17],
  #[53,  1, 57, 30,  4, 69, 27,  7,  8, 26, 10, 29, 12, 35, 14, 61, 16, 36,
    70, 19, 20, 38, 22, 23, 24, 51,  9,  6, 28, 11,  3, 31, 68, 41, 54, 13],
  #[48,  1, 58, 31, 70, 32, 28,  7,  8,  9, 61, 11, 36, 13, 26, 15, 29, 17,
    18, 35, 20, 21, 38, 23, 24, 46, 14, 27,  6, 16, 30,  3,  5, 69, 40, 19],
  #[44,  1, 59,  3, 33,  5,  6, 61, 36, 28, 10, 31, 12, 13, 27, 15, 30, 17,
    32, 19, 35, 21, 22, 38, 24, 43, 26, 14,  9, 29, 16, 11, 18,  4, 70, 20],
  #[ 0,  1, 60,  3,  4,  5,  6, 62, 65,  9, 63, 11, 66, 68, 14, 64, 16, 67,
    18, 69, 70, 21, 22, 23, 38, 25, 43, 46, 51, 44, 48, 53, 49, 55, 56, 71]
]

private def e6kRefl (i j : Fin 36) : Bool × Fin 36 :=
  let v := (e6kReflArr[i.1]!)[j.1]!
  if h : v < 36 then (false, ⟨v, h⟩)
  else if h2 : v - 36 < 36 then (true, ⟨v - 36, h2⟩)
  else (false, ⟨0, by decide⟩)

private def e6kDualArr : Array (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := #[
  ( 0,  0,  0,  0,  0, -4, -4,  4),
  (-3,  3,  3,  3,  3, -5, -5,  5),
  ( 3,  3,  3,  3,  3, -3, -3,  3),
  ( 0,  0,  6,  6,  6, -6, -6,  6),
  ( 0,  0,  0,  6,  6, -4, -4,  4),
  ( 0,  0,  0,  0,  6, -2, -2,  2)
]

private def e6kDual (a : Fin 6) : Vec8Z := tupToVec8Z (e6kDualArr[a.1]!)

private def e6kCoords (i : Fin 36) (a : Fin 6) : ℕ :=
  (dot8Z (e6kDual a) (e6kPos i) / 12).toNat

private lemma e6k_posRoots2_inj :
    ∀ i j : Fin 36, (∀ r : Fin 8, e6kPos i r = e6kPos j r) → i = j := by decide

private lemma e6k_posRoots2_ne_neg :
    ∀ i j : Fin 36, ¬ ∀ r : Fin 8, e6kPos i r = -e6kPos j r := by decide

private lemma e6k_normSq_eq :
    ∀ i : Fin 36, dot8Z (e6kPos i) (e6kPos i) = 8 := by decide

private lemma e6k_pair_div4 :
    ∀ i j : Fin 36, dot8Z (e6kPos j) (e6kPos i) % 4 = 0 := by decide

private lemma e6k_refl_spec :
    ∀ i j : Fin 36, ∀ r : Fin 8,
      e6kPos j r - (dot8Z (e6kPos j) (e6kPos i) / 4) * e6kPos i r =
        if (e6kRefl i j).1 then -e6kPos (e6kRefl i j).2 r else e6kPos (e6kRefl i j).2 r := by
  decide

private lemma e6k_dual_spec :
    ∀ a b : Fin 6, dot8Z (e6kDual a) (e6kPos ⟨b.1, by omega⟩) = if a = b then 12 else 0 := by
  decide

private lemma e6k_coords_spec :
    ∀ i : Fin 36, ∀ r : Fin 8,
      e6kPos i r = ∑ a : Fin 6, (e6kCoords i a : ℤ) * e6kPos ⟨a.1, by omega⟩ r := by
  decide

/-- Verified simply-laced positive root system `E₆` (compact subalgebra of `e₇`). -/
def E6k : SimplyLacedPosVec8 36 6 where
  posRoots2 := e6kPos
  posRefl := e6kRefl
  simple := fun a => ⟨a.1, by omega⟩
  posCoords := e6kCoords
  dual := e6kDual
  dualScale := 12
  dualScale_ne := by decide
  posRoots2_inj := e6k_posRoots2_inj
  posRoots2_ne_neg := e6k_posRoots2_ne_neg
  normSq_eq := e6k_normSq_eq
  pair_div4 := e6k_pair_div4
  refl_spec := e6k_refl_spec
  simple_inj := by decide
  dual_spec := e6k_dual_spec
  coords_spec := e6k_coords_spec

/-- Dominance for `E₆` (`v ∈ E6k.toRootPairing.dominantChamber E6k.toBase`). -/
abbrev IsDominant (v : Vec8) : Prop := v ∈ E6k.toRootPairing.dominantChamber E6k.toBase

/-- Weyl-orbit membership for `W(E₆)`. -/
abbrev InOrbit (u v : Vec8) : Prop := v ∈ MulAction.orbit (↥E6k.toRootPairing.weylGroup) u

lemma dom_eq_of_mem_orbit_of_isDominant {v u : Vec8} (horb : InOrbit v u) (hdom : IsDominant u) :
    E6k.dom v = u :=
  E6k.dom_eq_of_mem_orbit_of_mem_dominantChamber horb hdom

lemma dom_eq_self_of_isDominant {v : Vec8} (hdom : IsDominant v) :
    E6k.dom v = v :=
  E6k.dom_eq_self_of_mem_dominantChamber hdom

/-- Half-sum of positive roots `ρ` for `e₇` (Table 1). -/
@[expose] noncomputable def ρ : Vec8 := ![0, 1, 2, 3, 4, 5, -17/2, 17/2]

/-- Half-sum of compact positive roots `ρ_k` for `E₆ ⊂ e₇`. -/
@[expose] def ρ_k : Vec8 := ![0, 1, 2, 3, 4, -4, -4, 4]

/-- Half-sum of noncompact positive roots `ρ_n` for `e₇`. -/
@[expose] noncomputable def ρ_n : Vec8 := ![0, 0, 0, 0, 0, 9, -9/2, 9/2]

/-- The 6 simple roots of `E₆` as vectors in `ℝ⁸`. -/
@[expose] noncomputable def α1 : Vec8 := ![ 1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2]
@[expose] def α2 : Vec8 := ![ 1,  1,  0,  0,  0, 0, 0, 0]
@[expose] def α3 : Vec8 := ![-1,  1,  0,  0,  0, 0, 0, 0]
@[expose] def α4 : Vec8 := ![ 0, -1,  1,  0,  0, 0, 0, 0]
@[expose] def α5 : Vec8 := ![ 0,  0, -1,  1,  0, 0, 0, 0]
@[expose] def α6 : Vec8 := ![ 0,  0,  0, -1,  1, 0, 0, 0]

lemma posRootVec_0 : E6k.posRootVec 0 = α1 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α1]

lemma posRootVec_1 : E6k.posRootVec 1 = α3 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α3]

lemma posRootVec_2 : E6k.posRootVec 2 = α2 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α2]

lemma posRootVec_3 : E6k.posRootVec 3 = α4 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α4]

lemma posRootVec_4 : E6k.posRootVec 4 = α5 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α5]

lemma posRootVec_5 : E6k.posRootVec 5 = α6 := by
  ext r; rw [E6k.posRootVec_apply]
  fin_cases r <;> norm_num [E6k, e6kPos, e6kPosArr, tupToVec8Z, α6]

lemma inner8_α1 (v : Vec8) :
    inner8 v α1 = (v 0 - v 1 - v 2 - v 3 - v 4 - v 5 - v 6 + v 7) / 2 := by
  simp [inner8_eq, α1]; ring
lemma inner8_α2 (v : Vec8) : inner8 v α2 = v 0 + v 1 := by simp [inner8_eq, α2]
lemma inner8_α3 (v : Vec8) : inner8 v α3 = v 1 - v 0 := by simp [inner8_eq, α3]; ring
lemma inner8_α4 (v : Vec8) : inner8 v α4 = v 2 - v 1 := by simp [inner8_eq, α4]; ring
lemma inner8_α5 (v : Vec8) : inner8 v α5 = v 3 - v 2 := by simp [inner8_eq, α5]; ring
lemma inner8_α6 (v : Vec8) : inner8 v α6 = v 4 - v 3 := by simp [inner8_eq, α6]; ring

/-- Characterization of `E₆`-dominance. -/
lemma isDominant_iff (v : Vec8) :
    IsDominant v ↔
      |v 0| ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3 ∧ v 3 ≤ v 4 ∧
      0 ≤ (v 0 - v 1 - v 2 - v 3 - v 4 - v 5 - v 6 + v 7) / 2 := by
  rw [IsDominant, E6k.mem_dominantChamber_iff]
  have hs0 : E6k.simple 0 = 0 := rfl
  have hs1 : E6k.simple 1 = 1 := rfl
  have hs2 : E6k.simple 2 = 2 := rfl
  have hs3 : E6k.simple 3 = 3 := rfl
  have hs4 : E6k.simple 4 = 4 := rfl
  have hs5 : E6k.simple 5 = 5 := rfl
  have hsimp : (∀ a : Fin 6, 0 ≤ inner8 v (E6k.posRootVec (E6k.simple a))) ↔
      0 ≤ inner8 v α1 ∧ 0 ≤ inner8 v α3 ∧ 0 ≤ inner8 v α2 ∧
        0 ≤ inner8 v α4 ∧ 0 ≤ inner8 v α5 ∧ 0 ≤ inner8 v α6 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hs0, posRootVec_0] using h 0
      · simpa [hs1, posRootVec_1] using h 1
      · simpa [hs2, posRootVec_2] using h 2
      · simpa [hs3, posRootVec_3] using h 3
      · simpa [hs4, posRootVec_4] using h 4
      · simpa [hs5, posRootVec_5] using h 5
    · rintro ⟨h1, h3, h2, h4, h5, h6⟩ a
      fin_cases a
      · simpa [hs0, posRootVec_0] using h1
      · simpa [hs1, posRootVec_1] using h3
      · simpa [hs2, posRootVec_2] using h2
      · simpa [hs3, posRootVec_3] using h4
      · simpa [hs4, posRootVec_4] using h5
      · simpa [hs5, posRootVec_5] using h6
  rw [hsimp, inner8_α1, inner8_α3, inner8_α2, inner8_α4, inner8_α5, inner8_α6]
  constructor
  · rintro ⟨h1, h3, h2, h4, h5, h6⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, h1⟩
  · rintro ⟨h01, h12, h23, h34, h1⟩
    obtain ⟨hl, hr⟩ := abs_le.mp h01
    exact ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Weyl Vector and Unconditional Lemma 1.2 for `e₇` -/

private lemma sum_e6kPos_eq :
    ∀ r : Fin 8, (∑ i : Fin 36, e6kPos i r) =
      tupToVec8Z (0, 4, 8, 12, 16, -16, -16, 16) r := by
  decide

private lemma e6kPos_orth_ρn :
    ∀ i : Fin 36, dot8Z (e6kPos i) (tupToVec8Z (0, 0, 0, 0, 0, 18, -9, 9)) = 0 := by
  decide

/-- The upstream `TauCeti.weylVector` of `E₆` equals `ρ_k = (0, 1, 2, 3, 4, -4, -4, 4)`. -/
lemma weylVector_E6k : TauCeti.weylVector E6k.toRootPairing E6k.toBase = ρ_k := by
  rw [E6k.weylVector_eq]
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, E6k.posRootVec_apply]
  have hsum : (∑ i : Fin 36, (E6k.posRoots2 i r : ℝ) / 2) =
      ((∑ i : Fin 36, e6kPos i r : ℤ) : ℝ) / 2 := by
    rw [← Finset.sum_div]; push_cast; rfl
  rw [hsum, sum_e6kPos_eq r]
  fin_cases r <;> norm_num [tupToVec8Z, ρ_k]

lemma ρ_eq_add : ρ = ρ_k + ρ_n := by
  ext r; fin_cases r <;> norm_num [ρ, ρ_k, ρ_n]

lemma ρ_k_isDominant : IsDominant ρ_k := by
  rw [isDominant_iff]
  norm_num [ρ_k]

lemma inner8_posRootVec_ρ_n (i : Fin 36) : inner8 (E6k.posRootVec i) ρ_n = 0 := by
  have hdot := congr_arg (Int.cast (R := ℝ)) (e6kPos_orth_ρn i)
  rw [dot8Z_eq_sum] at hdot
  push_cast at hdot
  have hsum : inner8 (E6k.posRootVec i) ρ_n =
      (∑ r : Fin 8, (e6kPos i r : ℝ) * (tupToVec8Z (0, 0, 0, 0, 0, 18, -9, 9) r : ℝ)) / 4 := by
    rw [inner8_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [E6k.posRootVec_apply]
    have hr : ρ_n r = (tupToVec8Z (0, 0, 0, 0, 0, 18, -9, 9) r : ℝ) / 2 := by
      fin_cases r <;> norm_num [ρ_n, tupToVec8Z]
    change (e6kPos i r : ℝ) / 2 * ρ_n r = _
    rw [hr]; ring
  rw [hsum, hdot, zero_div]

/-- **Lemma 1.2 (`gen prv`, arXiv:2209.15331)** proved unconditionally for `e₇`:
for any `E₆`-dominant weights `μ, ν` and any `w₁, w₂ ∈ W(E₆)`,
`‖(μ - ν)⁺ + ρ‖² ≤ ‖(w₁ μ - w₂ ν)⁺ + ρ‖²`. -/
theorem gen_prv {μ ν : Vec8} (hμ : IsDominant μ) (hν : IsDominant ν)
    (w₁ w₂ : E6k.toRootPairing.weylGroup) :
    normSq8 (E6k.dom (μ - ν) + ρ) ≤ normSq8 (E6k.dom (w₁ • μ - w₂ • ν) + ρ) :=
  E6k.gen_prv ρ_eq_add ρ_k_isDominant inner8_posRootVec_ρ_n hμ hν w₁ w₂

/-! ### Explicit Action of Simple Reflections and Orbit Helpers for `W(E₆)` -/

lemma inOrbit_reflect_α1 (a b c d e f g h : ℝ) :
    let δ := (a - b - c - d - e - f - g + h) / 4
    InOrbit ![a, b, c, d, e, f, g, h]
      ![a - δ, b + δ, c + δ, d + δ, e + δ, f + δ, g + δ, h - δ] := by
  have h1 := E6k.mem_orbit_of_posRefl 0 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_0, inner8_α1] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α1] <;> ring

lemma inOrbit_reflect_α2 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![-b, -a, c, d, e, f, g, h] := by
  have h1 := E6k.mem_orbit_of_posRefl 2 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_2, inner8_α2] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α2]

lemma inOrbit_swap01 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![b, a, c, d, e, f, g, h] := by
  have h1 := E6k.mem_orbit_of_posRefl 1 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_1, inner8_α3] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α3]

lemma inOrbit_swap12 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, c, b, d, e, f, g, h] := by
  have h1 := E6k.mem_orbit_of_posRefl 3 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_3, inner8_α4] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α4]

lemma inOrbit_swap23 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, d, c, e, f, g, h] := by
  have h1 := E6k.mem_orbit_of_posRefl 4 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_4, inner8_α5] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α5]

lemma inOrbit_swap34 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, c, e, d, f, g, h] := by
  have h1 := E6k.mem_orbit_of_posRefl 5 ![a, b, c, d, e, f, g, h]
  rw [posRootVec_5, inner8_α6] at h1
  convert h1 using 1
  ext r; fin_cases r <;> simp [α6]

lemma inOrbit_neg01 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![-a, -b, c, d, e, f, g, h] :=
  E6k.mem_orbit_trans (inOrbit_swap01 a b c d e f g h) (inOrbit_reflect_α2 b a c d e f g h)

lemma inOrbit_neg12 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, -b, -c, d, e, f, g, h] := by
  refine E6k.mem_orbit_trans (inOrbit_swap01 a b c d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap12 b a c d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_neg01 b c a d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap12 (-b) (-c) a d e f g h) ?_
  exact inOrbit_swap01 (-b) a (-c) d e f g h

lemma inOrbit_neg23 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, -c, -d, e, f, g, h] := by
  refine E6k.mem_orbit_trans (inOrbit_swap12 a b c d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap23 a c b d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_neg12 a c d b e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap23 a (-c) (-d) b e f g h) ?_
  exact inOrbit_swap12 a (-c) b (-d) e f g h

lemma inOrbit_neg34 (a b c d e f g h : ℝ) :
    InOrbit ![a, b, c, d, e, f, g, h] ![a, b, c, -d, -e, f, g, h] := by
  refine E6k.mem_orbit_trans (inOrbit_swap23 a b c d e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap34 a b d c e f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_neg23 a b d e c f g h) ?_
  refine E6k.mem_orbit_trans (inOrbit_swap34 a b (-d) (-e) c f g h) ?_
  exact inOrbit_swap23 a b (-d) c (-e) f g h

/-- Key composite `W(E₆)` element used repeatedly in Section 2.2:
`s_{α₁} s_{ε₂ - ε₁} s_{ε₃ + ε₄} s_{α₁}` acting on `(0, 0, 0, 0, e, f, g, -g)`
yields `(0, 0, 0, 0, (e - f - 2g)/2, (f - e - 2g)/2, (-e - f)/2, (e + f)/2)`. -/
lemma inOrbit_e7_fourstep (e f g : ℝ) :
    InOrbit ![0, 0, 0, 0, e, f, g, -g]
      ![0, 0, 0, 0, (e - f - 2 * g) / 2, (f - e - 2 * g) / 2, (-e - f) / 2, (e + f) / 2] := by
  have h1 := inOrbit_reflect_α1 0 0 0 0 e f g (-g)
  dsimp only at h1
  have h2 := E6k.mem_orbit_trans h1 (inOrbit_neg23 _ _ _ _ _ _ _ _)
  have h3 := E6k.mem_orbit_trans h2 (inOrbit_swap01 _ _ _ _ _ _ _ _)
  have h4 := E6k.mem_orbit_trans h3 (inOrbit_reflect_α1 _ _ _ _ _ _ _ _)
  convert h4 using 1
  refine vec8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7] <;> ring

/-! ### Highest Weights and Schmid Modules for `e₇` (Table 2) -/

/-- `k`-dominant integral highest weights `λ` for `e₇` (Table 2). -/
structure IsHighestWeight (lam : Vec8) : Prop where
  coord8 : lam 7 = -lam 6
  dom : IsDominant lam
  diff_int : ∀ i j : Fin 5, ∃ z : ℤ, lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩ = z
  half_int : ∀ i : Fin 5, ∃ z : ℤ, 2 * lam ⟨i.1, by omega⟩ = z
  alpha1_nat : ∃ n : ℕ, inner8 lam α1 = n

lemma IsHighestWeight.dom_coords {lam : Vec8} (h : IsHighestWeight lam) :
    |lam 0| ≤ lam 1 ∧ lam 1 ≤ lam 2 ∧ lam 2 ≤ lam 3 ∧ lam 3 ≤ lam 4 ∧
    0 ≤ (lam 0 - lam 1 - lam 2 - lam 3 - lam 4 - lam 5 - lam 6 + lam 7) / 2 :=
  (isDominant_iff lam).mp h.dom

lemma IsHighestWeight.alpha1_eq {lam : Vec8} (h : IsHighestWeight lam) :
    inner8 lam α1 = (lam 0 - lam 1 - lam 2 - lam 3 - lam 4 - lam 5 - 2 * lam 6) / 2 := by
  rw [inner8_α1, h.coord8]; ring

lemma IsHighestWeight.alpha1_nonneg {lam : Vec8} (h : IsHighestWeight lam) :
    0 ≤ inner8 lam α1 := by
  have hs0 : E6k.simple 0 = 0 := rfl
  have h0 := (E6k.mem_dominantChamber_iff lam).mp h.dom 0
  simpa [hs0, posRootVec_0] using h0

lemma IsHighestWeight.alpha1_ge_one_of_ne_zero {lam : Vec8} (h : IsHighestWeight lam)
    (hne : inner8 lam α1 ≠ 0) : 1 ≤ inner8 lam α1 := by
  obtain ⟨n, hn⟩ := h.alpha1_nat
  have hn_pos : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact hne (by simpa using hn)
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  linarith

lemma IsHighestWeight.sum01_int {lam : Vec8} (h : IsHighestWeight lam) :
    ∃ z : ℤ, lam 0 + lam 1 = z := by
  obtain ⟨z1, hz1⟩ := h.diff_int ⟨1, by omega⟩ ⟨0, by omega⟩
  obtain ⟨z2, hz2⟩ := h.half_int ⟨0, by omega⟩
  change lam 1 - lam 0 = z1 at hz1
  change 2 * lam 0 = z2 at hz2
  exact ⟨z1 + z2, by push_cast; linarith⟩

lemma IsHighestWeight.sum01_ge_one_of_ne_zero {lam : Vec8} (h : IsHighestWeight lam)
    (hne : lam 0 + lam 1 ≠ 0) : 1 ≤ lam 0 + lam 1 := by
  have hge0 : 0 ≤ lam 0 + lam 1 := by
    have := (_root_.abs_le.mp h.dom_coords.1).1; linarith
  obtain ⟨z, hz⟩ := h.sum01_int
  have hz_pos : (0 : ℤ) < z :=
    Int.cast_pos.mp (by rw [← hz]; exact lt_of_le_of_ne hge0 (Ne.symm hne))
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

/-- Basic Schmid modules `s₁, s₂, s₃` for `e₇` (Table 2). -/
@[expose] def s1 : Vec8 := ![0, 0, 0, 0, 0, 0, -1, 1]
@[expose] def s2 : Vec8 := ![0, 0, 0, 0, 1, 1, -1, 1]
@[expose] def s3 : Vec8 := ![0, 0, 0, 0, 0, 2, -1, 1]

/-- General Schmid module `s_{a,b,c} = a s₁ + b s₂ + c s₃` for `e₇`. -/
@[expose] def schmid (a b c : ℕ) : Vec8 := (a : ℝ) • s1 + (b : ℝ) • s2 + (c : ℝ) • s3

/-- Level of a Schmid module `s_{a,b,c}`: `a + 2b + 3c`. -/
@[expose] def level (a b c : ℕ) : ℕ := a + 2 * b + 3 * c

lemma schmid_1_0_0 : schmid 1 0 0 = s1 := by ext i; simp [schmid]
lemma schmid_0_1_0 : schmid 0 1 0 = s2 := by ext i; simp [schmid]
lemma schmid_0_0_1 : schmid 0 0 1 = s3 := by ext i; simp [schmid]

lemma schmid_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    schmid (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) = schmid a₁ b₁ c₁ + schmid a₂ b₂ c₂ := by
  ext i; simp [schmid, Nat.cast_add]; ring

lemma schmid_vec (a b c : ℕ) :
    schmid a b c = ![0, 0, 0, 0, (b : ℝ), (b : ℝ) + 2 * c,
      -(a : ℝ) - b - c, (a : ℝ) + b + c] := by
  ext i; fin_cases i <;> simp [schmid, s1, s2, s3] <;> ring

lemma isHighestWeight_schmid (a b c : ℕ) : IsHighestWeight (schmid a b c) := by
  rw [schmid_vec]
  refine
    { coord8 := by simp; ring
      dom := (isDominant_iff _).mpr ?_
      diff_int := ?_
      half_int := ?_
      alpha1_nat := ⟨a, ?_⟩ }
  · have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    simp; linarith
  · intro i j
    have h0 : ∀ k : Fin 5, ∃ z : ℤ,
        ![0, 0, 0, 0, (b : ℝ), (b : ℝ) + 2 * c,
          -(a : ℝ) - b - c, (a : ℝ) + b + c] ⟨k.1, by omega⟩ = z := by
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
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2 * (b : ℤ), by simp⟩
  · rw [inner8_α1]; simp; ring

/-- Non-vacuity witness for `E7.IsHighestWeight`. -/
example : IsHighestWeight (schmid 1 1 1) := isHighestWeight_schmid 1 1 1

/-! ### Preservation of `IsHighestWeight` under `(λ - s_{a,b,c})⁺` -/

private def InLattice (v : Vec8) : Prop :=
  v 7 = -v 6 ∧ ∀ a : Fin 6, ∃ z : ℤ, inner8 v (E6k.posRootVec (E6k.simple a)) = z

private lemma e6kPos_coord67_sum :
    ∀ i : Fin 36, e6kPos i 6 + e6kPos i 7 = 0 := by
  decide

private lemma inner8_inLattice_posRoot {v : Vec8} (hv : InLattice v) (i : Fin 36) :
    ∃ z : ℤ, inner8 v (E6k.posRootVec i) = z := by
  have heq : E6k.posRootVec i =
      ∑ a : Fin 6, (E6k.posCoords i a : ℝ) • E6k.posRootVec (E6k.simple a) := by
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E6k.posRootVec_apply]
    have hsp := congr_arg (Int.cast (R := ℝ)) (E6k.coords_spec i r)
    push_cast at hsp
    rw [hsp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [heq]
  have hlin : ∀ s : Finset (Fin 6),
      inner8 v (∑ a ∈ s, (E6k.posCoords i a : ℝ) • E6k.posRootVec (E6k.simple a)) =
        ∑ a ∈ s, (E6k.posCoords i a : ℝ) * inner8 v (E6k.posRootVec (E6k.simple a)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [inner8_def]
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, inner8_comm, inner8_add_left,
        inner8_comm _ v, inner8_comm _ v, ih, inner8_smul_right]
  rw [hlin]
  choose z hz using hv.2
  refine ⟨∑ a : Fin 6, (E6k.posCoords i a : ℤ) * z a, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun a _ => by rw [hz a]

private lemma inLattice_weylGroup_smul (w : E6k.toRootPairing.weylGroup) {v : Vec8}
    (hv : InLattice v) : InLattice (w • v) := by
  rcases w with ⟨g, hg⟩
  change InLattice (g • v)
  refine RootPairing.weylGroup.induction (P := E6k.toRootPairing)
    (pred := fun g _ => ∀ v, InLattice v → InLattice (g • v)) ?_ ?_ ?_ hg v hv
  · intro p v hv
    change InLattice (E6k.toRootPairing.reflection p v)
    rw [E6k.toRootPairing_reflection_apply]
    have hsum67 : E6k.rootVec p 7 = -E6k.rootVec p 6 := by
      rcases p with ⟨b, i⟩
      have h0 : (e6kPos i 6 : ℝ) + (e6kPos i 7 : ℝ) = 0 := by
        exact_mod_cast e6kPos_coord67_sum i
      cases b
      · rw [E6k.rootVec_false, E6k.posRootVec_apply, E6k.posRootVec_apply]
        change (e6kPos i 7 : ℝ) / 2 = -((e6kPos i 6 : ℝ) / 2)
        linarith
      · rw [E6k.rootVec_true, Pi.neg_apply, Pi.neg_apply,
          E6k.posRootVec_apply, E6k.posRootVec_apply]
        change -((e6kPos i 7 : ℝ) / 2) = -(-((e6kPos i 6 : ℝ) / 2))
        linarith
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv.1, hsum67]
      ring
    · intro a
      rw [inner8_sub_left, inner8_smul_left]
      obtain ⟨z1, hz1⟩ := hv.2 a
      rcases p with ⟨b, i⟩
      obtain ⟨z2, hz2⟩ := inner8_inLattice_posRoot hv i
      cases b
      · rw [E6k.rootVec_false, E6k.inner8_posRootVec_eq (E6k.simple a) i]
        refine ⟨z1 - z2 * (dot8Z (E6k.posRoots2 i) (E6k.posRoots2 (E6k.simple a)) / 4), ?_⟩
        rw [hz1, hz2]; push_cast; ring
      · rw [E6k.rootVec_true, inner8_neg_right, inner8_neg_left,
          E6k.inner8_posRootVec_eq (E6k.simple a) i]
        refine ⟨z1 - z2 * (dot8Z (E6k.posRoots2 i) (E6k.posRoots2 (E6k.simple a)) / 4), ?_⟩
        rw [hz1, hz2]; push_cast; ring
  · intro v hv; rwa [one_smul]
  · intro a c _ _ ha hc v hv
    rw [mul_smul]
    exact ha _ (hc _ hv)

private lemma inLattice_of_isHighestWeight {lam : Vec8} (h : IsHighestWeight lam) :
    InLattice lam := by
  refine ⟨h.coord8, ?_⟩
  intro a
  fin_cases a
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 0) = z
    rw [posRootVec_0]; obtain ⟨n, hn⟩ := h.alpha1_nat; exact ⟨(n : ℤ), by exact_mod_cast hn⟩
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 1) = z
    rw [posRootVec_1, inner8_α3]; exact h.diff_int ⟨1, by omega⟩ ⟨0, by omega⟩
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 2) = z
    rw [posRootVec_2, inner8_α2]; exact h.sum01_int
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 3) = z
    rw [posRootVec_3, inner8_α4]; exact h.diff_int ⟨2, by omega⟩ ⟨1, by omega⟩
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 4) = z
    rw [posRootVec_4, inner8_α5]; exact h.diff_int ⟨3, by omega⟩ ⟨2, by omega⟩
  · change ∃ z : ℤ, inner8 lam (E6k.posRootVec 5) = z
    rw [posRootVec_5, inner8_α6]; exact h.diff_int ⟨4, by omega⟩ ⟨3, by omega⟩

private lemma isHighestWeight_of_inLattice_of_dom {v : Vec8}
    (hlat : InLattice v) (hdom : IsDominant v) : IsHighestWeight v := by
  have hs0 : E6k.simple 0 = 0 := rfl
  have hs1 : E6k.simple 1 = 1 := rfl
  have hs2 : E6k.simple 2 = 2 := rfl
  have hs3 : E6k.simple 3 = 3 := rfl
  have hs4 : E6k.simple 4 = 4 := rfl
  have hs5 : E6k.simple 5 = 5 := rfl
  have hz1 : ∃ z : ℤ, inner8 v α1 = z := by
    simpa [hs0, posRootVec_0] using hlat.2 0
  have hz3 : ∃ z : ℤ, v 1 - v 0 = z := by
    simpa [hs1, posRootVec_1, inner8_α3] using hlat.2 1
  have hz2 : ∃ z : ℤ, v 0 + v 1 = z := by
    simpa [hs2, posRootVec_2, inner8_α2] using hlat.2 2
  have hz4 : ∃ z : ℤ, v 2 - v 1 = z := by
    simpa [hs3, posRootVec_3, inner8_α4] using hlat.2 3
  have hz5 : ∃ z : ℤ, v 3 - v 2 = z := by
    simpa [hs4, posRootVec_4, inner8_α5] using hlat.2 4
  have hz6 : ∃ z : ℤ, v 4 - v 3 = z := by
    simpa [hs5, posRootVec_5, inner8_α6] using hlat.2 5
  obtain ⟨z1, hz1⟩ := hz1; obtain ⟨z2, hz2⟩ := hz2; obtain ⟨z3, hz3⟩ := hz3
  obtain ⟨z4, hz4⟩ := hz4; obtain ⟨z5, hz5⟩ := hz5; obtain ⟨z6, hz6⟩ := hz6
  refine ⟨hlat.1, hdom, ?_, ?_, ?_⟩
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
  · have hge0 : 0 ≤ inner8 v α1 := by
      have h0 := (E6k.mem_dominantChamber_iff v).mp hdom 0
      simpa [hs0, posRootVec_0] using h0
    have hz1_ge0 : (0 : ℤ) ≤ z1 := by
      have : (0 : ℝ) ≤ (z1 : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨z1.toNat, ?_⟩
    rw [hz1]
    exact_mod_cast (Int.toNat_of_nonneg hz1_ge0).symm

/-- If `λ` is an `e₇` highest weight, then `(λ - s_{a,b,c})⁺` is also an `e₇` highest weight. -/
lemma isHighestWeight_dom_sub_schmid {lam : Vec8} (h : IsHighestWeight lam) (a b c : ℕ) :
    IsHighestWeight (E6k.dom (lam - schmid a b c)) := by
  have hl1 := inLattice_of_isHighestWeight h
  have hl2 := inLattice_of_isHighestWeight (isHighestWeight_schmid a b c)
  have hsub : InLattice (lam - schmid a b c) := by
    refine ⟨by simp [hl1.1, hl2.1]; ring, ?_⟩
    intro idx
    obtain ⟨z1, hz1⟩ := hl1.2 idx
    obtain ⟨z2, hz2⟩ := hl2.2 idx
    exact ⟨z1 - z2, by rw [inner8_sub_left]; push_cast; linarith⟩
  rcases E6k.dom_mem_orbit (lam - schmid a b c) with ⟨w, hw⟩
  dsimp only at hw
  have hlat' : InLattice (E6k.dom (lam - schmid a b c)) := by
    rw [← hw]
    exact inLattice_weylGroup_smul w hsub
  exact isHighestWeight_of_inLattice_of_dom hlat' (E6k.dom_mem_dominantChamber _)

end

end Papers.arxiv_2209_15331.E7
