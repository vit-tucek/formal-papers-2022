# Formalization of `arxiv:2209.15331`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dirac inequality for highest weight Harish-Chandra modules II*
- **Author(s)**: Pavle Pandžić, Ana Prlić, Vladimír Souček, Vít Tuček
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.15331 (`arXiv:2209.15331v1`); DOI: https://doi.org/10.7153/mia-2023-26-44
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Lemma 1.2 (generalized PRV norm inequality, general crystallographic root system) | `Papers.arxiv_2209_15331.gen_prv_general` | `Basic.lean` |
| Lemma 1.2 specialized to `D₅ ⊂ e₆` and `E₆ ⊂ e₇` | `Papers.arxiv_2209_15331.E6.gen_prv`, `Papers.arxiv_2209_15331.E7.gen_prv` | `E6Setup.lean`, `E7Setup.lean` |
| Table 1: Weyl vector `ρ_k` of `D₅ ⊂ e₆` and `E₆ ⊂ e₇` | `Papers.arxiv_2209_15331.E6.weylVector_D5`, `Papers.arxiv_2209_15331.E7.weylVector_E6k` | `E6Setup.lean`, `E7Setup.lean` |
| Section 2.1, Case 1 (`e₆`, all five coordinates zero), Parts (1)–(3) | `Papers.arxiv_2209_15331.E6.case1_part1`, `case1_part2`, `case1_part3` | `E6Case1.lean` |
| Section 2.1, Case 2 (`e₆`, first four coordinates zero), Parts (1)–(3) | `Papers.arxiv_2209_15331.E6.case2_part1`, `case2_part2`, `case2_part3` | `E6Case2.lean` |
| Section 2.1, Lemma `second Schmid e6` | `Papers.arxiv_2209_15331.E6.second_schmid_e6` | `E6Case3.lean` |
| Section 2.1, Lemma `first Schmid e6` | `Papers.arxiv_2209_15331.E6.first_schmid_e6` | `E6Case3.lean` |
| Section 2.1, Case 3 (`e₆`, general strict Dirac inequality) | `Papers.arxiv_2209_15331.E6.case3_e6` | `E6Case3.lean` |
| Section 2.2, Case 1 (`e₇`, `⟨λ, α₁⟩ = 0` and first five coordinates zero), Parts (1)–(4) | `Papers.arxiv_2209_15331.E7.case1_part1`, `case1_part2`, `case1_part3`, `case1_part4` | `E7Case1.lean` |
| Section 2.2, Case 2 (`e₇`, `⟨λ, α₁⟩ = 0` and first four coordinates zero), Parts (1)–(3) | `Papers.arxiv_2209_15331.E7.case2_part1`, `case2_part2`, `case2_part3` | `E7Case2.lean` |
| Section 2.2, Lemma `third Schmid e7` | `Papers.arxiv_2209_15331.E7.third_schmid_e7` | `E7Case3.lean` |
| Section 2.2, Lemma `bs20` | `Papers.arxiv_2209_15331.E7.bs20` | `E7Case3.lean` |
| Section 2.2, Lemma `second Schmid e7` | `Papers.arxiv_2209_15331.E7.second_schmid_e7` | `E7Case3.lean` |
| Section 2.2, Lemma `first Schmid e7` | `Papers.arxiv_2209_15331.E7.first_schmid_e7` | `E7Case3.lean` |
| Section 2.2, Case 3 (`e₇`, general strict Dirac inequality) | `Papers.arxiv_2209_15331.E7.case3_e7` | `E7Case3.lean` |

## Formalization Notes

- **Scope & background theorem**: Theorem 1.1 of the paper is a recalled classification theorem from prior work (Pandžić–Prlić–Souček–Tuček) motivating the combinatorial analysis; all new theorems and lemmas proved in arXiv:2209.15331v1 — Lemma 1.2 and the full Case 1, Case 2, and Case 3 analyses for the exceptional Hermitian symmetric pairs `e₆` (Section 2.1) and `e₇` (Section 2.2) — are formalized without `sorry`.
- **Root-system grounding**: The compact root systems `D₅ ⊂ e₆` (20 positive roots) and `E₆ ⊂ e₇` (36 positive roots) are constructed as genuine Mathlib `RootPairing` and `RootPairing.Base` objects in `Basic.lean`, `E6Setup.lean`, and `E7Setup.lean`. Dominant Weyl-orbit representatives `v⁺` (`dominantRep` / `D5.dom` / `E6k.dom`) are built directly on `TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup`, and the compact half-sums `ρ_k` are proved equal to `TauCeti.weylVector`.
- **Unconditional Lemma 1.2**: Lemma 1.2 (`gen_prv_general`) is proved unconditionally from first principles via Weyl-group inversion induction and convexity along reflection line segments, so `E6.case3_e6` and `E7.case3_e7` require no auxiliary PRV hypothesis.
- **Non-vacuity**: Each case module (`E6Case1.lean`, `E6Case2.lean`, `E6Case3.lean`, `E7Case1.lean`, `E7Case2.lean`, `E7Case3.lean`) includes explicit joint-hypothesis witness `example`s demonstrating that the theorem hypotheses are simultaneously satisfiable.
