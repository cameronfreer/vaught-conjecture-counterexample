/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanLadderReading

/-!
# The finite catalogues at every grade and their descent

Process rank `ω₁`, toward the span of mutual forcing: the catalogue of states at a grade `k`, for
an arbitrary scheme whose fields `ι ⊕ ι` are read on its cells (`ProcessRank.spanCatalogue`), and
its descent under the orbit code, the hypothesis `reduce` of the ladder reading
(`ProcessRank.ladder_reading_of_successor_equations`).

* **Codes lie in the catalogue** (`ProcessRank.code_mem_spanCatalogue`): the orbit code at the
  grade `k ≥ 1` of a lawful, self-visible, admitted state, with the block bound at least twice the
  number of cells.
* **Descent** (`ProcessRank.code_mem_spanCatalogue_of_le`): the code at the grade `k` of a state of
  the catalogue at a grade `l ≥ k` lies in the catalogue at the grade `k`.
* **The two four-point tests** (`ProcessRank.spanCatalogue_k1_two` to
  `ProcessRank.spanCatalogue_k2_four`): the catalogues of the tests with `K = 1` and `K = 2` at the
  grades two to four are these catalogues.
-/

universe u v

namespace VaughtConjecture.ProcessRank

open Finset Label

section Catalogue

variable {n : ℕ} {ι : Type v} (S : Scheme.{u} n) (φ : ι ⊕ ι → Fin S.card) (T : Set ι)
  (K B : ℕ)

open Classical in
/-- **The catalogue at the grade `k`** of a scheme `S` whose fields `ι ⊕ ι` are read on its cells
through `φ`: the states with values in `codeGrid k B`, lawful below `(univ, k)`, with values
self-visible at the grade one, canonical for the orbit code at the grade `k`, and admitted at the
grade `k` for the top cells `T` with the threshold grade `K`. -/
noncomputable def spanCatalogue (k : ℕ) : Finset (Fin S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid k B).filter fun P ↦
    S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) (fun e ↦ P e) ∧
    (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode k P = P ∧ IsAdmitted T K k (P ∘ φ)

/-- Membership in the catalogue. -/
theorem mem_spanCatalogue {k : ℕ} {P : Fin S.card → Label.{u}} :
    P ∈ spanCatalogue S φ T K B k ↔
      (∀ e, P e ∈ codeGrid k B) ∧
      S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode k P = P ∧ IsAdmitted T K k (P ∘ φ) := by
  classical
  simp only [spanCatalogue, mem_filter, Fintype.mem_piFinset]

/-- **The code of a state lies in the catalogue**: at a grade `k ≥ 1`, with `2 · |S| ≤ B`, the
orbit code at the grade `k` of a state lawful below `(univ, k)`, with values self-visible at the
grade one and admitted at the grade `k`, lies in the catalogue at the grade `k`. -/
theorem code_mem_spanCatalogue {k : ℕ} (hk : 1 ≤ k) (hB : 2 * S.card ≤ B)
    {P : Fin S.card → Label.{u}}
    (hl : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) (fun e ↦ P e))
    (hv : ∀ e, IsSelfVisible 1 (P e)) (ha : IsAdmitted T K k (P ∘ φ)) :
    orbitCode k P ∈ spanCatalogue S φ T K B k := by
  refine (mem_spanCatalogue ..).mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by simpa using hB) _,
    hl.orbitCode fun e ↦ e.2.2, fun e ↦ isSelfVisible_one_orbitCode hk (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr ha

/-- **The descent of the catalogues**: for `1 ≤ k ≤ l` and `2 · |S| ≤ B`, the orbit code at the
grade `k` of a state of the catalogue at the grade `l` lies in the catalogue at the grade `k`. -/
theorem code_mem_spanCatalogue_of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hB : 2 * S.card ≤ B) {P : Fin S.card → Label.{u}}
    (hP : P ∈ spanCatalogue S φ T K B l) : orbitCode k P ∈ spanCatalogue S φ T K B k := by
  obtain ⟨-, hl, hv, -, ha⟩ := (mem_spanCatalogue ..).mp hP
  exact code_mem_spanCatalogue S φ T K B hk hB
    (hl.mono (X := ((univ : Finset (Fin n)), k)) ⟨subset_rfl, hkl⟩) hv (ha.mono hkl)

end Catalogue

/-! ### The two four-point tests -/

/-- **The grade-two catalogue of the test with `K = 1`** is the catalogue at the grade 2. -/
theorem spanCatalogue_k1_two :
    spanCatalogue k2AttachmentBase.{u}.S attField k1Tops 1 16 2 = k1Cat2 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k1Cat2.symm

/-- **The grade-three catalogue of the test with `K = 1`** is the catalogue at the grade 3. -/
theorem spanCatalogue_k1_three :
    spanCatalogue k2AttachmentBase.{u}.S attField k1Tops 1 16 3 = k1Cat3 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k1Cat3.symm

/-- **The grade-four catalogue of the test with `K = 1`** is the catalogue at the grade 4. -/
theorem spanCatalogue_k1_four :
    spanCatalogue k2AttachmentBase.{u}.S attField k1Tops 1 16 4 = k1Cat4 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k1Cat4.symm

/-- **The grade-two catalogue of the test with `K = 2`** is the catalogue at the grade 2. -/
theorem spanCatalogue_k2_two :
    spanCatalogue k2AttachmentBase.{u}.S attField k2Tops 2 16 2 = k2Cat2 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k2Cat2.symm

/-- **The grade-three catalogue of the test with `K = 2`** is the catalogue at the grade 3. -/
theorem spanCatalogue_k2_three :
    spanCatalogue k2AttachmentBase.{u}.S attField k2Tops 2 16 3 = k2Cat3 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k2Cat3.symm

/-- **The grade-four catalogue of the test with `K = 2`** is the catalogue at the grade 4. -/
theorem spanCatalogue_k2_four :
    spanCatalogue k2AttachmentBase.{u}.S attField k2Tops 2 16 4 = k2Cat4 := by
  ext P
  exact (mem_spanCatalogue ..).trans mem_k2Cat4.symm

end VaughtConjecture.ProcessRank
