/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK2GradeFourSection

/-!
# The grade-four controllers of the attachment of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: one cell at `(univ, 4)` for each state of
the grade-four catalogue `ProcessRank.k2Cat4`, appended to the grade-three scheme
`ProcessRank.k2Grade3` (`ProcessRank.k2Grade4`), at the block bound `16`.

**The rows** (`ProcessRank.k2Phi4`).  The controller of a state `P` reads an old cell `z` of the
grade-three scheme as the section `k2Sec4 P z` (`ProcessRank.k2Grade4_rowAt_natAdd_castAdd`), and
the controller of a catalogue state `Q` as the agreement height `agreementHeight (grid 4 16) P Q`
(`ProcessRank.k2Grade4_rowAt_natAdd_natAdd`).  Every value lies in `codeGrid 4 16`
(`ProcessRank.k2Phi4_mem_codeGrid`).

**Lawfulness and consistency** (`ProcessRank.isLawful_k2Phi4`, `ProcessRank.isConsistent_k2Grade4`).
For a catalogue state the row is lawful on the enlarged scheme:
* every old cell lies below `(univ, 3)`, where the row is the section, lawful on the grade-three
  scheme (`ProcessRank.isLawful_k2Sec4`);
* at a new cell, of the catalogue state `Q`, the witness is the identity with the suppressor equal
  to `κ = agreementHeight (grid 4 16) P Q` up to the grade four: the sections agree capped at `κ`
  on the old cells (`ProcessRank.min_k2Sec4_eq`), and the agreement heights compare among the new
  cells by `Label.agreementHeight_tri`;
* availability at a new cell is witnessed by the controller of `P` itself, which reads the top
  `gridPoint 4 16` of the grid.
Consistency of the enlarged scheme is `Scheme.isConsistent_appendFullCells`.

Open: the extension of the prescribed top labels to the enlarged scheme, the mirror conditions and
the mixed-face lifts at the grade four, legality of the completed scheme, the four-point span of
mutual rigidity of the test pair, and the countable upper bound on the Scott classes.  None of
these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-- **The row of the grade-four controller of a state**: the section on the old cells of the
grade-three scheme, the agreement heights in `grid 4 16` with the catalogue states on the new
cells. -/
noncomputable def k2Phi4 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    Fin (k2Grade3.{u}.card + k2Cat4.{u}.card) → Label.{u} :=
  Fin.append (k2Sec4 P) fun i ↦ agreementHeight (grid 4 16) P (k2Cat4.equivFin.symm i).1

theorem k2Phi4_castAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k2Grade3.{u}.card) : k2Phi4 P (Fin.castAdd _ z) = k2Sec4 P z :=
  Fin.append_left _ _ z

theorem k2Phi4_natAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (i : Fin k2Cat4.{u}.card) :
    k2Phi4 P (Fin.natAdd _ i) = agreementHeight (grid 4 16) P (k2Cat4.equivFin.symm i).1 :=
  Fin.append_right _ _ i

/-- **No cell of the grade-three scheme lies above `(univ, 4)`**: every cell has grade at most
three. -/
theorem k2Grade3_not_le_four (z : Fin k2Grade3.{u}.card) :
    ¬ ((univ : Finset (Fin 4)), 4) ≤ k2Grade3.{u}.toCellScheme.gradedIndex z :=
  fun h ↦ absurd (le_trans h.2 (k2Grade3_grade_le z)) (by decide)

/-- **The grade-four scheme**: the grade-three scheme with one cell at `(univ, 4)` for each state of
the grade-four catalogue, reading through the row of that state. -/
noncomputable abbrev k2Grade4 : Scheme.{u} 4 :=
  k2Grade3.appendFullCells 4 k2Cat4.card (fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1)
    k2Grade3_not_le_four

/-- Every cell of the grade-four scheme has grade at most four. -/
theorem k2Grade4_grade_le (z : Fin k2Grade4.{u}.card) : k2Grade4.{u}.toCellScheme.grade z ≤ 4 :=
  grade_appendFullCells_le (fun d ↦ (k2Grade3_grade_le d).trans (by decide)) le_rfl z

/-- Every cell of the grade-four scheme lies below `(univ, 4)`. -/
theorem k2Grade4_mem_below (z : Fin k2Grade4.{u}.card) :
    z ∈ k2Grade4.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 4) :=
  ⟨subset_univ _, k2Grade4_grade_le z⟩

/-- The sections take values in the code grid of the grade four. -/
theorem k2Sec4_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (z : Fin k2Grade3.{u}.card) : k2Sec4 P z ∈ codeGrid 4 16 :=
  upperDecoderAt_mem_codeGrid_of_mem (by decide) (mem_k2Cat4.mp hP).1
    (k2Phi3_mem_codeGrid (orbitCode_mem_k2Cat3 hP) z)

/-- **The row of a grade-four catalogue state takes values in the code grid** `codeGrid 4 16`. -/
theorem k2Phi4_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (z : Fin (k2Grade3.{u}.card + k2Cat4.{u}.card)) : k2Phi4 P z ∈ codeGrid 4 16 := by
  induction z using Fin.addCases with
  | left z =>
    rw [k2Phi4_castAdd]
    exact k2Sec4_mem_codeGrid hP z
  | right i =>
    rw [k2Phi4_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row of a grade-four catalogue state is lawful below `(univ, 4)` on the grade-four
scheme.** -/
theorem isLawfulBelow_k2Phi4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    k2Grade4.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 4) fun z ↦ k2Phi4 P z := by
  classical
  have hold : k2Grade4.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3)
      fun z ↦ k2Phi4 P z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff fun h ↦ absurd h.2 (by decide)).mpr ?_
    exact (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ k2Sec4 P d)
      (w' := fun d ↦ k2Phi4 P (Fin.castAdd _ d)) fun d _ ↦ (k2Phi4_castAdd P d).symm).mp
        ((isLawful_k2Sec4 hP).isLawfulBelow _)
  obtain ⟨ho, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hold
  have hcases (e : Fin k2Grade3.{u}.card) :
      Fin.castAdd k2Cat4.card e ∈ k2Grade4.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 3) := by
    have hg : k2Grade4.{u}.toCellScheme.gradedIndex (Fin.castAdd k2Cat4.card e) =
        k2Grade3.{u}.toCellScheme.gradedIndex e :=
      Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e
    rw [CellScheme.mem_below, hg]
    exact k2Grade3_mem_below e
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (k2Cat4.equivFin.symm i₀).1 = P :=
    ⟨k2Cat4.equivFin ⟨P, hP⟩, by simp⟩
  refine CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun z _ ↦ ?_, fun s _ ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e => exact ho _ (hcases e)
    | right i =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, k2Phi4_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e => exact hl _ (hcases e)
    | right i =>
      set κ := agreementHeight (grid 4 16) P (k2Cat4.equivFin.symm i).1 with hκ
      have hκm : κ ∈ grid 4 16 := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible 4 κ := isSelfVisible_of_mem_grid hκm
      have hQ := (k2Cat4.equivFin.symm i).2
      refine ⟨constStepSuppressor 4 κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : k2Grade4.{u}.toCellScheme.grade t ≤ 4 := k2Grade4_grade_le t
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, k2Phi4_natAdd,
        ← hκ]
      obtain ⟨t, -⟩ := t
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [k2Phi4_castAdd, k2Phi4_castAdd]
        exact min_k2Sec4_eq hP hQ e
      | right i' =>
        rw [k2Phi4_natAdd, k2Phi4_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e => exact ha s _ (hcases e) hst hg
    | right i =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [k2Phi4_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      exact le_gridPoint_of_mem_codeGrid (k2Phi4_mem_codeGrid hP s)

/-- **The row of a grade-four catalogue state is a lawful section of the grade-four scheme.** -/
theorem isLawful_k2Phi4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    k2Grade4.{u}.rows.IsLawful fun z ↦ k2Phi4 P z :=
  (isLawfulBelow_k2Phi4 hP).isLawful k2Grade4_mem_below

/-- **The grade-four scheme has consistent rows** (`Scheme.isConsistent_appendFullCells`). -/
theorem isConsistent_k2Grade4 : k2Grade4.{u}.rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells isConsistent_k2Grade3 fun i ↦
    isLawful_k2Phi4 (k2Cat4.equivFin.symm i).2

/-! ### The row equations -/

/-- **The row of a grade-four controller**: the controller of the `i`-th catalogue state reads
every cell of the grade-four scheme through the row of that state. -/
theorem k2Grade4_rowAt_natAdd (i : Fin k2Cat4.{u}.card) (z : Fin k2Grade4.{u}.card) :
    k2Grade4.{u}.rowAt (Fin.natAdd _ i) z = k2Phi4 (k2Cat4.equivFin.symm i).1 z := by
  have hz : z ∈ k2Grade4.{u}.toCellScheme.below
      (k2Grade4.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact k2Grade4_mem_below z
  rw [Scheme.rowAt_of_mem hz, Scheme.appendFullCells_row_natAdd]

/-- **The old-cell equation**: a grade-four controller reads an old cell of the grade-three scheme
through the section of its state. -/
theorem k2Grade4_rowAt_natAdd_castAdd (i : Fin k2Cat4.{u}.card) (z : Fin k2Grade3.{u}.card) :
    k2Grade4.{u}.rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      k2Sec4 (k2Cat4.equivFin.symm i).1 z := by
  rw [k2Grade4_rowAt_natAdd, k2Phi4_castAdd]

/-- **The new-controller equation**: a grade-four controller reads another as the agreement
height in `grid 4 16` of their states. -/
theorem k2Grade4_rowAt_natAdd_natAdd (i i' : Fin k2Cat4.{u}.card) :
    k2Grade4.{u}.rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid 4 16) (k2Cat4.equivFin.symm i).1 (k2Cat4.equivFin.symm i').1 := by
  rw [k2Grade4_rowAt_natAdd, k2Phi4_natAdd]

end VaughtConjecture.ProcessRank
