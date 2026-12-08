/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeFourSection

/-!
# The grade-four controllers of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: one cell at `(univ, 4)` for each state of
the grade-four catalogue `ProcessRank.k1Cat4`, appended to the grade-three scheme
`ProcessRank.k1Grade3` (`ProcessRank.k1Grade4`), one grade above `ProcessRank.k1Grade3` and as for
`K = 2` (`ProcessRank.k2Grade4`).

* **The rows** (`ProcessRank.k1Phi4`): the section of the state on the old cells, the agreement
  heights in `grid 4 16` on the new cells.  The two row equations are
  `ProcessRank.k1Grade4_rowAt_natAdd_castAdd` and `ProcessRank.k1Grade4_rowAt_natAdd_natAdd`.
* **Lawfulness and consistency** (`ProcessRank.isLawful_k1Phi4`,
  `ProcessRank.isConsistent_k1Grade4`): at the controller of a state `Q` the witness is the identity
  with the suppressor equal to the agreement height of the two states, by the capped locality of
  the sections (`ProcessRank.min_k1Sec4_eq`) on the old cells and `Label.agreementHeight_tri` on
  the new ones.

The prescribed labels are not extended to the new cells here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The appended controllers -/

/-- **The row of the grade-four controller of a state**: the section on the old cells of the
grade-three scheme, the agreement heights in `grid 4 16` with the catalogue states on the new
cells. -/
noncomputable def k1Phi4 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    Fin (k1Grade3.{u}.card + k1Cat4.{u}.card) → Label.{u} :=
  Fin.append (k1Sec4 P) fun i ↦ agreementHeight (grid 4 16) P (k1Cat4.equivFin.symm i).1

theorem k1Phi4_castAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Grade3.{u}.card) : k1Phi4 P (Fin.castAdd _ z) = k1Sec4 P z :=
  Fin.append_left _ _ z

theorem k1Phi4_natAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (i : Fin k1Cat4.{u}.card) :
    k1Phi4 P (Fin.natAdd _ i) = agreementHeight (grid 4 16) P (k1Cat4.equivFin.symm i).1 :=
  Fin.append_right _ _ i

/-- **No cell of the grade-three scheme lies above `(univ, 4)`**: every cell has grade at most
three. -/
theorem k1Grade3_not_le_four (z : Fin k1Grade3.{u}.card) :
    ¬ ((univ : Finset (Fin 4)), 4) ≤ k1Grade3.{u}.toCellScheme.gradedIndex z :=
  fun h ↦ absurd (le_trans h.2 (k1Grade3_grade_le z)) (by decide)

/-- **The grade-four scheme of the test with `K = 1`**: the grade-three scheme with one cell at
`(univ, 4)` for each state of the grade-four catalogue, reading through the row of that state. -/
noncomputable abbrev k1Grade4 : Scheme.{u} 4 :=
  k1Grade3.appendFullCells 4 k1Cat4.card (fun i ↦ k1Phi4 (k1Cat4.equivFin.symm i).1)
    k1Grade3_not_le_four

/-- Every cell of the grade-four scheme has grade at most four. -/
theorem k1Grade4_grade_le (z : Fin k1Grade4.{u}.card) : k1Grade4.{u}.toCellScheme.grade z ≤ 4 :=
  grade_appendFullCells_le (fun d ↦ (k1Grade3_grade_le d).trans (by decide)) le_rfl z

/-- Every cell of the grade-four scheme lies below `(univ, 4)`. -/
theorem k1Grade4_mem_below (z : Fin k1Grade4.{u}.card) :
    z ∈ k1Grade4.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 4) :=
  ⟨subset_univ _, k1Grade4_grade_le z⟩

/-- The sections of the grade-four states take values in the code grid of the grade four. -/
theorem k1Sec4_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (z : Fin k1Grade3.{u}.card) : k1Sec4 P z ∈ codeGrid 4 16 :=
  upperDecoderAt_mem_codeGrid_of_mem (by decide) (mem_k1Cat4.mp hP).1
    (k1Phi3_mem_codeGrid (orbitCode_mem_k1Cat3 hP) z)

/-- **The row of a grade-four catalogue state takes values in the code grid** `codeGrid 4 16`. -/
theorem k1Phi4_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (z : Fin (k1Grade3.{u}.card + k1Cat4.{u}.card)) : k1Phi4 P z ∈ codeGrid 4 16 := by
  induction z using Fin.addCases with
  | left z =>
    rw [k1Phi4_castAdd]
    exact k1Sec4_mem_codeGrid hP z
  | right i =>
    rw [k1Phi4_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row of a grade-four catalogue state is a lawful section of the grade-four scheme**
(`Scheme.isLawful_appendFullCells`).  On the grade-three scheme it is the lawful section; at the
controller of a state `Q` the witness is the identity with the suppressor equal to the agreement
height `κ` of the two states (`ProcessRank.min_k1Sec4_eq` on the old cells,
`Label.agreementHeight_tri` on the new ones); availability is witnessed by the controller of the
state itself, which reads the top of the grid. -/
theorem isLawful_k1Phi4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    k1Grade4.{u}.rows.IsLawful fun z ↦ k1Phi4 P z := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (k1Cat4.equivFin.symm i₀).1 = P :=
    ⟨k1Cat4.equivFin ⟨P, hP⟩, by simp⟩
  refine Scheme.isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun s _ ↦ ⟨i₀, ?_⟩)
  · convert isLawful_k1Sec4 hP using 1
    funext z
    exact k1Phi4_castAdd P z
  · rw [k1Phi4_natAdd]
    exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · set Q := (k1Cat4.equivFin.symm i).1
    have hQ : Q ∈ k1Cat4 := (k1Cat4.equivFin.symm i).2
    set κ := agreementHeight (grid 4 16) P Q with hκ
    have hκv : IsSelfVisible 4 κ :=
      isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
    refine ⟨constStepSuppressor 4 κ, id, ⟨antitone_constStepSuppressor _ _,
      isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
      fun t ↦ ?_⟩
    have htk : k1Grade4.{u}.toCellScheme.grade t ≤ 4 := k1Grade4_grade_le t
    rw [constStepSuppressor_of_le _ htk, id, k1Phi4_natAdd, ← hκ]
    obtain ⟨t, -⟩ := t
    dsimp only
    induction t using Fin.addCases with
    | left e =>
      rw [k1Phi4_castAdd, k1Phi4_castAdd]
      exact min_k1Sec4_eq hP hQ e
    | right i' =>
      rw [k1Phi4_natAdd, k1Phi4_natAdd]
      exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · rw [k1Phi4_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
      (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
    exact le_gridPoint_of_mem_codeGrid (k1Phi4_mem_codeGrid hP s)

/-- **The grade-four scheme has consistent rows** (`Scheme.isConsistent_appendFullCells`). -/
theorem isConsistent_k1Grade4 : k1Grade4.{u}.rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells isConsistent_k1Grade3 fun i ↦
    isLawful_k1Phi4 (k1Cat4.equivFin.symm i).2

/-! ### The row equations -/

/-- **The row of a grade-four controller**: the controller of the `i`-th catalogue state reads
every cell of the grade-four scheme through the row of that state. -/
theorem k1Grade4_rowAt_natAdd (i : Fin k1Cat4.{u}.card) (z : Fin k1Grade4.{u}.card) :
    k1Grade4.{u}.rowAt (Fin.natAdd _ i) z = k1Phi4 (k1Cat4.equivFin.symm i).1 z := by
  have hz : z ∈ k1Grade4.{u}.toCellScheme.below
      (k1Grade4.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact k1Grade4_mem_below z
  rw [Scheme.rowAt_of_mem hz, Scheme.appendFullCells_row_natAdd]

/-- **The old-cell equation**: a grade-four controller reads an old cell of the grade-three scheme
through the section of its state. -/
theorem k1Grade4_rowAt_natAdd_castAdd (i : Fin k1Cat4.{u}.card) (z : Fin k1Grade3.{u}.card) :
    k1Grade4.{u}.rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      k1Sec4 (k1Cat4.equivFin.symm i).1 z := by
  rw [k1Grade4_rowAt_natAdd, k1Phi4_castAdd]

/-- **The new-controller equation**: a grade-four controller reads another as the agreement height
in `grid 4 16` of their states. -/
theorem k1Grade4_rowAt_natAdd_natAdd (i i' : Fin k1Cat4.{u}.card) :
    k1Grade4.{u}.rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid 4 16) (k1Cat4.equivFin.symm i).1 (k1Cat4.equivFin.symm i').1 := by
  rw [k1Grade4_rowAt_natAdd, k1Phi4_natAdd]

end VaughtConjecture.ProcessRank
