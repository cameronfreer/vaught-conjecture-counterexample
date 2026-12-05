/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeThreeSection

/-!
# The grade-three controllers of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: one cell at `(univ, 3)` for each state of
the grade-three catalogue `ProcessRank.k1Cat3`, appended to the grade-two scheme
`ProcessRank.k1Grade2` (`ProcessRank.k1Grade3`), as for `K = 2` (`ProcessRank.k2Grade3`).

* **Locality of the grade-two rows** (`ProcessRank.min_k1Phi_eq`): for a cap `y` short and
  self-visible at the grade two, two grade-two catalogue states agreeing capped at `y` have rows
  agreeing capped at `y` on every cell of the grade-two scheme (the controller rows by
  `ProcessRank.min_k1ControllerRow_eq`, the agreement heights by
  `min_agreementHeight_eq_of_isShort`).
* **Locality of the sections** (`ProcessRank.min_k1Sec3_eq_of_isShort`): for a cap `y` short and
  self-visible at the grade three, two grade-three catalogue states agreeing capped at `y` on the
  attachment have sections agreeing capped at `y` on every cell of the grade-two scheme; the two
  decoders stay distinct (`min_upperDecoderAt_comp_eq_of_codes`).  At the agreement height in
  `grid 3 16` (`ProcessRank.min_k1Sec3_eq`) this gives the transformation of one section to the
  other capped there (`ProcessRank.transformsTo_k1Sec3`).
* **The rows** (`ProcessRank.k1Phi3`): the section of the state on the old cells, the agreement
  heights in `grid 3 16` on the new cells.  The two row equations are
  `ProcessRank.k1Grade3_rowAt_natAdd_castAdd` and `ProcessRank.k1Grade3_rowAt_natAdd_natAdd`.
* **Lawfulness and consistency** (`ProcessRank.isLawful_k1Phi3`,
  `ProcessRank.isConsistent_k1Grade3`).

The prescribed labels are not extended to the new cells here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### Locality -/

/-- **Locality of the grade-two rows**: for a cap `y` short and self-visible at the grade two,
two grade-two catalogue states agreeing capped at `y` have rows agreeing capped at `y`. -/
theorem min_k1Phi_eq {R S : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) (hS : S ∈ k1Cat2) {y : Label.{u}} (hv : IsSelfVisible 2 y)
    (hs : IsShort 2 y) (ha : ∀ d, min (R d) y = min (S d) y) (z : Fin k1Grade2.{u}.card) :
    min (k1Phi R z) y = min (k1Phi S z) y := by
  induction z using Fin.addCases with
  | left t =>
    rw [k1Phi_castAdd, k1Phi_castAdd]
    by_cases h0 : y = ⊥
    · rw [h0, min_bot_right, min_bot_right]
    exact min_k1ControllerRow_eq hS hR h0 (hv.mono (by decide)) ha t
  | right i =>
    rw [k1Phi_natAdd, k1Phi_natAdd]
    exact min_agreementHeight_eq_of_isShort hv hs
      (fun e ↦ ⟨(mem_k1Cat2.mp hR).1 e, (mem_k1Cat2.mp hS).1 e⟩) ha _

/-- **Locality of the sections**: for a cap `y` short and self-visible at the grade three, two
grade-three catalogue states agreeing capped at `y` on the attachment have sections agreeing capped
at `y` on every cell of the grade-two scheme. -/
theorem min_k1Sec3_eq_of_isShort {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) (hQ : Q ∈ k1Cat3) {y : Label.{u}} (hv : IsSelfVisible 3 y)
    (hs : IsShort 3 y) (ha : ∀ d, min (P d) y = min (Q d) y) (z : Fin k1Grade2.{u}.card) :
    min (k1Sec3 P z) y = min (k1Sec3 Q z) y :=
  min_upperDecoderAt_comp_eq_of_codes (k := 2) (K := 3) (B := 16) (by decide) hv hs
    (fun d ↦ le_gridPoint_of_mem_codeGrid ((mem_k1Cat3.mp hP).1 d)) ha k1Phi
    (fun _ hv' hs' ha' z' ↦
      min_k1Phi_eq (orbitCode_mem_k1Cat2 hP) (orbitCode_mem_k1Cat2 hQ) hv' hs' ha' z') z

/-- **The sections of two grade-three states agree capped at their agreement height** in
`grid 3 16`. -/
theorem min_k1Sec3_eq {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) (hQ : Q ∈ k1Cat3) (z : Fin k1Grade2.{u}.card) :
    min (k1Sec3 P z) (agreementHeight (grid 3 16) P Q) =
      min (k1Sec3 Q z) (agreementHeight (grid 3 16) P Q) := by
  have h := agreementHeight_spec (bot_mem_grid 3 16) P Q
  exact min_k1Sec3_eq_of_isShort hP hQ (isSelfVisible_of_mem_grid h.1)
    (isShort_of_mem_codeGrid (grid_subset_codeGrid _ _ h.1)) h.2 z

/-- **The section of one grade-three state transforms to that of another** capped at their
agreement height, by the identity with the suppressor equal to that height. -/
theorem transformsTo_k1Sec3 {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) (hQ : Q ∈ k1Cat3) :
    TransformsTo (fun d : Fin k1Grade2.{u}.card ↦ k1Grade2.{u}.toCellScheme.grade d) (k1Sec3 Q)
      (fun d ↦ min (k1Sec3 P d) (agreementHeight (grid 3 16) P Q)) := by
  have hv : IsSelfVisible 3 (agreementHeight (grid 3 16) P Q) :=
    isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 16) P Q).1
  refine ⟨constStepSuppressor 3 (agreementHeight (grid 3 16) P Q), id,
    ⟨antitone_constStepSuppressor _ _, isSelfVisible_constStepSuppressor hv, rfl, monotone_id,
      fun _ _ _ _ _ ↦ rfl⟩, fun d ↦ ?_⟩
  rw [constStepSuppressor_of_le _ ((k1Grade2_grade_le d).trans (by decide)), id]
  exact min_k1Sec3_eq hP hQ d

/-! ### The appended controllers -/

/-- **The row of the grade-three controller of a state**: the section on the old cells of the
grade-two scheme, the agreement heights in `grid 3 16` with the catalogue states on the new
cells. -/
noncomputable def k1Phi3 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    Fin (k1Grade2.{u}.card + k1Cat3.{u}.card) → Label.{u} :=
  Fin.append (k1Sec3 P) fun i ↦ agreementHeight (grid 3 16) P (k1Cat3.equivFin.symm i).1

theorem k1Phi3_castAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Grade2.{u}.card) : k1Phi3 P (Fin.castAdd _ z) = k1Sec3 P z :=
  Fin.append_left _ _ z

theorem k1Phi3_natAdd (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (i : Fin k1Cat3.{u}.card) :
    k1Phi3 P (Fin.natAdd _ i) = agreementHeight (grid 3 16) P (k1Cat3.equivFin.symm i).1 :=
  Fin.append_right _ _ i

/-- **No cell of the grade-two scheme lies above `(univ, 3)`**: every cell has grade at most two. -/
theorem k1Grade2_not_le_three (z : Fin k1Grade2.{u}.card) :
    ¬ ((univ : Finset (Fin 4)), 3) ≤ k1Grade2.{u}.toCellScheme.gradedIndex z :=
  fun h ↦ absurd (le_trans h.2 (k1Grade2_grade_le z)) (by decide)

/-- **The grade-three scheme of the test with `K = 1`**: the grade-two scheme with one cell at
`(univ, 3)` for each state of the grade-three catalogue, reading through the row of that state. -/
noncomputable abbrev k1Grade3 : Scheme.{u} 4 :=
  k1Grade2.appendFullCells 3 k1Cat3.card (fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1)
    k1Grade2_not_le_three

/-- Every cell of the grade-three scheme has grade at most three. -/
theorem k1Grade3_grade_le (z : Fin k1Grade3.{u}.card) : k1Grade3.{u}.toCellScheme.grade z ≤ 3 :=
  grade_appendFullCells_le (fun d ↦ (k1Grade2_grade_le d).trans (by decide)) le_rfl z

/-- Every cell of the grade-three scheme lies below `(univ, 3)`. -/
theorem k1Grade3_mem_below (z : Fin k1Grade3.{u}.card) :
    z ∈ k1Grade3.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 3) :=
  ⟨subset_univ _, k1Grade3_grade_le z⟩

/-- The sections take values in the code grid of the grade three. -/
theorem k1Sec3_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3)
    (z : Fin k1Grade2.{u}.card) : k1Sec3 P z ∈ codeGrid 3 16 :=
  upperDecoderAt_mem_codeGrid_of_mem (by decide) (mem_k1Cat3.mp hP).1
    (k1Phi_mem_codeGrid (orbitCode_mem_k1Cat2 hP) z)

/-- **The row of a grade-three catalogue state takes values in the code grid** `codeGrid 3 16`. -/
theorem k1Phi3_mem_codeGrid {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3)
    (z : Fin (k1Grade2.{u}.card + k1Cat3.{u}.card)) : k1Phi3 P z ∈ codeGrid 3 16 := by
  induction z using Fin.addCases with
  | left z =>
    rw [k1Phi3_castAdd]
    exact k1Sec3_mem_codeGrid hP z
  | right i =>
    rw [k1Phi3_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row of a grade-three catalogue state is a lawful section of the grade-three scheme**
(`Scheme.isLawful_appendFullCells`).  On the grade-two scheme it is the lawful section; at the
controller of a state `Q` the witness is the identity with the suppressor equal to the agreement
height `κ` of the two states (`ProcessRank.min_k1Sec3_eq` on the old cells,
`Label.agreementHeight_tri` on the new ones); availability is witnessed by the controller of the
state itself, which reads the top of the grid. -/
theorem isLawful_k1Phi3 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    k1Grade3.{u}.rows.IsLawful fun z ↦ k1Phi3 P z := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (k1Cat3.equivFin.symm i₀).1 = P :=
    ⟨k1Cat3.equivFin ⟨P, hP⟩, by simp⟩
  refine Scheme.isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun s _ ↦ ⟨i₀, ?_⟩)
  · convert isLawful_k1Sec3 hP using 1
    funext z
    exact k1Phi3_castAdd P z
  · rw [k1Phi3_natAdd]
    exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · set Q := (k1Cat3.equivFin.symm i).1
    have hQ : Q ∈ k1Cat3 := (k1Cat3.equivFin.symm i).2
    set κ := agreementHeight (grid 3 16) P Q with hκ
    have hκv : IsSelfVisible 3 κ :=
      isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
    refine ⟨constStepSuppressor 3 κ, id, ⟨antitone_constStepSuppressor _ _,
      isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
      fun t ↦ ?_⟩
    have htk : k1Grade3.{u}.toCellScheme.grade t ≤ 3 := k1Grade3_grade_le t
    rw [constStepSuppressor_of_le _ htk, id, k1Phi3_natAdd, ← hκ]
    obtain ⟨t, -⟩ := t
    dsimp only
    induction t using Fin.addCases with
    | left e =>
      rw [k1Phi3_castAdd, k1Phi3_castAdd]
      exact min_k1Sec3_eq hP hQ e
    | right i' =>
      rw [k1Phi3_natAdd, k1Phi3_natAdd]
      exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · rw [k1Phi3_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
      (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
    exact le_gridPoint_of_mem_codeGrid (k1Phi3_mem_codeGrid hP s)

/-- **The grade-three scheme has consistent rows** (`Scheme.isConsistent_appendFullCells`). -/
theorem isConsistent_k1Grade3 : k1Grade3.{u}.rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells isConsistent_k1Grade2 fun i ↦
    isLawful_k1Phi3 (k1Cat3.equivFin.symm i).2

/-! ### The row equations -/

/-- **The row of a grade-three controller**: the controller of the `i`-th catalogue state reads
every cell of the grade-three scheme through the row of that state. -/
theorem k1Grade3_rowAt_natAdd (i : Fin k1Cat3.{u}.card) (z : Fin k1Grade3.{u}.card) :
    k1Grade3.{u}.rowAt (Fin.natAdd _ i) z = k1Phi3 (k1Cat3.equivFin.symm i).1 z := by
  have hz : z ∈ k1Grade3.{u}.toCellScheme.below
      (k1Grade3.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact k1Grade3_mem_below z
  rw [Scheme.rowAt_of_mem hz, Scheme.appendFullCells_row_natAdd]

/-- **The old-cell equation**: a grade-three controller reads an old cell of the grade-two scheme
through the section of its state. -/
theorem k1Grade3_rowAt_natAdd_castAdd (i : Fin k1Cat3.{u}.card) (z : Fin k1Grade2.{u}.card) :
    k1Grade3.{u}.rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      k1Sec3 (k1Cat3.equivFin.symm i).1 z := by
  rw [k1Grade3_rowAt_natAdd, k1Phi3_castAdd]

/-- **The new-controller equation**: a grade-three controller reads another as the agreement
height in `grid 3 16` of their states. -/
theorem k1Grade3_rowAt_natAdd_natAdd (i i' : Fin k1Cat3.{u}.card) :
    k1Grade3.{u}.rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid 3 16) (k1Cat3.equivFin.symm i).1 (k1Cat3.equivFin.symm i').1 := by
  rw [k1Grade3_rowAt_natAdd, k1Phi3_natAdd]

end VaughtConjecture.ProcessRank
