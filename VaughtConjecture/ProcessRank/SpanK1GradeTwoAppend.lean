/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeTwo

/-!
# The grade-two controllers of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: one cell at `(univ, 2)` for each state of
the grade-two catalogue `ProcessRank.k1Cat2`, appended to the grade-one ladder
`ProcessRank.k1Ladder` over the restricted rank members (`ProcessRank.k1Grade2`), as for `K = 2`.

* **Locality** (`ProcessRank.min_k1ControllerRow_eq`): two catalogue states agreeing capped at a
  label `y ≠ ⊥` self-visible at the grade one have controller rows agreeing capped at `y` on every
  cell of the ladder.  The members of the states have the rank vectors of the states as profiles
  (`ProcessRank.k1Prof_ofState_eq`), so their ranks and base indices agree up to the low count of
  `y`, and the positive tables agree capped at `y` there.
* **The rows** (`ProcessRank.k1Phi`): the controller of a state `R` reads an old cell of the ladder
  as the controller row `ProcessRank.k1ControllerRow R`, and the controller of a catalogue state
  `Q` as the agreement height `agreementHeight (grid 2 16) R Q`.  The two row equations are
  `ProcessRank.k1Grade2_rowAt_natAdd_castAdd` and `ProcessRank.k1Grade2_rowAt_natAdd_natAdd`.
* **Lawfulness and consistency** (`ProcessRank.isLawful_k1Phi`,
  `ProcessRank.isConsistent_k1Grade2`): every complete row is a lawful section of the grade-two
  scheme, and its rows are consistent.

The prescribed labels are not extended to the new cells, and legality is not considered here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### Locality of the controller rows -/

/-- The rank profile of the member of a catalogue state is its rank vector. -/
theorem k1Prof_ofState_eq {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2) :
    k1Prof (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) = rankVector R :=
  funext (k1Prof_ofState _ _)

/-- **Locality of the controller rows**: two catalogue states agreeing capped at a label `y ≠ ⊥`
self-visible at the grade one have controller rows agreeing capped at `y` on every cell of the
ladder.  On the attachment the rows are the states; on the ladder points the ranks of the two
states agree up to the low count of `y` (`Label.rankAgree_of_min_eq`), hence so do the base
indices (`Scheme.baseIndex_agree`), and the positive tables agree capped at `y` there
(`Label.min_posTable_eq`). -/
theorem min_k1ControllerRow_eq {R Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) (hQ : Q ∈ k1Cat2) {y : Label.{u}} (hy0 : y ≠ ⊥) (hy1 : IsSelfVisible 1 y)
    (hag : ∀ e, min (Q e) y = min (R e) y) (t : Fin k1Ladder.{u}.card) :
    min (k1ControllerRow Q t) y = min (k1ControllerRow R t) y := by
  rw [k1ControllerRow_of_mem hQ, k1ControllerRow_of_mem hR]
  induction t using Fin.addCases with
  | left e => rw [Fin.append_left, Fin.append_left]; exact hag e
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    set a := K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2
    set a' := K1Member.ofState (k1Cat2_hyps hQ).1 (k1Cat2_hyps hQ).2
    set L := lowCount R y
    have hag' : RankAgree (k1Prof a') (k1Prof a) (L + 1) := by
      rw [k1Prof_ofState_eq hR, k1Prof_ofState_eq hQ]
      exact rankAgree_of_min_eq hag hy0
    have hcut := Scheme.baseIndex_agree (H := 8) (prof := k1Prof) a' a (Fin.natAdd _ j)
    have hle (b : K1Member.{u}) : Scheme.baseIndex 8 k1Prof b (Fin.natAdd _ j) ≤ 8 :=
      Scheme.baseIndex_le k1Prof_le b _
    refine min_posTable_eq hag (one_le_of_isSelfVisible hy1 hy0) ?_
    rcases le_or_gt (L + 1) 8 with hLH | hLH
    · have hc : L + 1 ≤ rankCut 8 (k1Prof a') (k1Prof a) := le_rankCut hLH hag'
      have e := congrArg (min · (L + 1)) hcut
      simp only [min_assoc, min_eq_right hc] at e
      exact e
    · have hc : 8 ≤ rankCut 8 (k1Prof a') (k1Prof a) := le_rankCut le_rfl (hag'.mono hLH.le)
      rw [min_eq_left ((hle a').trans hc), min_eq_left ((hle a).trans hc)] at hcut
      rw [hcut]

/-! ### The appended controllers -/

/-- **The row of the controller of a state**: the controller row on the old cells of the ladder,
the agreement heights in `grid 2 16` with the catalogue states on the new cells. -/
noncomputable def k1Phi (R : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    Fin (k1Ladder.{u}.card + k1Cat2.{u}.card) → Label.{u} :=
  Fin.append (k1ControllerRow R) fun i ↦ agreementHeight (grid 2 16) R (k1Cat2.equivFin.symm i).1

theorem k1Phi_castAdd (R : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Ladder.{u}.card) : k1Phi R (Fin.castAdd _ z) = k1ControllerRow R z :=
  Fin.append_left _ _ z

theorem k1Phi_natAdd (R : Fin k2AttachmentBase.{u}.S.card → Label.{u}) (i : Fin k1Cat2.{u}.card) :
    k1Phi R (Fin.natAdd _ i) = agreementHeight (grid 2 16) R (k1Cat2.equivFin.symm i).1 :=
  Fin.append_right _ _ i

/-- **No cell of the ladder lies above `(univ, 2)`**: the attachment cells have proper scope, the
ladder points grade one. -/
theorem k1Ladder_not_le (z : Fin k1Ladder.{u}.card) :
    ¬ ((univ : Finset (Fin 4)), 2) ≤ k1Ladder.{u}.toCellScheme.gradedIndex z := by
  induction z using Fin.addCases with
  | left e =>
    erw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact attachment_not_le e
  | right j =>
    erw [Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact fun h ↦ absurd h.2 (by decide)

/-- **The grade-two scheme of the test with `K = 1`**: the ladder with one controller at
`(univ, 2)` for each catalogue state, its row `k1Phi` of the state. -/
noncomputable abbrev k1Grade2 : Scheme.{u} 4 :=
  k1Ladder.appendFullCells 2 k1Cat2.card (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1)
    k1Ladder_not_le

/-- Every cell of the ladder has grade at most two. -/
theorem k1Ladder_grade_le (z : Fin k1Ladder.{u}.card) : k1Ladder.{u}.toCellScheme.grade z ≤ 2 :=
  grade_appendFullCells_le (h := k2AttachmentBase.noFull)
    (fun e ↦ (by decide : ∀ e : Fin 8, attGrade e ≤ 2) e) (by decide) z

/-- Every cell of the grade-two scheme has grade at most two. -/
theorem k1Grade2_grade_le (z : Fin k1Grade2.{u}.card) : k1Grade2.{u}.toCellScheme.grade z ≤ 2 :=
  grade_appendFullCells_le k1Ladder_grade_le le_rfl z

/-- Every cell of the grade-two scheme lies below `(univ, 2)`. -/
theorem k1Grade2_mem_below (z : Fin k1Grade2.{u}.card) :
    z ∈ k1Grade2.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 2) :=
  ⟨subset_univ _, k1Grade2_grade_le z⟩

/-- The row of a catalogue state takes values in the code grid. -/
theorem k1Phi_mem_codeGrid {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2)
    (z : Fin (k1Ladder.{u}.card + k1Cat2.{u}.card)) : k1Phi R z ∈ codeGrid 2 16 := by
  obtain ⟨hRB, -, -, -, -⟩ := mem_k1Cat2.mp hR
  induction z using Fin.addCases with
  | left t =>
    rw [k1Phi_castAdd, k1ControllerRow_of_mem hR]
    induction t using Fin.addCases with
    | left e => rw [Fin.append_left]; exact hRB e
    | right j =>
      rw [Fin.append_right]
      rcases posTable_eq (Z := R) (Scheme.baseIndex 8 k1Prof
        (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) (Fin.natAdd _ j))
        with h | h | ⟨d, h⟩ <;> rw [h]
      · exact mem_insert_self _ _
      · exact Seed.one_mem_codeGrid (by decide)
      · exact hRB d
  | right i =>
    rw [k1Phi_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row of a catalogue state is a lawful section of the grade-two scheme**
(`Scheme.isLawful_appendFullCells`).  On the ladder it is the lawful controller row; at the
controller of a state `Q` the witness is the identity with the suppressor equal to the agreement
height `κ` of the two states, the controller rows agreeing capped at `κ`
(`ProcessRank.min_k1ControllerRow_eq`) and the agreement heights comparing by
`Label.agreementHeight_tri`; availability is witnessed by the controller of the state itself,
which reads the top of the grid. -/
theorem isLawful_k1Phi {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2) :
    k1Grade2.{u}.rows.IsLawful (k1Phi R) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (k1Cat2.equivFin.symm i₀).1 = R :=
    ⟨k1Cat2.equivFin ⟨R, hR⟩, by simp⟩
  refine Scheme.isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun s _ ↦ ⟨i₀, ?_⟩)
  · convert isLawful_k1ControllerRow hR using 1
    funext z
    exact k1Phi_castAdd R z
  · rw [k1Phi_natAdd]
    exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · set Q := (k1Cat2.equivFin.symm i).1
    have hQ : Q ∈ k1Cat2 := (k1Cat2.equivFin.symm i).2
    set κ := agreementHeight (grid 2 16) R Q with hκ
    have hκm : κ ∈ grid 2 16 := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
    have hκv : IsSelfVisible 2 κ := isSelfVisible_of_mem_grid hκm
    refine ⟨constStepSuppressor 2 κ, id, ⟨antitone_constStepSuppressor _ _,
      isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
      fun t ↦ ?_⟩
    have htk : k1Grade2.{u}.toCellScheme.grade t ≤ 2 := k1Grade2_grade_le t
    rw [constStepSuppressor_of_le _ htk, id, k1Phi_natAdd, ← hκ]
    obtain ⟨t, -⟩ := t
    dsimp only
    induction t using Fin.addCases with
    | left e =>
      rw [k1Phi_castAdd, k1Phi_castAdd]
      by_cases hκ0 : κ = ⊥
      · rw [hκ0, min_bot_right, min_bot_right]
      exact (min_k1ControllerRow_eq hQ hR hκ0 (hκv.mono (by decide))
        (agreementHeight_spec (bot_mem_grid _ _) R Q).2 e)
    | right i' =>
      rw [k1Phi_natAdd, k1Phi_natAdd]
      exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · rw [k1Phi_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
      (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
    exact le_gridPoint_of_mem_codeGrid (k1Phi_mem_codeGrid hR s)

/-- **The grade-two scheme has consistent rows** (`Scheme.isConsistent_appendFullCells`). -/
theorem isConsistent_k1Grade2 : k1Grade2.{u}.rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells isConsistent_k1Ladder fun i ↦
    isLawful_k1Phi (k1Cat2.equivFin.symm i).2

/-! ### The row equations -/

/-- **The row of a controller**: the controller of the `i`-th catalogue state reads every cell of
the grade-two scheme through the row of that state. -/
theorem k1Grade2_rowAt_natAdd (i : Fin k1Cat2.{u}.card) (z : Fin k1Grade2.{u}.card) :
    k1Grade2.{u}.rowAt (Fin.natAdd _ i) z = k1Phi (k1Cat2.equivFin.symm i).1 z := by
  have hz : z ∈ k1Grade2.{u}.toCellScheme.below
      (k1Grade2.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact k1Grade2_mem_below z
  rw [Scheme.rowAt_of_mem hz, Scheme.appendFullCells_row_natAdd]

/-- **The old-cell equation**: a controller reads an old cell of the ladder through the controller
row of its state. -/
theorem k1Grade2_rowAt_natAdd_castAdd (i : Fin k1Cat2.{u}.card) (z : Fin k1Ladder.{u}.card) :
    k1Grade2.{u}.rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      k1ControllerRow (k1Cat2.equivFin.symm i).1 z := by
  rw [k1Grade2_rowAt_natAdd, k1Phi_castAdd]

/-- **The new-controller equation**: a controller reads another controller as the agreement
height of their states. -/
theorem k1Grade2_rowAt_natAdd_natAdd (i i' : Fin k1Cat2.{u}.card) :
    k1Grade2.{u}.rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid 2 16) (k1Cat2.equivFin.symm i).1 (k1Cat2.equivFin.symm i').1 := by
  rw [k1Grade2_rowAt_natAdd, k1Phi_natAdd]

end VaughtConjecture.ProcessRank
