/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeTwoType

/-!
# The mirror conditions of the grade-two scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the premises of the mirror theorem
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` for the grade-two scheme
`ProcessRank.k1Grade2`, over the restricted rank members, as for `K = 2`.

* **The cells of full scope at grade at least two** are the controllers, at the grade two
  (`ProcessRank.k1Grade2_exists_natAdd_of_gradedIndex`).
* **The one-member reading** (`ProcessRank.k1Grade2_hreadMember`): a controller of a state reads
  the ladder points and the attachment cells through the restricted member of the state and its
  positive table.
* **The common shadow** (`ProcessRank.k1Grade2_hshadow`): for controllers `f`, `u` and an
  attachment cell `e`, the witness is the shadow over `e` of the restricted member of the state of
  `u`; the reading by `f` agrees capped at the agreement height of the two states
  (`ProcessRank.min_k1ControllerRow_eq`).
* **The twin above** (`ProcessRank.k1Grade2_htwinAbove`): each controller witnesses its own bound,
  reading itself as `gridPoint 2 16`.
* **The other premises** (`hpos`, `hatt`, `hproperScope`, `hmix`, `hlad`, `hrowLL`, `hrowLA`,
  `hone`, `hexist`), as for `K = 2`.
* **The application** (`ProcessRank.k1Grade2_cappedLift_mirror_mixed`): with these premises the
  mirror theorem applies to the grade-two scheme mirrored at the mixed faces of the interval plan,
  for any placement of the cells of full scope at the larger face.

The mixed-face lifts of the mirrored scheme are not assembled here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof)

/-- The restricted members are not empty. -/
instance : Nonempty K1Member.{u} := ⟨k1LabelMember⟩

/-- The ladder points of the grade-two scheme. -/
noncomputable abbrev k1Lad (v : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) :
    Fin k1Grade2.{u}.card :=
  Fin.castAdd _ (Fin.natAdd _ (Scheme.ladderEquiv _ _ 8 v))

/-! ### Graded indices -/

/-- An old cell of the grade-two scheme keeps its graded index in the ladder. -/
theorem k1Grade2_gradedIndex_castAdd (z : Fin k1Ladder.{u}.card) :
    k1Grade2.{u}.toCellScheme.gradedIndex (Fin.castAdd _ z) =
      k1Ladder.{u}.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z

/-- The controllers lie at `(univ, 2)`. -/
theorem k1Grade2_gradedIndex_natAdd (i : Fin k1Cat2.{u}.card) :
    k1Grade2.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 4)), 2) :=
  Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i

/-- An attachment cell keeps its graded index in the ladder. -/
theorem k1Ladder_gradedIndex_castAdd (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Ladder.{u}.toCellScheme.gradedIndex (Fin.castAdd _ e) =
      k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e

/-- The ladder points lie at `(univ, 1)` in the ladder. -/
theorem k1Ladder_gradedIndex_natAdd
    (j : Fin (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)) :
    k1Ladder.{u}.toCellScheme.gradedIndex (Fin.natAdd _ j) = ((univ : Finset (Fin 4)), 1) :=
  Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ j

/-- **The cells of full scope at a grade at least two are the controllers**, at the grade two. -/
theorem k1Grade2_exists_natAdd_of_gradedIndex {f : Fin k1Grade2.{u}.card} {K : ℕ}
    (hf : k1Grade2.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K)) (hK : 2 ≤ K) :
    K = 2 ∧ ∃ i, f = Fin.natAdd _ i := by
  induction f using Fin.addCases with
  | left z =>
    have hz := (k1Grade2_gradedIndex_castAdd z).symm.trans hf
    exact (k1Ladder_not_le z (hz ▸ (show ((univ : Finset (Fin 4)), 2) ≤ (univ, K) from
      ⟨subset_rfl, hK⟩))).elim
  | right i => exact ⟨congrArg Prod.snd (hf.symm.trans (k1Grade2_gradedIndex_natAdd i)), i, rfl⟩

/-! ### The three controller conditions -/

/-- **The one-member reading** (`hreadMember`): every cell of full scope at a grade `K ≥ 2` reads
the ladder points and the attachment cells of grade at most `K` through one restricted member
(the member of its state) and one monotone table with `⊥` at `0` (the positive table of its
state). -/
theorem k1Grade2_hreadMember : ∀ (f : Fin k1Grade2.{u}.card) K,
    k1Grade2.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) → 2 ≤ K →
      ∃ (b : K1Member.{u}) (Φ : ℕ → Label.{u}), Monotone Φ ∧ Φ 0 = ⊥ ∧
        (∀ v, k1Grade2.{u}.rowAt f (k1Lad v) = Φ (idx b v)) ∧
        ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e ≤ K →
          k1Grade2.{u}.rowAt f (k1Att2 e) = Φ (k1Prof b e) := by
  intro f K hf hK
  obtain ⟨-, i, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hf hK
  have hm := (k1Cat2.equivFin.symm i).2
  have hv := (mem_k1Cat2.mp hm).2.2.1
  refine ⟨K1Member.ofState (k1Cat2_hyps hm).1 (k1Cat2_hyps hm).2,
    posTable (k1Cat2.equivFin.symm i).1, monotone_posTable, posTable_zero, fun v ↦ ?_,
    fun e _ ↦ ?_⟩
  · rw [k1Lad, k1Grade2_rowAt_natAdd_castAdd, k1ControllerRow_of_mem hm, Fin.append_right,
      Scheme.baseIndex_natAdd, Equiv.symm_apply_apply]
  · rw [k1Att2, k1Grade2_rowAt_natAdd_castAdd, k1ControllerRow_castAdd hm, k1Prof_ofState_eq hm]
    exact (posTable_rankVector hv e).symm

/-- **The common shadow** (`hshadow`): for the controllers `f`, `u` of states `R`, `Q` and an
attachment cell `e`, the shadow over `e` of the restricted member of `Q` is read by `u` as `e`,
and by `f` as `e` capped at the value read by `f` at `u` (the agreement height of `R` and `Q`,
by `ProcessRank.min_k1ControllerRow_eq`). -/
theorem k1Grade2_hshadow : ∀ (f u : Fin k1Grade2.{u}.card) K k,
    k1Grade2.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    k1Grade2.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ K →
    ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
      k1Grade2.{u}.rowAt u (k1Lad v) = k1Grade2.{u}.rowAt u (k1Att2 e) ∧
        min (k1Grade2.{u}.rowAt f (k1Lad v)) (k1Grade2.{u}.rowAt f u) =
          min (k1Grade2.{u}.rowAt f (k1Att2 e)) (k1Grade2.{u}.rowAt f u) := by
  intro f u K k hf hu h2 hk e _
  obtain ⟨-, i, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hf (h2.trans hk)
  obtain ⟨-, j, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hu h2
  set R := (k1Cat2.equivFin.symm i).1
  set Q := (k1Cat2.equivFin.symm j).1
  have hQ : Q ∈ k1Cat2 := (k1Cat2.equivFin.symm j).2
  have hR : R ∈ k1Cat2 := (k1Cat2.equivFin.symm i).2
  let b := K1Member.ofState (k1Cat2_hyps hQ).1 (k1Cat2_hyps hQ).2
  let v : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8 := (b, Sum.inr e)
  let z := Fin.natAdd k2AttachmentBase.{u}.S.card (Scheme.ladderEquiv _ _ 8 v)
  have he : k1ControllerRow Q z = k1ControllerRow Q (Fin.castAdd _ e) := by
    rw [k1ControllerRow_castAdd hQ, k1ControllerRow_of_mem hQ]
    dsimp only [z]
    rw [Fin.append_right, Scheme.baseIndex_self k1Prof_le v]
    change posTable Q (k1Prof b e) = Q e
    rw [k1Prof_ofState_eq hQ]
    exact posTable_rankVector (mem_k1Cat2.mp hQ).2.2.1 e
  refine ⟨v, ?_, ?_⟩
  · exact (k1Grade2_rowAt_natAdd_castAdd j z).trans
      (he.trans (k1Grade2_rowAt_natAdd_castAdd j _).symm)
  · change min (k1Grade2.{u}.rowAt _ (Fin.castAdd _ z)) _ =
      min (k1Grade2.{u}.rowAt _ (Fin.castAdd _ (Fin.castAdd _ e))) _
    rw [k1Grade2_rowAt_natAdd_castAdd, k1Grade2_rowAt_natAdd_castAdd,
      k1Grade2_rowAt_natAdd_natAdd]
    set y := agreementHeight (grid 2 16) R Q
    by_cases h0 : y = ⊥
    · rw [h0, min_bot_right, min_bot_right]
    have hs := agreementHeight_spec (bot_mem_grid 2 16) R Q
    have key := min_k1ControllerRow_eq hQ hR h0
      ((isSelfVisible_of_mem_grid hs.1).mono (by decide : 1 ≤ 2)) hs.2
    exact (key z).trans ((congrArg (min · y) he).trans (key _).symm)

/-- **The twin above** (`htwinAbove`): each controller is its own twin, reading itself as
`gridPoint 2 16`, which bounds every value of its row. -/
theorem k1Grade2_htwinAbove : ∀ (f : Fin k1Grade2.{u}.card) K k,
    k1Grade2.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    2 ≤ k → k ≤ K → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k1Grade2.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k1Grade2.{u}.rowAt f (k1Att2 e) ≤ k1Grade2.{u}.rowAt f et := by
  intro f K k hf h2 hk e _
  obtain ⟨rfl, i, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hf (h2.trans hk)
  obtain rfl : k = 2 := le_antisymm hk h2
  refine ⟨Fin.natAdd _ i, hf, ?_⟩
  rw [k1Grade2_rowAt_natAdd, k1Grade2_rowAt_natAdd, k1Phi_natAdd,
    agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
  exact le_gridPoint_of_mem_codeGrid (k1Phi_mem_codeGrid (k1Cat2.equivFin.symm i).2 _)

/-! ### The other premises of the mirror theorem -/

/-- **Positive grades** (`hpos`). -/
theorem k1Grade2_hpos : ∀ d, 1 ≤ k1Grade2.{u}.toCellScheme.grade d :=
  fun d ↦ k1Grade2Type.isWellFormed.isWellFormed.grade_pos d

/-- **The attachment cells keep their graded indices** (`hatt`). -/
theorem k1Grade2_hatt : ∀ e, k1Grade2.{u}.toCellScheme.gradedIndex (k1Att2 e) =
    k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  fun e ↦ (k1Grade2_gradedIndex_castAdd _).trans (k1Ladder_gradedIndex_castAdd e)

/-- **Every cell of proper scope is an attachment cell** (`hproperScope`). -/
theorem k1Grade2_hproperScope :
    ∀ x, k1Grade2.{u}.toCellScheme.scope x ≠ univ → ∃ e, x = k1Att2 e := by
  intro x hx
  induction x using Fin.addCases with
  | right i => exact absurd (congrArg Prod.fst (k1Grade2_gradedIndex_natAdd i)) hx
  | left z =>
    induction z using Fin.addCases with
    | left e => exact ⟨e, rfl⟩
    | right j =>
      exact absurd ((congrArg Prod.fst (k1Grade2_gradedIndex_castAdd _)).trans
        (congrArg Prod.fst (k1Ladder_gradedIndex_natAdd j))) hx

/-- **No mixed face lies inside the scope of a cell of proper scope** (`hmix`). -/
theorem k1Grade2_hmix : ∀ c, k1Grade2.{u}.toCellScheme.scope c ≠ univ →
    ∀ U ∈ k2MF, ¬ U ⊆ k1Grade2.{u}.toCellScheme.scope c :=
  hmix_of_attachment k1Grade2_hatt k1Grade2_hproperScope k2_hAtt

/-- **The ladder points lie at `(univ, 1)`** (`hlad`). -/
theorem k1Grade2_hlad :
    ∀ p, k1Grade2.{u}.toCellScheme.gradedIndex (k1Lad p) = ((univ : Finset (Fin 4)), 1) :=
  fun _ ↦ (k1Grade2_gradedIndex_castAdd _).trans (k1Ladder_gradedIndex_natAdd _)

/-- **A ladder point reads another** through its ceiling and the ladder index of its member
(`hrowLL`). -/
theorem k1Grade2_hrowLL : ∀ p v, k1Grade2.{u}.rowAt (k1Lad p) (k1Lad v) =
    ladderSource (Scheme.ladderCeil k1Prof p) (idx p.1 v) := by
  intro p v
  refine (Scheme.rowAt_appendFullCells_castAdd _ _).trans ?_
  refine (Scheme.rowAt_ladderBase_ladder (hS := k2AttachmentBase.noFull)
    k2AttachmentBase.wf p v).trans ?_
  rw [Scheme.baseIndex_natAdd, Equiv.symm_apply_apply]

/-- **A ladder point reads an attachment cell of grade one as the ladder point of its member over
that cell** (`hrowLA`). -/
theorem k1Grade2_hrowLA : ∀ p e, k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 →
    k1Grade2.{u}.rowAt (k1Lad p) (k1Att2 e) =
      k1Grade2.{u}.rowAt (k1Lad p) (k1Lad (p.1, Sum.inr e)) := by
  intro p e he
  rw [k1Grade2_hrowLL]
  refine (Scheme.rowAt_appendFullCells_castAdd _ _).trans ?_
  refine (Scheme.rowAt_ladderBase_old (hS := k2AttachmentBase.noFull)
    k2AttachmentBase.wf p he).trans ?_
  have hp := ladderIndex_parent (H := 8) (prof := k1Prof) (parent := Prod.fst)
    (ceil := Scheme.ladderCeil k1Prof) (Scheme.ladderCeil_le k1Prof_le) (p.1, Sum.inr e)
  rw [hp]
  rfl

/-- **Every cell at `(univ, 1)` is a ladder point** (`hone`). -/
theorem k1Grade2_hone : ∀ x, k1Grade2.{u}.toCellScheme.gradedIndex x =
    ((univ : Finset (Fin 4)), 1) → ∃ p, x = k1Lad p := by
  intro x hx
  induction x using Fin.addCases with
  | right i =>
    exact absurd (congrArg Prod.snd (hx.symm.trans (k1Grade2_gradedIndex_natAdd i))) (by decide)
  | left z =>
    induction z using Fin.addCases with
    | left e =>
      exact absurd ((congrArg Prod.fst (k1Grade2_hatt e)).symm.trans (congrArg Prod.fst hx))
        (k2AttachmentBase.scope_ne_univ e)
    | right j =>
      refine ⟨(Scheme.ladderEquiv _ _ 8).symm j, ?_⟩
      change _ = Fin.castAdd _ (Fin.natAdd _ (Scheme.ladderEquiv _ _ 8 _))
      rw [Equiv.apply_symm_apply]

/-- **A controller at the grade two** (`hexist`, through the grade two): the controller of the
code of the attachment labels. -/
theorem k1Grade2_hexist {j : ℕ} (hj : j ≤ 2) : ∀ k, 2 ≤ k → k ≤ j →
    ∃ f, k1Grade2.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), k) := by
  intro k hk hkj
  obtain rfl : k = 2 := le_antisymm (hkj.trans hj) hk
  exact ⟨Fin.natAdd _ (k1Cat2.equivFin ⟨k1Code, k1Code_mem⟩), k1Grade2_gradedIndex_natAdd _⟩

/-! ### The mirror theorem -/

/-- **The three controller conditions meet the mirror theorem**: with them and the other premises
above, `ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` gives, on the grade-two scheme
mirrored at the mixed faces of the interval plan, the capped lift from a mixed face `U` into any
face `W ⊇ U` at a grade `j ≤ 2`, for any placement `τ` of the cells of full scope at `W`. -/
theorem k1Grade2_cappedLift_mirror_mixed {U W : Finset (Fin 4)} (hU : U ∈ k2MF) (hUW : U ⊆ W)
    (τ : Fin k1Grade2.{u}.card → Fin (Scheme.mirror k1Grade2_hmix.{u}).card)
    (hτo : ∀ v, k1Grade2.{u}.mirrorOrig k2MF (τ v) = v) {j : ℕ}
    (hτg : ∀ v k, k1Grade2.{u}.toCellScheme.gradedIndex v = ((univ : Finset (Fin 4)), k) →
      k ≤ j → (Scheme.mirror k1Grade2_hmix.{u}).toCellScheme.gradedIndex (τ v) = (W, k))
    (hj2 : j ≤ 2) (hj1 : 1 ≤ j) (hjU : j ≤ #U) :
    (Scheme.mirror k1Grade2_hmix.{u}).rows.CappedLift (X := (U, j)) (Y := (W, j))
      ⟨hUW, le_rfl⟩ :=
  cappedLift_mirror_mixed (H := 8) (Att := k2AttachmentBase.S) (FA := leftFace)
    (FB := rightFace) (Pf := K1Member.{u}) (prof := k1Prof) (att := k1Att2) (lad := k1Lad)
    mixedFacesOf_spec k1Prof_le (by decide) isConsistent_k1Grade2 k1Grade2_hpos k1Grade2_hatt
    k1Grade2_hproperScope k2_hAtt (by decide) (by decide) not_subset_of_mem_mixedFacesOf
    k1Grade2_hlad k1Grade2_hrowLL k1Grade2_hrowLA k1Grade2_hone k1Grade2_hreadMember
    k1Grade2_hshadow k1Grade2_htwinAbove hU hUW τ hτo hτg (k1Grade2_hexist hj2) hj1 hjU

end VaughtConjecture.ProcessRank
