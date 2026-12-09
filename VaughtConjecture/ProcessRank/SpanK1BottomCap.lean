/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1SideLifts

/-!
# The side lifts of the grade-two scheme of the test with `K = 1`: the cap `⊥`

Process rank `ω₁`, the finite span of mutual rigidity: the side lifts of the grade-two scheme
`ProcessRank.k1Grade2` from `(sideFace s, 2)` into `(univ, 2)`, the premise
`ProcessRank.K1GradeTwoSideLift` of the legality of the mirrored grade-four scheme, as for `K = 2`.
The one-grade lift `CellScheme.Rows.cappedLift_of_ownerCappedLift` reduces each to owner-capped
lifts at the caps self-visible at the grade two.

Proved:
* **The cap `⊥`** (`ProcessRank.k1Grade2_hasOwnerCappedLifts_bot`, for the side `s`): for a
  prescription `p` lawful below `(sideFace s, 2)` with an owner `o`, the state of the attachment
  reading `p` capped at the label of `o` on the side and `⊥` on the opposite side is lawful below
  `(univ, 2)`.  The copy of `c₀` on the opposite side is designated and reads `⊥`, so the state is
  not separated, and its orbit code lies in the grade-two catalogue
  (`ProcessRank.orbitCode_mem_k1Cat2_of_not_isSeparated`); its section (`ProcessRank.k1Sec2`) is
  lawful on the grade-two scheme and reads the state on the attachment cells
  (`ProcessRank.k1Sec2_att`).

**Conditional**: the owner-capped lifts at the positive caps self-visible at the grade two are the
hypothesis `ProcessRank.K1PositiveCapLifts`, stated and not proved; they remain open.  From them,
with the cap `⊥` and the lift at the grade one (`ProcessRank.k1Ladder_cappedLift_side`, through
`ProcessRank.k1Grade2_cappedLift_one`), the side lift at the grade two follows
(`ProcessRank.k1GradeTwoSideLift_of_positiveCapLifts`), and the legality of the mirrored
grade-four scheme (`ProcessRank.k1Mirror4_isLegal_of_positiveCapLifts`), not outright.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### The attachment in the grade-two scheme -/

/-- The attachment is a source prefix of the grade-two scheme at every pair of a face other than
the ground set: every cell of proper scope is an attachment cell. -/
theorem isSourcePrefix_k1Att2 {F : Finset (Fin 4)} (hF : F ≠ univ) (j : ℕ) :
    k2AttachmentBase.{u}.S.toCellScheme.IsSourcePrefix k1Grade2.{u}.toCellScheme
      (Fin.castAdd k1Cat2.{u}.card ∘
        Fin.castAdd (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)) (F, j) :=
  ⟨isLowerEmbedding_k1Att2, fun t ↦ congrArg Prod.fst (k1Grade2_hatt t), fun d hd ↦ by
    obtain ⟨e, rfl⟩ := k1Grade2_hproperScope d fun h ↦ hF (univ_subset_iff.mp (h ▸ hd.1))
    exact ⟨e, rfl⟩⟩

/-! ### The section of a state of the attachment -/

/-- **The section of a state** on the grade-two scheme: the upper decoder of the state, at the
grade two with cap grade three and block bound `16`, applied to the row of its orbit code at the
grade two. -/
noncomputable def k1Sec2 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Grade2.{u}.card) : Label.{u} :=
  upperDecoderAt 2 3 16 P (k1Phi (orbitCode 2 P) z)

/-- The section of a state whose orbit code is in the grade-two catalogue is lawful. -/
theorem isLawful_k1Sec2 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : orbitCode 2 P ∈ k1Cat2) : k1Grade2.{u}.rows.IsLawful (k1Sec2 P) :=
  (isLawful_k1Phi hP).map_of_apply_eq_bot k1Grade2_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- The section reads the state on the attachment cells. -/
theorem k1Sec2_att {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : orbitCode 2 P ∈ k1Cat2) (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Sec2 P (k1Att2 e) = P e := by
  unfold k1Sec2
  rw [k1Phi_castAdd, k1ControllerRow_castAdd hP]
  exact upperDecoderAt_orbitCode e

/-- **A state lawful below `(univ, 2)` and not separated at the top cells has its orbit code at
the grade two in the grade-two catalogue**: admission binds only separated states. -/
theorem orbitCode_mem_k1Cat2_of_not_isSeparated {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ P d)
    (hsep : ¬ IsSeparated k1Tops fun x ↦ P (attField x)) : orbitCode 2 P ∈ k1Cat2 := by
  have hv (e : Fin k2AttachmentBase.{u}.S.card) : IsSelfVisible 1 (P e) := by
    have ho := (CellScheme.Rows.isLawfulBelow_iff_forall.mp hP).1 e
      ⟨subset_univ _, (by decide : ∀ d : Fin 8, attGrade d ≤ 2) e⟩
    exact ho.mono ((by decide : ∀ d : Fin 8, 1 ≤ attGrade d) e)
  refine mem_k1Cat2.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hP.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    fun _ h ↦ absurd h hsep

/-! ### Owner-capped lifts at the cap `⊥` -/

/-- Every attachment cell lies in a side or in the other. -/
theorem k1_att_cover (s : Bool) (e : Fin k2AttachmentBase.{u}.S.card) :
    k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ sideFace s ∨
      k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ sideFace (!s) := by
  cases s
  · exact k2_hAtt e
  · exact (k2_hAtt e).symm

/-- No attachment cell lies in both sides. -/
theorem k1_att_disjoint (s : Bool) (e : Fin k2AttachmentBase.{u}.S.card) :
    k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ sideFace s →
      k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ sideFace (!s) → False :=
  (by decide : ∀ s : Bool, ∀ d : Fin 8, attScope d ⊆ sideFace s → attScope d ⊆ sideFace (!s) →
    False) s e

/-- The copy of `c₀` on the other side does not lie in the side. -/
theorem k1_att_other_not_subset (s : Bool) :
    ¬ k2AttachmentBase.{u}.S.toCellScheme.scope (attField (sideField (!s) 0)) ⊆ sideFace s :=
  (by decide : ∀ s : Bool, ¬ attScope (attField.{u} (sideField (!s) 0)) ⊆ sideFace s) s

/-- A side is not the ground set. -/
theorem sideFace_ne_univ (s : Bool) : sideFace s ≠ univ := by
  cases s <;> decide

/-- **Owner-capped lifts at the cap `⊥` from a side.**  For a prescription `p` lawful below
`(sideFace s, 2)` with an owner `o`, the state of the attachment reading `p` capped at the label
of `o` on the side and `⊥` on the opposite side is lawful below `(univ, 2)` (glued from the two
sides).  The copy of `c₀` on the opposite side, a designated cell, reads `⊥`, so the state is not
separated, and its orbit code at the grade two lies in the grade-two catalogue; its section on the
grade-two scheme is lawful and reads the state on the attachment cells.  At the cap `⊥` the
ambient condition is empty. -/
theorem k1Grade2_hasOwnerCappedLifts_bot (s : Bool) :
    k1Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ (sideFace s)) 1 ⊥ := by
  intro p q hp _ _ o ho _ _
  have hpre := isSourcePrefix_k1Att2.{u} (sideFace_ne_univ s) 2
  have hs : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace s, 2)
      (p ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := k1Grade2.{u}.rows) (X := (sideFace s, 2)) le_rfl).mpr hp
    rwa [show k1Grade2.{u}.rows.comap hpre.isLowerEmbedding = k2AttachmentBase.{u}.S.rows from
      comap_rows_k1Att2] at this
  have hc : IsSelfVisible 2 (p o) := hp.isSelfVisible_of_gradedIndex_eq ho
  have hs' := hs.min_const_of_isSelfVisible hc
  set P : Fin k2AttachmentBase.{u}.S.card → Label.{u} := CellScheme.Rows.extendBot (sideFace s, 2)
    (fun d ↦ min ((p ∘ hpre.belowEquiv le_rfl) d) (p o)) with hPdef
  have hPF : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace s, 2) fun d ↦ P d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hPbot (d : Fin k2AttachmentBase.{u}.S.card)
      (hd : ¬ k2AttachmentBase.{u}.S.toCellScheme.scope d ⊆ sideFace s) : P d = ⊥ := by
    rw [hPdef]
    unfold CellScheme.Rows.extendBot
    exact dite_eq_right fun h ↦ hd h.1
  have hPG : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace (!s), 2) fun d ↦ P d :=
    (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ P d) (w' := fun _ ↦ ⊥)
      fun d hd ↦ hPbot d fun h ↦ k1_att_disjoint s d h hd.1).mpr
        (CellScheme.Rows.isLawfulBelow_const_bot _)
  have hP : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ P d :=
    hPF.glue hPG fun d hd ↦ (k1_att_cover s d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  have hsep : ¬ IsSeparated k1Tops fun x ↦ P (attField x) := fun h ↦ by
    have h1 : ⊥ < P (attField (sideField (!s) 0)) :=
      (h (sideField (!s) 0) (by cases s <;> exact .inl rfl)).1
    rw [hPbot _ (k1_att_other_not_subset s)] at h1
    exact lt_irrefl _ h1
  have hC := orbitCode_mem_k1Cat2_of_not_isSeparated hP hsep
  refine ⟨fun d ↦ k1Sec2 P d, (isLawful_k1Sec2 hC).isLawfulBelow _, fun e ↦ ?_,
    fun d ↦ by rw [min_bot_right, min_bot_right]⟩
  obtain ⟨t, rfl⟩ :=
    (hpre.belowEquiv (le_rfl : ((sideFace s, 2) : Finset (Fin 4) × ℕ) ≤ (sideFace s, 2))).surjective
      e
  change k1Sec2 P (k1Att2 t.1) = min (p (hpre.belowEquiv le_rfl t)) (p o)
  rw [k1Sec2_att hC, hPdef, CellScheme.Rows.extendBot_of_mem _ t.2]
  rfl

/-! ### The side lift at the grade two from the owner-capped lifts at the positive caps -/

/-- The ladder is a source prefix of the grade-two scheme at every pair of grade one. -/
theorem isSourcePrefix_k1Ladder_k1Grade2 (C : Finset (Fin 4)) :
    k1Ladder.{u}.toCellScheme.IsSourcePrefix k1Grade2.{u}.toCellScheme
      (Fin.castAdd k1Cat2.{u}.card) (C, 1) := by
  refine CellScheme.IsSourcePrefix.of_grade_le
    (Scheme.isLowerEmbedding_castAdd (S := k1Ladder.{u}) 2 _
      (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) k1Ladder_not_le)
    (fun t ↦ Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k1Grade2.{u}.toCellScheme.grade (Fin.natAdd _ i) = 2 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    have : (2 : ℕ) ≤ 1 := (le_of_eq hg.symm).trans hd
    omega
  | left t => exact ⟨t, rfl⟩

/-- **The grade-two scheme lifts from `(F, 1)` to `(univ, 1)`** when the ladder does. -/
theorem k1Grade2_cappedLift_one {F : Finset (Fin 4)}
    (hlad : k1Ladder.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩) :
    k1Grade2.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k1Ladder_k1Grade2.{u} univ
  refine (hpre.cappedLift_iff (R := k1Grade2.{u}.rows) _ le_rfl).mp ?_
  rw [show k1Grade2.{u}.rows.comap hpre.isLowerEmbedding = k1Ladder.{u}.rows from
    Scheme.comap_rows_castAdd (S := k1Ladder.{u}) (k := 2) (M := k1Cat2.{u}.card)
      (r := fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) (h := k1Ladder_not_le)]
  exact hlad

/-- **The owner-capped lifts at the positive caps** (a hypothesis, open), from the side `s`
(`{0, 1}` for `false`, `{2, 3}` for `true`): for every cap `c` self-visible at the grade two with
`⊥ < c`, the grade-two scheme has the owner-capped lifts from `(sideFace s, 2)` into `(univ, 2)`
at `c` (`CellScheme.Rows.HasOwnerCappedLifts`).  They are not proved here. -/
def K1PositiveCapLifts (s : Bool) : Prop :=
  ∀ c : Label.{u}, IsSelfVisible 2 c → ⊥ < c →
    k1Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ (sideFace s)) 1 c

/-- **The side lift at the grade two, conditional on the owner-capped lifts at the positive caps**
(`CellScheme.Rows.cappedLift_of_ownerCappedLift`): the lift at the grade one is proved
(`ProcessRank.k1Ladder_cappedLift_side`), the apex of the side sits at `(sideFace s, 2)`, the
owner-capped lifts at the cap `⊥` are `ProcessRank.k1Grade2_hasOwnerCappedLifts_bot`, and those at
the positive caps are the hypothesis `ProcessRank.K1PositiveCapLifts`. -/
theorem k1GradeTwoSideLift_of_positiveCapLifts (s : Bool) (hpos : K1PositiveCapLifts.{u} s) :
    K1GradeTwoSideLift.{u} s := by
  have hX : ∃ c, k1Grade2.{u}.toCellScheme.gradedIndex c = (sideFace s, 1 + 1) :=
    ⟨k1Att2 (attField (sideField s 3)), (k1Grade2_hatt _).trans (by cases s <;> rfl)⟩
  refine CellScheme.Rows.cappedLift_of_ownerCappedLift (j := 1) (subset_univ (sideFace s)) hX
    (k1Grade2_cappedLift_one (k1Ladder_cappedLift_side s)) fun c hc ↦ ?_
  rcases eq_bot_or_bot_lt c with rfl | hc0
  · exact k1Grade2_hasOwnerCappedLifts_bot s
  · exact hpos c hc hc0

/-- **Legality of the mirrored grade-four scheme, conditional on the owner-capped lifts at the
positive caps** (`ProcessRank.K1PositiveCapLifts` for both sides), which remain open. -/
theorem k1Mirror4_isLegal_of_positiveCapLifts (hpos : ∀ s, K1PositiveCapLifts.{u} s) :
    k1Mirror4.{u}.IsLegal :=
  k1Mirror4_isLegal_of_gradeTwoSideLifts fun s ↦ k1GradeTwoSideLift_of_positiveCapLifts s (hpos s)

end VaughtConjecture.ProcessRank
