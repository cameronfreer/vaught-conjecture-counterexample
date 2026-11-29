/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.Extension.Restoration
import VaughtConjecture.ProcessRank.SpanK2Legality

/-!
# The side lifts of the grade-two scheme of the test with `K = 2`: the cap `⊥`

Process rank `ω₁`, the finite span of mutual rigidity: the side lifts of the grade-two scheme
`ProcessRank.k2Grade2` from `({0, 1}, 2)` and `({2, 3}, 2)` into `(univ, 2)`, the premise
`ProcessRank.K2GradeTwoSideLifts` of the legality of the mirrored grade-four scheme.  The one-grade
lift `CellScheme.Rows.cappedLift_of_ownerCappedLift` reduces each to owner-capped lifts at the
caps self-visible at the grade two.  Compiled here (theorem named):
* **the cap `⊥`**, from either side `F` (`ProcessRank.k2Grade2_hasOwnerCappedLifts_bot`, for a side
  `F` with its complement `G`; `ProcessRank.k2Grade2_hasOwnerCappedLifts_bot_side`): for a
  prescription `p` lawful below `(F, 2)` with an owner `o`, the state of the attachment reading
  `p` capped at the label of `o` on `F` and `⊥` on `G` is lawful below `(univ, 2)` (glued from the
  two sides, `CellScheme.Rows.IsLawfulBelow.glue`) and not separated at the top cells, so its
  orbit code lies in the grade-two catalogue
  (`ProcessRank.orbitCode_mem_k2Cat2_of_not_isSeparated`);
  its section (`ProcessRank.k2Sec2`, the upper decoder of the state applied to the row of its
  code) is lawful on the grade-two scheme and reads the state literally on the attachment cells
  (`ProcessRank.k2Sec2_att`).  No cap condition binds at `⊥`;
* **the reduction** (`ProcessRank.k2Grade2_cappedLift_two_of`): the side lift at the grade two
  follows from the owner-capped lifts at the positive caps, with the lift at the grade one
  (`ProcessRank.k2Grade2_cappedLift_one`) and the attachment cells `3` and `7` at `({0, 1}, 2)` and
  `({2, 3}, 2)`; hence legality of the mirrored grade-four scheme from those owner-capped lifts
  (`ProcessRank.k2Mirror4_isLegal_of_ownerCappedLifts`).

Open: the owner-capped lifts at the positive caps (the ambient must then be matched capped on the
other side and on the ladder and controller cells as well), hence the legality of the mirrored
scheme, the four-point span of mutual rigidity of the test pair, and the countable upper bound on
the Scott classes.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### The attachment in the grade-two scheme -/

/-- The attachment cells form a lower embedding of the attachment into the grade-two scheme. -/
theorem isLowerEmbedding_k2Att_k2Grade2 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k2Grade2.{u}.toCellScheme k2Att :=
  (Scheme.isLowerEmbedding_castAdd (S := k2Ladder.{u}) 2 _
    (fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) k2Ladder_not_le).comp
    (Scheme.isLowerEmbedding_castAdd (S := k2AttachmentBase.{u}.S) 1 _ _ k2AttachmentBase.noFull)

/-- The rows of the grade-two scheme pull back to those of the attachment. -/
theorem comap_rows_k2Att_k2Grade2 :
    k2Grade2.{u}.rows.comap isLowerEmbedding_k2Att_k2Grade2 = k2AttachmentBase.{u}.S.rows := by
  have h := CellScheme.Rows.comap_comap k2Grade2.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k2Ladder.{u}) 2 _
      (fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) k2Ladder_not_le)
    (Scheme.isLowerEmbedding_castAdd (S := k2AttachmentBase.{u}.S) 1 _ _ k2AttachmentBase.noFull)
  rw [Scheme.comap_rows_castAdd (S := k2Ladder.{u}) (k := 2) (M := k2Cat2.{u}.card)
    (r := fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) (h := k2Ladder_not_le),
    Scheme.comap_rows_castAdd (h := k2AttachmentBase.noFull)] at h
  exact h.symm

/-- The attachment is a source prefix of the grade-two scheme at every pair of a face other than
the ground set: every cell of proper scope is an attachment cell. -/
theorem isSourcePrefix_k2Att_k2Grade2 {F : Finset (Fin 4)} (hF : F ≠ univ) (j : ℕ) :
    k2AttachmentBase.{u}.S.toCellScheme.IsSourcePrefix k2Grade2.{u}.toCellScheme k2Att (F, j) :=
  ⟨isLowerEmbedding_k2Att_k2Grade2, fun t ↦ congrArg Prod.fst (k2Grade2_hatt t), fun d hd ↦ by
    obtain ⟨e, rfl⟩ := k2Grade2_hproperScope d fun h ↦ hF (univ_subset_iff.mp (h ▸ hd.1))
    exact ⟨e, rfl⟩⟩

/-! ### The section of a state of the attachment -/

/-- **The section of a state** on the grade-two scheme: the upper decoder of the state, at the
grade two with cap grade three and block bound `16`, applied to the row of its orbit code at the
grade two. -/
noncomputable def k2Sec2 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k2Grade2.{u}.card) : Label.{u} :=
  upperDecoderAt 2 3 16 P (k2Phi (orbitCode 2 P) z)

/-- The section of a state whose orbit code is in the grade-two catalogue is lawful. -/
theorem isLawful_k2Sec2 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : orbitCode 2 P ∈ k2Cat2) : k2Grade2.{u}.rows.IsLawful (k2Sec2 P) :=
  (isLawful_k2Phi hP).map_of_apply_eq_bot k2Grade2_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- The section reads the state on the attachment cells. -/
theorem k2Sec2_att {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : orbitCode 2 P ∈ k2Cat2) (e : Fin k2AttachmentBase.{u}.S.card) :
    k2Sec2 P (k2Att e) = P e := by
  unfold k2Sec2
  rw [k2Phi_att hP]
  exact upperDecoderAt_orbitCode e

/-- **A state lawful below `(univ, 2)` and not separated at the top cells has its orbit code at
the grade two in the grade-two catalogue.** -/
theorem orbitCode_mem_k2Cat2_of_not_isSeparated {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ P d)
    (hsep : ¬ IsSeparated k2Tops fun x ↦ P (attField x)) : orbitCode 2 P ∈ k2Cat2 := by
  have hv (e : Fin k2AttachmentBase.{u}.S.card) : IsSelfVisible 1 (P e) := by
    have ho := (CellScheme.Rows.isLawfulBelow_iff_forall.mp hP).1 e
      ⟨subset_univ _, (by decide : ∀ d : Fin 8, attGrade d ≤ 2) e⟩
    exact ho.mono ((by decide : ∀ d : Fin 8, 1 ≤ attGrade d) e)
  refine mem_k2Cat2.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hP.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    fun _ h ↦ absurd h hsep

/-! ### Owner-capped lifts at the cap `⊥` -/

/-- **Owner-capped lifts at the cap `⊥`** from a side `F` of the attachment: for a prescription `p`
lawful below `(F, 2)` with an owner `o`, the state of the attachment reading `p` capped at the
label of `o` on the side `F` and `⊥` on the other side `G` is lawful below `(univ, 2)` (glued from
the two sides) and not separated at the top cells (a top field on `G` reads `⊥`), so its orbit code
at the grade two lies in the grade-two catalogue; its section on the grade-two scheme is lawful
and reads the state on the attachment cells.  At the cap `⊥` the ambient condition is empty. -/
theorem k2Grade2_hasOwnerCappedLifts_bot {F G : Finset (Fin 4)} (hF : F ≠ univ)
    (hcover : ∀ e, k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ F ∨
      k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ G)
    (hFG : ∀ e, k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ F →
      k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ G → False)
    (x₀ : Fin 4 ⊕ Fin 4) (hx₀ : IsDesignated k2Tops x₀)
    (hx₀F : ¬ k2AttachmentBase.{u}.S.toCellScheme.scope (attField x₀) ⊆ F) :
    k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ F) 1 ⊥ := by
  intro p q hp _ _ o ho _ _
  have hpre := isSourcePrefix_k2Att_k2Grade2.{u} hF 2
  have hs : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (F, 2) (p ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := k2Grade2.{u}.rows) (X := (F, 2)) le_rfl).mpr hp
    rwa [show k2Grade2.{u}.rows.comap hpre.isLowerEmbedding = k2AttachmentBase.{u}.S.rows from
      comap_rows_k2Att_k2Grade2] at this
  have hc : IsSelfVisible 2 (p o) := hp.isSelfVisible_of_gradedIndex_eq ho
  have hs' := hs.min_const_of_isSelfVisible hc
  set P : Fin k2AttachmentBase.{u}.S.card → Label.{u} := CellScheme.Rows.extendBot (F, 2)
    (fun d ↦ min ((p ∘ hpre.belowEquiv le_rfl) d) (p o)) with hPdef
  have hPF : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (F, 2) fun d ↦ P d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hPbot (d : Fin k2AttachmentBase.{u}.S.card)
      (hd : ¬ k2AttachmentBase.{u}.S.toCellScheme.scope d ⊆ F) : P d = ⊥ := by
    rw [hPdef]
    unfold CellScheme.Rows.extendBot
    exact dite_eq_right fun h ↦ hd h.1
  have hPG : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (G, 2) fun d ↦ P d :=
    (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ P d) (w' := fun _ ↦ ⊥)
      fun d hd ↦ hPbot d fun h ↦ hFG d h hd.1).mpr (CellScheme.Rows.isLawfulBelow_const_bot _)
  have hP : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ P d :=
    hPF.glue hPG fun d hd ↦ (hcover d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  have hsep : ¬ IsSeparated k2Tops fun x ↦ P (attField x) := fun h ↦ by
    have h1 : ⊥ < P (attField x₀) := (h x₀ hx₀).1
    rw [hPbot _ hx₀F] at h1
    exact lt_irrefl _ h1
  have hC := orbitCode_mem_k2Cat2_of_not_isSeparated hP hsep
  refine ⟨fun d ↦ k2Sec2 P d, (isLawful_k2Sec2 hC).isLawfulBelow _, fun e ↦ ?_,
    fun d ↦ by rw [min_bot_right, min_bot_right]⟩
  obtain ⟨t, rfl⟩ :=
    (hpre.belowEquiv (le_rfl : ((F, 2) : Finset (Fin 4) × ℕ) ≤ (F, 2))).surjective e
  change k2Sec2 P (k2Att t.1) = min (p (hpre.belowEquiv le_rfl t)) (p o)
  rw [k2Sec2_att hC, hPdef, CellScheme.Rows.extendBot_of_mem _ t.2]
  rfl

/-- **Owner-capped lifts at the cap `⊥` from `{0, 1}`.** -/
theorem k2Grade2_hasOwnerCappedLifts_bot_left :
    k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ leftFace) 1 ⊥ :=
  k2Grade2_hasOwnerCappedLifts_bot (G := rightFace) (by decide) k2_hAtt
    (fun e ↦ (by decide : ∀ d : Fin 8, attScope d ⊆ leftFace → attScope d ⊆ rightFace → False) e)
    (.inr 0) (.inl rfl) (by change ¬ attScope 4 ⊆ leftFace; decide)

/-- **Owner-capped lifts at the cap `⊥` from `{2, 3}`.** -/
theorem k2Grade2_hasOwnerCappedLifts_bot_right :
    k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ rightFace) 1 ⊥ :=
  k2Grade2_hasOwnerCappedLifts_bot (G := leftFace) (by decide) (fun e ↦ (k2_hAtt e).symm)
    (fun e ↦ (by decide : ∀ d : Fin 8, attScope d ⊆ rightFace → attScope d ⊆ leftFace → False) e)
    (.inl 0) (.inl rfl) (by change ¬ attScope 0 ⊆ rightFace; decide)

/-- **Owner-capped lifts at the cap `⊥` from either side** of the attachment. -/
theorem k2Grade2_hasOwnerCappedLifts_bot_side {F : Finset (Fin 4)}
    (hF : F = leftFace ∨ F = rightFace) :
    k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ F) 1 ⊥ := by
  rcases hF with rfl | rfl
  exacts [k2Grade2_hasOwnerCappedLifts_bot_left, k2Grade2_hasOwnerCappedLifts_bot_right]

/-! ### The side lift at the grade two from the owner-capped lifts at the positive caps -/

/-- The ladder is a source prefix of the grade-two scheme at every pair of grade one. -/
theorem isSourcePrefix_k2Ladder_k2Grade2 (C : Finset (Fin 4)) :
    k2Ladder.{u}.toCellScheme.IsSourcePrefix k2Grade2.{u}.toCellScheme
      (Fin.castAdd k2Cat2.{u}.card) (C, 1) := by
  refine CellScheme.IsSourcePrefix.of_grade_le
    (Scheme.isLowerEmbedding_castAdd (S := k2Ladder.{u}) 2 _
      (fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) k2Ladder_not_le)
    (fun t ↦ Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k2Grade2.{u}.toCellScheme.grade (Fin.natAdd _ i) = 2 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    have : (2 : ℕ) ≤ 1 := (le_of_eq hg.symm).trans hd
    omega
  | left t => exact ⟨t, rfl⟩

/-- **The grade-two scheme lifts from `(F, 1)` to `(univ, 1)`** when the ladder does. -/
theorem k2Grade2_cappedLift_one {F : Finset (Fin 4)}
    (hlad : k2Ladder.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩) :
    k2Grade2.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k2Ladder_k2Grade2.{u} univ
  refine (hpre.cappedLift_iff (R := k2Grade2.{u}.rows) _ le_rfl).mp ?_
  rw [show k2Grade2.{u}.rows.comap hpre.isLowerEmbedding = k2Ladder.{u}.rows from
    Scheme.comap_rows_castAdd (S := k2Ladder.{u}) (k := 2) (M := k2Cat2.{u}.card)
      (r := fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) (h := k2Ladder_not_le)]
  exact hlad

/-- **The side lift of the grade-two scheme at the grade two from the owner-capped lifts at the
positive caps** (`CellScheme.Rows.cappedLift_of_ownerCappedLift`): the lift at the grade one is
compiled, the attachment cells `3` and `7` sit at `({0, 1}, 2)` and `({2, 3}, 2)`, and the
owner-capped lifts at the cap `⊥` are `ProcessRank.k2Grade2_hasOwnerCappedLifts_bot_side`. -/
theorem k2Grade2_cappedLift_two_of {F : Finset (Fin 4)} (hF : F = leftFace ∨ F = rightFace)
    (hpos : ∀ c : Label.{u}, IsSelfVisible 2 c → ⊥ < c →
      k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ F) 1 c) :
    k2Grade2.{u}.rows.CappedLift (X := (F, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩ := by
  have hX : ∃ c, k2Grade2.{u}.toCellScheme.gradedIndex c = (F, 1 + 1) := by
    rcases hF with rfl | rfl
    · exact ⟨k2Att (3 : Fin 8), (k2Grade2_hatt _).trans rfl⟩
    · exact ⟨k2Att (7 : Fin 8), (k2Grade2_hatt _).trans rfl⟩
  have hlift : k2Grade2.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
    rcases hF with rfl | rfl
    · exact k2Grade2_cappedLift_one (k2Ladder_cappedLift_one (by decide) k2Att_cappedLift_left_one)
    · exact k2Grade2_cappedLift_one
        (k2Ladder_cappedLift_one (by decide) k2Att_cappedLift_right_one)
  refine CellScheme.Rows.cappedLift_of_ownerCappedLift (j := 1) (subset_univ F) hX hlift
    fun c hc ↦ ?_
  rcases eq_bot_or_bot_lt c with rfl | hc0
  · exact k2Grade2_hasOwnerCappedLifts_bot_side hF
  · exact hpos c hc hc0

/-- **Legality of the mirrored grade-four scheme from the owner-capped lifts of the grade-two
scheme at the positive caps** of grade two, from each side. -/
theorem k2Mirror4_isLegal_of_ownerCappedLifts
    (hpos : ∀ F : Finset (Fin 4), (F = leftFace ∨ F = rightFace) → ∀ c : Label.{u},
      IsSelfVisible 2 c → ⊥ < c → k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ F) 1 c) :
    k2Mirror4.{u}.IsLegal :=
  k2Mirror4_isLegal_of_gradeTwoSideLifts
    ⟨k2Grade2_cappedLift_two_of (.inl rfl) (hpos _ (.inl rfl)),
      k2Grade2_cappedLift_two_of (.inr rfl) (hpos _ (.inr rfl))⟩

end VaughtConjecture.ProcessRank
