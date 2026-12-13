/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanLevelMirror
import VaughtConjecture.ProcessRank.SpanK1GradeFourMixedLifts
import VaughtConjecture.ProcessRank.SpanK2GradeFourLifts

/-!
# The mixed-face lifts of the mirrored levels, on an arbitrary ground set

Process rank `ω₁`, toward the span of mutual forcing: the geometry of the mirror over an attachment
on `Fin n` whose cells lie inside one of two proper faces `FA`, `FB`, and the lifts from the mixed
faces of a family of faces into larger faces of the family, for the mirrored levels of the tower
(`ProcessRank.initTower`).

* **The mixed faces** of a family `R` of faces (`ProcessRank.MirrorAttachment.mixedFacesIn`): the
  faces of `R` inside neither side, other than the ground set.  They have a point and are proper
  (`ProcessRank.MirrorAttachment.mixedFacesIn_spec`); a face of `R` containing a mixed face is mixed
  or the ground set (`ProcessRank.MirrorAttachment.mem_mixedFacesIn_or_eq_univ`); the mirror premise
  follows from the attachment (`ProcessRank.MirrorAttachment.hmix_of_sides`).  No axiom of plans is
  used.
* **The lifts** (`ProcessRank.initTower_cappedLift_mixed`): for a mixed face `U`, a face `W ⊇ U` of
  the family, `1 ≤ j ≤ l`, `j ≤ |U|` and `j` at most the grade of the level, the rows of the
  mirrored level lift capped from `(U, j)` to `(W, l)`.  The cells of full scope are placed at their
  copies at `W` for a mixed `W` (`ProcessRank.MirrorAttachment.mCpy`), at themselves for the ground
  set; the grade of the target is raised by `CellScheme.Rows.cappedLift_of_fst_eq`.  The member type
  is inhabited by the member of the grade-two code of the admissible state.
* **The two four-point tests** (`ProcessRank.k1Mirror4_cappedLift_of_tower`,
  `ProcessRank.k2Mirror4_cappedLift_of_tower`): the statements of
  `ProcessRank.k1Mirror4_cappedLift` and `ProcessRank.k2Mirror4_cappedLift`, through the tower.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace ProcessRank.MirrorAttachment

variable {n : ℕ}

/-- **The mixed faces of a family of faces** of `Fin n` for two sides `FA`, `FB`: the faces of the
family inside neither side, other than the ground set. -/
def mixedFacesIn (R : Finset (Finset (Fin n))) (FA FB : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  R.filter fun U ↦ ¬ U ⊆ FA ∧ ¬ U ⊆ FB ∧ U ≠ univ

variable {R : Finset (Finset (Fin n))} {FA FB : Finset (Fin n)}

theorem mixedFacesIn_spec : ∀ U ∈ mixedFacesIn R FA FB, 1 ≤ #U ∧ U ≠ univ := fun _ hU ↦ by
  obtain ⟨-, hl, -, hne⟩ := mem_filter.mp hU
  exact ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr fun h ↦ hl (h ▸ empty_subset _)), hne⟩

theorem not_subset_of_mem_mixedFacesIn : ∀ U ∈ mixedFacesIn R FA FB, ¬ U ⊆ FA ∧ ¬ U ⊆ FB :=
  fun _ hU ↦ ⟨(mem_filter.mp hU).2.1, (mem_filter.mp hU).2.2.1⟩

/-- **A face of the family containing a mixed face is mixed or the ground set.** -/
theorem mem_mixedFacesIn_or_eq_univ {U W : Finset (Fin n)} (hU : U ∈ mixedFacesIn R FA FB)
    (hW : W ∈ R) (hUW : U ⊆ W) : W ∈ mixedFacesIn R FA FB ∨ W = univ := by
  by_cases hWu : W = univ
  · exact .inr hWu
  obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesIn U hU
  exact .inl (mem_filter.mpr ⟨hW, fun h ↦ hl (hUW.trans h), fun h ↦ hr (hUW.trans h), hWu⟩)

/-- The mixed faces of the four-point test are those of `Fin 4` for the sides `{0, 1}` and
`{2, 3}`. -/
theorem mixedFacesOf_eq_mixedFacesIn (R : Finset (Finset (Fin 4))) :
    mixedFacesOf R = mixedFacesIn R leftFace rightFace := rfl

/-- **The mirror premise from the attachment**: no mixed face lies inside the scope of a cell of
proper scope, which is the scope of a cell of the attachment, inside one of the sides. -/
theorem hmix_of_sides {Att T : Scheme.{u} n} {att : Fin Att.card → Fin T.card}
    (hatt : ∀ e, T.toCellScheme.gradedIndex (att e) = Att.toCellScheme.gradedIndex e)
    (hproperScope : ∀ x, T.toCellScheme.scope x ≠ univ → ∃ e, x = att e)
    (hAtt : ∀ e, Att.toCellScheme.scope e ⊆ FA ∨ Att.toCellScheme.scope e ⊆ FB) :
    ∀ c, T.toCellScheme.scope c ≠ univ → ∀ U ∈ mixedFacesIn R FA FB,
      ¬ U ⊆ T.toCellScheme.scope c := by
  intro c hc U hU hUc
  obtain ⟨e, rfl⟩ := hproperScope c hc
  rw [show T.toCellScheme.scope (att e) = Att.toCellScheme.scope e from
    congrArg Prod.fst (hatt e)] at hUc
  obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesIn U hU
  exact (hAtt e).elim (fun h ↦ hl (hUc.trans h)) fun h ↦ hr (hUc.trans h)

/-- Mirrors of equal schemes at the same mixed faces are equal. -/
theorem mirror_congr {MF : Finset (Finset (Fin n))} {T T' : Scheme.{u} n} (h : T = T')
    {hmix : ∀ c, T.toCellScheme.scope c ≠ univ → ∀ U ∈ MF, ¬ U ⊆ T.toCellScheme.scope c}
    {hmix' : ∀ c, T'.toCellScheme.scope c ≠ univ → ∀ U ∈ MF, ¬ U ⊆ T'.toCellScheme.scope c} :
    Scheme.mirror hmix = Scheme.mirror hmix' := by
  subst h
  rfl

end ProcessRank.MirrorAttachment

namespace ProcessRank

open MirrorAttachment

variable {n : ℕ} {Q : Type} [Fintype Q] {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ}
  {hS : S.NoFullOne} {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
  {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}
  {Cs : ℕ → Finset (Fin S.card → Label.{u})}

/-- **The mixed-face lifts of a mirrored level of the tower**: for a mixed face `U` of a family `R`
of faces, a face `W ⊇ U` of `R`, `1 ≤ j ≤ l`, `j ≤ |U|` and `j` at most the grade `k + 2` of the
level, the rows of the mirrored level lift capped from `(U, j)` to `(W, l)`.  Besides the data of
the tower, the premises are: the cells of the attachment lie inside one of two proper faces `FA`,
`FB`, and some state is admissible at the grade of the level.  The placement of the cells of full
scope is that of the copies at `W` for a mixed `W`, the cells themselves for the ground set
(`ProcessRank.initTower_cappedLift_mirror_mixed`). -/
theorem initTower_cappedLift_mixed {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hL : (initLvl H prof hS hS2 B C sel).Good φ T K B) (hwf : S.IsWellFormed) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (hB : 2 * S.card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) (k : ℕ) (hk : k + 2 ≤ n)
    {R : Finset (Finset (Fin n))} {FA FB : Finset (Fin n)}
    (hAtt : ∀ e, S.toCellScheme.scope e ⊆ FA ∨ S.toCellScheme.scope e ⊆ FB)
    (hFA : FA ≠ univ) (hFB : FB ≠ univ)
    {hmix : ∀ c, (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn R FA FB,
        ¬ U ⊆ (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.scope c}
    {U W : Finset (Fin n)} (hU : U ∈ mixedFacesIn R FA FB) (hW : W ∈ R) (hUW : U ⊆ W)
    {Wst : Fin S.card → Label.{u}} (hWst : SpanAdm S φ T K (k + 2) Wst) {j l : ℕ} (hj1 : 1 ≤ j)
    (hjU : j ≤ #U) (hjk : j ≤ k + 2) (hjl : j ≤ l) :
    (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, l)) ⟨hUW, hjl⟩ := by
  have : Nonempty Q :=
    ⟨sel ⟨orbitCode 2 Wst, (hC _).mpr (code_mem_of_spanAdm (by decide) hB (hWst.mono (by omega)))⟩⟩
  have : Fact (∀ U ∈ mixedFacesIn R FA FB, 1 ≤ #U ∧ U ≠ univ) := ⟨mixedFacesIn_spec⟩
  have : Fact (∀ q d, prof q d ≤ H) := ⟨hprof⟩
  suffices h : (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, j)) ⟨hUW, le_rfl⟩ by
    exact h.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (W, j)) (Y := (W, l))
      ⟨subset_refl _, hjl⟩ rfl)
  rcases mem_mixedFacesIn_or_eq_univ hU hW hUW with hm | rfl
  · refine initTower_cappedLift_mirror_mixed hL hwf hH hprof hB hC hsel hCs k hk mixedFacesIn_spec
      hAtt hFA hFB not_subset_of_mem_mixedFacesIn hU hUW (mCpy hmix hm) (mirrorOrig_mCpy hm) ?_
      hWst hjk hj1 hjU
    intro v g hv hg
    rw [mCpy_eq hm hv (hg.trans (hjU.trans (card_le_card hUW)))]
    exact gradedIndex_mCopyFull hm _ _ _
  · exact initTower_cappedLift_mirror_mixed hL hwf hH hprof hB hC hsel hCs k hk mixedFacesIn_spec
      hAtt hFA hFB not_subset_of_mem_mixedFacesIn hU (subset_univ _) (Fin.castAdd _)
      (fun v ↦ Scheme.mirrorOrig_castAdd _ _ v)
      (fun v _ hv _ ↦ (Scheme.gradedIndex_mirror_castAdd (hmix := hmix) v).trans hv) hWst hjk hj1
      hjU

/-! ### The two four-point tests -/

/-- The grade-four scheme of the test with `K = 1` is the grade-four level of its tower. -/
theorem k1Grade4_eq_initTower :
    k1Grade4.{u} = (initTower 8 k1Prof k2AttachmentBase.noFull attachment_not_le 16 k1Cat2 k1Sel
      k1Cs 2).sch :=
  k1Grade4_eq.trans (congrArg SpanLvl.sch k1Tower_two).symm

/-- The grade-four scheme of the test with `K = 2` is the grade-four level of its tower. -/
theorem k2Grade4_eq_initTower :
    k2Grade4.{u} = (initTower 8 (Scheme.rankProf k2AttachmentBase.S 8) k2AttachmentBase.noFull
      attachment_not_le 16 k2Cat2 k2Sel k2Cs 2).sch :=
  k2Grade4_eq.trans (congrArg SpanLvl.sch k2Tower_two).symm

/-- **The mixed-face lifts of the mirrored grade-four scheme of the test with `K = 1`, through the
tower** (`ProcessRank.initTower_cappedLift_mixed`): the statement of
`ProcessRank.k1Mirror4_cappedLift`. -/
theorem k1Mirror4_cappedLift_of_tower {U W : Finset (Fin 4)} (hU : U ∈ k2MF)
    (hW : W ∈ Geometry.intervalPlan univ) (hUW : U ⊆ W) {j k : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (hjk : j ≤ k) (hk4 : k ≤ 4) :
    k1Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, k)) ⟨hUW, hjk⟩ := by
  have hE := spanTower_embedded (initLvl_embedded (hS := k2AttachmentBase.noFull)
    (hS2 := attachment_not_le) (B := 16) (C := k1Cat2) (sel := k1Sel) (H := 8) (prof := k1Prof))
    16 k1Cs 2
  have hmix := hmix_of_sides (R := Geometry.intervalPlan univ) hE.gradedIndex_attEmb
    (fun x hx ↦ hE.exists_attEmb_of_scope_ne hx) k2_hAtt
  rw [show k1Mirror4.{u} = Scheme.mirror hmix from mirror_congr k1Grade4_eq_initTower]
  have hWst : SpanAdm k2AttachmentBase.{u}.S attField k1Tops 1 (2 + 2) k1Code4 :=
    spanAdm_of_mem (B := 16) (by rw [spanCatalogue_k1_four]; exact k1Code4_mem)
  exact initTower_cappedLift_mixed k1Lvl2_good k2AttachmentBase.wf (by decide) k1Prof_le
    (by decide : 2 * 8 ≤ 16) (fun R ↦ by rw [spanCatalogue_k1_two]) k1Grade2_controllerHyps.2.1
    mem_k1Cs 2 le_rfl k2_hAtt (by decide) (by decide) hU hW hUW
    hWst hj1 hjU
    ((hjk.trans hk4).trans le_rfl) hjk

/-- **The mixed-face lifts of the mirrored grade-four scheme of the test with `K = 2`, through the
tower** (`ProcessRank.initTower_cappedLift_mixed`): the statement of
`ProcessRank.k2Mirror4_cappedLift`. -/
theorem k2Mirror4_cappedLift_of_tower {U W : Finset (Fin 4)} (hU : U ∈ k2MF)
    (hW : W ∈ Geometry.intervalPlan univ) (hUW : U ⊆ W) {j k : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (hjk : j ≤ k) (hk4 : k ≤ 4) :
    k2Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, k)) ⟨hUW, hjk⟩ := by
  have hE := spanTower_embedded (initLvl_embedded (hS := k2AttachmentBase.noFull)
    (hS2 := attachment_not_le) (B := 16) (C := k2Cat2) (sel := k2Sel) (H := 8)
    (prof := Scheme.rankProf k2AttachmentBase.S 8)) 16 k2Cs 2
  have hmix := hmix_of_sides (R := Geometry.intervalPlan univ) hE.gradedIndex_attEmb
    (fun x hx ↦ hE.exists_attEmb_of_scope_ne hx) k2_hAtt
  rw [show k2Mirror4.{u} = Scheme.mirror hmix from mirror_congr k2Grade4_eq_initTower]
  have hWst : SpanAdm k2AttachmentBase.{u}.S attField k2Tops 2 (2 + 2) k2Code4 :=
    spanAdm_of_mem (B := 16) (by rw [spanCatalogue_k2_four]; exact k2Code4_mem)
  exact initTower_cappedLift_mixed k2Lvl2_good k2AttachmentBase.wf (by decide)
    (Scheme.rankProf_le _ _)
    (by decide : 2 * 8 ≤ 16) (fun R ↦ by rw [spanCatalogue_k2_two]) k2Grade2_controllerHyps.2.1
    mem_k2Cs 2 le_rfl k2_hAtt (by decide) (by decide) hU hW hUW
    hWst hj1 hjU
    ((hjk.trans hk4).trans le_rfl) hjk

end ProcessRank

end VaughtConjecture
