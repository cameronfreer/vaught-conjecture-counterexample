/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointSideGrades

/-!
# Bountifulness of the mirrored top level over the disjoint attachment

Process rank `ω₁`, toward the span of mutual forcing: every inclusion of graded faces of the
mirrored level of the tower over the disjoint attachment at the grade `n + n` lifts capped.

* **The attachment in the mirrored level** (`ProcessRank.DisjointAtt.isLowerEmbedding_mirrorAtt`,
  `ProcessRank.DisjointAtt.comap_rows_mirrorAtt`): the attachment cells form a lower embedding of
  the attachment into the mirrored level, pulling back its rows; a copy has a mixed scope, inside
  no side.  Composed with a side copy, the cells below a pair `(C.map e, j)` inside the side are
  the copies of the cells of the scheme below `(C, j)`
  (`ProcessRank.DisjointAtt.image_mirrorSide_below`).
* **Inside a side** (`ProcessRank.DisjointAtt.mirror_cappedLift_of_subset_side`): the lifts of
  the scheme, bountiful since legal, carried along the side copy.
* **Bountifulness** (`ProcessRank.DisjointAtt.mirror_isBountiful`): inside a side as above; from a
  mixed face by the mixed-face lifts (`ProcessRank.initTower_cappedLift_mixed`); within the ground
  set at any two grades; and from a face inside a side into a face inside neither side, through the
  side face into the ground set at the same grade (the side lifts at every grade,
  `ProcessRank.DisjointAtt.initTower_cappedLift_side`, carried to the mirror by
  `Scheme.cappedLift_mirror_of`), extracted into a mixed face from its lift into the ground set
  (`CellScheme.Rows.cappedLift_of_extend`), then raised within the face.
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label MirrorAttachment

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ}
  {prof : Q → Fin (disjointScheme S).card → ℕ} {hD : (disjointScheme S).NoFullOne}

/-! ### The sides as embeddings -/

/-- The embedding of the side `b`. -/
def sideEmb (n : ℕ) (b : Bool) : Fin n ↪ Fin (n + n) :=
  bif b then Fin.natAddEmb n else Fin.castAddEmb n

theorem side_eq_map (b : Bool) : side n b = univ.map (sideEmb n b) := by
  cases b <;> rfl

theorem gradedIndex_sideCopy (b : Bool) (d : Fin S.card) :
    (disjointScheme S).toCellScheme.gradedIndex (sideCopy S b d) =
      ((S.toCellScheme.scope d).map (sideEmb n b), S.toCellScheme.grade d) := by
  cases b
  · exact gradedIndex_castAdd S d
  · exact gradedIndex_natAdd S d

/-- A face moved to a side is a face of the disjoint plan exactly when it is a face of `S`. -/
theorem map_sideEmb_mem_iff (hwf : S.IsWellFormed) (b : Bool) (C : Finset (Fin n)) :
    C.map (sideEmb n b) ∈ disjointPlan S.toCellScheme.faces ↔ C ∈ S.toCellScheme.faces := by
  cases b
  · have h : C ∈ (disjointPlan S.toCellScheme.faces).preimage (Finset.map (Fin.castAddEmb n))
        (map_injective _).injOn ↔ _ := mem_preimage
    rw [preimage_left hwf] at h
    exact h.symm
  · have h : C ∈ (disjointPlan S.toCellScheme.faces).preimage (Finset.map (Fin.natAddEmb n))
        (map_injective _).injOn ↔ _ := mem_preimage
    rw [preimage_right hwf] at h
    exact h.symm

/-! ### The attachment in the mirrored level -/

section Mirror

variable {j : ℕ} {N : SpanLvl (disjointScheme S) H prof hD j}
  {R : Finset (Finset (Fin (n + n)))}
  {hmix : ∀ c, N.sch.toCellScheme.scope c ≠ univ →
    ∀ U ∈ mixedFacesIn R (leftSide n) (rightSide n), ¬ U ⊆ N.sch.toCellScheme.scope c}

/-- **The attachment cells form a lower embedding of the attachment into the mirrored level**: a
cell below an attachment cell has scope inside a side, so it is no copy, and it is an attachment
cell of the level. -/
theorem isLowerEmbedding_mirrorAtt (hE : N.Embedded) :
    (disjointScheme S).toCellScheme.IsLowerEmbedding (Scheme.mirror hmix).toCellScheme
      fun e ↦ Fin.castAdd _ (N.attEmb e) where
  injective := (Fin.castAdd_injective _ _).comp hE.attLowerEmb.injective
  grade_eq t := (congrArg Prod.snd (Scheme.gradedIndex_mirror_castAdd (hmix := hmix)
    _)).trans (hE.attLowerEmb.grade_eq t)
  le_iff s t := by
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := hmix),
      Scheme.gradedIndex_mirror_castAdd (hmix := hmix)]
    exact hE.attLowerEmb.le_iff s t
  mem_range t d hd := by
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := hmix), hE.gradedIndex_attEmb] at hd
    induction d using Fin.addCases with
    | left c =>
      rw [Scheme.gradedIndex_mirror_castAdd (hmix := hmix), ← hE.gradedIndex_attEmb t] at hd
      obtain ⟨e, rfl⟩ := hE.attLowerEmb.mem_range t c hd
      exact ⟨e, rfl⟩
    | right i =>
      exfalso
      have hs : (Scheme.mirror hmix).toCellScheme.scope (Fin.natAdd _ i) ⊆
          (disjointScheme S).toCellScheme.scope t := hd.1
      rw [Scheme.scope_mirror_natAdd] at hs
      obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesIn _ ((N.sch.copyEquiv _).symm i).2.1
      rcases scope_subset_sides t with h | h
      exacts [hl (hs.trans h), hr (hs.trans h)]

/-- **The rows of the mirrored level pull back to those of the attachment.** -/
theorem comap_rows_mirrorAtt (hE : N.Embedded) :
    (Scheme.mirror hmix).rows.comap (isLowerEmbedding_mirrorAtt hE) = (disjointScheme S).rows := by
  rw [← hE.comap_rows_attEmb]
  ext s t
  rw [CellScheme.Rows.comap_row, CellScheme.Rows.comap_row]
  exact N.sch.rows.row_congr (Scheme.mirrorOrig_castAdd _ _ _) (Scheme.mirrorOrig_castAdd _ _ _)

/-- **The cells of the mirrored level below a pair inside a side** are the copies on that side of
the cells of the scheme below the pair moved back: a copy has a mixed scope, and an attachment cell
inside a side is the copy of a cell of the scheme there. -/
theorem image_mirrorSide_below (hwf : S.IsWellFormed) (hn : 0 < n) (hE : N.Embedded) (b : Bool)
    (C : Finset (Fin n)) (g : ℕ) :
    (fun d ↦ Fin.castAdd _ (N.attEmb (sideCopy S b d))) '' S.toCellScheme.below (C, g) =
      (Scheme.mirror hmix).toCellScheme.below (C.map (sideEmb n b), g) := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [CellScheme.mem_below, Scheme.gradedIndex_mirror_castAdd (hmix := hmix),
      hE.gradedIndex_attEmb, gradedIndex_sideCopy]
    exact ⟨map_subset_map.mpr hd.1, hd.2⟩
  · intro hz
    have hCb : C.map (sideEmb n b) ⊆ side n b := side_eq_map b ▸ map_subset_map.mpr (subset_univ _)
    induction z using Fin.addCases with
    | right i =>
      exfalso
      have hs : (Scheme.mirror hmix).toCellScheme.scope (Fin.natAdd _ i) ⊆ side n b :=
        hz.1.trans hCb
      rw [Scheme.scope_mirror_natAdd] at hs
      obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesIn _ ((N.sch.copyEquiv _).symm i).2.1
      cases b
      exacts [hl hs, hr hs]
    | left c =>
      rw [CellScheme.mem_below, Scheme.gradedIndex_mirror_castAdd (hmix := hmix)] at hz
      obtain ⟨e, rfl⟩ := hE.exists_attEmb_of_scope_ne (z := c) fun h ↦
        side_ne_univ hn b (univ_subset_iff.mp (h ▸ hz.1.trans hCb))
      rw [hE.gradedIndex_attEmb] at hz
      obtain ⟨b', d, rfl⟩ := exists_sideCopy e
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · rw [gradedIndex_sideCopy] at hz
        exact ⟨d, ⟨map_subset_map.mp hz.1, hz.2⟩, rfl⟩
      · exact absurd (hz.1.trans hCb) (not_subset_side_of_subset_not hwf b
          (by simpa using scope_sideCopy_subset (!b) d))

/-- The side copies into the mirrored level: a lower embedding of the scheme. -/
theorem isLowerEmbedding_mirrorSide (hwf : S.IsWellFormed) (hE : N.Embedded) (b : Bool) :
    S.toCellScheme.IsLowerEmbedding (Scheme.mirror hmix).toCellScheme
      fun d ↦ Fin.castAdd _ (N.attEmb (sideCopy S b d)) :=
  (isLowerEmbedding_mirrorAtt hE).comp (isLowerEmbedding_side hwf b)

/-- The rows of the mirrored level pull back along a side copy to those of the scheme. -/
theorem comap_rows_mirrorSide (hwf : S.IsWellFormed) (hE : N.Embedded) (b : Bool) :
    (Scheme.mirror hmix).rows.comap (isLowerEmbedding_mirrorSide hwf hE b) = S.rows := by
  have h := CellScheme.Rows.comap_comap (Scheme.mirror hmix).rows (isLowerEmbedding_mirrorAtt hE)
    (isLowerEmbedding_side hwf b)
  rw [comap_rows_mirrorAtt hE, comap_rows_side hwf b] at h
  exact h.symm

/-- **Lifts inside a side** of the mirrored level: the capped lifts of the scheme, bountiful since
legal, carried along the side copy (`CellScheme.Rows.CappedLift.of_comap`). -/
theorem mirror_cappedLift_of_subset_side (hS : S.IsLegal) (hn : 0 < n) (hE : N.Embedded)
    (hfaces : N.sch.toCellScheme.faces = disjointPlan S.toCellScheme.faces) (b : Bool)
    {X Y : Finset (Fin (n + n)) × ℕ} (hX : X ∈ (Scheme.mirror hmix).toCellScheme.gradedFaces)
    (hY : Y ∈ (Scheme.mirror hmix).toCellScheme.gradedFaces) (h : X ≤ Y)
    (hYb : Y.1 ⊆ side n b) : (Scheme.mirror hmix).rows.CappedLift h := by
  have hwf := hS.isWellFormed
  have hfM : (Scheme.mirror hmix).toCellScheme.faces = disjointPlan S.toCellScheme.faces := hfaces
  obtain ⟨X1, X2⟩ := X
  obtain ⟨Y1, Y2⟩ := Y
  obtain ⟨C', -, rfl⟩ := Finset.subset_map_iff.mp (side_eq_map b ▸ hYb)
  obtain ⟨C, hCC', rfl⟩ := Finset.subset_map_iff.mp h.1
  have hgX : (C, X2) ∈ S.toCellScheme.gradedFaces := by
    refine ⟨(map_sideEmb_mem_iff hwf b C).mp (hfM ▸ hX.1), hX.2.1, ?_⟩
    rw [← card_map (sideEmb n b)]
    exact hX.2.2
  have hgY : (C', Y2) ∈ S.toCellScheme.gradedFaces := by
    refine ⟨(map_sideEmb_mem_iff hwf b C').mp (hfM ▸ hY.1), hY.2.1, ?_⟩
    rw [← card_map (sideEmb n b)]
    exact hY.2.2
  have hl := hS.isBountiful hgX hgY (⟨hCC', h.2⟩ : (C, X2) ≤ (C', Y2))
  rw [← comap_rows_mirrorSide (hmix := hmix) hwf hE b] at hl
  exact CellScheme.Rows.CappedLift.of_comap (isLowerEmbedding_mirrorSide hwf hE b)
    (image_mirrorSide_below hwf hn hE b C X2) (image_mirrorSide_below hwf hn hE b C' Y2) le_rfl hl

end Mirror

/-! ### Bountifulness -/

variable {hD2 : ∀ d, ¬ ((univ : Finset (Fin (n + n))), 2) ≤
    (disjointScheme S).toCellScheme.gradedIndex d}
  {T : Set (Fin S.card)} {K B : ℕ} {C : Finset (Fin (disjointScheme S).card → Label.{u})}
  {sel : C → Q} {Cs : ℕ → Finset (Fin (disjointScheme S).card → Label.{u})}

/-- The levels of the tower have the faces of the disjoint plan. -/
theorem initTower_faces : ∀ k, (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.faces =
    disjointPlan S.toCellScheme.faces
  | 0 => rfl
  | k + 1 => initTower_faces k

/-- **The mirrored top level of the tower over the disjoint attachment is bountiful**, for a
legal scheme and a member family with the data of the tower and the grade-one side lifts of its
ladder base.  The level is the level `k` with `k + 2 = n + n`, the arity of the attachment; this
hypothesis excludes the arity zero, where the attachment has no points and the tower no level.
An inclusion `X ≤ Y` of graded faces lifts: inside a side through the scheme; from a mixed face by
the mixed-face lifts; within the ground set; and from a face inside a side into a face inside
neither side through the side face into the ground set at the grade of `X` (the side lifts at every
grade, carried to the mirror), extracted into a mixed face from its lift into the ground set, then
raised within the face.  The top cells have grade at most the threshold (`hTK`). -/
theorem mirror_isBountiful (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H) (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B)
    (hone : ∀ b, (Scheme.ladderBase H prof hD).rows.CappedLift (X := (side n b, 1))
      (Y := ((univ : Finset (Fin (n + n))), 1)) ⟨subset_univ _, le_rfl⟩)
    (k : ℕ) (hk : k + 2 = n + n)
    {hmix : ∀ c, (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.scope c} :
    (Scheme.mirror hmix).rows.IsBountiful := by
  intro X Y hX hY h
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  have hE := spanTower_embedded (initLvl_embedded (H := H) (prof := prof) (hS := hD) (hS2 := hD2)
    (B := B) (C := C) (sel := sel)) B Cs k
  have hfaces := initTower_faces (H := H) (prof := prof) (hD := hD) (hD2 := hD2) (B := B) (C := C)
    (sel := sel) (Cs := Cs) k
  have hfM : (Scheme.mirror hmix).toCellScheme.faces = disjointPlan S.toCellScheme.faces := hfaces
  have hface {Z : Finset (Fin (n + n)) × ℕ}
      (hZ : Z ∈ (Scheme.mirror hmix).toCellScheme.gradedFaces) :
      Z.1 ∈ disjointPlan S.toCellScheme.faces := hfM ▸ hZ.1
  have hcard (U : Finset (Fin (n + n))) : #U ≤ k + 2 :=
    (card_le_univ U).trans_eq (by rw [Fintype.card_fin, hk])
  -- the mixed-face lifts
  have hmixed {U W : Finset (Fin (n + n))}
      (hU : U ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n))
      (hW : W ∈ disjointPlan S.toCellScheme.faces) (hUW : U ⊆ W) {j l : ℕ} (hj1 : 1 ≤ j)
      (hjU : j ≤ #U) (hjl : j ≤ l) :
      (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, l)) ⟨hUW, hjl⟩ :=
    initTower_cappedLift_mixed hL (isWellFormed hwf) hH hprof hB hC hsel hCs k (by omega)
      scope_subset_sides (leftSide_ne_univ hn) (rightSide_ne_univ hn) hU hW hUW
      (spanAdm_bot (S := S) (T := T) (K := K) (k + 2)) hj1 hjU (hjU.trans (hcard U)) hjl
  -- inside a side
  by_cases hYl : Y.1 ⊆ side n false
  · exact mirror_cappedLift_of_subset_side hS hn hE hfaces false hX hY h hYl
  by_cases hYr : Y.1 ⊆ side n true
  · exact mirror_cappedLift_of_subset_side hS hn hE hfaces true hX hY h hYr
  -- within the ground set
  by_cases hXu : X.1 = univ
  · exact CellScheme.Rows.cappedLift_of_fst_eq h
      (hXu.trans (univ_subset_iff.mp (hXu ▸ h.1)).symm)
  -- from a mixed face
  by_cases hXm : X.1 ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n)
  · exact hmixed hXm (hface hY) h.1 hX.2.1 hX.2.2 h.2
  -- from a face inside a side into a face inside neither side
  obtain ⟨b, hb⟩ : ∃ b, X.1 ⊆ side n b := by
    by_contra hc
    push Not at hc
    exact hXm (mem_filter.mpr ⟨hface hX, hc false, hc true, hXu⟩)
  have hsn : #(side n b) = n := by rw [side_eq_map, card_map, card_univ, Fintype.card_fin]
  have hXn : X.2 ≤ n := hX.2.2.trans ((card_le_card hb).trans_eq hsn)
  have hsF : (side n b, X.2) ∈ (Scheme.mirror hmix).toCellScheme.gradedFaces := by
    refine ⟨?_, hX.2.1, ?_⟩
    · change side n b ∈ (Scheme.mirror hmix).toCellScheme.faces
      rw [hfM]
      cases b
      exacts [leftSide_mem hwf, rightSide_mem hwf]
    · change X.2 ≤ #(side n b)
      rw [hsn]
      exact hXn
  have h1 : (Scheme.mirror hmix).rows.CappedLift (X := X) (Y := (side n b, X.2)) ⟨hb, le_rfl⟩ :=
    mirror_cappedLift_of_subset_side hS hn hE hfaces b hX hsF ⟨hb, le_rfl⟩ subset_rfl
  have h2 : (Scheme.mirror hmix).rows.CappedLift (X := (side n b, X.2))
      (Y := ((univ : Finset (Fin (n + n))), X.2)) ⟨subset_univ _, le_rfl⟩ :=
    Scheme.cappedLift_mirror_of (hmix := hmix) (fun U hU ↦ (mixedFacesIn_spec U hU).2) _ rfl
      (fun U hU ↦ by
        cases b
        exacts [(not_subset_of_mem_mixedFacesIn U hU).1, (not_subset_of_mem_mixedFacesIn U hU).2])
      (initTower_cappedLift_side hS hTK hH hprof hB hC hsel hCs hL hone k b hX.2.1
        (hX.2.2.trans (hcard _)) hXn)
  have hXU := h1.trans h2
  by_cases hYu : Y.1 = univ
  · exact hXU.trans (CellScheme.Rows.cappedLift_of_fst_eq
      (X := ((univ : Finset (Fin (n + n))), X.2)) (Y := Y) ⟨univ_subset_iff.mpr hYu, h.2⟩ hYu.symm)
  have hYm : Y.1 ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n) :=
    mem_filter.mpr ⟨hface hY, hYl, hYr, hYu⟩
  have hsame : (Scheme.mirror hmix).rows.CappedLift (X := X) (Y := (Y.1, X.2)) ⟨h.1, le_rfl⟩ :=
    CellScheme.Rows.cappedLift_of_extend (X := X) (Y := (Y.1, X.2))
      (Z := ((univ : Finset (Fin (n + n))), X.2)) ⟨h.1, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ rfl hXU
      (hmixed hYm (isWellFormed hwf).univ_mem_faces (subset_univ _) hX.2.1
        (hX.2.2.trans (card_le_card h.1)) le_rfl)
  exact hsame.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (Y.1, X.2)) (Y := Y)
    ⟨subset_rfl, h.2⟩ rfl)

/-! ### The two member families -/

/-- **Bountifulness of the mirrored top level over the rank members**, at a threshold `K` bounding
the grades of the top cells.  The hypothesis `k + 2 = n + n` excludes the arity zero. -/
theorem mirror_isBountiful_rankMember (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (k : ℕ) (hk : k + 2 = n + n)
    {hmix : ∀ c, (initTower (dH S) (Scheme.rankProf (disjointScheme S) (dH S))
        (noFullOne hS.isWellFormed) (not_univ_two_le hS.isWellFormed) (dB S) (dCat S T K)
        (selU hS.isWellFormed) (spanCatalogue (disjointScheme S) (dField S) T K (dB S))
        k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower (dH S) (Scheme.rankProf (disjointScheme S) (dH S))
          (noFullOne hS.isWellFormed) (not_univ_two_le hS.isWellFormed) (dB S) (dCat S T K)
          (selU hS.isWellFormed) (spanCatalogue (disjointScheme S) (dField S) T K (dB S))
          k).sch.toCellScheme.scope c} :
    (Scheme.mirror hmix).rows.IsBountiful := by
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  have hL := initLvl_good (S := disjointScheme S) (H := dH S)
    (prof := Scheme.rankProf (disjointScheme S) (dH S)) (hS := noFullOne hwf)
    (hS2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T K) (sel := selU hwf) (φ := dField S)
    (T := T) (K := K) (isWellFormed hwf) (isConsistent hwf hS.isConsistent) (Nat.succ_pos _)
    (Scheme.rankProf_le _ _) (Scheme.rankTablesLawful_rankMember _ _) (by omega) le_rfl
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  exact mirror_isBountiful (H := dH S) (prof := Scheme.rankProf (disjointScheme S) (dH S))
    (hD := noFullOne hwf) (hD2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T K)
    (sel := selU hwf) (Cs := spanCatalogue (disjointScheme S) (dField S) T K (dB S))
    hS hTK (Nat.succ_pos _) (Scheme.rankProf_le _ _) le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ Iff.rfl) hL (fun b ↦ ladder_cappedLift_side_one hwf hn b) k hk

/-- **Bountifulness of the mirrored top level over the admitted members**, at the threshold one,
the top cells having grade one.  The hypothesis `k + 2 = n + n` excludes the arity zero. -/
theorem mirror_isBountiful_admMember (hS : S.IsLegal) (hT : ∀ d ∈ T, S.toCellScheme.grade d ≤ 1)
    (k : ℕ) (hk : k + 2 = n + n)
    {hmix : ∀ c, (initTower (dH S) (admProf T) (noFullOne hS.isWellFormed)
        (not_univ_two_le hS.isWellFormed) (dB S) (dCat S T 1) (selA hS.isWellFormed)
        (spanCatalogue (disjointScheme S) (dField S) T 1 (dB S)) k).sch.toCellScheme.scope c ≠
          univ →
      ∀ U ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower (dH S) (admProf T) (noFullOne hS.isWellFormed)
          (not_univ_two_le hS.isWellFormed) (dB S) (dCat S T 1) (selA hS.isWellFormed)
          (spanCatalogue (disjointScheme S) (dField S) T 1 (dB S)) k).sch.toCellScheme.scope c} :
    (Scheme.mirror hmix).rows.IsBountiful := by
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  have hL := initLvl_good (S := disjointScheme S) (H := dH S) (prof := admProf T)
    (hS := noFullOne hwf) (hS2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T 1)
    (sel := selA hwf) (φ := dField S) (T := T) (K := 1) (isWellFormed hwf)
    (isConsistent hwf hS.isConsistent) (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1)
    (fun a ↦ Scheme.rankTablesLawful_rankMember _ _ a.1) (by omega) le_rfl (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ rfl)
  exact mirror_isBountiful (H := dH S) (prof := admProf T) (hD := noFullOne hwf)
    (hD2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T 1) (sel := selA hwf)
    (Cs := spanCatalogue (disjointScheme S) (dField S) T 1 (dB S))
    hS hT (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1) le_rfl (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hL (fun b ↦ adm_cappedLift_side_one hS hT hn b) k hk

end VaughtConjecture.ProcessRank.DisjointAtt
