/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointLegal
import VaughtConjecture.ProcessRank.SpanTargets

/-!
# Legal disjoint spans of two stage types with the same scheme and top pattern

Process rank `ω₁`, toward the span of mutual forcing: for legal stage types `p`, `q` on `n`
points with the same scheme and top pattern, at a limit stage `α ≥ ω ^ 2`, a legal stage type on
`n + n` points whose faces along `Fin.castAddEmb n` and `Fin.natAddEmb n` are `p` and `q`
(`ProcessRank.DisjointAtt.exists_legal_disjoint_span`).  This is the statement of
`StageType.MutualForcingSpanTarget` without its two forcing conclusions, with the hypothesis
`ω ^ 2 ≤ α`.

* **The stage type** (`ProcessRank.DisjointAtt.towerType`): the mirrored top level of the tower
  over the disjoint attachment, with the labels of the sections at the prescribed state, the
  labels of `p` on the left copy and those of `q` on the right copy
  (`ProcessRank.DisjointAtt.disjointType`).
  The prescribed state is admissible at every grade and threshold
  (`ProcessRank.DisjointAtt.spanAdm_disjointType`).
* **The faces** (`ProcessRank.DisjointAtt.restrictFace_towerType`): along either side they are
  those of the disjoint attachment, `p` and `q`: the attachment embeds as a lower embedding in
  increasing order, and a cell of scope inside a side is an attachment cell, a copy having a mixed
  scope.
* **The two member families**: over the rank members at a threshold `K`
  (`ProcessRank.DisjointAtt.rankSpanType`), and over the admitted members at the threshold one
  (`ProcessRank.DisjointAtt.admSpanType`); both are legal, through the bountifulness of the
  mirrored top level (`ProcessRank.DisjointAtt.mirror_isBountiful_rankMember`,
  `ProcessRank.DisjointAtt.mirror_isBountiful_admMember`), and have the faces `p` and `q`.
* **The span type** (`ProcessRank.DisjointAtt.spanType`) at the threshold `K = p.topGrade`, which
  bounds the grades of the top cells of `p`
  (`ProcessRank.DisjointAtt.grade_le_topGrade_of_mem_dTops`): the admitted members when `K = 1`,
  the rank members when `K = 0` (no top cells) or `K ≥ 2`.  On no points the span is `p` itself.

The forcing of the top cells of each face by the other is not considered here.
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label MirrorAttachment
open scoped Ordinal

variable {n : ℕ} {α : Ordinal.{u}} {p q : StageType.{u} α n}

/-- The top cells of `p` have grade at most the top grade of `p`. -/
theorem grade_le_topGrade_of_mem_dTops {d : Fin p.card} (hd : d ∈ dTops p.label) :
    p.toCellScheme.grade d ≤ p.topGrade :=
  StageType.grade_le_topGrade hd

section Tower

variable {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin (disjointScheme p.toScheme).card → ℕ}
  {hD : (disjointScheme p.toScheme).NoFullOne}
  {hD2 : ∀ d, ¬ ((univ : Finset (Fin (n + n))), 2) ≤
    (disjointScheme p.toScheme).toCellScheme.gradedIndex d}
  {K B : ℕ} {C : Finset (Fin (disjointScheme p.toScheme).card → Label.{u})}
  {sel : C → Q} {Cs : ℕ → Finset (Fin (disjointScheme p.toScheme).card → Label.{u})}

/-- **The prescribed state is admissible** at every threshold and grade: the labels of `p` on the
left copy and those of `q` on the right copy. -/
theorem spanAdm_disjointType (h : p.toScheme = q.toScheme)
    (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (K j : ℕ) :
    SpanAdm (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) K j
      (disjointType p q h).label :=
  spanAdm_label p.isWellFormed p.isLawful (isLawful_transLabel h) htop K j

/-- **The stage type over the mirrored top level** of the tower over the disjoint attachment of
`p` and `q`, at the grade `k + 2 = n + n`: the labels of the sections at the prescribed state, at a
limit stage at least `ω ^ 2`. -/
noncomputable def towerType (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤)
    (hB : 2 * (disjointScheme p.toScheme).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme)
      (dTops p.label) K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme)
      (dTops p.label) K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField p.toScheme) (dTops p.label) K B)
    (k : ℕ) (hk : k + 2 = n + n) : StageType.{u} α (n + n) where
  toScheme := towerMirror H prof hD hD2 B C sel Cs k
  label := towerLabel H prof hD hD2 B C sel Cs k (disjointType p q h).label
  isWellFormed := towerMirror_isWellFormed hB hCs hL k hk
  isCoded := towerMirror_isCoded p.isCoded hB hC hCs hL k hk
  isLawful := isLawful_towerLabel hB hCs hL k hk (spanAdm_disjointType h htop K (k + 2))
  atStage := atStage_towerLabel hα hα2 hB hC hCs hL k hk (spanAdm_disjointType h htop K (k + 2))
    (disjointType p q h).atStage

/-- **The faces of the stage type along the sides are those of the disjoint attachment**: the
cells of scope inside a side are attachment cells (a copy has a mixed scope), which carry the
prescribed labels. -/
theorem restrictFace_towerType (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤)
    (hB : 2 * (disjointScheme p.toScheme).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme)
      (dTops p.label) K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme)
      (dTops p.label) K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField p.toScheme) (dTops p.label) K B)
    (k : ℕ) (hk : k + 2 = n + n) (b : Bool) :
    StageType.restrictFace (sideEmb n b) (towerType hα hα2 h htop hB hC hCs hL k hk) =
      StageType.restrictFace (sideEmb n b) (disjointType p q h) := by
  have hn : 0 < n := by omega
  have hE := spanTower_embedded (initLvl_embedded (H := H) (prof := prof) (hS := hD)
    (hS2 := hD2) (B := B) (C := C) (sel := sel)) B Cs k
  refine StageType.restrictFace_eq_of_strictMono (s := disjointType p q h)
    (t := towerType hα hα2 h htop hB hC hCs hL k hk)
    (φ := fun e ↦ Fin.castAdd _ ((initTower H prof hD hD2 B C sel Cs k).attEmb e)) (sideEmb n b)
    ((Fin.strictMono_castAdd _).comp (initTower_attEmb_strictMono k))
    (isLowerEmbedding_mirrorAtt hE) (fun e ↦ congrArg Prod.fst
      ((Scheme.gradedIndex_mirror_castAdd (hmix := initTower_hmix k) _).trans
        (hE.gradedIndex_attEmb e)))
    (comap_rows_mirrorAtt hE)
    ((towerMirror_isWellFormed hB hCs hL k hk).ground_eq.trans
      (isWellFormed p.isWellFormed).ground_eq.symm) (initTower_faces k)
    (fun e ↦ towerLabel_attEmb hB hC k (spanAdm_disjointType h htop K (k + 2)) e)
    (fun z hz ↦ ?_)
  have hzb : (towerType hα hα2 h htop hB hC hCs hL k hk).toCellScheme.scope z ⊆ side n b := by
    intro x hx
    obtain ⟨a, ha⟩ := hz hx
    rw [side_eq_map, ← ha]
    exact mem_map_of_mem _ (mem_univ a)
  change Fin ((initTower H prof hD hD2 B C sel Cs k).sch.card + _) at z
  induction z using Fin.addCases with
  | right i =>
    exfalso
    have hs : (towerMirror H prof hD hD2 B C sel Cs k).toCellScheme.scope (Fin.natAdd _ i) ⊆
        side n b := hzb
    rw [Scheme.scope_mirror_natAdd] at hs
    obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesIn _
      (((initTower H prof hD hD2 B C sel Cs k).sch.copyEquiv _).symm i).2.1
    cases b
    exacts [hl hs, hr hs]
  | left c =>
    have hs : (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.scope c ⊆ side n b := by
      have h' := hzb
      change (initTower H prof hD hD2 B C sel Cs k).sch.mirrorScope _ (Fin.castAdd _ c) ⊆
        side n b at h'
      rwa [Scheme.mirrorScope_castAdd] at h'
    obtain ⟨e, rfl⟩ := hE.exists_attEmb_of_scope_ne (z := c) fun hc ↦
      side_ne_univ hn b (univ_subset_iff.mp (hc ▸ hs))
    exact ⟨e, rfl⟩

end Tower

/-! ### The rank members -/

/-- **The initial level over the rank members is good**, at every threshold. -/
theorem initLvl_good_rankMember (hp : p.IsLegal) (hn : 0 < n) (K : ℕ) :
    (initLvl (dH p.toScheme) (Scheme.rankProf (disjointScheme p.toScheme) (dH p.toScheme))
      (noFullOne p.isWellFormed) (not_univ_two_le p.isWellFormed) (dB p.toScheme)
      (dCat p.toScheme (dTops p.label) K) (selU p.isWellFormed)).Good (dField p.toScheme)
      (dTops p.label) K (dB p.toScheme) :=
  initLvl_good (isWellFormed p.isWellFormed) (isConsistent p.isWellFormed hp.isConsistent)
    (Nat.succ_pos _) (Scheme.rankProf_le _ _) (Scheme.rankTablesLawful_rankMember _ _) (by omega)
    le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)

/-- **The span type over the rank members** at the threshold `K`: the stage type over the mirrored
top level of the tower whose members are the rank members of the attachment. -/
noncomputable def rankSpanType (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (K k : ℕ)
    (hk : k + 2 = n + n) : StageType.{u} α (n + n) :=
  towerType (Cs := spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) K
    (dB p.toScheme)) hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_rankMember hp (by omega) K) k hk

/-- **The span type over the rank members is legal.** -/
theorem rankSpanType_isLegal (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (K k : ℕ)
    (hk : k + 2 = n + n) : (rankSpanType hα hα2 hp h htop K k hk).IsLegal :=
  towerMirror_isLegal hp (Nat.succ_pos _) le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_rankMember hp (by omega) K) k hk (mirror_isBountiful_rankMember hp k hk)

/-- **The face of the span type over the rank members along the left embedding is `p`.** -/
theorem restrictFace_rankSpanType_left (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (h : p.toScheme = q.toScheme)
    (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (K k : ℕ) (hk : k + 2 = n + n) :
    StageType.restrictFace (Fin.castAddEmb n) (rankSpanType hα hα2 hp h htop K k hk) = some p :=
  (restrictFace_towerType hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_rankMember hp (by omega) K) k hk false).trans (restrictFace_left p q h)

/-- **The face of the span type over the rank members along the right embedding is `q`.** -/
theorem restrictFace_rankSpanType_right (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (h : p.toScheme = q.toScheme)
    (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (K k : ℕ) (hk : k + 2 = n + n) :
    StageType.restrictFace (Fin.natAddEmb n) (rankSpanType hα hα2 hp h htop K k hk) = some q :=
  (restrictFace_towerType hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_rankMember hp (by omega) K) k hk true).trans (restrictFace_right p q h)

/-! ### The admitted members -/

/-- **The initial level over the admitted members is good**, at the threshold one. -/
theorem initLvl_good_admMember (hp : p.IsLegal) (hn : 0 < n) :
    (initLvl (dH p.toScheme) (admProf (dTops p.label)) (noFullOne p.isWellFormed)
      (not_univ_two_le p.isWellFormed) (dB p.toScheme) (dCat p.toScheme (dTops p.label) 1)
      (selA p.isWellFormed)).Good (dField p.toScheme) (dTops p.label) 1 (dB p.toScheme) :=
  initLvl_good (isWellFormed p.isWellFormed) (isConsistent p.isWellFormed hp.isConsistent)
    (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1)
    (fun a ↦ Scheme.rankTablesLawful_rankMember _ _ a.1) (by omega) le_rfl (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ rfl)

/-- **The span type over the admitted members**, at the threshold one: the stage type over the
mirrored top level of the tower whose members are the rank members admitted at the grade one. -/
noncomputable def admSpanType (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (k : ℕ)
    (hk : k + 2 = n + n) : StageType.{u} α (n + n) :=
  towerType (Cs := spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) 1
    (dB p.toScheme)) hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_admMember hp (by omega)) k hk

/-- **The span type over the admitted members is legal.** -/
theorem admSpanType_isLegal (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (h : p.toScheme = q.toScheme) (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (k : ℕ)
    (hk : k + 2 = n + n) : (admSpanType hα hα2 hp h htop k hk).IsLegal :=
  towerMirror_isLegal hp (Nat.succ_pos _) le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_admMember hp (by omega)) k hk (mirror_isBountiful_admMember hp k hk)

/-- **The face of the span type over the admitted members along the left embedding is `p`.** -/
theorem restrictFace_admSpanType_left (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (h : p.toScheme = q.toScheme)
    (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (k : ℕ) (hk : k + 2 = n + n) :
    StageType.restrictFace (Fin.castAddEmb n) (admSpanType hα hα2 hp h htop k hk) = some p :=
  (restrictFace_towerType hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_admMember hp (by omega)) k hk false).trans (restrictFace_left p q h)

/-- **The face of the span type over the admitted members along the right embedding is `q`.** -/
theorem restrictFace_admSpanType_right (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (h : p.toScheme = q.toScheme)
    (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤) (k : ℕ) (hk : k + 2 = n + n) :
    StageType.restrictFace (Fin.natAddEmb n) (admSpanType hα hα2 hp h htop k hk) = some q :=
  (restrictFace_towerType hα hα2 h htop le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (initLvl_good_admMember hp (by omega)) k hk true).trans (restrictFace_right p q h)

/-! ### The span type -/

/-- **The span type** of two legal stage types with the same scheme and top pattern on `n > 0`
points, with the threshold `K = p.topGrade`: over the admitted members when `K = 1`, over the rank
members otherwise (`K = 0`, the top-free case, and `K ≥ 2`). -/
noncomputable def spanType (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (hs : StageType.SameSchemeTopPattern p q) (hn : 0 < n) : StageType.{u} α (n + n) :=
  if p.topGrade = 1 then
    admSpanType hα hα2 hp hs.1 (htop_of_sameSchemeTopPattern hs) (n + n - 2) (by omega)
  else rankSpanType hα hα2 hp hs.1 (htop_of_sameSchemeTopPattern hs) p.topGrade (n + n - 2)
    (by omega)

/-- **The span type is legal.** -/
theorem spanType_isLegal (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α) (hp : p.IsLegal)
    (hs : StageType.SameSchemeTopPattern p q) (hn : 0 < n) :
    (spanType hα hα2 hp hs hn).IsLegal := by
  unfold spanType
  split_ifs
  · exact admSpanType_isLegal ..
  · exact rankSpanType_isLegal ..

/-- **The face of the span type along the left embedding is `p`.** -/
theorem restrictFace_spanType_left (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (hs : StageType.SameSchemeTopPattern p q) (hn : 0 < n) :
    StageType.restrictFace (Fin.castAddEmb n) (spanType hα hα2 hp hs hn) = some p := by
  unfold spanType
  split_ifs
  · exact restrictFace_admSpanType_left ..
  · exact restrictFace_rankSpanType_left ..

/-- **The face of the span type along the right embedding is `q`.** -/
theorem restrictFace_spanType_right (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (hs : StageType.SameSchemeTopPattern p q) (hn : 0 < n) :
    StageType.restrictFace (Fin.natAddEmb n) (spanType hα hα2 hp hs hn) = some q := by
  unfold spanType
  split_ifs
  · exact restrictFace_admSpanType_right ..
  · exact restrictFace_rankSpanType_right ..

/-- The ranges of the left and right embeddings are disjoint. -/
theorem disjoint_range_castAddEmb_natAddEmb :
    Disjoint (Set.range (Fin.castAddEmb n)) (Set.range (Fin.natAddEmb n)) :=
  Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ castAdd_ne_natAdd a b (ha.trans hb.symm)

/-- **Legal disjoint spans**: at a limit stage at least `ω ^ 2`, two legal stage types on `n`
points with the same scheme and top pattern are the faces, along embeddings with disjoint ranges,
of one legal stage type on `n + n` points.  This is the statement of
`StageType.MutualForcingSpanTarget` without the two forcing conclusions, with the further
hypothesis `ω ^ 2 ≤ α`, the stage bound of the labels of the controllers (grid points below
`ω ^ 2`).  On no points the span is `p` itself. -/
theorem exists_legal_disjoint_span (hα : Order.IsSuccLimit α) (hα2 : ω ^ 2 ≤ α)
    (hp : p.IsLegal) (_hq : q.IsLegal) (hs : StageType.SameSchemeTopPattern p q) :
    ∃ (D : StageType.{u} α (n + n)) (i j : Fin n ↪ Fin (n + n)), D.IsLegal ∧
      Disjoint (Set.range i) (Set.range j) ∧ StageType.restrictFace i D = some p ∧
        StageType.restrictFace j D = some q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨p, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, hp, by simp,
      StageType.restrictFace_eq_of_zero _ _ _, StageType.restrictFace_eq_of_zero _ _ _⟩
  · exact ⟨spanType hα.isSuccPrelimit hα2 hp hs hn, Fin.castAddEmb n, Fin.natAddEmb n,
      spanType_isLegal .., disjoint_range_castAddEmb_natAddEmb,
      restrictFace_spanType_left .., restrictFace_spanType_right ..⟩

end VaughtConjecture.ProcessRank.DisjointAtt
