/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointAttachment

/-!
# The tower over the disjoint attachment and its mixed-face lifts

Process rank `ω₁`, toward the span of mutual forcing: the levels over the disjoint attachment of
two legal stage types with the same scheme and top pattern
(`ProcessRank.DisjointAtt.disjointType`), and the lifts from the mixed faces of its plan.

* **The geometry** (`ProcessRank.DisjointAtt.scope_subset_sides`,
  `ProcessRank.DisjointAtt.noFullOne`, `ProcessRank.DisjointAtt.not_univ_two_le`): every cell lies
  on one side, so no cell has full scope.
* **The fields and the top cells** (`ProcessRank.DisjointAtt.dField`,
  `ProcessRank.DisjointAtt.dTops`): the two copies of a cell of the scheme, and the cells labelled
  `⊤`.  The prescribed labelling is admissible at every grade and every threshold
  (`ProcessRank.DisjointAtt.spanAdm_label`): at a top cell both copies are `⊤`.
* **The members**: the rank members of the attachment (`Scheme.RankMember`, selector
  `ProcessRank.DisjointAtt.selU`), and for the threshold one the rank members admitted at the grade
  one (`ProcessRank.DisjointAtt.AdmMember`, selector `ProcessRank.DisjointAtt.selA`).
* **The lifts** (`ProcessRank.DisjointAtt.cappedLift_mixed_rankMember`,
  `ProcessRank.DisjointAtt.cappedLift_mixed_admMember`): for either family, from a mixed face of
  the disjoint plan into a larger face of it, on every mirrored level of the tower within the
  arity.  On no points there is no mixed face.
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label MirrorAttachment

variable {n : ℕ} {S : Scheme.{u} n}

/-! ### The geometry -/

theorem scope_subset_sides (z : Fin (disjointScheme S).card) :
    (disjointScheme S).toCellScheme.scope z ⊆ leftSide n ∨
      (disjointScheme S).toCellScheme.scope z ⊆ rightSide n := by
  induction z using Fin.addCases with
  | left e =>
    refine .inl ?_
    rw [show (disjointScheme S).toCellScheme.scope (Fin.castAdd S.card e) =
      (S.toCellScheme.scope e).map (Fin.castAddEmb n) from
        congrArg Prod.fst (gradedIndex_castAdd S e)]
    exact map_subset_map.mpr (subset_univ _)
  | right e =>
    refine .inr ?_
    rw [show (disjointScheme S).toCellScheme.scope (Fin.natAdd S.card e) =
      (S.toCellScheme.scope e).map (Fin.natAddEmb n) from
        congrArg Prod.fst (gradedIndex_natAdd S e)]
    exact map_subset_map.mpr (subset_univ _)

/-- **No cell of the disjoint attachment has full scope**: a cell lies on one side, a proper face,
there being a point since the scope of a cell is not empty. -/
theorem noFullOne (hwf : S.IsWellFormed) : (disjointScheme S).NoFullOne := fun z hz ↦ by
  have hne := (isWellFormed hwf).isWellFormed.gradedIndex_mem z
  obtain ⟨x, -⟩ := card_pos.mp (hne.2.1.trans_le hne.2.2)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact x.elim0
    · exact h
  rcases scope_subset_sides z with h | h
  · exact leftSide_ne_univ hn (univ_subset_iff.mp (hz.1.trans h))
  · exact rightSide_ne_univ hn (univ_subset_iff.mp (hz.1.trans h))

theorem not_univ_two_le (hwf : S.IsWellFormed) (z : Fin (disjointScheme S).card) :
    ¬ ((univ : Finset (Fin (n + n))), 2) ≤ (disjointScheme S).toCellScheme.gradedIndex z :=
  fun h ↦ noFullOne hwf z ⟨h.1, (by decide : 1 ≤ 2).trans h.2⟩

/-- On no points there is no mixed face. -/
theorem pos_of_mem_mixedFacesIn {R : Finset (Finset (Fin (n + n)))} {U : Finset (Fin (n + n))}
    (hU : U ∈ mixedFacesIn R (leftSide n) (rightSide n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact absurd (fun x _ ↦ x.elim0) (not_subset_of_mem_mixedFacesIn U hU).1
  · exact h

/-! ### The fields, the top cells and the prescribed labelling -/

variable (S) in
/-- The two copies of a cell of the scheme: the fields of the attachment. -/
def dField : Fin S.card ⊕ Fin S.card → Fin (disjointScheme S).card :=
  Sum.elim (Fin.castAdd S.card) (Fin.natAdd S.card)

/-- The top cells of a labelling: the cells labelled `⊤`. -/
def dTops (l : Fin S.card → Label.{u}) : Set (Fin S.card) := {d | l d = ⊤}

/-- **The prescribed labelling is admissible at every grade and every threshold**: it is lawful,
self-visible at the grade one, and at a top cell both copies are `⊤`. -/
theorem spanAdm_label (hwf : S.IsWellFormed) {lp lq : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawful lp) (hq : S.rows.IsLawful lq) (htop : ∀ d, lp d = ⊤ ↔ lq d = ⊤)
    (K k : ℕ) : SpanAdm (disjointScheme S) (dField S) (dTops lp) K k (Fin.append lp lq) := by
  have hl := isLawful_append hwf hp hq
  refine ⟨hl.isLawfulBelow _, fun z ↦ ?_, fun _ _ d hd ↦ ?_⟩
  · have hz := (isWellFormed hwf).isWellFormed.gradedIndex_mem z
    exact (hl.orderly z).mono hz.2.1
  · change Fin.append lp lq (Fin.castAdd S.card d) = Fin.append lp lq (Fin.natAdd S.card d)
    rw [Fin.append_left, Fin.append_right]
    have hd' : lp d = ⊤ := hd
    rw [hd', (htop d).mp hd']

/-! ### The members -/

/-- The block bound of the tower over the attachment. -/
noncomputable abbrev dB (S : Scheme.{u} n) : ℕ := 2 * (disjointScheme S).card

/-- The height of the ladder over the attachment. -/
noncomputable abbrev dH (S : Scheme.{u} n) : ℕ := (disjointScheme S).card + 1

variable (S) in
/-- The grade-two catalogue of the attachment. -/
noncomputable abbrev dCat (T : Set (Fin S.card)) (K : ℕ) :
    Finset (Fin (disjointScheme S).card → Label.{u}) :=
  spanCatalogue (disjointScheme S) (dField S) T K (dB S) 2

theorem lawfulBelow_one_of_mem {T : Set (Fin S.card)} {K : ℕ} (R : dCat S T K) :
    (disjointScheme S).rows.IsLawfulBelow ((univ : Finset (Fin (n + n))), 1)
      fun d ↦ R.1 d :=
  ((mem_spanCatalogue ..).mp R.2).2.1.mono (X := ((univ : Finset (Fin (n + n))), 1))
    ⟨subset_rfl, show (1 : ℕ) ≤ 2 by decide⟩

/-- **The selector of rank members**: the rank member read from the grade one. -/
noncomputable def selU (hwf : S.IsWellFormed) {T : Set (Fin S.card)} {K : ℕ} (R : dCat S T K) :
    Scheme.RankMember (disjointScheme S) (dH S) :=
  Scheme.RankMember.ofLawfulBelowOne (isWellFormed hwf) (Nat.le_succ _) (lawfulBelow_one_of_mem R)

variable (S) in
/-- **The rank members admitted at the grade one**, for the threshold one. -/
def AdmMember (T : Set (Fin S.card)) : Type :=
  {a : Scheme.RankMember (disjointScheme S) (dH S) //
    IsAdmitted T 1 1 (Scheme.rankProf (disjointScheme S) (dH S) a ∘ dField S)}

open Classical in
noncomputable instance (T : Set (Fin S.card)) : Fintype (AdmMember S T) :=
  Subtype.fintype _

/-- The profile of an admitted member. -/
noncomputable def admProf (T : Set (Fin S.card)) (a : AdmMember S T) :
    Fin (disjointScheme S).card → ℕ :=
  Scheme.rankProf (disjointScheme S) (dH S) a.1

/-- **The selector of admitted members**: the rank member read from the grade one, admitted
since the state is admitted and the ranks compare like the values. -/
noncomputable def selA (hwf : S.IsWellFormed) {T : Set (Fin S.card)} (R : dCat S T 1) :
    AdmMember S T :=
  ⟨selU hwf R, by
    have ha := ((mem_spanCatalogue ..).mp R.2).2.2.2.2.mono (by decide : 1 ≤ 2)
    exact (isAdmitted_iff_of_le_iff (Q := fun x ↦ rankVector (fun d ↦ R.1 d) (dField S x))
      (P := fun x ↦ R.1 (dField S x)) (fun _ _ ↦ rankVector_le_rankVector_iff)
      fun x ↦ (Nat.bot_eq_zero ▸ rankVector_eq_zero_iff (dField S x))).mpr ha⟩

/-! ### The lifts -/

variable {α : Ordinal.{u}}

section Lifts

variable {p q : StageType.{u} α n} (hp : p.IsLegal) (h : p.toScheme = q.toScheme)
  (htop : ∀ d, p.label d = ⊤ ↔ transLabel h d = ⊤)

include hp htop

/-- **The mixed-face lifts over the disjoint attachment, with the rank members**: on every
mirrored level of the tower over the attachment within the arity, for a threshold `K`, from a
mixed face `U` of the disjoint plan into a face `W ⊇ U` of the plan, at grades `1 ≤ j ≤ l` with
`j ≤ |U|` and `j` at most the grade of the level. -/
theorem cappedLift_mixed_rankMember (K k : ℕ) (hk : k + 2 ≤ n + n)
    {hmix : ∀ c, (initTower (dH p.toScheme) (Scheme.rankProf (disjointScheme p.toScheme)
        (dH p.toScheme)) (noFullOne p.isWellFormed) (not_univ_two_le p.isWellFormed)
        (dB p.toScheme) (dCat p.toScheme (dTops p.label) K) (selU p.isWellFormed)
        (spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) K
          (dB p.toScheme)) k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn (disjointPlan p.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower (dH p.toScheme) (Scheme.rankProf (disjointScheme p.toScheme)
          (dH p.toScheme)) (noFullOne p.isWellFormed) (not_univ_two_le p.isWellFormed)
          (dB p.toScheme) (dCat p.toScheme (dTops p.label) K) (selU p.isWellFormed)
          (spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) K
            (dB p.toScheme)) k).sch.toCellScheme.scope c}
    {U W : Finset (Fin (n + n))}
    (hU : U ∈ mixedFacesIn (disjointPlan p.toCellScheme.faces) (leftSide n) (rightSide n))
    (hW : W ∈ disjointPlan p.toCellScheme.faces) (hUW : U ⊆ W) {j l : ℕ} (hj1 : 1 ≤ j)
    (hjU : j ≤ #U) (hjk : j ≤ k + 2) (hjl : j ≤ l) :
    (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, l)) ⟨hUW, hjl⟩ := by
  have hwf := p.isWellFormed
  have hn := pos_of_mem_mixedFacesIn hU
  have hwfD := isWellFormed hwf
  have hL := initLvl_good (S := disjointScheme p.toScheme) (H := dH p.toScheme)
    (prof := Scheme.rankProf (disjointScheme p.toScheme) (dH p.toScheme))
    (hS := noFullOne hwf) (hS2 := not_univ_two_le hwf) (B := dB p.toScheme)
    (C := dCat p.toScheme (dTops p.label) K) (sel := selU hwf) (φ := dField p.toScheme)
    (T := dTops p.label) (K := K) hwfD (isConsistent hwf hp.isConsistent) (Nat.succ_pos _)
    (Scheme.rankProf_le _ _) (Scheme.rankTablesLawful_rankMember _ _) (by omega) le_rfl
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  exact initTower_cappedLift_mixed hL hwfD (Nat.succ_pos _) (Scheme.rankProf_le _ _) le_rfl
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) k hk scope_subset_sides
    (leftSide_ne_univ hn) (rightSide_ne_univ hn) hU hW hUW
    (spanAdm_label hwf p.isLawful (isLawful_transLabel h) htop K (k + 2)) hj1 hjU hjk hjl

/-- **The mixed-face lifts over the disjoint attachment, with the admitted members** at the
threshold one. -/
theorem cappedLift_mixed_admMember (k : ℕ) (hk : k + 2 ≤ n + n)
    {hmix : ∀ c, (initTower (dH p.toScheme) (admProf (dTops p.label))
        (noFullOne p.isWellFormed) (not_univ_two_le p.isWellFormed)
        (dB p.toScheme) (dCat p.toScheme (dTops p.label) 1) (selA p.isWellFormed)
        (spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) 1
          (dB p.toScheme)) k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn (disjointPlan p.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower (dH p.toScheme) (admProf (dTops p.label))
          (noFullOne p.isWellFormed) (not_univ_two_le p.isWellFormed)
          (dB p.toScheme) (dCat p.toScheme (dTops p.label) 1) (selA p.isWellFormed)
          (spanCatalogue (disjointScheme p.toScheme) (dField p.toScheme) (dTops p.label) 1
            (dB p.toScheme)) k).sch.toCellScheme.scope c}
    {U W : Finset (Fin (n + n))}
    (hU : U ∈ mixedFacesIn (disjointPlan p.toCellScheme.faces) (leftSide n) (rightSide n))
    (hW : W ∈ disjointPlan p.toCellScheme.faces) (hUW : U ⊆ W) {j l : ℕ} (hj1 : 1 ≤ j)
    (hjU : j ≤ #U) (hjk : j ≤ k + 2) (hjl : j ≤ l) :
    (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, l)) ⟨hUW, hjl⟩ := by
  have hwf := p.isWellFormed
  have hn := pos_of_mem_mixedFacesIn hU
  have hwfD := isWellFormed hwf
  have hL := initLvl_good (S := disjointScheme p.toScheme) (H := dH p.toScheme)
    (prof := admProf (dTops p.label))
    (hS := noFullOne hwf) (hS2 := not_univ_two_le hwf) (B := dB p.toScheme)
    (C := dCat p.toScheme (dTops p.label) 1) (sel := selA hwf) (φ := dField p.toScheme)
    (T := dTops p.label) (K := 1) hwfD (isConsistent hwf hp.isConsistent) (Nat.succ_pos _)
    (fun a ↦ Scheme.rankProf_le _ _ a.1) (fun a ↦ Scheme.rankTablesLawful_rankMember _ _ a.1)
    (by omega) le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  exact initTower_cappedLift_mixed hL hwfD (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1)
    le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) k hk scope_subset_sides
    (leftSide_ne_univ hn) (rightSide_ne_univ hn) hU hW hUW
    (spanAdm_label hwf p.isLawful (isLawful_transLabel h) htop 1 (k + 2)) hj1 hjU hjk hjl

end Lifts

end VaughtConjecture.ProcessRank.DisjointAtt
