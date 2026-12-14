/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointOwnerLifts

/-!
# The side lifts over the disjoint attachment at every grade

Process rank `ω₁`, toward the span of mutual forcing: on every level of the tower over the disjoint
attachment, the lifts from `(side b, l)` into `(univ, l)` at every grade `1 ≤ l ≤ n` up to the
grade of the level, for both member families.

* **Through the levels**: the ladder base is a source prefix of an embedded level at the grade
  one (`ProcessRank.SpanLvl.Embedded.cappedLift_one`), and a level of a next level at the grades
  up to its own (`ProcessRank.DisjointAtt.cappedLift_next_of`), so lifts pass up the tower.
* **The top grade of each level** (`ProcessRank.DisjointAtt.initTower_cappedLift_side_top`): the
  lift at the grade `k + 2` on the level `k`, by the one-grade reduction
  (`ProcessRank.DisjointAtt.cappedLift_side_succ`) from the lift at the grade `k + 1` and the
  owner-capped lifts on that level (`ProcessRank.DisjointAtt.initLvl_hown`,
  `ProcessRank.DisjointAtt.next_hown`), starting from the grade-one lift of the ladder base.
* **Every grade** (`ProcessRank.DisjointAtt.initTower_cappedLift_side`), and the two families:
  the rank members at a threshold `K` (`ProcessRank.DisjointAtt.cappedLift_side_rankMember`, from
  `ProcessRank.DisjointAtt.ladder_cappedLift_side_one`) and the admitted members at the threshold
  one (`ProcessRank.DisjointAtt.cappedLift_side_admMember`, from
  `ProcessRank.DisjointAtt.adm_cappedLift_side_one`).  The state lift and the rank glue on the
  scheme are stated for top cells of grade at most the threshold; this bound is the explicit
  premise `hTK`.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label

variable {n : ℕ} {Q : Type} [Fintype Q]

/-- **Grade-one lifts of the ladder base pass to an embedded level**: the cells of grade one of a
well-formed embedded level are the attachment cells and the ladder points. -/
theorem SpanLvl.Embedded.cappedLift_one {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ}
    {hS : S.NoFullOne} {j : ℕ} {N : SpanLvl S H prof hS j} (hE : N.Embedded)
    (hwf : N.sch.IsWellFormed) {F : Finset (Fin n)}
    (h : (Scheme.ladderBase H prof hS).rows.CappedLift (X := (F, 1))
      (Y := ((univ : Finset (Fin n)), 1)) ⟨subset_univ _, le_rfl⟩) :
    N.sch.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin n)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre : (Scheme.ladderBase H prof hS).toCellScheme.IsSourcePrefix N.sch.toCellScheme
      N.embed ((univ : Finset (Fin n)), 1) := by
    refine CellScheme.IsSourcePrefix.of_grade_le hE.lowerEmb hE.scope_embed (fun d hd ↦ ?_) univ
    by_cases hs : N.sch.toCellScheme.scope d = univ
    · have h1 : N.sch.toCellScheme.grade d = 1 := le_antisymm hd (hwf.isWellFormed.grade_pos d)
      obtain ⟨i, rfl⟩ := hE.mem_range_one d (Prod.ext hs h1)
      exact ⟨_, rfl⟩
    · obtain ⟨e, rfl⟩ := hE.mem_range d hs
      exact ⟨_, rfl⟩
  refine (hpre.cappedLift_iff (R := N.sch.rows) _ le_rfl).mp ?_
  rw [hE.comap_rows]
  exact h

namespace DisjointAtt

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin (disjointScheme S).card → ℕ}
  {hD : (disjointScheme S).NoFullOne}
  {hD2 : ∀ d, ¬ ((univ : Finset (Fin (n + n))), 2) ≤ (disjointScheme S).toCellScheme.gradedIndex d}
  {T : Set (Fin S.card)} {K B : ℕ} {C : Finset (Fin (disjointScheme S).card → Label.{u})}
  {sel : C → Q} {Cs : ℕ → Finset (Fin (disjointScheme S).card → Label.{u})}

/-- **Lifts below the grade of a level pass to the next level**: the cells of grade at most the
grade of the level are its cells. -/
theorem cappedLift_next_of {j : ℕ} (N : SpanLvl (disjointScheme S) H prof hD j)
    (C' : Finset (Fin (disjointScheme S).card → Label.{u})) {F : Finset (Fin (n + n))} {l : ℕ}
    (hl : l ≤ j)
    (h : N.sch.rows.CappedLift (X := (F, l)) (Y := ((univ : Finset (Fin (n + n))), l))
      ⟨subset_univ _, le_rfl⟩) :
    (N.next B C').sch.rows.CappedLift (X := (F, l)) (Y := ((univ : Finset (Fin (n + n))), l))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre : N.sch.toCellScheme.IsSourcePrefix (N.next B C').sch.toCellScheme
      (Fin.castAdd C'.card) ((univ : Finset (Fin (n + n))), l) := by
    refine CellScheme.IsSourcePrefix.of_grade_le (Scheme.isLowerEmbedding_castAdd (j + 1)
      C'.card (fun i ↦ N.Φ B C' (C'.equivFin.symm i).1) N.not_le)
      (fun t ↦ Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t) (fun d hd ↦ ?_) univ
    induction d using Fin.addCases with
    | left z => exact ⟨z, rfl⟩
    | right i =>
      have hg : (N.next B C').sch.toCellScheme.grade (Fin.natAdd _ i) = j + 1 :=
        Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
      have hd' : (N.next B C').sch.toCellScheme.grade (Fin.natAdd _ i) ≤ l := hd
      omega
  refine (hpre.cappedLift_iff (R := (N.next B C').sch.rows) _ le_rfl).mp ?_
  rw [show (N.next B C').sch.rows.comap hpre.isLowerEmbedding = N.sch.rows from
    Scheme.comap_rows_castAdd (S := N.sch) (k := j + 1) (M := C'.card)
      (r := fun i ↦ N.Φ B C' (C'.equivFin.symm i).1) (h := N.not_le)]
  exact h

section Tower

variable (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K) (hH : 0 < H)
  (hprof : ∀ a d, prof a d ≤ H) (hB : 2 * (disjointScheme S).card ≤ B)
  (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
  (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
  (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
  (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B)
  (hone : ∀ b, (Scheme.ladderBase H prof hD).rows.CappedLift (X := (side n b, 1))
    (Y := ((univ : Finset (Fin (n + n))), 1)) ⟨subset_univ _, le_rfl⟩)

include hS hTK hH hprof hB hC hsel hCs hL hone

/-- **The side lift at the top grade of each level**: on the level `k` of the tower, with
`k + 2 ≤ n`, the lift from `(side b, k + 2)` into `(univ, k + 2)`; by the one-grade reduction from
the lift at the grade `k + 1` (the grade-one lift of the ladder base on the initial level, the lift
of the level below otherwise) and the owner-capped lifts of the level. -/
theorem initTower_cappedLift_side_top : ∀ k, k + 2 ≤ n → ∀ b,
    (initTower H prof hD hD2 B C sel Cs k).sch.rows.CappedLift (X := (side n b, k + 2))
      (Y := ((univ : Finset (Fin (n + n))), k + 2)) ⟨subset_univ _, le_rfl⟩
  | 0, hk, b => cappedLift_side_succ (j := 1) hS.isWellFormed hS.isComplete
      (initLvl_embedded (hS2 := hD2)) b hk (initLvl_embedded.cappedLift_one hL.wf (hone b))
      (initLvl_hown hS hTK hB hk hH hprof hC hsel hL b)
  | k + 1, hk, b => cappedLift_side_succ (j := k + 2) hS.isWellFormed hS.isComplete
      (spanTower_embedded initLvl_embedded B Cs (k + 1)) b hk
      (cappedLift_next_of _ _ le_rfl (initTower_cappedLift_side_top k (by omega) b))
      (next_hown hS hTK hB (by omega) hk (spanTower_good hL hB hCs k (by omega))
        (spanTower_readable hL (initLvl_readable hB hC) hB hCs k (by omega))
        (spanTower_embedded initLvl_embedded B Cs k) (hCs (k + 3)) b)

/-- **The side lifts at every grade**: on the level `k` of the tower, the lift from `(side b, l)`
into `(univ, l)` at every grade `1 ≤ l ≤ n` at most the grade `k + 2` of the level; the lift at the
top grade of a lower level passes up the tower. -/
theorem initTower_cappedLift_side : ∀ k b {l : ℕ}, 1 ≤ l → l ≤ k + 2 → l ≤ n →
    (initTower H prof hD hD2 B C sel Cs k).sch.rows.CappedLift (X := (side n b, l))
      (Y := ((univ : Finset (Fin (n + n))), l)) ⟨subset_univ _, le_rfl⟩
  | 0, b, l, hl1, hlk, hln => by
    rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
    · exact initLvl_embedded.cappedLift_one hL.wf (hone b)
    · exact initTower_cappedLift_side_top hS hTK hH hprof hB hC hsel hCs hL hone 0 hln b
  | k + 1, b, l, hl1, hlk, hln => by
    rcases (show l = k + 3 ∨ l ≤ k + 2 by omega) with rfl | hl
    · exact initTower_cappedLift_side_top hS hTK hH hprof hB hC hsel hCs hL hone (k + 1) hln b
    · exact cappedLift_next_of _ _ hl (initTower_cappedLift_side k b hl1 hl hln)

end Tower

/-! ### The two member families -/

/-- **The side lifts at every grade over the rank members**, at a threshold `K`: on the level `k`
of the tower over the disjoint attachment of a legal scheme, from `(side b, l)` into `(univ, l)`
for `1 ≤ l ≤ n` with `l ≤ k + 2`.  The grade one is
`ProcessRank.DisjointAtt.ladder_cappedLift_side_one`. -/
theorem cappedLift_side_rankMember (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (k : ℕ) (b : Bool) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k + 2) (hln : l ≤ n) :
    (initTower (dH S) (Scheme.rankProf (disjointScheme S) (dH S)) (noFullOne hS.isWellFormed)
      (not_univ_two_le hS.isWellFormed) (dB S) (dCat S T K) (selU hS.isWellFormed)
      (spanCatalogue (disjointScheme S) (dField S) T K (dB S)) k).sch.rows.CappedLift
        (X := (side n b, l)) (Y := ((univ : Finset (Fin (n + n))), l))
        ⟨subset_univ _, le_rfl⟩ := by
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  have hL := initLvl_good (S := disjointScheme S) (H := dH S)
    (prof := Scheme.rankProf (disjointScheme S) (dH S)) (hS := noFullOne hwf)
    (hS2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T K) (sel := selU hwf) (φ := dField S)
    (T := T) (K := K) (isWellFormed hwf) (isConsistent hwf hS.isConsistent) (Nat.succ_pos _)
    (Scheme.rankProf_le _ _) (Scheme.rankTablesLawful_rankMember _ _) (by omega) le_rfl
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  exact initTower_cappedLift_side (H := dH S) (prof := Scheme.rankProf (disjointScheme S) (dH S))
    (hD := noFullOne hwf) (hD2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T K)
    (sel := selU hwf) (Cs := spanCatalogue (disjointScheme S) (dField S) T K (dB S))
    hS hTK (Nat.succ_pos _) (Scheme.rankProf_le _ _) le_rfl
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hL
    (fun b ↦ ladder_cappedLift_side_one hwf hn b) k b hl1 hlk hln

/-- **The side lifts at every grade over the admitted members**, at the threshold one: on the
level `k` of the tower over the disjoint attachment of a legal scheme whose top cells have grade
one, from `(side b, l)` into `(univ, l)` for `1 ≤ l ≤ n` with `l ≤ k + 2`.  The grade one is
`ProcessRank.DisjointAtt.adm_cappedLift_side_one`. -/
theorem cappedLift_side_admMember (hS : S.IsLegal) (hT : ∀ d ∈ T, S.toCellScheme.grade d ≤ 1)
    (k : ℕ) (b : Bool) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k + 2) (hln : l ≤ n) :
    (initTower (dH S) (admProf T) (noFullOne hS.isWellFormed) (not_univ_two_le hS.isWellFormed)
      (dB S) (dCat S T 1) (selA hS.isWellFormed)
      (spanCatalogue (disjointScheme S) (dField S) T 1 (dB S)) k).sch.rows.CappedLift
        (X := (side n b, l)) (Y := ((univ : Finset (Fin (n + n))), l))
        ⟨subset_univ _, le_rfl⟩ := by
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  have hL := initLvl_good (S := disjointScheme S) (H := dH S) (prof := admProf T)
    (hS := noFullOne hwf) (hS2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T 1)
    (sel := selA hwf) (φ := dField S) (T := T) (K := 1) (isWellFormed hwf)
    (isConsistent hwf hS.isConsistent) (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1)
    (fun a ↦ Scheme.rankTablesLawful_rankMember _ _ a.1) (by omega) le_rfl (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ rfl)
  exact initTower_cappedLift_side (H := dH S) (prof := admProf T) (hD := noFullOne hwf)
    (hD2 := not_univ_two_le hwf) (B := dB S) (C := dCat S T 1) (sel := selA hwf)
    (Cs := spanCatalogue (disjointScheme S) (dField S) T 1 (dB S))
    hS hT (Nat.succ_pos _) (fun a ↦ Scheme.rankProf_le _ _ a.1)
    le_rfl (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hL
    (fun b ↦ adm_cappedLift_side_one hS hT hn b) k b hl1 hlk hln

end DisjointAtt

end VaughtConjecture.ProcessRank
