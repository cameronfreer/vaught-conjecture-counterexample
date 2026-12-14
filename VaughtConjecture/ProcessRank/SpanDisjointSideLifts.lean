/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointTower
import VaughtConjecture.Extension.Restoration

/-!
# The side lifts over the disjoint attachment: the grade one and the reduction to owners

Process rank `ω₁`, toward the span of mutual forcing: the lifts from a side of the disjoint
attachment (`ProcessRank.DisjointAtt.disjointScheme`) into the ground set.

* **The top pattern** (`ProcessRank.DisjointAtt.htop_of_sameSchemeTopPattern`): two stage types
  with the same scheme and top pattern have the top cells of the transported labels.
* **The grade one, over the rank members** (`ProcessRank.DisjointAtt.ladder_cappedLift_side_one`):
  the ladder base over the rank members of the attachment lifts capped from `(side b, 1)` into
  `(univ, 1)`, through the cover of the cells of grade one by the two sides, which meet in no cell
  (`Scheme.cappedLift_ladderBase_rankMember_of_union`).
* **The owners** (`ProcessRank.DisjointAtt.exists_gradedIndex_side`): when the scheme is complete,
  each side carries a cell at every grade up to the arity, the copy of a cell of full scope of the
  scheme.  These cells take the place of the distinguished cells of the four-point tests.
* **The reduction** (`ProcessRank.DisjointAtt.cappedLift_side_succ`): on an embedded level, the
  lift from `(side b, j + 1)` into `(univ, j + 1)` follows from the lift at the grade `j` and the
  owner-capped lifts at the caps self-visible at `j + 1`
  (`CellScheme.Rows.cappedLift_of_ownerCappedLift`).
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label

variable {n : ℕ}

/-! ### The top pattern -/

/-- **Two stage types with the same scheme and top pattern** have the top cells of the labels of
the second read on the cells of the first. -/
theorem htop_of_sameSchemeTopPattern {α : Ordinal.{u}} {p q : StageType.{u} α n}
    (hs : StageType.SameSchemeTopPattern p q) :
    ∀ d, p.label d = ⊤ ↔ transLabel hs.1 d = ⊤ :=
  fun d ↦ hs.2 d _ rfl

/-! ### The sides as one family -/

/-- The side `b`: the left side for `false`, the right side for `true`. -/
def side (n : ℕ) (b : Bool) : Finset (Fin (n + n)) := bif b then rightSide n else leftSide n

theorem side_ne_univ (hn : 0 < n) (b : Bool) : side n b ≠ univ := by
  cases b
  · exact leftSide_ne_univ hn
  · exact rightSide_ne_univ hn

theorem side_inter_side_not (b : Bool) : side n b ∩ side n (!b) = ∅ := by
  cases b
  · exact leftSide_inter_rightSide
  · rw [inter_comm]; exact leftSide_inter_rightSide

variable {S : Scheme.{u} n}

theorem scope_subset_side (z : Fin (disjointScheme S).card) (b : Bool) :
    (disjointScheme S).toCellScheme.scope z ⊆ side n b ∨
      (disjointScheme S).toCellScheme.scope z ⊆ side n (!b) := by
  cases b
  · exact scope_subset_sides z
  · exact (scope_subset_sides z).symm

/-! ### The grade one over the rank members -/

/-- **The ladder base over the rank members lifts from a side at the grade one** into the ground
set: the cells of grade one lie below one of the two sides, no cell lies below both, the lift from
the side into itself is trivial, and below `(∅, 1)` there is no cell. -/
theorem ladder_cappedLift_side_one (hwf : S.IsWellFormed) (hn : 0 < n) (b : Bool) :
    (Scheme.ladderBase (dH S) (Scheme.rankProf (disjointScheme S) (dH S))
      (noFullOne hwf)).rows.CappedLift (X := (side n b, 1))
        (Y := ((univ : Finset (Fin (n + n))), 1)) ⟨subset_univ _, le_rfl⟩ := by
  have hwfD := isWellFormed hwf
  have hO : ∀ d, d ∉ (disjointScheme S).toCellScheme.below ((∅ : Finset (Fin (n + n))), 1) :=
    fun d hd ↦ by
      obtain ⟨x, hx⟩ := scope_nonempty hwfD d
      exact absurd (hd.1 hx) (notMem_empty x)
  refine Scheme.cappedLift_ladderBase_rankMember_of_union (I := (side n b, 1))
    (U := (side n b, 1)) (V := (side n (!b), 1)) (O := ((∅ : Finset (Fin (n + n))), 1))
    hwfD (Nat.succ_pos _) (Nat.le_succ _) le_rfl ⟨empty_subset _, le_rfl⟩
    ⟨empty_subset _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
    (fun h ↦ side_ne_univ hn b (univ_subset_iff.mp h.1)) (fun d hd ↦ ?_) (fun d hU hV ↦ ?_)
    (CellScheme.Rows.cappedLift_of_fst_eq _ rfl) ?_
  · rcases scope_subset_side d b with h | h
    · exact .inl ⟨h, hd.2⟩
    · exact .inr ⟨h, hd.2⟩
  · have h := subset_inter hU.1 hV.1
    rw [side_inter_side_not] at h
    exact ⟨h, hU.2⟩
  · refine CellScheme.Rows.cappedLift_of_forall_full _ fun c _ w v _ hv _ ↦
      ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ absurd he (hO e)⟩

/-! ### The owners -/

/-- **A cell at each side and each grade up to the arity**: when the scheme is complete, the copy
on the side of a cell of `S` of graded index `(univ, j)`. -/
theorem exists_gradedIndex_side (hwf : S.IsWellFormed) (hcomp : S.toCellScheme.IsComplete)
    (b : Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∃ z, (disjointScheme S).toCellScheme.gradedIndex z = (side n b, j) := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces := hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  obtain ⟨d, hd⟩ := hcomp ((univ : Finset (Fin n)), j)
    ⟨hP.ground_mem, hj1, by simpa using hjn⟩
  have hs : S.toCellScheme.scope d = univ := congrArg Prod.fst hd
  have hg : S.toCellScheme.grade d = j := congrArg Prod.snd hd
  cases b
  · exact ⟨Fin.castAdd _ d, by rw [gradedIndex_castAdd, hs, hg]; rfl⟩
  · exact ⟨Fin.natAdd _ d, by rw [gradedIndex_natAdd, hs, hg]; rfl⟩

/-! ### The reduction to owner-capped lifts -/

variable {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin (disjointScheme S).card → ℕ}
  {hS : (disjointScheme S).NoFullOne} {k : ℕ}

/-- **The one-grade reduction of the side lifts** on an embedded level: the lift from
`(side b, j + 1)` into `(univ, j + 1)` follows from the lift at the grade `j` and the owner-capped
lifts at the caps self-visible at `j + 1`, the owner being the attachment cell of the side at the
grade `j + 1` (`ProcessRank.DisjointAtt.exists_gradedIndex_side`). -/
theorem cappedLift_side_succ (hwf : S.IsWellFormed) (hcomp : S.toCellScheme.IsComplete)
    {N : SpanLvl (disjointScheme S) H prof hS k} (hE : N.Embedded) (b : Bool) {j : ℕ}
    (hj : j + 1 ≤ n)
    (hlift : N.sch.rows.CappedLift (X := (side n b, j))
      (Y := ((univ : Finset (Fin (n + n))), j)) ⟨subset_univ _, le_rfl⟩)
    (hown : ∀ c : Label.{u}, IsSelfVisible (j + 1) c →
      N.sch.rows.HasOwnerCappedLifts (subset_univ (side n b)) j c) :
    N.sch.rows.CappedLift (X := (side n b, j + 1))
      (Y := ((univ : Finset (Fin (n + n))), j + 1)) ⟨subset_univ _, le_rfl⟩ := by
  obtain ⟨z, hz⟩ := exists_gradedIndex_side hwf hcomp b (Nat.succ_pos j) hj
  exact CellScheme.Rows.cappedLift_of_ownerCappedLift (subset_univ _)
    ⟨N.attEmb z, (hE.gradedIndex_attEmb z).trans hz⟩ hlift hown

end VaughtConjecture.ProcessRank.DisjointAtt
