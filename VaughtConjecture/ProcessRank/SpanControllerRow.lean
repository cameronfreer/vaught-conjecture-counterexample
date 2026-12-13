/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanCatalogue

/-!
# The controller row of a state, for an arbitrary ladder

Process rank `ω₁`, toward the span of mutual forcing: the row of a grade-two controller, which
reads its state on the attachment and the positive table of the state on the ladder points, for an
arbitrary ladder base and member family.

* **The profile row** (`ProcessRank.profileRow`) and its lawfulness below a grade
  (`ProcessRank.profileRow_lawfulBelow`), given a member whose profile is the rank vector of the
  state.
* **The two four-point tests**: for a grade-two catalogue state of the test with `K = 1`, the
  restricted member of the state (`ProcessRank.K1Member.ofState`) has the rank vector of the state
  as profile, and the controller row is its profile row
  (`ProcessRank.k1ControllerRow_eq_profileRow`); for the test with `K = 2` the rank member of the
  state read from the grade one (`Scheme.RankMember.ofLawfulBelowOne`) plays this part
  (`ProcessRank.k2ControllerRow_eq_profileRow`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

section Generic

variable {n H : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q]
variable (prof : Q → Fin S.card → ℕ)

/-- **The profile row** of a state `R` for a member `a` of the ladder: `R` on the cells of the
scheme, the positive table of `R` at the base indices of `a` on the ladder points. -/
noncomputable def profileRow (a : Q) (R : Fin S.card → Label.{u}) :
    Fin (S.card + ladderCard S Q H) → Label.{u} :=
  Fin.append R fun j ↦ posTable R (baseIndex H prof a (Fin.natAdd _ j))

/-- **The profile row is lawful below the grade `k`**: for a member `a` whose profile is the rank
vector of a state `R` lawful below `(univ, k)` with `1 ≤ k` and values self-visible at the grade
one, the profile row of `R` for `a` is lawful below `(univ, k)` on the ladder base
(`Scheme.isLawful_ladderExtend`, after truncating `R` above the grade `k`). -/
theorem profileRow_lawfulBelow {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    {R : Fin S.card → Label.{u}} (a : Q) (hr : ∀ d, prof a d = rankVector R d)
    {k : ℕ} (hk : 1 ≤ k)
    (hR : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) fun d ↦ R d)
    (hv1 : ∀ d, IsSelfVisible 1 (R d)) :
    (Scheme.ladderBase H prof hS).rows.IsLawfulBelow ((univ : Finset (Fin n)), k) fun t ↦
      profileRow (H := H) prof a R t := by
  classical
  set T : Fin S.card → Label.{u} := fun d ↦ if S.toCellScheme.grade d ≤ k then R d else ⊥
    with hT
  set v : Fin (Scheme.ladderBase H prof hS).card → Label.{u} :=
    Fin.append T fun j ↦ posTable R (baseIndex H prof a (Fin.natAdd _ j)) with hv
  have hlaw : (Scheme.ladderBase H prof hS).rows.IsLawful v := by
    refine isLawful_ladderExtend hwf hH hprof a (monotone_posTable)
      posTable_zero (isSelfVisible_posTable hv1) (fun _ hi _ ↦ posTable_ne_bot (by omega))
      ?_ fun t ht ↦ ?_
    · have e : (fun d ↦ v (Fin.castAdd _ d)) = T := funext fun d ↦ Fin.append_left _ _ d
      rw [e]
      exact isLawful_truncate hR
    · induction t using Fin.addCases with
      | left d =>
        rw [appendFullCellsScheme_grade_castAdd] at ht
        change Fin.append T _ (Fin.castAdd _ d) = _
        rw [Fin.append_left, baseIndex_castAdd]
        change (if S.toCellScheme.grade d ≤ k then R d else ⊥) = _
        rw [ite_eq_left (ht.trans_le hk)]
        rw [hr d]
        exact (posTable_rankVector hv1 d).symm
      | right j => exact Fin.append_right _ _ j
  have e : (fun t : (Scheme.ladderBase H prof hS).toCellScheme.below
      ((univ : Finset (Fin n)), k) ↦ profileRow (H := H) prof a R t) =
      fun t : (Scheme.ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), k) ↦
        v t := by
    funext t
    obtain ⟨t, htk⟩ := t
    induction t using Fin.addCases with
    | left d =>
      have hd : S.toCellScheme.grade d ≤ k := by
        have := htk.2
        change (S.appendFullCellsScheme 1 _).grade (Fin.castAdd _ d) ≤ k at this
        rwa [appendFullCellsScheme_grade_castAdd] at this
      change Fin.append R _ (Fin.castAdd _ d) = Fin.append T _ (Fin.castAdd _ d)
      rw [Fin.append_left, Fin.append_left, hT]
      beta_reduce
      rw [ite_eq_left hd]
    | right j =>
      change Fin.append R _ (Fin.natAdd _ j) = Fin.append T _ (Fin.natAdd _ j)
      rw [Fin.append_right, Fin.append_right]
  rw [e]
  exact hlaw.isLawfulBelow _

end Generic

/-! ### The two four-point tests -/

/-- **A member of the test with `K = 1` with the rank vector of a grade-two catalogue state**: the
restricted member of the state. -/
theorem exists_k1Member_profile {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ spanCatalogue k2AttachmentBase.{u}.S attField k1Tops 1 16 2) :
    ∃ m : K1Member.{u}, ∀ d, k1Prof m d = rankVector R d := by
  rw [spanCatalogue_k1_two] at hR
  exact ⟨K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2, k1Prof_ofState _ _⟩

/-- **The controller row of the test with `K = 1` is the profile row** of the state for its
restricted member. -/
theorem k1ControllerRow_eq_profileRow {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) :
    k1ControllerRow R = profileRow (H := 8) k1Prof
      (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) R := by
  rw [k1ControllerRow_of_mem hR]
  rfl

/-- **A rank member of the test with `K = 2` with the rank vector of a grade-two catalogue
state**: the rank member of the state read from the grade one. -/
theorem exists_k2RankMember_profile {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ spanCatalogue k2AttachmentBase.{u}.S attField k2Tops 2 16 2) :
    ∃ m : RankMember k2AttachmentBase.{u}.S 8, ∀ d, rankProf k2AttachmentBase.S 8 m d =
      rankVector R d := by
  rw [spanCatalogue_k2_two] at hR
  obtain ⟨-, hl, -, -, -⟩ := mem_k2Cat2.mp hR
  exact ⟨RankMember.ofLawfulBelowOne (H := 8) k2AttachmentBase.wf k2_card_le
    (isLawfulBelow_one_of_two hl), rankProf_ofLawfulBelowOne _ _ _⟩

/-- **The controller row of the test with `K = 2` is the profile row** of the state for its rank
member read from the grade one. -/
theorem k2ControllerRow_eq_profileRow {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k2Cat2) :
    k2ControllerRow R = profileRow (H := 8) (rankProf k2AttachmentBase.S 8)
      (RankMember.ofLawfulBelowOne (H := 8) k2AttachmentBase.wf k2_card_le
        (isLawfulBelow_one_of_two (mem_k2Cat2.mp hR).2.1)) R := by
  rw [k2ControllerRow_of_isLawfulBelow (isLawfulBelow_one_of_two (mem_k2Cat2.mp hR).2.1)]
  rfl

end VaughtConjecture.ProcessRank
