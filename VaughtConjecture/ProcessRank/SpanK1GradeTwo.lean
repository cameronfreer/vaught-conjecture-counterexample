/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1LadderType

/-!
# The grade-two catalogue and the controller rows of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-two catalogue over the attachment
for the test with `K = 1`, and the rows its states give on the grade-one ladder
`ProcessRank.k1Ladder` over the restricted rank members.

* **The catalogue** (`ProcessRank.k1Cat2`): as for `K = 2` (`ProcessRank.k2Cat2`), the states in
  `codeGrid 2 16`, lawful below `(univ, 2)`, self-visible at the grade one and canonical for the
  orbit code at the grade two, now admitted at the grade two for the top cells `{c₀, c₀₁}` with
  `K = 1`.  The code of the labels `k1Left`, `k1Right` lies in it (`ProcessRank.k1Code_mem`).
* **The restricted member of a state** (`ProcessRank.isSpanRankMember_rankVector`): for any state
  lawful below `(univ, 1)` and admitted at the grade one, its rank vector on the fields is a member
  of the restricted catalogue.  No specific value is used: the bound and density are those of the
  rank member `Scheme.RankMember.ofLawfulBelowOne`, the tables are lawful on each side by
  restriction from the attachment, and admission passes from the values to the ranks, which
  compare as the values (`ProcessRank.rankVector_le_rankVector_iff`).  The member is
  `ProcessRank.K1Member.ofState`.
* **The controller rows** (`ProcessRank.k1ControllerRow`): the state on the attachment, and its
  positive table at the base indices of its member on the ladder points.  For a catalogue state
  the row reads all eight attachment values literally (`ProcessRank.k1ControllerRow_castAdd`), is a
  lawful section of the ladder (`ProcessRank.isLawful_k1ControllerRow`), and on the cells of grade
  one factors through a restricted member and a positive table (`ProcessRank.k1Cat2_factor`).

The grade-two cells are not appended here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The catalogue -/

open Classical in
/-- **The grade-two catalogue of the test with `K = 1`**: the states in `codeGrid 2 16`, lawful
below `(univ, 2)` on the attachment, with values self-visible at the grade one, canonical for the
orbit code at the grade two, and admitted at the grade two for the top cells `{c₀, c₀₁}` with
`K = 1`. -/
noncomputable def k1Cat2 : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid 2 16).filter fun R ↦
    k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) (fun e ↦ R e) ∧
      (∀ e, IsSelfVisible 1 (R e)) ∧ orbitCode 2 R = R ∧
      IsAdmitted k1Tops 1 2 fun x ↦ R (attField x)

theorem mem_k1Cat2 {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} :
    R ∈ k1Cat2 ↔ (∀ e, R e ∈ codeGrid 2 16) ∧
      k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) (fun e ↦ R e) ∧
      (∀ e, IsSelfVisible 1 (R e)) ∧ orbitCode 2 R = R ∧
      IsAdmitted k1Tops 1 2 fun x ↦ R (attField x) := by
  classical
  simp only [k1Cat2, mem_filter, Fintype.mem_piFinset]

/-- The labels `k1Left`, `k1Right` of the attachment are admitted at the grade two: the two copies
of `c₀` and of `c₀₁` are `⊤`. -/
theorem isAdmitted_k1AttLabel : IsAdmitted k1Tops 1 2 fun x ↦ k1AttLabel.{u} (attField x) := by
  intro _ _ d hd
  rcases hd with rfl | rfl <;> rfl

/-- The **code of the attachment labels** at the grade two. -/
noncomputable def k1Code : Fin k2AttachmentBase.{u}.S.card → Label.{u} :=
  orbitCode 2 fun e ↦ k1AttLabel e

/-- **The code of the attachment labels lies in the catalogue.** -/
theorem k1Code_mem : k1Code.{u} ∈ k1Cat2 := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k1AttLabel e := isLawful_k1AttLabel
  refine mem_k1Cat2.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _, ?_, fun e ↦ ?_,
    orbitCode_orbitCode, ?_⟩
  · exact (hl.isLawfulBelow _).orbitCode fun d ↦ d.2.2
  · exact isSelfVisible_one_orbitCode (by decide) (k2AttachmentBase.isSelfVisible_one_of_isLawful
      hl e)
  · exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
      isAdmitted_k1AttLabel

/-! ### The restricted member of a state -/

/-- The ranks of a state compare as its values. -/
theorem rankVector_le_rankVector_iff {ι : Type*} [Fintype ι] {R : ι → Label.{u}} {d e : ι} :
    rankVector R d ≤ rankVector R e ↔ R d ≤ R e := by
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, rankVector_le_rankVector⟩
  exact absurd h (not_le.mpr (valueRank_lt_valueRank (ne_bot_of_gt hlt) hlt))

/-- **The ranks of an admitted state are a member of the restricted catalogue.**  For a state `R`
of the attachment lawful below `(univ, 1)` and admitted at the grade one for `{c₀, c₀₁}` with
`K = 1`, its rank vector on the fields is a member: the ranks are at most `8` and dense (the rank
member `Scheme.RankMember.ofLawfulBelowOne`), their tables are lawful on each side (lawful on the
attachment, restricted to a side), and they are admitted, since ranks compare as values. -/
theorem isSpanRankMember_rankVector {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hl : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e))
    (hA : IsAdmitted k1Tops 1 1 fun x ↦ R (attField x)) :
    IsSpanRankMember testScheme.{u} 8 k1Tops 1 fun x ↦ rankVector R (attField x) := by
  have hH (d : Fin k2AttachmentBase.{u}.S.card) : rankVector R d ≤ 8 :=
    (rankVector_le d).trans ((Fintype.card_fin _).le.trans k2_card_le)
  refine ⟨fun x ↦ hH _, fun i hi x hix ↦ ?_, fun s ↦ ?_, ?_⟩
  · obtain ⟨e, -, he⟩ := exists_valueRank_eq (Z := R) hi
      ((show i ≤ valueRank R (R (attField x)) from hix).trans (valueRank_le_card_values _))
    exact ⟨fieldOf e, (congrArg (rankVector R) (attField_fieldOf e)).trans he⟩
  · intro f hf h0 hv hp
    have hL := Scheme.isLawful_rankTable_of_isLawfulBelow_one k2AttachmentBase.wf hl hH hf h0 hv hp
    have ht := (isLawfulBelow_attSide_iff s fun d ↦
      if k2AttachmentBase.{u}.S.toCellScheme.grade d = 1 then f (rankVector R d) else ⊥).mpr
        (hL.isLawfulBelow (sideFace s, 2))
    let w : Fin testScheme.{u}.card → Label.{u} := fun d ↦
      if testScheme.{u}.toCellScheme.grade d = 1 then f (rankVector R (attField (sideField s d)))
      else ⊥
    have hT : testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 2) fun d ↦ w d := by
      convert ht using 2 with d
      simp only [w]
      rw [(isLowerEmbedding_attSide s).grade_eq]
      rfl
    exact CellScheme.Rows.IsLawfulBelow.isLawful (r := fun d ↦ w d.1) hT
      fun d ↦ ⟨subset_univ _, (by decide : ∀ d : Fin 4, testGrade d ≤ 2) d⟩
  · exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ rankVector_le_rankVector_iff)
      fun _ ↦ by rw [Nat.bot_eq_zero]; exact rankVector_eq_zero_iff _).mpr hA

/-- **The member of an admitted state.** -/
noncomputable def K1Member.ofState {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hl : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e))
    (hA : IsAdmitted k1Tops 1 1 fun x ↦ R (attField x)) : K1Member.{u} :=
  K1Member.ofSpanRankMember (isSpanRankMember_rankVector hl hA)

theorem K1Member.ranks_ofState {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hl : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e))
    (hA : IsAdmitted k1Tops 1 1 fun x ↦ R (attField x)) :
    (K1Member.ofState hl hA).ranks = fun x ↦ rankVector R (attField x) :=
  K1Member.ranks_ofSpanRankMember _

theorem k1Prof_ofState {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hl : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e))
    (hA : IsAdmitted k1Tops 1 1 fun x ↦ R (attField x)) (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Prof (K1Member.ofState hl hA) e = rankVector R e := by
  rw [k1Prof, K1Member.ranks_ofState]
  exact congrArg (rankVector R) (attField_fieldOf e)

/-! ### The controller rows -/

open Classical in
/-- **The controller row** of a state: for a state lawful below `(univ, 1)` and admitted at the
grade one, the state on the attachment and its positive table at the base indices of its member on
the ladder points; `⊥` otherwise. -/
noncomputable def k1ControllerRow (R : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    Fin k1Ladder.{u}.card → Label.{u} :=
  if h : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e) ∧
      IsAdmitted k1Tops 1 1 (fun x ↦ R (attField x)) then
    Fin.append R fun j ↦ posTable R
      (Scheme.baseIndex 8 k1Prof (K1Member.ofState h.1 h.2) (Fin.natAdd _ j))
  else fun _ ↦ ⊥

/-- The catalogue hypotheses used by the rows. -/
theorem k1Cat2_hyps {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2) :
    k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ R e) ∧
      IsAdmitted k1Tops 1 1 (fun x ↦ R (attField x)) := by
  obtain ⟨-, hl, -, -, hA⟩ := mem_k1Cat2.mp hR
  exact ⟨isLawfulBelow_one_of_two hl, hA.mono (by decide)⟩

theorem k1ControllerRow_of_mem {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) :
    k1ControllerRow R = Fin.append R fun j ↦ posTable R (Scheme.baseIndex 8 k1Prof
      (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) (Fin.natAdd _ j)) :=
  dite_eq_left (k1Cat2_hyps hR)

/-- **The controller row reads the attachment values literally.** -/
theorem k1ControllerRow_castAdd {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) (e : Fin k2AttachmentBase.{u}.S.card) :
    k1ControllerRow R (Fin.castAdd _ e) = R e := by
  rw [k1ControllerRow_of_mem hR, Fin.append_left]

/-- **On the cells of grade one the controller row reads the positive table of the state at the
base indices of its member.** -/
theorem k1ControllerRow_of_grade_one {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) (t : Fin k1Ladder.{u}.card)
    (ht : (k2AttachmentBase.{u}.S.appendFullCellsScheme 1
      (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)).grade t = 1) :
    k1ControllerRow R t = posTable R (Scheme.baseIndex 8 k1Prof
      (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) t) := by
  obtain ⟨-, -, hv, -, -⟩ := mem_k1Cat2.mp hR
  rw [k1ControllerRow_of_mem hR]
  induction t using Fin.addCases with
  | left e =>
    rw [Fin.append_left, Scheme.baseIndex_castAdd, k1Prof_ofState]
    exact (posTable_rankVector hv e).symm
  | right j => rw [Fin.append_right]

/-- **The controller row of a catalogue state is a lawful section of the ladder**
(`Scheme.isLawful_ladderExtend`): the state is lawful on the attachment, and on the cells of grade
one the row reads the positive table of the state at the base indices of its member. -/
theorem isLawful_k1ControllerRow {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) : k1Ladder.{u}.rows.IsLawful (k1ControllerRow R) := by
  obtain ⟨-, hl, hv, -, -⟩ := mem_k1Cat2.mp hR
  refine Scheme.isLawful_ladderExtend k2AttachmentBase.wf (by decide) k1Prof_le
    (K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2) monotone_posTable posTable_zero
    (isSelfVisible_posTable hv) (fun _ hi _ ↦ posTable_ne_bot (by omega)) ?_
    (k1ControllerRow_of_grade_one hR)
  have hall : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ R e :=
    hl.isLawful fun d ↦ ⟨subset_univ _, (by decide : ∀ e : Fin 8, attGrade e ≤ 2) d⟩
  convert hall using 1
  funext e
  exact k1ControllerRow_castAdd hR e

/-- **The controller rows factor through a restricted member and a positive table**: for every
catalogue state, the controller row reads the attachment literally, and at every cell of grade one
it reads a positive table at the base indices of a member of the ladder, whose ranks are the rank
vector of the state. -/
theorem k1Cat2_factor {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2) :
    ∃ (m : K1Member.{u}) (F : ℕ → Label.{u}), IsPositiveTable 8 F ∧
      (∀ x, m.ranks x = rankVector R (attField x)) ∧
      (∀ e, k1ControllerRow R (Fin.castAdd _ e) = R e) ∧
      ∀ t, (k2AttachmentBase.{u}.S.appendFullCellsScheme 1
        (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)).grade t = 1 →
        k1ControllerRow R t = F (Scheme.baseIndex 8 k1Prof m t) := by
  obtain ⟨-, -, hv, -, -⟩ := mem_k1Cat2.mp hR
  exact ⟨K1Member.ofState (k1Cat2_hyps hR).1 (k1Cat2_hyps hR).2, posTable R,
    ⟨monotone_posTable, posTable_zero, isSelfVisible_posTable hv,
      fun _ hi _ ↦ posTable_ne_bot (by omega)⟩, congrFun (K1Member.ranks_ofState _ _),
    k1ControllerRow_castAdd hR,
    k1ControllerRow_of_grade_one hR⟩

end VaughtConjecture.ProcessRank
