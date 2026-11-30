/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.Extension.LadderStates
import VaughtConjecture.ProcessRank.SpanK2PositiveCaps
import VaughtConjecture.ProcessRank.SpanRankGlueProof

/-!
# The grade-one ladder of the test with `K = 1` over the restricted rank members

Process rank `ω₁`, the finite span of mutual rigidity: the grade-one ladder of the test with
`K = 1`, over the members of the restricted rank catalogue in place of the unrestricted rank
members of the test with `K = 2`.

* **The members** (`ProcessRank.K1Member`): the rank vectors on the fields with values at most `8`
  that are members of the restricted catalogue over the test scheme (`ProcessRank.IsSpanRankMember`
  with the top cells `{c₀, c₀₁}`, `K = 1`, `H = 8`); every member of the catalogue is one
  (`ProcessRank.K1Member.ofSpanRankMember`).  Its rank profile on the attachment cells is
  `ProcessRank.k1Prof`.
* **The ladder** (`ProcessRank.k1Ladder`): the attachment of the two copies of the test scheme
  (the scheme of `ProcessRank.k2AttachmentBase`; the labels do not enter) with the ladder points of
  these members at `({0, 1, 2, 3}, 1)`, at the height `8`.  It is consistent
  (`ProcessRank.isConsistent_k1Ladder`): the rank tables of a member are lawful on the attachment
  (`ProcessRank.k1_rankTablesLawful`), being the lawful tables of the member on each side, glued.
* **The extension** (`ProcessRank.k1LadderExt`) of a member `m` and a table `F`: `F` at the base
  indices of `m` at the cells of grade one, `⊥` elsewhere.  For a positive table it is a lawful
  section of the ladder (`ProcessRank.isLawful_k1LadderExt`, by `Scheme.isLawful_ladderExtend`).
  The table need not be strictly increasing, so repeated values are allowed.

The three checks of the interface:
* **The ladder accepts the member of the restricted rank glue**
  (`ProcessRank.k1Ladder_restrictedRankGlue`): for the data of `ProcessRank.restrictedRankGlue` over
  the test scheme, the member it produces is a member of the ladder, and the extension by it and
  its table is lawful.
* **The ladder preserves the prescribed side** (the same theorem): the extension reads the
  prescribed labelling `r` at the attachment cells of the side `b` below the graded face `X`.
* **The ladder realizes the repeated-value test** (`ProcessRank.k1Ladder_k1RankGlueTest`): the
  member and table of `ProcessRank.k1RankGlueTest` give a lawful extension reading the prescription
  `ω * 3 + 1` at `c₀` on the right side and the same value `ω + 1` at the rungs of the distinct
  ranks `1` and `2` (`ProcessRank.k1LadderExt_k1Rung`).  The naive ranks are no member
  (`ProcessRank.k1Member_ranks_ne_k1NaiveRanks`).

Open: the stage type of the ladder with the labels `k1Left` and `k1Right`, the controllers of
grade two and above, and the four-point span of mutual rigidity of the test with `K = 1`.  None of
these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The restricted rank members -/

/-- **The restricted rank members of the test with `K = 1`**: the rank vectors on the fields of the
attachment, with values at most `8`, that are members of the restricted catalogue over the test
scheme with the top cells `{c₀, c₀₁}`, `K = 1` and `H = 8`. -/
abbrev K1Member : Type :=
  {a : Fin 4 ⊕ Fin 4 → Fin 9 // IsSpanRankMember testScheme.{u} 8 k1Tops 1 fun x ↦ (a x : ℕ)}

noncomputable instance : Fintype K1Member.{u} := Fintype.ofFinite _

/-- The ranks of a member at a field. -/
abbrev K1Member.ranks (m : K1Member.{u}) (x : Fin 4 ⊕ Fin 4) : ℕ := m.1 x

/-- **A member of the restricted catalogue is a member of the ladder.** -/
def K1Member.ofSpanRankMember {a : Fin 4 ⊕ Fin 4 → ℕ}
    (ha : IsSpanRankMember testScheme.{u} 8 k1Tops 1 a) : K1Member.{u} :=
  ⟨fun x ↦ ⟨a x, Nat.lt_succ_of_le (ha.1 x)⟩, ha⟩

@[simp] theorem K1Member.ranks_ofSpanRankMember {a : Fin 4 ⊕ Fin 4 → ℕ}
    (ha : IsSpanRankMember testScheme.{u} 8 k1Tops 1 a) :
    (K1Member.ofSpanRankMember ha).ranks = a := rfl

/-- The rank profile of a member on the cells of the attachment. -/
def k1Prof (m : K1Member.{u}) (e : Fin k2AttachmentBase.{u}.S.card) : ℕ := m.ranks (fieldOf e)

theorem k1Prof_le (m : K1Member.{u}) (e : Fin k2AttachmentBase.{u}.S.card) : k1Prof m e ≤ 8 :=
  Nat.lt_succ_iff.mp (m.1 (fieldOf e)).2

/-- The rank profile at the cell of a field is the rank of the field. -/
theorem k1Prof_attField (m : K1Member.{u}) (x : Fin 4 ⊕ Fin 4) :
    k1Prof m (attField x) = m.ranks x := by
  rw [k1Prof, fieldOf_attField]

/-- **The rank tables of the members are lawful** on the attachment: on each side they are the
lawful tables of the member, and the attachment is glued from its two sides. -/
theorem k1_rankTablesLawful : Scheme.RankTablesLawful k2AttachmentBase.{u}.S 8 k1Prof := by
  intro m f hf h0 hv hp
  let w : Fin k2AttachmentBase.{u}.S.card → Label.{u} := fun d ↦
    if k2AttachmentBase.{u}.S.toCellScheme.grade d = 1 then f (k1Prof m d) else ⊥
  have hside (b : Bool) :
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ w d := by
    refine (isLawfulBelow_attSide_iff b w).mp ?_
    have ht := (m.2.2.2.1 b f hf h0 hv hp).isLawfulBelow ((univ : Finset (Fin 2)), 2)
    convert ht using 2 with i
    simp only [w]
    rw [(isLowerEmbedding_attSide b).grade_eq, attSide, k1Prof_attField]
    rfl
  have hY : ∀ d ∈ k2AttachmentBase.{u}.S.toCellScheme.below ((univ : Finset (Fin 4)), 2),
      d ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace false, 2) ∨
        d ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace true, 2) := fun d hd ↦
    (k2_hAtt d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  exact (CellScheme.Rows.IsLawfulBelow.glue (w := w) (hside false) (hside true) hY).isLawful
    fun d ↦ ⟨subset_univ _, (by decide : ∀ e : Fin 8, attGrade e ≤ 2) d⟩

/-! ### The ladder -/

/-- **The grade-one ladder of the test with `K = 1`**: the attachment with the ladder points of the
restricted rank members at `({0, 1, 2, 3}, 1)`, at the height `8`. -/
noncomputable abbrev k1Ladder : Scheme.{u} 4 :=
  Scheme.ladderBase 8 k1Prof k2AttachmentBase.{u}.noFull

/-- **The ladder is consistent.** -/
theorem isConsistent_k1Ladder : k1Ladder.{u}.rows.IsConsistent :=
  Scheme.isConsistent_ladderBase k2AttachmentBase.wf k2AttachmentBase.cons (by decide) k1Prof_le
    k1_rankTablesLawful

/-- **The ladder is well formed.** -/
theorem isWellFormed_k1Ladder : k1Ladder.{u}.IsWellFormed :=
  Scheme.isWellFormed_ladderBase k2AttachmentBase.wf (by decide)

/-- **The ladder is coded.** -/
theorem isCoded_k1Ladder : k1Ladder.{u}.IsCoded :=
  Scheme.isCoded_ladderBase k2AttachmentBase.coded

/-- **The extension of a member and a table**: the table at the base indices of the member at the
cells of grade one, `⊥` at the other cells. -/
noncomputable def k1LadderExt (m : K1Member.{u}) (F : ℕ → Label.{u}) (t : Fin k1Ladder.{u}.card) :
    Label.{u} :=
  if (k2AttachmentBase.{u}.S.appendFullCellsScheme 1
      (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)).grade t = 1 then
    F (Scheme.baseIndex 8 k1Prof m t) else ⊥

/-- On the old cells the extension is the rank table of the member. -/
theorem k1LadderExt_castAdd (m : K1Member.{u}) (F : ℕ → Label.{u})
    (e : Fin k2AttachmentBase.{u}.S.card) :
    k1LadderExt m F (Fin.castAdd _ e) =
      if k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 then F (k1Prof m e) else ⊥ := by
  unfold k1LadderExt
  rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.baseIndex_castAdd]

/-- **The extension of a member and a positive table is a lawful section of the ladder.** -/
theorem isLawful_k1LadderExt (m : K1Member.{u}) {F : ℕ → Label.{u}} (hF : IsPositiveTable 8 F) :
    k1Ladder.{u}.rows.IsLawful (k1LadderExt m F) :=
  Scheme.isLawful_ladderExtend k2AttachmentBase.wf (by decide) k1Prof_le m hF.1 hF.2.1 hF.2.2.1
    hF.2.2.2 (by
      convert k1_rankTablesLawful m F hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 using 1
      funext e
      exact k1LadderExt_castAdd m F e) fun _ ht ↦ ite_eq_left ht

/-- At a cell of grade one of the attachment, the extension reads the table at the rank. -/
theorem k1LadderExt_attField (m : K1Member.{u}) (F : ℕ → Label.{u}) {x : Fin 4 ⊕ Fin 4}
    (hx : k2AttachmentBase.{u}.S.toCellScheme.grade (attField x) = 1) :
    k1LadderExt m F (Fin.castAdd _ (attField x)) = F (m.ranks x) := by
  rw [k1LadderExt_castAdd, ite_eq_left hx, k1Prof_attField]

/-- The rung of a member at the rank `i + 1`. -/
noncomputable def k1Rung (m : K1Member.{u}) (i : Fin 8) : Fin k1Ladder.{u}.card :=
  Fin.natAdd _ (Scheme.ladderEquiv k2AttachmentBase.{u}.S K1Member.{u} 8 (m, Sum.inl i))

/-- **At its own rung `i` a member reads the table at `i + 1`.** -/
theorem k1LadderExt_k1Rung (m : K1Member.{u}) (F : ℕ → Label.{u}) (i : Fin 8) :
    k1LadderExt m F (k1Rung m i) = F (i + 1) := by
  unfold k1LadderExt k1Rung
  rw [Scheme.appendFullCellsScheme_grade_natAdd, ite_eq_left rfl,
    Scheme.baseIndex_self k1Prof_le (m, Sum.inl i)]
  rfl

/-! ### The three checks -/

/-- A cell below a graded face of grade one of the test scheme has grade one, and so has its copy
on either side of the attachment. -/
theorem attSide_grade_of_mem_below {b : Bool} {X : Finset (Fin 2) × ℕ} (hX1 : X.2 = 1)
    (d : testScheme.{u}.toCellScheme.below X) :
    k2AttachmentBase.{u}.S.toCellScheme.grade (attSide b d.1) = 1 :=
  ((isLowerEmbedding_attSide b).grade_eq d.1).trans
    (le_antisymm (hX1 ▸ d.2.2) (isWellFormed_testScheme.isWellFormed.grade_pos d.1))

/-- **The ladder accepts the member of the restricted rank glue, and preserves the prescribed
side.**  For the data of the restricted rank glue over the test scheme (top cells `{c₀, c₀₁}`,
`K = 1`, `H = 8`), the member and the table it produces are a member `m` of the ladder and a
positive table `F'`, with the conclusions of the glue; the extension of `m` and `F'` is a lawful
section of the ladder and reads the prescribed labelling `r` on the attachment cells of the side
`b` below `X`. -/
theorem k1Ladder_restrictedRankGlue (b : Bool) (X : Finset (Fin 2) × ℕ)
    (hX : X ∈ testScheme.{u}.toCellScheme.gradedFaces) (hX1 : X.2 = 1)
    (a : Fin 4 ⊕ Fin 4 → ℕ) (F : ℕ → Label.{u}) (c : Label.{u}) (ℓ : ℕ)
    (r : testScheme.{u}.toCellScheme.below X → Label.{u})
    (ha : IsSpanRankMember testScheme.{u} 8 k1Tops 1 a) (hF : IsPositiveTable 8 F)
    (hc : IsSelfVisible 1 c) (hℓ : ℓ ≤ 8 + 1) (hℓF : ∀ i ≤ 8, i < ℓ ↔ F i < c)
    (hr : testScheme.{u}.rows.IsLawfulBelow X r)
    (hrF : ∀ d : testScheme.{u}.toCellScheme.below X,
      min (F (a (sideField b d.1))) c = min (r d) c) :
    ∃ (m : K1Member.{u}) (F' : ℕ → Label.{u}), IsPositiveTable 8 F' ∧
      (∀ x, min (a x) ℓ = min (m.ranks x) ℓ) ∧ (∀ i < ℓ, F' i = F i) ∧
      (∀ i ≤ 8, min (F' i) c = min (F i) c) ∧ (∀ x, min (F' (m.ranks x)) c = min (F (a x)) c) ∧
      k1Ladder.{u}.rows.IsLawful (k1LadderExt m F') ∧
      ∀ d : testScheme.{u}.toCellScheme.below X,
        k1LadderExt m F' (Fin.castAdd _ (attSide b d.1)) = r d := by
  obtain ⟨a', F', ha', hF', hlow, htab, hcap, hstate, hside⟩ := restrictedRankGlue testScheme.{u}
    isLegal_testScheme k1Tops 1 8 (fun d hd ↦ by
      rcases hd with rfl | rfl <;> decide) (by decide) (by decide) b X hX hX1 a F c ℓ r ha hF hc
    hℓ hℓF hr hrF
  refine ⟨K1Member.ofSpanRankMember ha', F', hF', hlow, htab, hcap, hstate,
    isLawful_k1LadderExt _ hF', fun d ↦ ?_⟩
  rw [attSide, k1LadderExt_attField _ _ (attSide_grade_of_mem_below hX1 d)]
  exact hside d

/-- **The ladder realizes the repeated-value test.**  The member and the table of the grade-one
test (`ProcessRank.k1RankGlueTest`) are a member `m` of the ladder and a positive table `F'`, with
the conclusions of the test; the extension of `m` and `F'` is a lawful section of the ladder, reads
the prescription `ω * 3 + 1` at `c₀` on the right side, and reads the same value `ω + 1` at the
rungs of `m` of the distinct ranks `1` and `2`. -/
theorem k1Ladder_k1RankGlueTest :
    ∃ (m : K1Member.{u}) (F' : ℕ → Label.{u}), IsPositiveTable 8 F' ∧
      (∀ x, min (k1Ranks x) 3 = min (m.ranks x) 3) ∧ (∀ i < 3, F' i = k1Table i) ∧
      (∀ i ≤ 8, min (F' i) k1Cap = min (k1Table i) k1Cap) ∧
      (∀ x, min (F' (m.ranks x)) k1Cap = min (k1Table (k1Ranks x)) k1Cap) ∧
      k1Ladder.{u}.rows.IsLawful (k1LadderExt m F') ∧
      (∀ d : testScheme.{u}.toCellScheme.below k1Face,
        k1LadderExt m F' (Fin.castAdd _ (attSide true d.1)) = k1Prescription d) ∧
      k1LadderExt m F' (k1Rung m 0) = ((ω + 1 : Ordinal.{u}) : Label.{u}) ∧
      k1LadderExt m F' (k1Rung m 1) = ((ω + 1 : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨-, a', F', ha', hF', hlow, htab, hcap, hstate, hside⟩ := k1RankGlueTest.{u}
  refine ⟨K1Member.ofSpanRankMember ha', F', hF', hlow, htab, hcap, hstate,
    isLawful_k1LadderExt _ hF', fun d ↦ ?_, ?_, ?_⟩
  · rw [attSide, k1LadderExt_attField _ _ (attSide_grade_of_mem_below rfl d)]
    exact hside d
  · rw [k1LadderExt_k1Rung]
    exact (htab 1 (by decide)).trans (by simp [k1Table])
  · rw [k1LadderExt_k1Rung]
    exact (htab 2 (by decide)).trans (by simp [k1Table])

/-- **The ladder has no member with the naive ranks** `(3, 1, 3, 2)`, `(4, 1, 4, 2)`: they are
separated with unequal designated ranks, hence not admitted
(`ProcessRank.not_isAdmitted_k1NaiveRanks`). -/
theorem k1Member_ranks_ne_k1NaiveRanks (m : K1Member.{u}) : m.ranks ≠ k1NaiveRanks := fun h ↦ by
  have hA : IsAdmitted k1Tops 1 1 m.ranks := m.2.2.2.2
  rw [h] at hA
  exact not_isAdmitted_k1NaiveRanks hA

end VaughtConjecture.ProcessRank
