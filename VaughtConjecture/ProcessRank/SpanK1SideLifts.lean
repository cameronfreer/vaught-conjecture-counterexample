/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1Legality

/-!
# The side lifts of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the lifts of the mirrored grade-four
scheme `ProcessRank.k1Mirror4` from a side `{0, 1}` or `{2, 3}` into the ground set, which reduce
its legality to two lifts on the grade-two scheme.

Proved:
* **The grade-one side lifts on the ladder** (`ProcessRank.k1Ladder_cappedLift_side`, one theorem
  over the side `s`): the grade-one ladder `ProcessRank.k1Ladder` lifts capped from
  `(sideFace s, 1)` into `(univ, 1)`.  The restricted rank glue on the side
  (`ProcessRank.k1Ladder_restrictedRankGlue`) gives a restricted member and a positive table whose
  extension reads the prescription exactly on that side and agrees with the ambient section
  capped at the cap on every rung (`Scheme.min_render_eq_of_prefix`), also where distinct ranks
  have equal table values.  The lawfulness of the side labelling at the grade one is that of the
  test scheme (`ProcessRank.isLawfulBelow_attSide_one_iff`).
* **The passage to the mirrored scheme**: the ladder and the grade-two scheme are source prefixes
  of the grade-four scheme at the grades one and two (`ProcessRank.k1Grade4_cappedLift_one`,
  `ProcessRank.k1Grade4_cappedLift_two`), and lifts into the ground set from a face containing no
  mixed face pass to the mirror (`ProcessRank.k1Mirror4_cappedLift_univ_of`); hence the side lifts
  at the grade one on the mirrored scheme (`ProcessRank.k1Mirror4_cappedLift_side_one`).
* **The crossing lift from the side lifts** (`ProcessRank.k1Mirror4_cappedLift_crossing`).

**Conditional**: a source inside a side has grade one or two.  At the grade two the side lifts on
the grade-two scheme are the hypotheses `ProcessRank.K1GradeTwoSideLift`, stated and not proved;
they remain open.  From them the crossing lifts follow
(`ProcessRank.k1Mirror4_crossingLifts_of_gradeTwoSideLifts`), and with them the legality of the
mirrored scheme (`ProcessRank.k1Mirror4_isLegal_of_gradeTwoSideLifts`), not outright.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### The sides at the grade one -/

/-- The cells of the side `b` of grade one are the cells of the attachment below
`(sideFace b, 1)`. -/
theorem image_attSide_one (b : Bool) :
    attSide.{u} b '' testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1) =
      k2AttachmentBase.{u}.S.toCellScheme.below (sideFace b, 1) := by
  ext d
  constructor
  · rintro ⟨i, hi, rfl⟩
    change (attScope (attSide b i), attGrade (attSide b i)) ≤ (sideFace b, 1)
    have hi1 : testGrade i ≤ 1 := hi.2
    simp only [Prod.mk_le_mk]
    exact (by decide : ∀ b : Bool, ∀ i : Fin 4, testGrade i ≤ 1 →
      attScope (attSide.{u} b i) ⊆ sideFace b ∧ attGrade (attSide.{u} b i) ≤ 1) b i hi1
  · intro hd
    change (attScope d, attGrade d) ≤ (sideFace b, 1) at hd
    simp only [Prod.mk_le_mk] at hd
    have key : ∀ b : Bool, ∀ d : Fin 8, attScope d ⊆ sideFace b ∧ attGrade d ≤ 1 →
        ∃ i : Fin 4, testGrade i ≤ 1 ∧ (i : ℕ) + (bif b then 4 else 0) = d := by decide
    obtain ⟨i, hi1, hi⟩ := key b d hd
    exact ⟨i, ⟨subset_univ _, hi1⟩, Fin.ext ((attSide_val b i).trans hi)⟩

/-- **Lawfulness on a side of the attachment at the grade one is lawfulness on the test scheme at
the grade one.** -/
theorem isLawfulBelow_attSide_one_iff (b : Bool)
    (W : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun i ↦ W (attSide b i.1)) ↔
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 1) (fun d ↦ W d) := by
  have h := CellScheme.Rows.isLawfulBelow_comap_iff (R := k2AttachmentBase.{u}.S.rows)
    (isLowerEmbedding_attSide b) (image_attSide_one b) (r := fun d ↦ W d)
  rw [comap_rows_attSide] at h
  exact h

/-- A side face is not above the full face at the grade one. -/
theorem not_univ_one_le_sideFace (b : Bool) :
    ¬ ((univ : Finset (Fin 4)), 1) ≤ (sideFace b, 1) := by
  cases b <;> exact fun h ↦ absurd h.1 (by decide)

/-! ### The ladder lifts from a side at the grade one -/

/-- **The grade-one ladder lifts from a side to the full face at the grade one.**  Let `v` be a
lawful section of the ladder below `(univ, 1)` and `w` a lawful section below `(sideFace s, 1)`
agreeing with `v` capped at a cap `c` self-visible at the grade one.  At grade one `v` is `⊥` or
reads a positive table `F` at the base indices of a restricted member `b`
(`Scheme.exists_render_of_isLawful`).  If `v` is `⊥` there, or `F` stays below `c` up to the
height, `v` itself is the lift.  Otherwise, at the first rank `ℓ` where `F` reaches `c` (or at
`ℓ = 0` for the cap `⊥`), the restricted rank glue on the side `s`
(`ProcessRank.k1Ladder_restrictedRankGlue`) gives a restricted member and a positive table whose
extension reads `w` exactly on the side, keeps the ranks of `b` below `ℓ` and `F` below `ℓ`, and
reaches `c` at `ℓ`; its rendering agrees with that of `F` for `b`, hence with `v`, capped at `c` on
every rung (`Scheme.min_render_eq_of_prefix`), also where distinct ranks have equal table
values. -/
theorem k1Ladder_cappedLift_side (s : Bool) :
    k1Ladder.{u}.rows.CappedLift (X := (sideFace s, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  classical
  have hX := not_univ_one_le_sideFace s
  have hXU : (sideFace s, 1) ≤ ((univ : Finset (Fin 4)), 1) := ⟨subset_univ _, le_rfl⟩
  refine CellScheme.Rows.cappedLift_of_forall_full hXU fun c hc w v hw hv hwv ↦ ?_
  have hc1 : IsSelfVisible 1 c := hc
  set G := k2AttachmentBase.{u}.S.appendFullCellsScheme 1
    (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8) with hG
  have hgpos (t : Fin k1Ladder.{u}.card) : 0 < G.grade t := by
    induction t using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact k2AttachmentBase.wf.isWellFormed.grade_pos d
    | right j => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  -- the cells below the side: the attachment cells of the side, of grade one
  have hXold (e : Fin k1Ladder.{u}.card)
      (he : e ∈ k1Ladder.{u}.toCellScheme.below (sideFace s, 1)) :
      ∃ i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1),
        e = Fin.castAdd _ (attSide s i.1) := by
    rw [← Scheme.image_castAdd_below (r := Scheme.baseRow 8 k1Prof)
      (h := k2AttachmentBase.noFull) hX] at he
    obtain ⟨d, hd, rfl⟩ := he
    rw [← image_attSide_one s] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    exact ⟨⟨i, hi⟩, rfl⟩
  have hside_mem (i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1)) :
      (Fin.castAdd _ (attSide s i.1) : Fin k1Ladder.{u}.card) ∈
        k1Ladder.{u}.toCellScheme.below (sideFace s, 1) := by
    rw [← Scheme.image_castAdd_below (r := Scheme.baseRow 8 k1Prof)
      (h := k2AttachmentBase.noFull) hX]
    exact ⟨attSide s i.1, (image_attSide_one s) ▸ ⟨i.1, i.2, rfl⟩, rfl⟩
  have hside_grade (i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1)) :
      G.grade (Fin.castAdd _ (attSide s i.1)) = 1 := by
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact attSide_grade_of_mem_below rfl i
  -- the section `v`, made `⊥` above grade one, is lawful on the ladder
  set v0 : Fin k1Ladder.{u}.card → Label.{u} := fun t ↦ if G.grade t = 1 then v t else ⊥ with hv0
  have hv0l : k1Ladder.{u}.rows.IsLawful v0 := by
    have h := Scheme.isLawful_splice_bot (S := k1Ladder.{u}) (k := 1) hv
    convert h using 1
    funext t
    simp only [hv0, CellScheme.splice]
    by_cases ht : G.grade t = 1
    · rw [ite_eq_left ht, ite_eq_left ht.le]
    · rw [ite_eq_right ht, ite_eq_right fun h ↦ ht (Nat.le_antisymm h (hgpos t))]
  -- the prescription on the side, as a labelling of the test scheme
  set r : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1) → Label.{u} :=
    fun i ↦ w (Fin.castAdd _ (attSide s i.1)) with hr
  have hrl : testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) r :=
    (isLawfulBelow_attSide_one_iff s fun d ↦ w (Fin.castAdd _ d)).mpr
      ((Scheme.isLawfulBelow_ladderBase_iff hX).mp hw)
  have hXt : ((univ : Finset (Fin 2)), 1) ∈ testScheme.{u}.toCellScheme.gradedFaces :=
    ⟨(by decide : (univ : Finset (Fin 2)) ∈ Geometry.intervalPlan univ), by decide, by decide⟩
  -- the lift from a glued member and table
  have hfinish (m : K1Member.{u}) (F' : ℕ → Label.{u}) (hF' : IsPositiveTable 8 F')
      (hread : ∀ i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1),
        k1LadderExt m F' (Fin.castAdd _ (attSide s i.1)) = r i)
      (hcap : ∀ e ∈ k1Ladder.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 1),
        min (k1LadderExt m F' e) c = min (v e) c) :
      ∃ q : Fin k1Ladder.{u}.card → Label.{u},
        k1Ladder.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1) (fun e ↦ q e) ∧
        (∀ e ∈ k1Ladder.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 1),
          min (q e) c = min (v e) c) ∧
        ∀ e ∈ k1Ladder.{u}.toCellScheme.below (sideFace s, 1), q e = w e := by
    refine ⟨k1LadderExt m F', (isLawful_k1LadderExt m hF').isLawfulBelow _, hcap, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    exact hread i
  by_cases hcb : c = ⊥
  · -- the cap `⊥`: the glue at the cut `0`
    obtain ⟨m, F', hF', -, -, -, -, -, hread⟩ := k1Ladder_restrictedRankGlue s _ hXt rfl
      k1LabelMember.{u}.ranks k1LabelTable c 0 r k1LabelMember.2 isPositiveTable_k1LabelTable hc1
      (by omega) (fun i _ ↦ by rw [hcb]; exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _),
        fun h ↦ absurd h (not_lt_bot)⟩) hrl fun _ ↦ by rw [hcb, min_bot_right, min_bot_right]
    exact hfinish m F' hF' hread fun _ _ ↦ by rw [hcb, min_bot_right, min_bot_right]
  rcases Scheme.exists_render_of_isLawful (hS := k2AttachmentBase.noFull) k2AttachmentBase.wf
    (by decide) k1Prof_le hv0l with hzero | ⟨b, F, hF, hF0, hFv, hFp, hFv0⟩
  · -- `v` is `⊥` at grade one: it is the lift
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    have h0 : v (Fin.castAdd _ (attSide s i.1)) = ⊥ := by
      have := hzero _ (hside_grade i)
      simpa only [hv0, ite_eq_left (hside_grade i)] using this
    have h := hwv _ (hside_mem i)
    rw [h0, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h.symm with h' | h'
    · rw [h0, h']
    · exact absurd h' hcb
  have hvF (t : Fin k1Ladder.{u}.card) (ht : G.grade t = 1) :
      v t = F (Scheme.baseIndex 8 k1Prof b t) := by
    have := hFv0 t ht
    simpa only [hv0, ite_eq_left ht] using this
  have hFpos : IsPositiveTable 8 F := ⟨hF, hF0, hFv, hFp⟩
  by_cases hreach : ∃ i, i ≤ 8 ∧ c ≤ F i
  swap
  · -- `F` stays below the cap: `v` is the lift
    push Not at hreach
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    have hlt : v (Fin.castAdd _ (attSide s i.1)) < c := by
      rw [hvF _ (hside_grade i)]; exact hreach _ (Scheme.baseIndex_le k1Prof_le b _)
    have h := hwv _ (hside_mem i)
    rw [min_eq_left hlt.le] at h
    rcases le_total (w (Fin.castAdd _ (attSide s i.1))) c with hle | hle
    · rw [min_eq_left hle] at h; exact h
    · rw [min_eq_right hle] at h; exact absurd h hlt.ne
  -- the first rank where `F` reaches the cap
  set k := Nat.find hreach with hk
  obtain ⟨hkH, hck⟩ := Nat.find_spec hreach
  have hℓF : ∀ i ≤ 8, i < k ↔ F i < c := fun i hi ↦ by
    constructor
    · intro hik
      have := Nat.find_min hreach hik
      push Not at this
      exact this hi
    · intro hFi
      by_contra hki
      exact absurd (hck.trans (hF (not_lt.mp hki))) (not_le.mpr hFi)
  have hrF : ∀ i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 1),
      min (F (b.ranks (sideField s i.1))) c = min (r i) c := fun i ↦ by
    have h := hwv _ (hside_mem i)
    rw [hvF _ (hside_grade i), Scheme.baseIndex_castAdd] at h
    change min (F (k1Prof b (attField (sideField s i.1)))) c = _ at h
    rw [k1Prof_attField] at h
    exact h
  obtain ⟨m, F', hF', hlow, htab, hcap, -, -, hread⟩ := k1Ladder_restrictedRankGlue s _ hXt rfl
    b.ranks F c k r b.2 hFpos hc1 (by omega) hℓF hrl hrF
  have hF'k : c ≤ F' k := by
    have h := hcap k hkH
    rw [min_eq_right hck] at h
    exact min_eq_right_iff.mp h
  have hab : ∀ d, min (k1Prof m d) k = min (k1Prof b d) k := fun d ↦ (hlow (fieldOf d)).symm
  refine hfinish m F' hF' hread fun e he ↦ ?_
  have he1 : G.grade e = 1 :=
    Scheme.grade_eq_one_of_mem_below (hS := k2AttachmentBase.noFull) k2AttachmentBase.wf he
  have hrender := Scheme.min_render_eq_of_prefix (S := k2AttachmentBase.{u}.S) (H := 8)
    (prof := k1Prof) hkH hab hF'.1 hF htab hF'k hck e
  rw [hvF e he1]
  change min (Scheme.render _ 8 k1Prof m F' e) c = _
  rw [hrender, Scheme.render, ite_eq_left he1]

/-! ### From the grade-four scheme to the mirrored scheme -/

/-- The grade-two scheme in the grade-four scheme: a lower embedding of its cells. -/
theorem isLowerEmbedding_k1Grade2_k1Grade4 :
    k1Grade2.{u}.toCellScheme.IsLowerEmbedding k1Grade4.{u}.toCellScheme
      (Fin.castAdd k1Cat4.{u}.card ∘ Fin.castAdd k1Cat3.{u}.card) :=
  (Scheme.isLowerEmbedding_castAdd (S := k1Grade3.{u}) 4 _
    (fun i ↦ k1Phi4 (k1Cat4.equivFin.symm i).1) k1Grade3_not_le_four).comp
    (Scheme.isLowerEmbedding_castAdd (S := k1Grade2.{u}) 3 _
      (fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) k1Grade2_not_le_three)

/-- The rows of the grade-four scheme pull back to those of the grade-two scheme. -/
theorem comap_rows_k1Grade2_k1Grade4 :
    k1Grade4.{u}.rows.comap isLowerEmbedding_k1Grade2_k1Grade4 = k1Grade2.{u}.rows := by
  have h := CellScheme.Rows.comap_comap k1Grade4.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k1Grade3.{u}) 4 _
      (fun i ↦ k1Phi4 (k1Cat4.equivFin.symm i).1) k1Grade3_not_le_four)
    (Scheme.isLowerEmbedding_castAdd (S := k1Grade2.{u}) 3 _
      (fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) k1Grade2_not_le_three)
  rw [Scheme.comap_rows_castAdd (S := k1Grade3.{u}) (k := 4) (M := k1Cat4.{u}.card)
    (r := fun i ↦ k1Phi4 (k1Cat4.equivFin.symm i).1) (h := k1Grade3_not_le_four),
    Scheme.comap_rows_castAdd (S := k1Grade2.{u}) (k := 3) (M := k1Cat3.{u}.card)
    (r := fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) (h := k1Grade2_not_le_three)] at h
  exact h.symm

/-- The ladder in the grade-four scheme: a lower embedding of its cells. -/
theorem isLowerEmbedding_k1Ladder_k1Grade4 :
    k1Ladder.{u}.toCellScheme.IsLowerEmbedding k1Grade4.{u}.toCellScheme
      ((Fin.castAdd k1Cat4.{u}.card ∘ Fin.castAdd k1Cat3.{u}.card) ∘
        Fin.castAdd k1Cat2.{u}.card) :=
  isLowerEmbedding_k1Grade2_k1Grade4.comp
    (Scheme.isLowerEmbedding_castAdd (S := k1Ladder.{u}) 2 _
      (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) k1Ladder_not_le)

/-- The rows of the grade-four scheme pull back to those of the ladder. -/
theorem comap_rows_k1Ladder_k1Grade4 :
    k1Grade4.{u}.rows.comap isLowerEmbedding_k1Ladder_k1Grade4 = k1Ladder.{u}.rows := by
  have h := CellScheme.Rows.comap_comap k1Grade4.{u}.rows isLowerEmbedding_k1Grade2_k1Grade4
    (Scheme.isLowerEmbedding_castAdd (S := k1Ladder.{u}) 2 _
      (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) k1Ladder_not_le)
  rw [comap_rows_k1Grade2_k1Grade4, Scheme.comap_rows_castAdd (S := k1Ladder.{u}) (k := 2)
    (M := k1Cat2.{u}.card) (r := fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1)
    (h := k1Ladder_not_le)] at h
  exact h.symm

/-- The grade-two scheme is a source prefix of the grade-four scheme at every pair of grade two:
every cell of grade at most two is a cell of the grade-two scheme. -/
theorem isSourcePrefix_k1Grade2_k1Grade4 (C : Finset (Fin 4)) :
    k1Grade2.{u}.toCellScheme.IsSourcePrefix k1Grade4.{u}.toCellScheme
      (Fin.castAdd k1Cat4.{u}.card ∘ Fin.castAdd k1Cat3.{u}.card) (C, 2) := by
  refine CellScheme.IsSourcePrefix.of_grade_le isLowerEmbedding_k1Grade2_k1Grade4
    (fun t ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t)) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k1Grade4.{u}.toCellScheme.grade (Fin.natAdd _ i) = 4 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    omega
  | left z =>
    have hz : k1Grade4.{u}.toCellScheme.grade (Fin.castAdd _ z) =
        k1Grade3.{u}.toCellScheme.grade z := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ z
    rw [hz] at hd
    induction z using Fin.addCases with
    | right i =>
      have hg : k1Grade3.{u}.toCellScheme.grade (Fin.natAdd _ i) = 3 :=
        Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
      omega
    | left w => exact ⟨w, rfl⟩

/-- The ladder is a source prefix of the grade-four scheme at every pair of grade one: every cell
of grade one is a ladder cell. -/
theorem isSourcePrefix_k1Ladder_k1Grade4 (C : Finset (Fin 4)) :
    k1Ladder.{u}.toCellScheme.IsSourcePrefix k1Grade4.{u}.toCellScheme
      ((Fin.castAdd k1Cat4.{u}.card ∘ Fin.castAdd k1Cat3.{u}.card) ∘
        Fin.castAdd k1Cat2.{u}.card) (C, 1) := by
  refine CellScheme.IsSourcePrefix.of_grade_le isLowerEmbedding_k1Ladder_k1Grade4
    (fun t ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t))) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k1Grade4.{u}.toCellScheme.grade (Fin.natAdd _ i) = 4 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    omega
  | left z =>
    have hz : k1Grade4.{u}.toCellScheme.grade (Fin.castAdd _ z) =
        k1Grade3.{u}.toCellScheme.grade z := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ z
    rw [hz] at hd
    induction z using Fin.addCases with
    | right i =>
      have hg : k1Grade3.{u}.toCellScheme.grade (Fin.natAdd _ i) = 3 :=
        Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
      omega
    | left w =>
      have hw : k1Grade3.{u}.toCellScheme.grade (Fin.castAdd _ w) =
          k1Grade2.{u}.toCellScheme.grade w := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ w
      rw [hw] at hd
      induction w using Fin.addCases with
      | right i =>
        have hg : k1Grade2.{u}.toCellScheme.grade (Fin.natAdd _ i) = 2 :=
          Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
        omega
      | left t => exact ⟨t, rfl⟩

/-- **The grade-four scheme lifts from `(F, 1)` to `(univ, 1)`** when the ladder does. -/
theorem k1Grade4_cappedLift_one {F : Finset (Fin 4)}
    (hlad : k1Ladder.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩) :
    k1Grade4.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k1Ladder_k1Grade4.{u} univ
  refine (hpre.cappedLift_iff (R := k1Grade4.{u}.rows) _ le_rfl).mp ?_
  rw [show k1Grade4.{u}.rows.comap hpre.isLowerEmbedding = k1Ladder.{u}.rows from
    comap_rows_k1Ladder_k1Grade4]
  exact hlad

/-- **The grade-four scheme lifts from `(F, 2)` to `(univ, 2)`** when the grade-two scheme
does. -/
theorem k1Grade4_cappedLift_two {F : Finset (Fin 4)}
    (h2 : k1Grade2.{u}.rows.CappedLift (X := (F, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩) :
    k1Grade4.{u}.rows.CappedLift (X := (F, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k1Grade2_k1Grade4.{u} univ
  refine (hpre.cappedLift_iff (R := k1Grade4.{u}.rows) _ le_rfl).mp ?_
  rw [show k1Grade4.{u}.rows.comap hpre.isLowerEmbedding = k1Grade2.{u}.rows from
    comap_rows_k1Grade2_k1Grade4]
  exact h2

/-- **Lifts into the full face pass to the mirrored scheme** from a face containing no mixed face
(`Scheme.cappedLift_mirror_of`). -/
theorem k1Mirror4_cappedLift_univ_of {F : Finset (Fin 4)} {k : ℕ} (hF : ∀ U ∈ k2MF, ¬ U ⊆ F)
    (hT : k1Grade4.{u}.rows.CappedLift (X := (F, k)) (Y := ((univ : Finset (Fin 4)), k))
      ⟨subset_univ _, le_rfl⟩) :
    k1Mirror4.{u}.rows.CappedLift (X := (F, k)) (Y := ((univ : Finset (Fin 4)), k))
      ⟨subset_univ _, le_rfl⟩ :=
  Scheme.cappedLift_mirror_of (hmix := k1Grade4_hmix) (fun U hU ↦ (mixedFacesOf_spec U hU).2) _
    rfl hF hT

/-- No mixed face lies inside a side. -/
theorem not_subset_sideFace_of_mem_k2MF (s : Bool) : ∀ U ∈ k2MF, ¬ U ⊆ sideFace s := by
  cases s
  · exact fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1
  · exact fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2

/-- **The side lift at the grade one on the mirrored scheme**, from the ladder lift
(`ProcessRank.k1Ladder_cappedLift_side`). -/
theorem k1Mirror4_cappedLift_side_one (s : Bool) :
    k1Mirror4.{u}.rows.CappedLift (X := (sideFace s, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ :=
  k1Mirror4_cappedLift_univ_of (not_subset_sideFace_of_mem_k2MF s)
    (k1Grade4_cappedLift_one (k1Ladder_cappedLift_side s))

/-! ### The crossing lifts from the side lifts -/

/-- **A crossing lift from the side lifts**: for `X ≤ Y` with `X` inside `{0, 1}` or `{2, 3}` and
`Y` inside neither, the lift goes through the side face into `(univ, X.2)` (the side lifts at the
grade of `X`); into a mixed face it is extracted by `CellScheme.Rows.cappedLift_of_extend` from the
mirror lift of the mixed face into the full face; the grade is then raised within the face. -/
theorem k1Mirror4_cappedLift_crossing {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k1Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k1Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y)
    (hside : X.1 ⊆ leftFace ∨ X.1 ⊆ rightFace) (hYl : ¬ Y.1 ⊆ leftFace) (hYr : ¬ Y.1 ⊆ rightFace)
    (hL : k1Mirror4.{u}.rows.CappedLift (X := (leftFace, X.2))
      (Y := ((univ : Finset (Fin 4)), X.2)) ⟨subset_univ _, le_rfl⟩)
    (hR : k1Mirror4.{u}.rows.CappedLift (X := (rightFace, X.2))
      (Y := ((univ : Finset (Fin 4)), X.2)) ⟨subset_univ _, le_rfl⟩) :
    k1Mirror4.{u}.rows.CappedLift h := by
  have hcard4 : X.2 ≤ #(univ : Finset (Fin 4)) := hX.2.2.trans (card_le_univ _)
  have hXU : k1Mirror4.{u}.rows.CappedLift (X := X) (Y := ((univ : Finset (Fin 4)), X.2))
      ⟨subset_univ _, le_rfl⟩ := by
    rcases hside with hl | hr
    · have h1 := k1Mirror4_cappedLift_of_subset_leftFace (Y := (leftFace, X.2)) hX
        ⟨(by decide : leftFace ∈ Geometry.intervalPlan univ), hX.2.1,
          hX.2.2.trans (card_le_card hl)⟩ ⟨hl, le_rfl⟩ subset_rfl
      exact h1.trans hL
    · have h1 := k1Mirror4_cappedLift_of_subset_rightFace (Y := (rightFace, X.2)) hX
        ⟨(by decide : rightFace ∈ Geometry.intervalPlan univ), hX.2.1,
          hX.2.2.trans (card_le_card hr)⟩ ⟨hr, le_rfl⟩ subset_rfl
      exact h1.trans hR
  have hY1 : Y.1 ∈ Geometry.intervalPlan univ := hY.1
  have hsame : k1Mirror4.{u}.rows.CappedLift (X := X) (Y := (Y.1, X.2)) ⟨h.1, le_rfl⟩ := by
    rcases intervalPlan_cases hY1 with hl | hr | hu | hm
    · exact absurd hl hYl
    · exact absurd hr hYr
    · exact k1Mirror4_cappedLift_congr (X := X) (Y := ((univ : Finset (Fin 4)), X.2))
        (X' := X) (Y' := (Y.1, X.2)) rfl (Prod.ext hu.symm rfl) hXU
    · exact CellScheme.Rows.cappedLift_of_extend (X := X) (Y := (Y.1, X.2))
        (Z := ((univ : Finset (Fin 4)), X.2)) ⟨h.1, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ rfl hXU
        (k1Mirror4_cappedLift_of_mixed (X := (Y.1, X.2)) (Y := ((univ : Finset (Fin 4)), X.2))
          ⟨hY.1, hX.2.1, hX.2.2.trans (card_le_card h.1)⟩
          ⟨(by decide : (univ : Finset (Fin 4)) ∈ Geometry.intervalPlan univ), hX.2.1, hcard4⟩
          ⟨subset_univ _, le_rfl⟩ hm)
  exact hsame.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (Y.1, X.2)) (Y := Y)
    ⟨subset_rfl, h.2⟩ rfl)

/-- **The side lift at the grade two** (a hypothesis, open), for the side `s` (`{0, 1}` for
`false`, `{2, 3}` for `true`): the grade-two scheme lifts capped from `(sideFace s, 2)` into
`(univ, 2)`.  It is not proved here. -/
def K1GradeTwoSideLift (s : Bool) : Prop :=
  k1Grade2.{u}.rows.CappedLift (X := (sideFace s, 2)) (Y := ((univ : Finset (Fin 4)), 2))
    ⟨subset_univ _, le_rfl⟩

/-- **The crossing lifts, conditional on the side lifts at the grade two**: a source inside
`{0, 1}` or `{2, 3}` has grade one or two; at the grade one the side lifts are proved
(`ProcessRank.k1Mirror4_cappedLift_side_one`), at the grade two they are the hypotheses
`ProcessRank.K1GradeTwoSideLift`, carried to the grade-four scheme by
`ProcessRank.k1Grade4_cappedLift_two` and to the mirrored scheme by
`ProcessRank.k1Mirror4_cappedLift_univ_of`. -/
theorem k1Mirror4_crossingLifts_of_gradeTwoSideLifts
    (h2 : ∀ s, K1GradeTwoSideLift.{u} s) : K1CrossingLifts.{u} := by
  intro X Y hX hY h hside hYl hYr
  have hX2 : X.2 ≤ 2 := by
    rcases hside with hl | hr
    · exact hX.2.2.trans ((card_le_card hl).trans (by decide))
    · exact hX.2.2.trans ((card_le_card hr).trans (by decide))
  obtain ⟨X1, X2⟩ := X
  change X2 ≤ 2 at hX2
  have hX0 : 0 < X2 := hX.2.1
  rcases (show X2 = 1 ∨ X2 = 2 by omega) with rfl | rfl
  · exact k1Mirror4_cappedLift_crossing hX hY h hside hYl hYr
      (k1Mirror4_cappedLift_side_one false) (k1Mirror4_cappedLift_side_one true)
  · exact k1Mirror4_cappedLift_crossing hX hY h hside hYl hYr
      (k1Mirror4_cappedLift_univ_of (not_subset_sideFace_of_mem_k2MF false)
        (k1Grade4_cappedLift_two (h2 false)))
      (k1Mirror4_cappedLift_univ_of (not_subset_sideFace_of_mem_k2MF true)
        (k1Grade4_cappedLift_two (h2 true)))

/-- **Legality of the mirrored grade-four scheme, conditional on the side lifts at the grade
two** (`ProcessRank.K1GradeTwoSideLift` for both sides), which remain open. -/
theorem k1Mirror4_isLegal_of_gradeTwoSideLifts (h2 : ∀ s, K1GradeTwoSideLift.{u} s) :
    k1Mirror4.{u}.IsLegal :=
  k1Mirror4_isLegal_of_crossing (k1Mirror4_crossingLifts_of_gradeTwoSideLifts h2)

end VaughtConjecture.ProcessRank
