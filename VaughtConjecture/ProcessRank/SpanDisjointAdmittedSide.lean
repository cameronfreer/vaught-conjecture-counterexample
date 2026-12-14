/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointSideLifts
import VaughtConjecture.ProcessRank.SpanRankGlueProof

/-!
# The side lifts over the disjoint attachment at the grade one, for the admitted members

Process rank `ω₁`, toward the span of mutual forcing: the grade-one lift from a side of the
disjoint attachment into the ground set, on the ladder base over the admitted members
(`ProcessRank.DisjointAtt.AdmMember`, the threshold one).

* **The copies on the sides** (`ProcessRank.DisjointAtt.sideCopy`): the copy of a cell of the
  scheme on a side is a lower embedding pulling back the rows of the attachment to those of the
  scheme, and the cells of the attachment below `(side b, j)` are the copies of the cells of the
  scheme below `(univ, j)` (`ProcessRank.DisjointAtt.image_sideCopy_below`).  So lawfulness on a
  side is lawfulness on the scheme (`ProcessRank.DisjointAtt.isLawfulBelow_side_iff`).
* **The admitted members are the restricted members**: the ranks of an admitted member, read on
  the fields, form a member of the restricted catalogue of the scheme at the threshold one
  (`ProcessRank.DisjointAtt.isSpanRankMember_admMember`), the tables of each side being the
  tables of the attachment pulled back to that side; conversely every member of the restricted
  catalogue is the rank vector of an admitted member
  (`ProcessRank.DisjointAtt.AdmMember.ofSpanRankMember`), its tables on the attachment glued from
  those of the two sides (`ProcessRank.DisjointAtt.isLawful_append`).
* **The grade-one side lift** (`ProcessRank.DisjointAtt.adm_cappedLift_side_one`): the ladder
  base over the admitted members lifts capped from `(side b, 1)` into `(univ, 1)`, through the
  restricted rank glue on the scheme (`ProcessRank.restrictedRankGlue`), as for the four-point
  test with `K = 1` (`ProcessRank.k1Ladder_cappedLift_side`).  The height `2 · |S| + 1` of the
  ladder meets the bound `2 · |S|` of the glue.  The glue is stated for top cells of grade at most
  the threshold, here one; this bound is the explicit premise `hT`.
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n}

/-! ### The copies on the sides -/

variable (S) in
/-- The copy on the side `b` of a cell of the scheme. -/
def sideCopy (b : Bool) (d : Fin S.card) : Fin (disjointScheme S).card :=
  dField S (sideField b d)

theorem exists_sideCopy (z : Fin (disjointScheme S).card) : ∃ b e, z = sideCopy S b e := by
  induction z using Fin.addCases with
  | left e => exact ⟨false, e, rfl⟩
  | right e => exact ⟨true, e, rfl⟩

theorem isLowerEmbedding_side (hwf : S.IsWellFormed) (b : Bool) :
    S.toCellScheme.IsLowerEmbedding (disjointScheme S).toCellScheme (sideCopy S b) := by
  cases b
  · exact isLowerEmbedding_left hwf
  · exact isLowerEmbedding_right hwf

theorem comap_rows_side (hwf : S.IsWellFormed) (b : Bool) :
    (disjointScheme S).rows.comap (isLowerEmbedding_side hwf b) = S.rows := by
  cases b
  · exact comap_rows_left hwf
  · exact comap_rows_right hwf

theorem grade_sideCopy (hwf : S.IsWellFormed) (b : Bool) (d : Fin S.card) :
    (disjointScheme S).toCellScheme.grade (sideCopy S b d) = S.toCellScheme.grade d :=
  (isLowerEmbedding_side hwf b).grade_eq d

theorem scope_sideCopy_subset (b : Bool) (d : Fin S.card) :
    (disjointScheme S).toCellScheme.scope (sideCopy S b d) ⊆ side n b := by
  cases b
  · rw [show (disjointScheme S).toCellScheme.scope (sideCopy S false d) =
      (S.toCellScheme.scope d).map (Fin.castAddEmb n) from
        congrArg Prod.fst (gradedIndex_castAdd S d)]
    exact map_subset_map.mpr (subset_univ _)
  · rw [show (disjointScheme S).toCellScheme.scope (sideCopy S true d) =
      (S.toCellScheme.scope d).map (Fin.natAddEmb n) from
        congrArg Prod.fst (gradedIndex_natAdd S d)]
    exact map_subset_map.mpr (subset_univ _)

/-- **The cells of the attachment below `(side b, j)` are the copies on the side `b` of the cells
of the scheme below `(univ, j)`**: a cell on the other side has a scope meeting the side in no
point. -/
theorem image_sideCopy_below (hwf : S.IsWellFormed) (b : Bool) (j : ℕ) :
    sideCopy S b '' S.toCellScheme.below ((univ : Finset (Fin n)), j) =
      (disjointScheme S).toCellScheme.below (side n b, j) := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨scope_sideCopy_subset b d, (grade_sideCopy hwf b d).trans_le hd.2⟩
  · intro hz
    obtain ⟨b', e, rfl⟩ := exists_sideCopy z
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact ⟨e, ⟨subset_univ _, (grade_sideCopy hwf b' e).symm.trans_le hz.2⟩, rfl⟩
    · exfalso
      have h := subset_inter (scope_sideCopy_subset (!b) e) hz.1
      rw [inter_comm, side_inter_side_not] at h
      obtain ⟨x, hx⟩ := scope_nonempty (isWellFormed hwf) (sideCopy S (!b) e)
      exact notMem_empty x (h hx)

/-- **Lawfulness on a side of the attachment is lawfulness on the scheme.** -/
theorem isLawfulBelow_side_iff (hwf : S.IsWellFormed) (b : Bool) (j : ℕ)
    (W : Fin (disjointScheme S).card → Label.{u}) :
    S.rows.IsLawfulBelow ((univ : Finset (Fin n)), j) (fun i ↦ W (sideCopy S b i.1)) ↔
      (disjointScheme S).rows.IsLawfulBelow (side n b, j) (fun z ↦ W z) := by
  have h := CellScheme.Rows.isLawfulBelow_comap_iff (R := (disjointScheme S).rows)
    (isLowerEmbedding_side hwf b) (image_sideCopy_below hwf b j) (r := fun z ↦ W z)
  rw [comap_rows_side hwf] at h
  exact h

/-- A lawful labelling of the attachment is lawful on each side. -/
theorem isLawful_sideCopy (hwf : S.IsWellFormed) (b : Bool)
    {L : Fin (disjointScheme S).card → Label.{u}} (hL : (disjointScheme S).rows.IsLawful L) :
    S.rows.IsLawful fun d ↦ L (sideCopy S b d) :=
  ((isLawfulBelow_side_iff hwf b n L).mpr (hL.isLawfulBelow _)).isLawful fun d ↦
    ⟨subset_univ _, (hwf.isWellFormed.grade_le_card d).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-! ### The admitted members are the restricted members -/

/-- **The ranks of an admitted member, read on the fields, are a member of the restricted
catalogue** at the threshold one: they are bounded and dense, the tables on each side are the
tables of the attachment pulled back to the side, and they are admitted. -/
theorem isSpanRankMember_admMember (hwf : S.IsWellFormed) {T : Set (Fin S.card)}
    (a : AdmMember S T) :
    IsSpanRankMember S (dH S) T 1 (Scheme.rankProf (disjointScheme S) (dH S) a.1 ∘ dField S) := by
  refine ⟨fun x ↦ Scheme.rankProf_le _ _ _ _, fun i hi x hx ↦ ?_, fun b f hf h0 hv hp ↦ ?_, a.2⟩
  · obtain ⟨e, he⟩ := a.1.2.1 i hi _ hx
    obtain ⟨b, d, rfl⟩ := exists_sideCopy e
    exact ⟨sideField b d, he⟩
  · have h := isLawful_sideCopy hwf b (a.1.2.2 f hf h0 hv hp)
    convert h using 1
    funext d
    rw [grade_sideCopy hwf b d]
    rfl

/-- **A member of the restricted catalogue at the threshold one is an admitted member**: the rank
member of the attachment reading the member on the fields, with tables glued from the tables of the
two sides. -/
noncomputable def AdmMember.ofSpanRankMember (hwf : S.IsWellFormed) {T : Set (Fin S.card)}
    {a : Fin S.card ⊕ Fin S.card → ℕ} (ha : IsSpanRankMember S (dH S) T 1 a) : AdmMember S T :=
  ⟨⟨fun z ↦ ⟨a (finSumFinEquiv.symm z), Nat.lt_succ_of_le (ha.1 _)⟩,
    fun i hi _ hx ↦ by
      obtain ⟨y, hy⟩ := ha.2.1 i hi _ hx
      exact ⟨finSumFinEquiv y, by simpa using hy⟩,
    fun f hf h0 hv hp ↦ by
      refine Eq.mpr (congrArg (disjointScheme S).rows.IsLawful (funext fun z ↦ ?_))
        (isLawful_append hwf (ha.2.2.1 false f hf h0 hv hp) (ha.2.2.1 true f hf h0 hv hp))
      induction z using Fin.addCases with
      | left d =>
        rw [Fin.append_left, (isLowerEmbedding_left hwf).grade_eq d]
        simp [sideField]
      | right d =>
        rw [Fin.append_right, (isLowerEmbedding_right hwf).grade_eq d]
        simp only [finSumFinEquiv_symm_apply_natAdd]
        rfl⟩,
    by
      convert ha.2.2.2 using 1
      funext x
      cases x with
      | inl d => exact congrArg a (finSumFinEquiv_symm_apply_castAdd d)
      | inr d => exact congrArg a (finSumFinEquiv_symm_apply_natAdd d)⟩

/-- The admitted member of a restricted member reads it on the fields. -/
theorem admProf_ofSpanRankMember (hwf : S.IsWellFormed) {T : Set (Fin S.card)}
    {a : Fin S.card ⊕ Fin S.card → ℕ} (ha : IsSpanRankMember S (dH S) T 1 a)
    (x : Fin S.card ⊕ Fin S.card) :
    admProf T (AdmMember.ofSpanRankMember hwf ha) (dField S x) = a x := by
  cases x with
  | inl d => exact congrArg a (finSumFinEquiv_symm_apply_castAdd d)
  | inr d => exact congrArg a (finSumFinEquiv_symm_apply_natAdd d)

/-- The zero member: every rank `0`, admitted since its two copies agree. -/
noncomputable def admZero (T : Set (Fin S.card)) : AdmMember S T :=
  ⟨⟨fun _ ↦ 0, fun i hi d hd ↦ absurd hd (by simp; omega), fun f _ h0 _ _ ↦ by
    simp only [Fin.val_zero, h0, ite_self]
    exact CellScheme.Rows.isLawful_const_bot⟩, fun _ _ _ _ ↦ rfl⟩

instance (T : Set (Fin S.card)) : Nonempty (AdmMember S T) := ⟨admZero T⟩

/-! ### The grade-one side lift for the admitted members -/

/-- **The ladder base over the admitted members lifts from a side at the grade one** into the
ground set.  Let `v` be lawful below `(univ, 1)` and `w` lawful below `(side b, 1)`, agreeing with
`v` capped at a cap `c` self-visible at the grade one.  At the grade one `v` is `⊥` or reads a
positive table `F` at the base indices of an admitted member `a`
(`Scheme.exists_render_of_isLawful`).  If `v` is `⊥` there, or `F` stays below `c` up to the
height, `v` is the lift.  Otherwise, at the first rank `ℓ` where `F` reaches `c` (at `ℓ = 0`, with
the zero member and the table `⊤` above `0`, for the cap `⊥`), the restricted rank glue on the
scheme (`ProcessRank.restrictedRankGlue`) gives a restricted member, hence an admitted member,
and a positive table whose rendering reads `w` on the side, keeps the ranks of `a` and `F` below
`ℓ`, and reaches `c` at `ℓ`; it agrees with the rendering of `F` for `a`, hence with `v`, capped
at `c` (`Scheme.min_render_eq_of_prefix`).  The glue asks the top cells to have grade at most the
threshold one (`hT`). -/
theorem adm_cappedLift_side_one (hS : S.IsLegal) {T : Set (Fin S.card)}
    (hT : ∀ d ∈ T, S.toCellScheme.grade d ≤ 1) (hn : 0 < n) (b : Bool) :
    (Scheme.ladderBase (dH S) (admProf T) (noFullOne hS.isWellFormed)).rows.CappedLift
      (X := (side n b, 1)) (Y := ((univ : Finset (Fin (n + n))), 1)) ⟨subset_univ _, le_rfl⟩ := by
  classical
  have hwf := hS.isWellFormed
  have hwfD := isWellFormed hwf
  have hX : ¬ ((univ : Finset (Fin (n + n))), 1) ≤ (side n b, 1) :=
    fun h ↦ side_ne_univ hn b (univ_subset_iff.mp h.1)
  have hXU : (side n b, 1) ≤ ((univ : Finset (Fin (n + n))), 1) := ⟨subset_univ _, le_rfl⟩
  have hprof : ∀ a d, admProf T a d ≤ dH S := fun a ↦ Scheme.rankProf_le _ _ a.1
  have hH2 : 2 * S.card ≤ dH S := show 2 * S.card ≤ S.card + S.card + 1 by omega
  set L := Scheme.ladderBase (dH S) (admProf T) (noFullOne hwf) with hL
  set G := (disjointScheme S).appendFullCellsScheme 1
    (Scheme.ladderCard (disjointScheme S) (AdmMember S T) (dH S)) with hG
  refine CellScheme.Rows.cappedLift_of_forall_full hXU fun c hc w v hw hv hwv ↦ ?_
  have hc1 : IsSelfVisible 1 c := hc
  have hgpos (t : Fin L.card) : 0 < G.grade t := by
    induction t using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact hwfD.isWellFormed.grade_pos d
    | right j => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  -- the cells below the side: the copies on the side of the cells of grade one
  have hXold (e : Fin L.card) (he : e ∈ L.toCellScheme.below (side n b, 1)) :
      ∃ i : S.toCellScheme.below ((univ : Finset (Fin n)), 1),
        e = Fin.castAdd _ (sideCopy S b i.1) := by
    rw [← Scheme.image_castAdd_below (r := Scheme.baseRow (dH S) (admProf T))
      (h := noFullOne hwf) hX] at he
    obtain ⟨d, hd, rfl⟩ := he
    rw [← image_sideCopy_below hwf b 1] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    exact ⟨⟨i, hi⟩, rfl⟩
  have hside_mem (i : S.toCellScheme.below ((univ : Finset (Fin n)), 1)) :
      (Fin.castAdd _ (sideCopy S b i.1) : Fin L.card) ∈ L.toCellScheme.below (side n b, 1) := by
    rw [← Scheme.image_castAdd_below (r := Scheme.baseRow (dH S) (admProf T))
      (h := noFullOne hwf) hX]
    exact ⟨sideCopy S b i.1, (image_sideCopy_below hwf b 1) ▸ ⟨i.1, i.2, rfl⟩, rfl⟩
  have hgr1 (i : S.toCellScheme.below ((univ : Finset (Fin n)), 1)) :
      (disjointScheme S).toCellScheme.grade (sideCopy S b i.1) = 1 :=
    (grade_sideCopy hwf b i.1).trans (le_antisymm i.2.2 (hwf.isWellFormed.grade_pos i.1))
  have hside_grade (i : S.toCellScheme.below ((univ : Finset (Fin n)), 1)) :
      G.grade (Fin.castAdd _ (sideCopy S b i.1)) = 1 := by
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact hgr1 i
  -- the section `v`, made `⊥` above grade one, is lawful on the ladder
  set v0 : Fin L.card → Label.{u} := fun t ↦ if G.grade t = 1 then v t else ⊥ with hv0
  have hv0l : L.rows.IsLawful v0 := by
    have h := Scheme.isLawful_splice_bot (S := L) (k := 1) hv
    convert h using 1
    funext t
    simp only [hv0, CellScheme.splice]
    by_cases ht : G.grade t = 1
    · rw [ite_eq_left ht, ite_eq_left ht.le]
    · rw [ite_eq_right ht, ite_eq_right fun h ↦ ht (Nat.le_antisymm h (hgpos t))]
  -- the prescription on the side, as a labelling of the scheme
  set r : S.toCellScheme.below ((univ : Finset (Fin n)), 1) → Label.{u} :=
    fun i ↦ w (Fin.castAdd _ (sideCopy S b i.1)) with hr
  have hrl : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) r :=
    (isLawfulBelow_side_iff hwf b 1 fun d ↦ w (Fin.castAdd _ d)).mpr
      ((Scheme.isLawfulBelow_ladderBase_iff hX).mp hw)
  have hXt : ((univ : Finset (Fin n)), 1) ∈ S.toCellScheme.gradedFaces :=
    ⟨hwf.univ_mem_faces, Nat.one_pos, by rw [card_univ, Fintype.card_fin]; exact hn⟩
  -- the lift from a glued member and table
  have hfinish (m : AdmMember S T) (F' : ℕ → Label.{u}) (hF' : IsPositiveTable (dH S) F')
      (hread : ∀ i : S.toCellScheme.below ((univ : Finset (Fin n)), 1),
        F' (admProf T m (sideCopy S b i.1)) = r i)
      (hcap : ∀ e ∈ L.toCellScheme.below ((univ : Finset (Fin (n + n))), 1),
        min (Scheme.render (disjointScheme S) (dH S) (admProf T) m F' e) c = min (v e) c) :
      ∃ q : Fin L.card → Label.{u},
        L.rows.IsLawfulBelow ((univ : Finset (Fin (n + n))), 1) (fun e ↦ q e) ∧
        (∀ e ∈ L.toCellScheme.below ((univ : Finset (Fin (n + n))), 1),
          min (q e) c = min (v e) c) ∧
        ∀ e ∈ L.toCellScheme.below (side n b, 1), q e = w e := by
    refine ⟨Scheme.render (disjointScheme S) (dH S) (admProf T) m F',
      (Scheme.isLawful_render hwfD (Nat.succ_pos _) hprof m hF'.1 hF'.2.1 hF'.2.2.1 hF'.2.2.2
        (m.1.2.2 F' hF'.1 hF'.2.1 hF'.2.2.1 hF'.2.2.2)).isLawfulBelow _, hcap, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    rw [Scheme.render_castAdd, ite_eq_left (hgr1 i)]
    exact hread i
  -- the glue for an admitted member
  have hglue (a : AdmMember S T) (F : ℕ → Label.{u}) (ℓ : ℕ) (hF : IsPositiveTable (dH S) F)
      (hℓ : ℓ ≤ dH S + 1) (hℓF : ∀ i ≤ dH S, i < ℓ ↔ F i < c)
      (hrF : ∀ i : S.toCellScheme.below ((univ : Finset (Fin n)), 1),
        min (F (admProf T a (sideCopy S b i.1))) c = min (r i) c) :
      ∃ (m : AdmMember S T) (F' : ℕ → Label.{u}), IsPositiveTable (dH S) F' ∧
        (∀ e, min (admProf T m e) ℓ = min (admProf T a e) ℓ) ∧ (∀ i < ℓ, F' i = F i) ∧
        (∀ i ≤ dH S, min (F' i) c = min (F i) c) ∧
        ∀ i : S.toCellScheme.below ((univ : Finset (Fin n)), 1),
          F' (admProf T m (sideCopy S b i.1)) = r i := by
    obtain ⟨a', F', ha', hF', hlow, htab, hcap, -, hside⟩ := restrictedRankGlue S hS T 1 (dH S)
      hT hH2 (Nat.succ_pos _) b _ hXt rfl _ F c ℓ r (isSpanRankMember_admMember hwf a) hF hc1
      hℓ hℓF hrl hrF
    refine ⟨AdmMember.ofSpanRankMember hwf ha', F', hF', fun e ↦ ?_, htab, hcap, fun i ↦ ?_⟩
    · obtain ⟨b', d, rfl⟩ := exists_sideCopy e
      rw [sideCopy, admProf_ofSpanRankMember]
      exact (hlow _).symm
    · rw [sideCopy, admProf_ofSpanRankMember]
      exact hside i
  by_cases hcb : c = ⊥
  · -- the cap `⊥`: the glue at the cut `0`, from the zero member and the table `⊤` above `0`
    have hFt : IsPositiveTable (dH S) fun i ↦ if i = 0 then (⊥ : Label.{u}) else ⊤ :=
      ⟨fun i j hij ↦ by
        by_cases hi : i = 0
        · simp only [hi, ite_true]; exact bot_le
        · simp only [hi, show j ≠ 0 by omega, ite_false, le_refl],
        by simp, fun i ↦ by dsimp only; split_ifs <;> simp, fun i hi _ ↦ by
          simp only [show i ≠ 0 by omega, ite_false]; exact top_ne_bot⟩
    obtain ⟨m, F', hF', -, -, -, hread⟩ := hglue (admZero T) _ 0 hFt (Nat.zero_le _)
      (fun i _ ↦ by rw [hcb]; exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _),
        fun h ↦ absurd h not_lt_bot⟩) fun _ ↦ by rw [hcb, min_bot_right, min_bot_right]
    exact hfinish m F' hF' hread fun _ _ ↦ by rw [hcb, min_bot_right, min_bot_right]
  rcases Scheme.exists_render_of_isLawful (hS := noFullOne hwf) hwfD (Nat.succ_pos _) hprof hv0l
    with hzero | ⟨a, F, hF, hF0, hFv, hFp, hFv0⟩
  · -- `v` is `⊥` at grade one: it is the lift
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    have h0 : v (Fin.castAdd _ (sideCopy S b i.1)) = ⊥ := by
      have := hzero _ (hside_grade i)
      simpa only [hv0, ite_eq_left (hside_grade i)] using this
    have h := hwv _ (hside_mem i)
    rw [h0, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h.symm with h' | h'
    · rw [h0, h']
    · exact absurd h' hcb
  have hvF (t : Fin L.card) (ht : G.grade t = 1) :
      v t = F (Scheme.baseIndex (dH S) (admProf T) a t) := by
    have := hFv0 t ht
    simpa only [hv0, ite_eq_left ht] using this
  have hFpos : IsPositiveTable (dH S) F := ⟨hF, hF0, hFv, hFp⟩
  by_cases hreach : ∃ i, i ≤ dH S ∧ c ≤ F i
  swap
  · -- `F` stays below the cap: `v` is the lift
    push Not at hreach
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hXold e he
    have hlt : v (Fin.castAdd _ (sideCopy S b i.1)) < c := by
      rw [hvF _ (hside_grade i)]; exact hreach _ (Scheme.baseIndex_le hprof a _)
    have h := hwv _ (hside_mem i)
    rw [min_eq_left hlt.le] at h
    rcases le_total (w (Fin.castAdd _ (sideCopy S b i.1))) c with hle | hle
    · rw [min_eq_left hle] at h; exact h
    · rw [min_eq_right hle] at h; exact absurd h hlt.ne
  -- the first rank where `F` reaches the cap
  set k := Nat.find hreach with hk
  obtain ⟨hkH, hck⟩ := Nat.find_spec hreach
  have hℓF : ∀ i ≤ dH S, i < k ↔ F i < c := fun i hi ↦ by
    constructor
    · intro hik
      have := Nat.find_min hreach hik
      push Not at this
      exact this hi
    · intro hFi
      by_contra hki
      exact absurd (hck.trans (hF (not_lt.mp hki))) (not_le.mpr hFi)
  have hrF : ∀ i : S.toCellScheme.below ((univ : Finset (Fin n)), 1),
      min (F (admProf T a (sideCopy S b i.1))) c = min (r i) c := fun i ↦ by
    have h := hwv _ (hside_mem i)
    rw [hvF _ (hside_grade i), Scheme.baseIndex_castAdd] at h
    exact h
  obtain ⟨m, F', hF', hlow, htab, hcap, hread⟩ := hglue a F k hFpos (by omega) hℓF hrF
  have hF'k : c ≤ F' k := by
    have h := hcap k hkH
    rw [min_eq_right hck] at h
    exact min_eq_right_iff.mp h
  refine hfinish m F' hF' hread fun e he ↦ ?_
  have he1 : G.grade e = 1 := Scheme.grade_eq_one_of_mem_below (hS := noFullOne hwf) hwfD he
  have hrender := Scheme.min_render_eq_of_prefix (S := disjointScheme S) (H := dH S)
    (prof := admProf T) hkH hlow hF'.1 hF htab hF'k hck e
  rw [hvF e he1, hrender, Scheme.render, ite_eq_left he1]

end VaughtConjecture.ProcessRank.DisjointAtt
