/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanLevelMixedLift
import VaughtConjecture.Extension.CoatomScheme
import VaughtConjecture.MainTheorem.LevelExtendingLabel

/-!
# The disjoint attachment of two stage types with the same scheme

Process rank `ω₁`, toward the span of mutual forcing: for two stage types `p`, `q` on `n` points
with the same scheme `S`, the attachment on `n + n` points carrying `S` on the first `n` points
with the labels of `p`, and `S` on the last `n` points with the labels of `q`.

* **The sides** (`ProcessRank.DisjointAtt.leftSide`, `ProcessRank.DisjointAtt.rightSide`): the
  images of `Fin.castAddEmb n` and `Fin.natAddEmb n`, disjoint and covering `Fin (n + n)`.
* **The plan** (`ProcessRank.DisjointAtt.disjointPlan`): the amalgam over the empty face
  (`Geometry.IsPlan.amalgamate`) of the plan of `S` pushed to the two sides
  (`Geometry.IsPlan.map`); it restricts to them on the two sides.
* **The scheme** (`ProcessRank.DisjointAtt.disjointScheme`): the cells of `S` on the left, then on
  the right, with the scopes moved to the sides, the grades and the rows of `S`.  The two copies
  are lower embeddings along which the rows pull back to those of `S`
  (`ProcessRank.DisjointAtt.isLowerEmbedding_left`, `ProcessRank.DisjointAtt.comap_rows_left`, and
  on the right).  The scheme is well formed, coded and consistent when `S` is
  (`ProcessRank.DisjointAtt.isWellFormed`, `ProcessRank.DisjointAtt.isCoded`,
  `ProcessRank.DisjointAtt.isConsistent`), and two lawful labellings of `S` give a lawful labelling
  (`ProcessRank.DisjointAtt.isLawful_append`).
* **The stage type** (`ProcessRank.DisjointAtt.disjointType`) of two stage types with equal schemes,
  whose faces along the two embeddings are the two stage types
  (`ProcessRank.DisjointAtt.restrictFace_left`, `ProcessRank.DisjointAtt.restrictFace_right`).
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label

variable {n : ℕ}

/-! ### The sides -/

/-- The left side: the first `n` points of `Fin (n + n)`. -/
def leftSide (n : ℕ) : Finset (Fin (n + n)) := univ.map (Fin.castAddEmb n)

/-- The right side: the last `n` points of `Fin (n + n)`. -/
def rightSide (n : ℕ) : Finset (Fin (n + n)) := univ.map (Fin.natAddEmb n)

theorem castAdd_ne_natAdd (a b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd n b := fun h ↦ by
  have h1 := congrArg Fin.val h
  have h2 := a.2
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

theorem leftSide_inter_rightSide : leftSide n ∩ rightSide n = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hl, hr⟩ := mem_inter.mp hx
  obtain ⟨a, -, rfl⟩ := mem_map.mp hl
  obtain ⟨b, -, hb⟩ := mem_map.mp hr
  exact castAdd_ne_natAdd a b hb.symm

theorem leftSide_union_rightSide : leftSide n ∪ rightSide n = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  induction x using Fin.addCases with
  | left a => exact .inl (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  | right b => exact .inr (mem_map.mpr ⟨b, mem_univ _, rfl⟩)

theorem leftSide_ne_univ (hn : 0 < n) : leftSide n ≠ univ := fun h ↦ by
  have hx : Fin.natAdd n (⟨0, hn⟩ : Fin n) ∈ leftSide n := h ▸ mem_univ _
  obtain ⟨a, -, ha⟩ := mem_map.mp hx
  exact castAdd_ne_natAdd a _ ha

theorem rightSide_ne_univ (hn : 0 < n) : rightSide n ≠ univ := fun h ↦ by
  have hx : Fin.castAdd n (⟨0, hn⟩ : Fin n) ∈ rightSide n := h ▸ mem_univ _
  obtain ⟨b, -, hb⟩ := mem_map.mp hx
  exact castAdd_ne_natAdd _ b hb.symm

/-! ### The plan -/

/-- **The amalgam over the empty face**: a plan on `univ` restricting on the two sides to the
plan pushed there. -/
theorem exists_disjointPlan {P : Finset (Finset (Fin n))} (hP : Geometry.IsPlan univ P) :
    ∃ R, Geometry.IsPlan univ R ∧
      Geometry.restrict R (leftSide n) = P.map (mapEmbedding (Fin.castAddEmb n)).toEmbedding ∧
      Geometry.restrict R (rightSide n) = P.map (mapEmbedding (Fin.natAddEmb n)).toEmbedding := by
  have hL := hP.map (Fin.castAddEmb n)
  have hR := hP.map (Fin.natAddEmb n)
  have hi : leftSide n ∩ rightSide n = ∅ := leftSide_inter_rightSide
  obtain ⟨R, hR', h1, h2⟩ := hL.amalgamate hR (hi ▸ hL.empty_mem) (hi ▸ hR.empty_mem)
    (by
      change Geometry.restrict _ (leftSide n ∩ rightSide n) =
        Geometry.restrict _ (leftSide n ∩ rightSide n)
      rw [hi]
      ext C
      simp only [Geometry.mem_restrict, subset_empty]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h ▸ hR.empty_mem, h⟩, fun ⟨_, h⟩ ↦ ⟨h ▸ hL.empty_mem, h⟩⟩)
  exact ⟨R, (leftSide_union_rightSide (n := n)) ▸ hR', h1, h2⟩

open Classical in
/-- **The disjoint plan** of a plan `P` on `Fin n`: the amalgam over the empty face of `P` on the
two sides (the empty family when `P` is not a plan). -/
noncomputable def disjointPlan (P : Finset (Finset (Fin n))) : Finset (Finset (Fin (n + n))) :=
  if hP : Geometry.IsPlan univ P then Classical.choose (exists_disjointPlan hP) else ∅

theorem disjointPlan_spec {P : Finset (Finset (Fin n))} (hP : Geometry.IsPlan univ P) :
    Geometry.IsPlan univ (disjointPlan P) ∧
      Geometry.restrict (disjointPlan P) (leftSide n) =
        P.map (mapEmbedding (Fin.castAddEmb n)).toEmbedding ∧
      Geometry.restrict (disjointPlan P) (rightSide n) =
        P.map (mapEmbedding (Fin.natAddEmb n)).toEmbedding := by
  unfold disjointPlan
  rw [dite_eq_left hP]
  exact Classical.choose_spec (exists_disjointPlan hP)

/-! ### The scheme -/

variable (S : Scheme.{u} n)

/-- The cell of `S` copied by a cell of the attachment. -/
def src : Fin (S.card + S.card) → Fin S.card := Fin.append id id

theorem src_castAdd (d : Fin S.card) : src S (Fin.castAdd S.card d) = d := Fin.append_left _ _ d

theorem src_natAdd (d : Fin S.card) : src S (Fin.natAdd S.card d) = d := Fin.append_right _ _ d

/-- The scopes of the cells of the attachment: those of `S`, moved to the sides. -/
def dScope : Fin (S.card + S.card) → Finset (Fin (n + n)) :=
  Fin.append (fun d ↦ (S.toCellScheme.scope d).map (Fin.castAddEmb n))
    (fun d ↦ (S.toCellScheme.scope d).map (Fin.natAddEmb n))

open Classical in
/-- **The disjoint attachment scheme** of `S`: the cells of `S` on the left side, then on the right
side, over the disjoint plan, with the grades and the rows of `S`. -/
noncomputable def disjointScheme : Scheme.{u} (n + n) where
  card := S.card + S.card
  toCellScheme := ⟨univ, disjointPlan S.toCellScheme.faces, dScope S,
    fun z ↦ S.toCellScheme.grade (src S z)⟩
  rows := ⟨fun s t ↦ if h : src S t.1 ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex (src S s))
    then S.rows.row (src S s) ⟨src S t.1, h⟩ else ⊥⟩

theorem gradedIndex_castAdd (d : Fin S.card) :
    (disjointScheme S).toCellScheme.gradedIndex (Fin.castAdd S.card d) =
      ((S.toCellScheme.scope d).map (Fin.castAddEmb n), S.toCellScheme.grade d) :=
  Prod.ext (Fin.append_left (fun d ↦ (S.toCellScheme.scope d).map (Fin.castAddEmb n))
    (fun d ↦ (S.toCellScheme.scope d).map (Fin.natAddEmb n)) d)
    (congrArg S.toCellScheme.grade (src_castAdd S d))

theorem gradedIndex_natAdd (d : Fin S.card) :
    (disjointScheme S).toCellScheme.gradedIndex (Fin.natAdd S.card d) =
      ((S.toCellScheme.scope d).map (Fin.natAddEmb n), S.toCellScheme.grade d) :=
  Prod.ext (Fin.append_right (fun d ↦ (S.toCellScheme.scope d).map (Fin.castAddEmb n))
    (fun d ↦ (S.toCellScheme.scope d).map (Fin.natAddEmb n)) d)
    (congrArg S.toCellScheme.grade (src_natAdd S d))

variable {S}

theorem scope_nonempty (hwf : S.IsWellFormed) (d : Fin S.card) :
    (S.toCellScheme.scope d).Nonempty := by
  have h := hwf.isWellFormed.gradedIndex_mem d
  exact card_pos.mp (h.2.1.trans_le h.2.2)

/-- **The left copy is a lower embedding.** -/
theorem isLowerEmbedding_left (hwf : S.IsWellFormed) :
    S.toCellScheme.IsLowerEmbedding (disjointScheme S).toCellScheme (Fin.castAdd S.card) where
  injective := Fin.castAdd_injective _ _
  grade_eq t := congrArg Prod.snd (gradedIndex_castAdd S t)
  le_iff s t := by
    rw [gradedIndex_castAdd, gradedIndex_castAdd]
    exact ⟨fun h ↦ ⟨map_subset_map.mp h.1, h.2⟩, fun h ↦ ⟨map_subset_map.mpr h.1, h.2⟩⟩
  mem_range t d hd := by
    induction d using Fin.addCases with
    | left e => exact ⟨e, rfl⟩
    | right e =>
      exfalso
      rw [gradedIndex_natAdd, gradedIndex_castAdd] at hd
      obtain ⟨x, hx⟩ := scope_nonempty hwf e
      obtain ⟨y, -, hy⟩ := mem_map.mp (hd.1 (mem_map_of_mem _ hx))
      exact castAdd_ne_natAdd y x hy

/-- **The right copy is a lower embedding.** -/
theorem isLowerEmbedding_right (hwf : S.IsWellFormed) :
    S.toCellScheme.IsLowerEmbedding (disjointScheme S).toCellScheme (Fin.natAdd S.card) where
  injective := Fin.natAdd_injective _ _
  grade_eq t := congrArg Prod.snd (gradedIndex_natAdd S t)
  le_iff s t := by
    rw [gradedIndex_natAdd, gradedIndex_natAdd]
    exact ⟨fun h ↦ ⟨map_subset_map.mp h.1, h.2⟩, fun h ↦ ⟨map_subset_map.mpr h.1, h.2⟩⟩
  mem_range t d hd := by
    induction d using Fin.addCases with
    | right e => exact ⟨e, rfl⟩
    | left e =>
      exfalso
      rw [gradedIndex_castAdd, gradedIndex_natAdd] at hd
      obtain ⟨x, hx⟩ := scope_nonempty hwf e
      obtain ⟨y, -, hy⟩ := mem_map.mp (hd.1 (mem_map_of_mem _ hx))
      exact castAdd_ne_natAdd x y hy.symm

/-- **The rows pull back along the left copy to the rows of `S`.** -/
theorem comap_rows_left (hwf : S.IsWellFormed) :
    (disjointScheme S).rows.comap (isLowerEmbedding_left hwf) = S.rows := by
  classical
  ext s t
  change (if h : src S (Fin.castAdd S.card t.1) ∈ S.toCellScheme.below
      (S.toCellScheme.gradedIndex (src S (Fin.castAdd S.card s)))
    then S.rows.row (src S (Fin.castAdd S.card s)) ⟨_, h⟩ else ⊥) = S.rows.row s t
  rw [dite_eq_left (by rw [src_castAdd, src_castAdd]; exact t.2)]
  exact S.rows.row_congr (src_castAdd S s) (src_castAdd S t.1)

/-- **The rows pull back along the right copy to the rows of `S`.** -/
theorem comap_rows_right (hwf : S.IsWellFormed) :
    (disjointScheme S).rows.comap (isLowerEmbedding_right hwf) = S.rows := by
  classical
  ext s t
  change (if h : src S (Fin.natAdd S.card t.1) ∈ S.toCellScheme.below
      (S.toCellScheme.gradedIndex (src S (Fin.natAdd S.card s)))
    then S.rows.row (src S (Fin.natAdd S.card s)) ⟨_, h⟩ else ⊥) = S.rows.row s t
  rw [dite_eq_left (by rw [src_natAdd, src_natAdd]; exact t.2)]
  exact S.rows.row_congr (src_natAdd S s) (src_natAdd S t.1)

/-- **The disjoint attachment is well formed** when `S` is. -/
theorem isWellFormed (hwf : S.IsWellFormed) : (disjointScheme S).IsWellFormed := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces :=
    hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  obtain ⟨hR, hRl, hRr⟩ := disjointPlan_spec hP
  refine ⟨rfl, ⟨inferInstance, hR, fun d ↦ ?_⟩⟩
  have hd (e : Fin S.card) := hwf.isWellFormed.gradedIndex_mem e
  induction d using Fin.addCases with
  | left e =>
    rw [gradedIndex_castAdd]
    refine ⟨?_, (hd e).2.1, (hd e).2.2.trans_eq (card_map _).symm⟩
    have hm : (S.toCellScheme.scope e).map (Fin.castAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (leftSide n) := by
      rw [hRl]
      exact mem_map_of_mem _ (hd e).1
    exact (Geometry.mem_restrict.mp hm).1
  | right e =>
    rw [gradedIndex_natAdd]
    refine ⟨?_, (hd e).2.1, (hd e).2.2.trans_eq (card_map _).symm⟩
    have hm : (S.toCellScheme.scope e).map (Fin.natAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (rightSide n) := by
      rw [hRr]
      exact mem_map_of_mem _ (hd e).1
    exact (Geometry.mem_restrict.mp hm).1

/-- **The disjoint attachment is coded** when `S` is. -/
theorem isCoded (hc : S.IsCoded) : (disjointScheme S).IsCoded := fun s t ↦ by
  classical
  change (if h : _ then _ else ⊥) < _
  split_ifs
  · exact hc _ _
  · exact bot_lt_iff_ne_bot.mpr (by simp)

/-- **The disjoint attachment has consistent rows** when `S` does. -/
theorem isConsistent (hwf : S.IsWellFormed) (hcons : S.rows.IsConsistent) :
    (disjointScheme S).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | left s =>
    have hφ := isLowerEmbedding_left hwf
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [comap_rows_left hwf]
    convert hcons s using 1
    funext t
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row s t) (comap_rows_left hwf)
  | right s =>
    have hφ := isLowerEmbedding_right hwf
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [comap_rows_right hwf]
    convert hcons s using 1
    funext t
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row s t) (comap_rows_right hwf)

/-- **Two lawful labellings of `S` give a lawful labelling of the disjoint attachment.** -/
theorem isLawful_append (hwf : S.IsWellFormed) {lp lq : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawful lp) (hq : S.rows.IsLawful lq) :
    (disjointScheme S).rows.IsLawful (Fin.append lp lq) := by
  refine CellScheme.Rows.isLawful_of_forall_isLawfulBelow_gradedIndex fun z ↦ ?_
  induction z using Fin.addCases with
  | left z =>
    have hφ := isLowerEmbedding_left hwf
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex z)).mp ?_
    rw [comap_rows_left hwf]
    convert hp.isLawfulBelow (S.toCellScheme.gradedIndex z) using 1
    funext t
    exact Fin.append_left _ _ t.1
  | right z =>
    have hφ := isLowerEmbedding_right hwf
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex z)).mp ?_
    rw [comap_rows_right hwf]
    convert hq.isLawfulBelow (S.toCellScheme.gradedIndex z) using 1
    funext t
    exact Fin.append_right _ _ t.1

/-! ### The visible cells of the sides -/

theorem strictMono_castAdd : StrictMono (Fin.castAdd S.card : Fin S.card → Fin (S.card + S.card)) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by simp only [Fin.val_castAdd]; exact Fin.lt_def.mp hij)

theorem strictMono_natAdd : StrictMono (Fin.natAdd S.card : Fin S.card → Fin (S.card + S.card)) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by
    simp only [Fin.val_natAdd]
    exact Nat.add_lt_add_left (Fin.lt_def.mp hij) _)

theorem mem_range_castAdd_iff (hwf : S.IsWellFormed) (d : Fin (disjointScheme S).card) :
    d ∈ Set.range (Fin.castAdd S.card) ↔
      d ∈ (disjointScheme S).visibleCells (Fin.castAddEmb n) := by
  rw [Scheme.mem_visibleCells]
  induction d using Fin.addCases with
  | left e =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨e, rfl⟩⟩
    rw [show (disjointScheme S).toCellScheme.scope (Fin.castAdd S.card e) =
      (S.toCellScheme.scope e).map (Fin.castAddEmb n) from
        congrArg Prod.fst (gradedIndex_castAdd S e)]
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact ⟨y, rfl⟩
  | right e =>
    refine ⟨fun ⟨a, ha⟩ ↦ absurd ha (fun h ↦ ?_), fun h ↦ ?_⟩
    · have h1 := congrArg Fin.val h
      have h2 := a.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · exfalso
      rw [show (disjointScheme S).toCellScheme.scope (Fin.natAdd S.card e) =
        (S.toCellScheme.scope e).map (Fin.natAddEmb n) from
          congrArg Prod.fst (gradedIndex_natAdd S e)] at h
      obtain ⟨x, hx⟩ := scope_nonempty hwf e
      obtain ⟨y, hy⟩ := h (mem_map_of_mem _ hx)
      exact castAdd_ne_natAdd y x hy

theorem mem_range_natAdd_iff (hwf : S.IsWellFormed) (d : Fin (disjointScheme S).card) :
    d ∈ Set.range (Fin.natAdd S.card) ↔
      d ∈ (disjointScheme S).visibleCells (Fin.natAddEmb n) := by
  rw [Scheme.mem_visibleCells]
  induction d using Fin.addCases with
  | right e =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨e, rfl⟩⟩
    rw [show (disjointScheme S).toCellScheme.scope (Fin.natAdd S.card e) =
      (S.toCellScheme.scope e).map (Fin.natAddEmb n) from
        congrArg Prod.fst (gradedIndex_natAdd S e)]
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact ⟨y, rfl⟩
  | left e =>
    refine ⟨fun ⟨a, ha⟩ ↦ absurd ha (fun h ↦ ?_), fun h ↦ ?_⟩
    · have h1 := congrArg Fin.val h
      have h2 := e.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · exfalso
      rw [show (disjointScheme S).toCellScheme.scope (Fin.castAdd S.card e) =
        (S.toCellScheme.scope e).map (Fin.castAddEmb n) from
          congrArg Prod.fst (gradedIndex_castAdd S e)] at h
      obtain ⟨x, hx⟩ := scope_nonempty hwf e
      obtain ⟨y, hy⟩ := h (mem_map_of_mem _ hx)
      exact castAdd_ne_natAdd x y hy.symm

/-! ### The stage type -/

variable {α : Ordinal.{u}}

/-- The labels of `q` read on the cells of the scheme of `p`, for equal schemes. -/
def transLabel {p q : StageType.{u} α n} (h : p.toScheme = q.toScheme) (d : Fin p.card) :
    Label.{u} :=
  q.label (Fin.cast (congrArg Scheme.card h) d)

theorem isLawful_transLabel {p q : StageType.{u} α n} (h : p.toScheme = q.toScheme) :
    p.rows.IsLawful (transLabel h) := by
  obtain ⟨S, lp, -, -, -, -⟩ := p
  obtain ⟨S', lq, -, -, hq, -⟩ := q
  change S = S' at h
  subst h
  exact hq

/-- **The disjoint attachment of two stage types with equal schemes**: the labels of `p` on the
left copy and those of `q` on the right copy. -/
noncomputable def disjointType (p q : StageType.{u} α n) (h : p.toScheme = q.toScheme) :
    StageType.{u} α (n + n) where
  toScheme := disjointScheme p.toScheme
  label := Fin.append p.label (transLabel h)
  isWellFormed := isWellFormed p.isWellFormed
  isCoded := isCoded p.isCoded
  isLawful := isLawful_append p.isWellFormed p.isLawful (isLawful_transLabel h)
  atStage z := by
    induction z using Fin.addCases with
    | left d => rw [Fin.append_left]; exact p.atStage d
    | right d => rw [Fin.append_right]; exact q.atStage _

/-- The left side is a face of the disjoint plan. -/
theorem leftSide_mem (hwf : S.IsWellFormed) : leftSide n ∈ disjointPlan S.toCellScheme.faces := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces := hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  have hm : leftSide n ∈ Geometry.restrict (disjointPlan S.toCellScheme.faces) (leftSide n) := by
    rw [(disjointPlan_spec hP).2.1]
    exact mem_map_of_mem _ hP.ground_mem
  exact (Geometry.mem_restrict.mp hm).1

/-- The right side is a face of the disjoint plan. -/
theorem rightSide_mem (hwf : S.IsWellFormed) :
    rightSide n ∈ disjointPlan S.toCellScheme.faces := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces := hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  have hm : rightSide n ∈ Geometry.restrict (disjointPlan S.toCellScheme.faces) (rightSide n) := by
    rw [(disjointPlan_spec hP).2.2]
    exact mem_map_of_mem _ hP.ground_mem
  exact (Geometry.mem_restrict.mp hm).1

/-- The faces of the disjoint plan inside a side are the faces of `S` moved there: the faces of
`S` are the preimages along the left embedding. -/
theorem preimage_left (hwf : S.IsWellFormed) :
    (disjointPlan S.toCellScheme.faces).preimage (Finset.map (Fin.castAddEmb n))
      (map_injective _).injOn = S.toCellScheme.faces := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces := hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  have hRl := (disjointPlan_spec hP).2.1
  ext C
  rw [mem_preimage]
  constructor
  · intro hC
    have hm : C.map (Fin.castAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (leftSide n) :=
      Geometry.mem_restrict.mpr ⟨hC, map_subset_map.mpr (subset_univ _)⟩
    rw [hRl] at hm
    obtain ⟨C', hC', hCC⟩ := mem_map.mp hm
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, map_inj] at hCC
    exact hCC ▸ hC'
  · intro hC
    have hm : C.map (Fin.castAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (leftSide n) := by
      rw [hRl]; exact mem_map_of_mem _ hC
    exact (Geometry.mem_restrict.mp hm).1

/-- The faces of `S` are the preimages along the right embedding. -/
theorem preimage_right (hwf : S.IsWellFormed) :
    (disjointPlan S.toCellScheme.faces).preimage (Finset.map (Fin.natAddEmb n))
      (map_injective _).injOn = S.toCellScheme.faces := by
  have hP : Geometry.IsPlan univ S.toCellScheme.faces := hwf.ground_eq ▸ hwf.isWellFormed.isPlan
  have hRr := (disjointPlan_spec hP).2.2
  ext C
  rw [mem_preimage]
  constructor
  · intro hC
    have hm : C.map (Fin.natAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (rightSide n) :=
      Geometry.mem_restrict.mpr ⟨hC, map_subset_map.mpr (subset_univ _)⟩
    rw [hRr] at hm
    obtain ⟨C', hC', hCC⟩ := mem_map.mp hm
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, map_inj] at hCC
    exact hCC ▸ hC'
  · intro hC
    have hm : C.map (Fin.natAddEmb n) ∈
        Geometry.restrict (disjointPlan S.toCellScheme.faces) (rightSide n) := by
      rw [hRr]; exact mem_map_of_mem _ hC
    exact (Geometry.mem_restrict.mp hm).1

/-! ### The faces along the two embeddings -/

/-- **The face of the disjoint attachment along the left embedding is `p`.** -/
theorem restrictFace_left (p q : StageType.{u} α n) (h : p.toScheme = q.toScheme) :
    StageType.restrictFace (Fin.castAddEmb n) (disjointType p q h) = some p := by
  have hwf := p.isWellFormed
  have hf : univ.map (Fin.castAddEmb n) ∈ (disjointType p q h).toCellScheme.faces :=
    leftSide_mem hwf
  rw [StageType.restrictFace_of_mem _ _ hf]
  have hr := mem_range_castAdd_iff hwf
  have he := strictMono_castAdd (S := p.toScheme)
  have hcm {i : Fin p.card} {j : Fin ((disjointScheme p.toScheme).comap (Fin.castAddEmb n)).card}
      (hij : (i : ℕ) = j) :
      Fin.castAdd p.card i = (disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) j :=
    (disjointScheme p.toScheme).cellMap_eq_of_strictMono _ he hr hij
  congr 1
  refine StageType.ext (Scheme.ext
    ((disjointScheme p.toScheme).card_visibleCells_eq_of_strictMono _ he hr) ?_ ?_
    (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun s s' t t' hs ht ↦ ?_)) (fun i j hij ↦ ?_)
  · change (univ : Finset (Fin (n + n))).preimage (Fin.castAddEmb n)
      (Fin.castAddEmb n).injective.injOn = _
    rw [hwf.ground_eq]
    simp
  · exact preimage_left hwf
  · change ((disjointScheme p.toScheme).toCellScheme.scope
      ((disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) i)).preimage (Fin.castAddEmb n)
        (Fin.castAddEmb n).injective.injOn = _
    rw [← hcm hij.symm, show (disjointScheme p.toScheme).toCellScheme.scope (Fin.castAdd p.card j) =
      (p.toCellScheme.scope j).map (Fin.castAddEmb n) from
        congrArg Prod.fst (gradedIndex_castAdd _ j)]
    ext x
    simp
  · change (disjointScheme p.toScheme).toCellScheme.grade
      ((disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) i) = _
    rw [← hcm hij.symm]
    exact congrArg Prod.snd (gradedIndex_castAdd _ j)
  · change (disjointScheme p.toScheme).rows.row
      ((disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) s)
      ⟨(disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) t.1, _⟩ = p.rows.row s' t'
    exact ((disjointScheme p.toScheme).rows.row_congr (hcm hs.symm).symm
      (t' := ⟨Fin.castAdd p.card t'.1, ((isLowerEmbedding_left hwf).le_iff t'.1 s').mpr t'.2⟩)
      (hcm ht.symm).symm).trans
        (congrArg (fun R : p.toCellScheme.Rows ↦ R.row s' t') (comap_rows_left hwf))
  · change Fin.append p.label (transLabel h)
      ((disjointScheme p.toScheme).cellMap (Fin.castAddEmb n) i) = p.label j
    rw [← hcm hij.symm, Fin.append_left]

/-- **The face of the disjoint attachment along the right embedding is `q`.** -/
theorem restrictFace_right (p q : StageType.{u} α n) (h : p.toScheme = q.toScheme) :
    StageType.restrictFace (Fin.natAddEmb n) (disjointType p q h) = some q := by
  have hwf := p.isWellFormed
  have hf : univ.map (Fin.natAddEmb n) ∈ (disjointType p q h).toCellScheme.faces :=
    rightSide_mem hwf
  rw [StageType.restrictFace_of_mem _ _ hf]
  have hr := mem_range_natAdd_iff hwf
  have he := strictMono_natAdd (S := p.toScheme)
  have hcm {i : Fin p.card} {j : Fin ((disjointScheme p.toScheme).comap (Fin.natAddEmb n)).card}
      (hij : (i : ℕ) = j) :
      Fin.natAdd p.card i = (disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) j :=
    (disjointScheme p.toScheme).cellMap_eq_of_strictMono _ he hr hij
  congr 1
  have hsch : ((disjointType p q h).comap (Fin.natAddEmb n) hf).toScheme = p.toScheme := by
    refine Scheme.ext
      ((disjointScheme p.toScheme).card_visibleCells_eq_of_strictMono _ he hr) ?_ ?_
      (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
    · change (univ : Finset (Fin (n + n))).preimage (Fin.natAddEmb n)
        (Fin.natAddEmb n).injective.injOn = _
      rw [hwf.ground_eq]
      simp
    · exact preimage_right hwf
    · change ((disjointScheme p.toScheme).toCellScheme.scope
        ((disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) i)).preimage (Fin.natAddEmb n)
          (Fin.natAddEmb n).injective.injOn = _
      rw [← hcm hij.symm, show (disjointScheme p.toScheme).toCellScheme.scope
        (Fin.natAdd p.card j) = (p.toCellScheme.scope j).map (Fin.natAddEmb n) from
          congrArg Prod.fst (gradedIndex_natAdd _ j)]
      ext x
      simp
    · change (disjointScheme p.toScheme).toCellScheme.grade
        ((disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) i) = _
      rw [← hcm hij.symm]
      exact congrArg Prod.snd (gradedIndex_natAdd _ j)
    · change (disjointScheme p.toScheme).rows.row
        ((disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) s)
        ⟨(disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) t.1, _⟩ = p.rows.row s' t'
      exact ((disjointScheme p.toScheme).rows.row_congr (hcm hs.symm).symm
        (t' := ⟨Fin.natAdd p.card t'.1, ((isLowerEmbedding_right hwf).le_iff t'.1 s').mpr t'.2⟩)
        (hcm ht.symm).symm).trans
          (congrArg (fun R : p.toCellScheme.Rows ↦ R.row s' t') (comap_rows_right hwf))
  refine StageType.ext (hsch.trans h) (fun i j hij ↦ ?_)
  have hc : p.card = q.card := congrArg Scheme.card h
  change Fin.append p.label (transLabel h)
    ((disjointScheme p.toScheme).cellMap (Fin.natAddEmb n) i) = q.label j
  rw [← hcm (i := Fin.cast hc.symm j) hij.symm, Fin.append_right]
  rfl

end VaughtConjecture.ProcessRank.DisjointAtt
