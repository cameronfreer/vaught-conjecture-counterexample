/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanLevel

/-!
# The embeddings, readability and ladder reading of the levels

Process rank `ω₁`, toward the span of mutual forcing: the structural facts about the levels over an
arbitrary attachment (`ProcessRank.SpanLvl`) used by the mirror machinery, readability of the
sections, and the reading of the ladder points through the tower.

* **Embedded levels** (`ProcessRank.SpanLvl.Embedded`): the ladder base embeds as a lower
  embedding keeping scopes, pulling back the rows and keeping the rows of its cells; every cell of
  proper scope is a cell of the attachment; every cell at `(univ, 1)` is a ladder point.  The
  attachment then embeds as a lower embedding keeping scopes and graded indices and pulling back
  the rows (`ProcessRank.SpanLvl.Embedded.attLowerEmb`, `ProcessRank.SpanLvl.Embedded.scope_attEmb`,
  `ProcessRank.SpanLvl.Embedded.gradedIndex_attEmb`,
  `ProcessRank.SpanLvl.Embedded.comap_rows_attEmb`), and below a pair of proper scope the level is
  the attachment (`ProcessRank.SpanLvl.Embedded.isLawfulBelow_attEmb_iff`).  The initial level is
  embedded, and so is the next level of an embedded level (`ProcessRank.initLvl_embedded`,
  `ProcessRank.SpanLvl.Embedded.next`).
* **The ladder points** (`ProcessRank.SpanLvl.lad`) lie at `(univ, 1)`, read one another through
  their ceilings and ladder indices, and read an attachment cell of grade one as the ladder point
  of their member over it.
* **Readability** (`ProcessRank.SpanLvl.Readable`): the section of an admissible state canonical at
  the next grade reads labels readable for it; the initial level is readable, and the next level
  of a good level is readable (`ProcessRank.initLvl_readable`,
  `ProcessRank.SpanLvl.Good.readable_next`).
* **The ladder reading through the tower** (`ProcessRank.tower_ladder_reading`): the section of the
  level at the grade `d + 2` of the tower from the initial level, at a state admissible at the
  grade `d + 2` with some value other than `⊥`, reads a ladder point as the positive table of the
  state at the ladder index of any member with the rank vector of the state
  (`ProcessRank.ladder_reading_of_successor_equations`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

variable {n : ℕ} {Q : Type} [Fintype Q]

/-- The base index of a member depends on the member only through its profile. -/
theorem baseIndex_congr {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {a a' : Q}
    (h : ∀ d, prof a d = prof a' d) : baseIndex H prof a = baseIndex H prof a' := by
  unfold baseIndex ladderIndex
  rw [show prof a = prof a' from funext h]

namespace SpanLvl

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne} {j : ℕ}

/-- The cell of a ladder point in a level. -/
noncomputable def lad (N : SpanLvl S H prof hS j) (p : LadderPt S Q H) : Fin N.sch.card :=
  N.embed (Fin.natAdd _ (ladderEquiv S Q H p))

/-- **An embedded level**: the ladder base embeds as a lower embedding keeping scopes, pulling back
the rows and keeping the rows of its cells; every cell of proper scope is a cell of the attachment,
and every cell at `(univ, 1)` is a ladder point. -/
structure Embedded (N : SpanLvl S H prof hS j) : Prop where
  lowerEmb : (Scheme.ladderBase H prof hS).toCellScheme.IsLowerEmbedding N.sch.toCellScheme
    N.embed
  scope_embed : ∀ t, N.sch.toCellScheme.scope (N.embed t) =
    (Scheme.ladderBase H prof hS).toCellScheme.scope t
  comap_rows : N.sch.rows.comap lowerEmb = (Scheme.ladderBase H prof hS).rows
  rowAt_embed : ∀ s t, N.sch.rowAt (N.embed s) (N.embed t) =
    (Scheme.ladderBase H prof hS).rowAt s t
  mem_range : ∀ z, N.sch.toCellScheme.scope z ≠ univ → z ∈ Set.range N.attEmb
  mem_range_one : ∀ z, N.sch.toCellScheme.gradedIndex z = ((univ : Finset (Fin n)), 1) →
    ∃ i, z = N.embed (Fin.natAdd _ i)

namespace Embedded

variable {N : SpanLvl S H prof hS j} (hE : N.Embedded)
include hE

/-- The ladder base keeps its graded indices. -/
theorem gradedIndex_embed (t : Fin (Scheme.ladderBase H prof hS).card) :
    N.sch.toCellScheme.gradedIndex (N.embed t) =
      (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex t :=
  Prod.ext (hE.scope_embed t) (hE.lowerEmb.grade_eq t)

/-- **The attachment embeds as a lower embedding.** -/
theorem attLowerEmb : S.toCellScheme.IsLowerEmbedding N.sch.toCellScheme N.attEmb :=
  hE.lowerEmb.comp (Scheme.isLowerEmbedding_castAdd 1 _ (baseRow H prof) hS)

/-- **The attachment keeps its scopes.** -/
theorem scope_attEmb (d : Fin S.card) :
    N.sch.toCellScheme.scope (N.attEmb d) = S.toCellScheme.scope d :=
  (hE.scope_embed _).trans (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d)

/-- **The attachment keeps its graded indices.** -/
theorem gradedIndex_attEmb (d : Fin S.card) :
    N.sch.toCellScheme.gradedIndex (N.attEmb d) = S.toCellScheme.gradedIndex d :=
  Prod.ext (hE.scope_attEmb d) (hE.attLowerEmb.grade_eq d)

/-- **The rows pulled back to the attachment are the rows of the attachment.** -/
theorem comap_rows_attEmb : N.sch.rows.comap hE.attLowerEmb = S.rows := by
  have h := CellScheme.Rows.comap_comap N.sch.rows hE.lowerEmb
    (Scheme.isLowerEmbedding_castAdd 1 _ (baseRow H prof) hS)
  rw [hE.comap_rows, Scheme.comap_rows_castAdd] at h
  exact h.symm

/-- **The attachment is a source prefix** of the level at every pair of proper scope. -/
theorem isSourcePrefix {X : Finset (Fin n) × ℕ} (hX : X.1 ≠ univ) :
    S.toCellScheme.IsSourcePrefix N.sch.toCellScheme N.attEmb X :=
  ⟨hE.attLowerEmb, hE.scope_attEmb, fun z hz ↦ hE.mem_range z fun he ↦
    hX (univ_subset_iff.mp (he ▸ hz.1))⟩

/-- **Below a pair of proper scope the level is the attachment.** -/
theorem isLawfulBelow_attEmb_iff {X : Finset (Fin n) × ℕ} (hX : X.1 ≠ univ)
    {w : Fin N.sch.card → Label.{u}} :
    N.sch.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      S.rows.IsLawfulBelow X (fun e ↦ w (N.attEmb e)) := by
  have h := hE.isSourcePrefix hX
  rw [← h.isLawfulBelow_iff le_rfl, hE.comap_rows_attEmb]
  rfl

/-- **The ladder points lie at `(univ, 1)`.** -/
theorem gradedIndex_lad (p : LadderPt S Q H) :
    N.sch.toCellScheme.gradedIndex (N.lad p) = ((univ : Finset (Fin n)), 1) :=
  (hE.gradedIndex_embed _).trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _)

/-- **Every cell at `(univ, 1)` is a ladder point.** -/
theorem exists_lad_of_gradedIndex {z : Fin N.sch.card}
    (hz : N.sch.toCellScheme.gradedIndex z = ((univ : Finset (Fin n)), 1)) :
    ∃ p, z = N.lad p := by
  obtain ⟨i, rfl⟩ := hE.mem_range_one z hz
  exact ⟨(ladderEquiv S Q H).symm i, by rw [lad, Equiv.apply_symm_apply]⟩

/-- **Every cell of proper scope is an attachment cell.** -/
theorem exists_attEmb_of_scope_ne {z : Fin N.sch.card} (hz : N.sch.toCellScheme.scope z ≠ univ) :
    ∃ e, z = N.attEmb e := by
  obtain ⟨e, rfl⟩ := hE.mem_range z hz
  exact ⟨e, rfl⟩

/-- **A ladder point reads another** through its ceiling and the ladder index of its member. -/
theorem rowAt_lad_lad (hwf : S.IsWellFormed) (p v : LadderPt S Q H) :
    N.sch.rowAt (N.lad p) (N.lad v) =
      ladderSource (ladderCeil prof p) (ladderIndex H prof Prod.fst (ladderCeil prof) p.1 v) := by
  rw [lad, lad, hE.rowAt_embed, Scheme.rowAt_ladderBase_ladder hwf p v, baseIndex_natAdd,
    Equiv.symm_apply_apply]

/-- **A ladder point reads an attachment cell of grade one as the ladder point of its member over
that cell.** -/
theorem rowAt_lad_attEmb (hwf : S.IsWellFormed) (hprof : ∀ a d, prof a d ≤ H) (p : LadderPt S Q H)
    {e : Fin S.card} (he : S.toCellScheme.grade e = 1) :
    N.sch.rowAt (N.lad p) (N.attEmb e) = N.sch.rowAt (N.lad p) (N.lad (p.1, Sum.inr e)) := by
  rw [hE.rowAt_lad_lad hwf, lad, attEmb, hE.rowAt_embed, Scheme.rowAt_ladderBase_old hwf p he,
    ladderIndex_parent (ladderCeil_le hprof) (p.1, Sum.inr e)]
  rfl

end Embedded

end SpanLvl

/-! ### The initial and next levels are embedded -/

section Embedding

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}

/-- Every cell of proper scope of the grade-two controllers appended to the ladder is a cell of the
attachment. -/
theorem controllerAppend_exists_att
    {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}
    (z : Fin (controllerAppend H prof hS hS2 B C sel).card)
    (hz : (controllerAppend H prof hS hS2 B C sel).toCellScheme.scope z ≠ univ) :
    ∃ e, z = Fin.castAdd _ (Fin.castAdd _ e) := by
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left e => exact ⟨e, rfl⟩
    | right j =>
      have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
          (Fin.castAdd _ (Fin.natAdd _ j)) = ((univ : Finset (Fin n)), 1) :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ j)
      exact absurd (congrArg Prod.fst hg) hz
  | right i =>
    have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
        (Fin.natAdd _ i) = ((univ : Finset (Fin n)), 2) :=
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i
    exact absurd (congrArg Prod.fst hg) hz

/-- Every cell at `(univ, 1)` of the grade-two controllers appended to the ladder is a ladder
point. -/
theorem controllerAppend_exists_lad
    {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}
    (z : Fin (controllerAppend H prof hS hS2 B C sel).card)
    (hz : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex z =
      ((univ : Finset (Fin n)), 1)) :
    ∃ i, z = Fin.castAdd _ (Fin.natAdd _ i) := by
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left e =>
      have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
          (Fin.castAdd _ (Fin.castAdd _ e)) = S.toCellScheme.gradedIndex e :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e)
      exact absurd (hg.symm.trans hz).ge (hS e)
    | right j => exact ⟨j, rfl⟩
  | right i =>
    have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
        (Fin.natAdd _ i) = ((univ : Finset (Fin n)), 2) :=
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i
    exact absurd (congrArg Prod.snd (hg.symm.trans hz)) (by simp)

/-- **The initial level is embedded.** -/
theorem initLvl_embedded {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q} :
    (initLvl H prof hS hS2 B C sel).Embedded where
  lowerEmb := Scheme.isLowerEmbedding_castAdd 2 C.card
    (fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i)) (ladderBase_not_le hS2)
  scope_embed t := Scheme.appendFullCellsScheme_scope_castAdd (Scheme.ladderBase H prof hS) 2
    C.card t
  comap_rows := Scheme.comap_rows_castAdd (S := Scheme.ladderBase H prof hS) (k := 2) (M := C.card)
    (r := fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i)) (h := ladderBase_not_le hS2)
  rowAt_embed s t := Scheme.rowAt_appendFullCells_castAdd (S := Scheme.ladderBase H prof hS)
    (k := 2) (M' := C.card) (r' := fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i))
    (h := ladderBase_not_le hS2) s t
  mem_range z hz := by
    obtain ⟨e, he⟩ := controllerAppend_exists_att (hS2 := hS2) z hz
    exact ⟨e, he.symm⟩
  mem_range_one z hz := controllerAppend_exists_lad (hS2 := hS2) z hz

/-- Every cell of proper scope of the next level is an old cell. -/
theorem SpanLvl.nextSch_exists_castAdd {j : ℕ} (N : SpanLvl S H prof hS j) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (z : Fin (N.nextSch B C).card)
    (hz : (N.nextSch B C).toCellScheme.gradedIndex z ≠ ((univ : Finset (Fin n)), j + 1)) :
    ∃ e, z = Fin.castAdd _ e := by
  induction z using Fin.addCases with
  | left e => exact ⟨e, rfl⟩
  | right i => exact absurd (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i) hz

namespace SpanLvl.Embedded

variable {j : ℕ} {N : SpanLvl S H prof hS j}

/-- **The next level of an embedded level at a grade at least one is embedded.** -/
theorem next (hE : N.Embedded) (hj : 1 ≤ j) (B : ℕ) (C : Finset (Fin S.card → Label.{u})) :
    (N.next B C).Embedded where
  lowerEmb := (Scheme.isLowerEmbedding_castAdd (j + 1) C.card
    (fun i ↦ N.Φ B C (C.equivFin.symm i).1) N.not_le).comp hE.lowerEmb
  scope_embed t := (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans (hE.scope_embed t)
  comap_rows := by
    have h := CellScheme.Rows.comap_comap (N.nextSch B C).rows
      (Scheme.isLowerEmbedding_castAdd (j + 1) C.card
        (fun i ↦ N.Φ B C (C.equivFin.symm i).1) N.not_le) hE.lowerEmb
    rw [Scheme.comap_rows_castAdd, hE.comap_rows] at h
    exact h.symm
  rowAt_embed s t := (Scheme.rowAt_appendFullCells_castAdd (S := N.sch) (k := j + 1)
    (M' := C.card) (r' := fun i ↦ N.Φ B C (C.equivFin.symm i).1) (h := N.not_le) _ _).trans
      (hE.rowAt_embed s t)
  mem_range z hz := by
    obtain ⟨w, rfl⟩ := N.nextSch_exists_castAdd B C z fun h ↦ hz (congrArg Prod.fst h)
    have hg : (N.nextSch B C).toCellScheme.gradedIndex (Fin.castAdd _ w) =
        N.sch.toCellScheme.gradedIndex w :=
      Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ w
    obtain ⟨e, he⟩ := hE.mem_range w fun h ↦ hz ((congrArg Prod.fst hg).trans h)
    exact ⟨e, congrArg (Fin.castAdd _) he⟩
  mem_range_one z hz := by
    obtain ⟨w, rfl⟩ := N.nextSch_exists_castAdd B C z fun h ↦ by
      have h2 := congrArg Prod.snd (h.symm.trans hz)
      simp only at h2
      omega
    have hg : (N.nextSch B C).toCellScheme.gradedIndex (Fin.castAdd _ w) =
        N.sch.toCellScheme.gradedIndex w :=
      Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ w
    obtain ⟨i, hi⟩ := hE.mem_range_one w (hg.symm.trans hz)
    exact ⟨i, congrArg (Fin.castAdd _) hi⟩

end SpanLvl.Embedded

/-- **The tower from an embedded level is embedded.** -/
theorem spanTower_embedded {L : SpanLvl S H prof hS 2} (hL : L.Embedded) (B : ℕ)
    (Cs : ℕ → Finset (Fin S.card → Label.{u})) : ∀ k, (spanTower L B Cs k).Embedded
  | 0 => hL
  | k + 1 => (spanTower_embedded hL B Cs k).next (by omega) B (Cs (k + 3))

end Embedding

/-! ### Readability -/

namespace SpanLvl

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne} {j : ℕ}

/-- **A readable level** at the grade `j`: the section of a state admissible at `j`, canonical for
the orbit code at `j + 1` with values in `codeGrid (j + 1) B`, reads labels readable at `j + 1` for
the state. -/
def Readable {ι : Type*} (N : SpanLvl S H prof hS j) (φ : ι ⊕ ι → Fin S.card) (T : Set ι)
    (K B : ℕ) : Prop :=
  ∀ P, SpanAdm S φ T K j P → orbitCode (j + 1) P = P → (∀ d, P d ∈ codeGrid (j + 1) B) →
    ∀ z, IsReadableAt (j + 1) P (N.σ P z)

/-- **The next level of a good level is readable**, at a block bound at least twice the number of
cells: the section is the upper decoder of the state applied to a row labelling with values in the
code grid (`Label.isReadableAt_upperDecoderAt_of_mem`). -/
theorem Good.readable_next {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K B : ℕ}
    {N : SpanLvl S H prof hS j} (hN : N.Good φ T K B) (hB : 2 * S.card ≤ B)
    (C : Finset (Fin S.card → Label.{u})) : (N.next B C).Readable φ T K B :=
  fun P hP hPc hPB z ↦ isReadableAt_upperDecoderAt_of_mem hPc (by omega) hPB
    (isReadableAt_apply P) (hN.Φ_mem_codeGrid C (code_mem_of_spanAdm (by omega) hB hP) z)

end SpanLvl

section Readable

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}

/-- **The initial level is readable**, on the catalogue at the grade two, at a block bound at least
twice the number of cells. -/
theorem initLvl_readable {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K B : ℕ}
    {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    {C : Finset (Fin S.card → Label.{u})} {sel : C → Q} (hB : 2 * S.card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2) :
    (initLvl H prof hS hS2 B C sel).Readable φ T K B :=
  fun P hP hPc hPB z ↦ isReadableAt_upperDecoderAt_of_mem hPc (by decide) hPB
    (isReadableAt_apply P) (controllerRow_mem_codeGrid (fun R hR ↦ (hC R).mp hR)
      ((hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)) z)

/-- **The tower is readable up to the arity**, from a good readable level at the grade two. -/
theorem spanTower_readable {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K B : ℕ}
    {L : SpanLvl S H prof hS 2} (hL : L.Good φ T K B) (hLr : L.Readable φ T K B)
    (hB : 2 * S.card ≤ B) {Cs : ℕ → Finset (Fin S.card → Label.{u})}
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ k, k + 2 ≤ n → (spanTower L B Cs k).Readable φ T K B
  | 0, _ => hLr
  | k + 1, hk => (spanTower_good hL hB hCs k (by omega)).readable_next hB (Cs (k + 3))

end Readable

/-! ### The ladder reading through the tower -/

section Reading

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}
  {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d} {B : ℕ}
  {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}

/-- **The states of the depths of the tower**: the states of `C` at depth `0`, the states
admissible at the grade `d + 2` at depth `d + 1`. -/
def towerOk {ι : Type*} (S : Scheme.{u} n) (φ : ι ⊕ ι → Fin S.card) (T : Set ι) (K : ℕ)
    (C : Finset (Fin S.card → Label.{u})) : ℕ → (Fin S.card → Label.{u}) → Prop
  | 0, A => A ∈ C
  | d + 1, A => SpanAdm S φ T K (d + 2) A

variable (H prof hS hS2 B C sel) in
/-- **The readings of a ladder point through the tower**: the row labelling of the grade-two
controllers at depth `0`, and at depth `d + 1` the section of the level at the grade `d + 2` of the
tower from the initial level. -/
noncomputable def towerReading (Cs : ℕ → Finset (Fin S.card → Label.{u})) (p : LadderPt S Q H) :
    ℕ → (Fin S.card → Label.{u}) → Label.{u}
  | 0, A => controllerRow H prof B C sel A (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H p)))
  | d + 1, A => (spanTower (initLvl H prof hS hS2 B C sel) B Cs d).σ A
      ((spanTower (initLvl H prof hS hS2 B C sel) B Cs d).lad p)

/-- **The ladder reading through the tower**: the section of the level at the grade `d + 2` of the
tower from the initial level, at a state admissible at the grade `d + 2` with some value other
than `⊥`, reads a ladder point as the positive table of the state at the ladder index of any member
with the rank vector of the state as profile.  The successor equations hold by definition of the
levels; the descent is that of the admissible states (`ProcessRank.code_mem_of_spanAdm`); the base
is the profile row of the grade-two controllers. -/
theorem tower_ladder_reading {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hB : 2 * S.card ≤ B) (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (Cs : ℕ → Finset (Fin S.card → Label.{u})) (a : Q) (p : LadderPt S Q H) (d : ℕ)
    {A : Fin S.card → Label.{u}} (hA : SpanAdm S φ T K (d + 2) A)
    (hr : ∀ e, prof a e = rankVector A e) (hp : ∃ e, A e ≠ ⊥) :
    (spanTower (initLvl H prof hS hS2 B C sel) B Cs d).σ A
        ((spanTower (initLvl H prof hS hS2 B C sel) B Cs d).lad p) =
      posTable A (ladderIndex H prof Prod.fst (ladderCeil prof) a p) := by
  have h := ladder_reading_of_successor_equations (H := H) (S := S) (prof := prof) a p
    (towerOk S φ T K C) (towerReading H prof hS hS2 B C sel Cs p) (fun d ↦ d + 3) (fun _ ↦ B)
    (fun A hA hr ↦ ?_) (fun d A hA ↦ ?_) (fun d A hA ↦ ?_) (d + 1) hA hr hA.2.1 hp
  · rw [render_ladderPt] at h
    exact h
  · -- base
    change A ∈ C at hA
    change controllerRow H prof B C sel A _ = _
    rw [controllerRow_of_mem hA, controllerPhi_castAdd]
    unfold profileRow
    rw [Fin.append_right, Scheme.render_natAdd,
      baseIndex_congr fun e ↦ (hsel ⟨A, hA⟩ e).trans (hr e).symm]
  · -- descent
    match d, hA with
    | 0, hA => exact (hC _).mpr (code_mem_of_spanAdm (by decide) hB hA)
    | d + 1, hA => exact (spanAdm_of_mem (code_mem_of_spanAdm (by omega) hB hA)).mono (by omega)
  · -- successor equations
    match d with
    | 0 => rfl
    | d + 1 =>
      change upperDecoderAt _ _ B A ((spanTower (initLvl H prof hS hS2 B C sel) B Cs d).Φ B
        (Cs (d + 3)) (orbitCode (d + 3) A)
          (Fin.castAdd _ ((spanTower (initLvl H prof hS hS2 B C sel) B Cs d).lad p))) = _
      rw [SpanLvl.Φ_castAdd]
      rfl

end Reading

/-! ### The two four-point tests -/

theorem spanTower_zero {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}
    (L : SpanLvl S H prof hS 2) (B : ℕ) (Cs : ℕ → Finset (Fin S.card → Label.{u})) :
    spanTower L B Cs 0 = L := rfl

theorem spanTower_succ {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}
    (L : SpanLvl S H prof hS 2) (B : ℕ) (Cs : ℕ → Finset (Fin S.card → Label.{u})) (k : ℕ) :
    spanTower L B Cs (k + 1) = (spanTower L B Cs k).next B (Cs (k + 3)) := rfl

open Classical in
/-- The catalogues of the tower of the test with `K = 1`: `k1Cat2`, `k1Cat3`, `k1Cat4` at the
grades two to four, the catalogue `ProcessRank.spanCatalogue` at the other grades. -/
noncomputable def k1Cs (k : ℕ) : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  if k = 2 then k1Cat2 else if k = 3 then k1Cat3 else if k = 4 then k1Cat4
  else spanCatalogue k2AttachmentBase.S attField k1Tops 1 16 k

theorem mem_k1Cs (k : ℕ) (R : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    R ∈ k1Cs k ↔ R ∈ spanCatalogue k2AttachmentBase.S attField k1Tops 1 16 k := by
  unfold k1Cs
  split_ifs with h2 h3 h4
  · subst h2; rw [spanCatalogue_k1_two]
  · subst h3; rw [spanCatalogue_k1_three]
  · subst h4; rw [spanCatalogue_k1_four]
  · rfl

theorem k1Cs_three : k1Cs.{u} 3 = k1Cat3 := by simp [k1Cs]

theorem k1Cs_four : k1Cs.{u} 4 = k1Cat4 := by simp [k1Cs]

open Classical in
/-- The catalogues of the tower of the test with `K = 2`. -/
noncomputable def k2Cs (k : ℕ) : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  if k = 2 then k2Cat2 else if k = 3 then k2Cat3 else if k = 4 then k2Cat4
  else spanCatalogue k2AttachmentBase.S attField k2Tops 2 16 k

theorem mem_k2Cs (k : ℕ) (R : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    R ∈ k2Cs k ↔ R ∈ spanCatalogue k2AttachmentBase.S attField k2Tops 2 16 k := by
  unfold k2Cs
  split_ifs with h2 h3 h4
  · subst h2; rw [spanCatalogue_k2_two]
  · subst h3; rw [spanCatalogue_k2_three]
  · subst h4; rw [spanCatalogue_k2_four]
  · rfl

theorem k2Cs_three : k2Cs.{u} 3 = k2Cat3 := by simp [k2Cs]

theorem k2Cs_four : k2Cs.{u} 4 = k2Cat4 := by simp [k2Cs]

/-- **The grade-four level of the tower of the test with `K = 1`** is the level of its grade-four
scheme (`ProcessRank.k1Grade4_eq`). -/
theorem k1Tower_two :
    spanTower k1Lvl2.{u} 16 k1Cs 2 = (k1Lvl2.next 16 k1Cat3).next 16 k1Cat4 := by
  rw [spanTower_succ, spanTower_succ, spanTower_zero, k1Cs_three, k1Cs_four]

/-- **The grade-four level of the tower of the test with `K = 2`.** -/
theorem k2Tower_two :
    spanTower k2Lvl2.{u} 16 k2Cs 2 = (k2Lvl2.next 16 k2Cat3).next 16 k2Cat4 := by
  rw [spanTower_succ, spanTower_succ, spanTower_zero, k2Cs_three, k2Cs_four]

/-- **The tower of the test with `K = 1` is good, embedded and readable** at the grades two to
four. -/
theorem k1Tower_good_embedded_readable (k : ℕ) (hk : k ≤ 2) :
    (spanTower k1Lvl2.{u} 16 k1Cs k).Good attField k1Tops 1 16 ∧
      (spanTower k1Lvl2.{u} 16 k1Cs k).Embedded ∧
      (spanTower k1Lvl2.{u} 16 k1Cs k).Readable attField k1Tops 1 16 :=
  ⟨spanTower_good k1Lvl2_good (by decide : 2 * 8 ≤ 16) mem_k1Cs k (by omega),
    spanTower_embedded initLvl_embedded 16 k1Cs k,
    spanTower_readable k1Lvl2_good (initLvl_readable (by decide : 2 * 8 ≤ 16)
      (fun R ↦ by rw [spanCatalogue_k1_two])) (by decide : 2 * 8 ≤ 16) mem_k1Cs k (by omega)⟩

/-- **The tower of the test with `K = 2` is good, embedded and readable** at the grades two to
four. -/
theorem k2Tower_good_embedded_readable (k : ℕ) (hk : k ≤ 2) :
    (spanTower k2Lvl2.{u} 16 k2Cs k).Good attField k2Tops 2 16 ∧
      (spanTower k2Lvl2.{u} 16 k2Cs k).Embedded ∧
      (spanTower k2Lvl2.{u} 16 k2Cs k).Readable attField k2Tops 2 16 :=
  ⟨spanTower_good k2Lvl2_good (by decide : 2 * 8 ≤ 16) mem_k2Cs k (by omega),
    spanTower_embedded initLvl_embedded 16 k2Cs k,
    spanTower_readable k2Lvl2_good (initLvl_readable (by decide : 2 * 8 ≤ 16)
      (fun R ↦ by rw [spanCatalogue_k2_two])) (by decide : 2 * 8 ≤ 16) mem_k2Cs k (by omega)⟩

set_option maxRecDepth 20000 in
/-- The labels of the grade-four scheme of the test with `K = 1` on a ladder point are the section
of its grade-four level at the attachment labels. -/
theorem k1Grade4Label_k1Lad4_eq (p : LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) :
    k1Grade4Label (k1Lad4 p) = ((k1Lvl2.next 16 k1Cat3).next 16 k1Cat4).σ
      (fun e ↦ k1AttLabel e) (((k1Lvl2.next 16 k1Cat3).next 16 k1Cat4).lad p) := by
  unfold k1Grade4Label
  rw [k1Phi4_eq k1Code4_mem]
  rfl

/-- **The labels of the completed scheme of the test with `K = 1` on the ladder points, from the
ladder reading through the tower** (`ProcessRank.tower_ladder_reading`): the statement of
`ProcessRank.exists_k1Grade4Label_k1Lad4`. -/
theorem exists_k1Grade4Label_k1Lad4_tower :
    ∃ m : K1Member.{u}, (∀ d, k1Prof m d = rankVector (fun e ↦ k1AttLabel.{u} e) d) ∧
      ∀ p, k1Grade4Label (k1Lad4 p) = posTable (fun e ↦ k1AttLabel.{u} e)
        (ladderIndex 8 k1Prof Prod.fst (ladderCeil k1Prof) m p) := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k1AttLabel e := isLawful_k1AttLabel
  have hA0 : k1AttLabel.{u} (0 : Fin 8) ≠ ⊥ := by simp [k1AttLabel, attCell, k1Left]
  set m := K1Member.ofState (hl.isLawfulBelow ((univ : Finset (Fin 4)), 1))
    (isAdmitted_k1AttLabel.mono (by decide))
  have hm : ∀ d, k1Prof m d = rankVector (fun e ↦ k1AttLabel.{u} e) d := k1Prof_ofState _ _
  have hA : SpanAdm k2AttachmentBase.{u}.S attField k1Tops 1 (2 + 2) fun e ↦ k1AttLabel e := by
    obtain ⟨-, -, -, -, hca⟩ := mem_k1Cat4.mp k1Code4_mem
    exact ⟨hl.isLawfulBelow _, k2AttachmentBase.isSelfVisible_one_of_isLawful hl,
      (isAdmitted_iff_of_le_iff (Q := fun x ↦ k1Code4.{u} (attField x))
        (P := fun x ↦ k1AttLabel.{u} (attField x)) (fun _ _ ↦ orbitCode_le_iff)
        fun _ ↦ orbitCode_eq_bot_iff).mp hca⟩
  refine ⟨m, hm, fun p ↦ ?_⟩
  have h := tower_ladder_reading (hS := k2AttachmentBase.noFull) (hS2 := attachment_not_le)
    (by decide : 2 * 8 ≤ 16) (fun R ↦ by rw [spanCatalogue_k1_two])
    k1Grade2_controllerHyps.2.1 k1Cs m p 2 hA hm ⟨(0 : Fin 8), hA0⟩
  rw [k1Tower_two] at h
  exact (k1Grade4Label_k1Lad4_eq p).trans h

end VaughtConjecture.ProcessRank
