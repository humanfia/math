/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/CellGraph.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness

/-!
# The actual incidence graph over coarse tube cells

The support of a tube cell records every point whose attached family meets
that cell. Different points need not have the same occupied tube cells.
The exact identities below keep their supporting populations when local
estimates are summed.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {X Y B : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq B]

/-- Points with an actual attached incidence in the specified tube cell. -/
def tubeSupport (P : Finset X) (T : X → Finset Y) (q : Y → B) (b : B) : Finset X :=
  P.filter (fun x => b ∈ (T x).image q)

/-- All actual lines in one coarse tube cell of the union. -/
def unionCell (P : Finset X) (T : X → Finset Y) (q : Y → B) (b : B) : Finset Y :=
  (P.biUnion T).filter (fun l => q l = b)

/-- The lines of one attached family in a specified coarse tube cell. -/
def attachedCell (T : X → Finset Y) (q : Y → B) (x : X) (b : B) : Finset Y :=
  (T x).filter (fun l => q l = b)

theorem mem_tubeSupport {P : Finset X} {T : X → Finset Y} {q : Y → B}
    {b : B} {x : X} :
    x ∈ tubeSupport P T q b ↔ x ∈ P ∧ ∃ l ∈ T x, q l = b := by
  simp only [tubeSupport, mem_filter, mem_image]

/-- Restricting to a union cell keeps exactly the original attached cell. -/
theorem attachedCell_eq_inter {P : Finset X} {T : X → Finset Y} {q : Y → B}
    {x : X} (hx : x ∈ P) (b : B) :
    attachedCell T q x b = T x ∩ unionCell P T q b := by
  ext l
  simp only [attachedCell, unionCell, mem_filter, mem_inter]
  constructor
  · rintro ⟨hl, hq⟩
    exact ⟨hl, mem_biUnion.mpr ⟨x, hx, hl⟩, hq⟩
  · tauto

/-- The population assumption is used only at cells actually met by the
family. This gives the exact degree in each restricted incidence graph. -/
theorem attachedCell_card {P : Finset X} {T : X → Finset Y} {q : Y → B} {p : ℕ}
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun z => q z = q l)).card = p)
    {x : X} {b : B} (hx : x ∈ tubeSupport P T q b) :
    (attachedCell T q x b).card = p := by
  obtain ⟨hxP, l, hl, rfl⟩ := mem_tubeSupport.mp hx
  exact hpop x hxP l hl

/-- The total number of point/coarse-tube incidences is the sum of the
actual occupied counts of the attached families. -/
theorem sum_tubeSupport_card (P : Finset X) (T : X → Finset Y) (q : Y → B) :
    (∑ b ∈ (P.biUnion T).image q, (tubeSupport P T q b).card) =
      ∑ x ∈ P, ((T x).image q).card := by
  classical
  let labels := (P.biUnion T).image q
  have hsub x (hx : x ∈ P) : (T x).image q ⊆ labels := by
    exact image_subset_image (subset_biUnion_of_mem T hx)
  calc
    _ = ∑ b ∈ labels, ∑ x ∈ P, if b ∈ (T x).image q then (1 : ℕ) else 0 := by
      simp [tubeSupport, labels]
    _ = ∑ x ∈ P, ∑ b ∈ labels, if b ∈ (T x).image q then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      simp only [sum_boole, Nat.cast_id]
      congr 1
      ext b
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hb => hsub x hx hb)

/-- Common occupied counts factor the coarse incidence total, even though
the actual occupied cell sets may vary with the supporting point. -/
theorem sum_tubeSupport_card_of_uniform (P : Finset X) (T : X → Finset Y)
    (q : Y → B) (f : ℕ) (hcount : ∀ x ∈ P, ((T x).image q).card = f) :
    (∑ b ∈ (P.biUnion T).image q, (tubeSupport P T q b).card) = P.card * f := by
  rw [sum_tubeSupport_card]
  calc
    _ = ∑ _x ∈ P, f := sum_congr rfl hcount
    _ = _ := by simp

/-- The union cells are disjoint and exhaust the actual union. -/
theorem sum_unionCell_card (P : Finset X) (T : X → Finset Y) (q : Y → B) :
    (∑ b ∈ (P.biUnion T).image q, (unionCell P T q b).card) = (P.biUnion T).card :=
  (card_eq_sum_card_image q (P.biUnion T)).symm

/-- All restricted incidence graphs retain their exact attached degree;
the sum counts every assigned fine incidence once. -/
theorem sum_local_assigned_card {P : Finset X} {T : X → Finset Y} {q : Y → B}
    {f p m : ℕ} (hcount : ∀ x ∈ P, ((T x).image q).card = f)
    (hfactor : f * p = m) :
    (∑ b ∈ (P.biUnion T).image q, (tubeSupport P T q b).card * p) = P.card * m := by
  rw [← sum_mul, sum_tubeSupport_card_of_uniform P T q f hcount, mul_assoc, hfactor]

/-- Without any regularity assumption, the actual attached populations in
all restricted graphs partition the original assigned fine incidences. -/
theorem sum_attachedCell_card (P : Finset X) (T : X → Finset Y) (q : Y → B) :
    (∑ b ∈ (P.biUnion T).image q, ∑ x ∈ tubeSupport P T q b,
      (attachedCell T q x b).card) = ∑ x ∈ P, (T x).card := by
  classical
  have hinner b : (∑ x ∈ tubeSupport P T q b, (attachedCell T q x b).card) =
      ∑ x ∈ P, (attachedCell T q x b).card := by
    apply sum_subset (filter_subset _ _)
    intro x hx hnot
    have hn : b ∉ (T x).image q := fun hb => hnot (mem_filter.mpr ⟨hx, hb⟩)
    have he : attachedCell T q x b = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro l hl heq
      exact hn (mem_image.mpr ⟨l, hl, heq⟩)
    rw [he, card_empty]
  simp_rw [hinner]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact (card_eq_sum_card_fiberwise (s := T x) (f := q) (t := (P.biUnion T).image q)
    (fun l hl => mem_image_of_mem q (mem_biUnion.mpr ⟨x, hx, hl⟩))).symm

/-- Any relation containing all original assigned edges dominates the
assigned incidence total when counted over the actual coarse tube graphs.
This also provides the bounded-small-K case of coarse high-low. -/
theorem assigned_le_tube_relation (P : Finset X) (T : X → Finset Y) (q : Y → B)
    (R : X → Y → Prop) [DecidableRel R]
    (hR : ∀ x ∈ P, ∀ l ∈ T x, R x l) :
    (∑ x ∈ P, (T x).card) ≤
      ∑ b ∈ (P.biUnion T).image q, ∑ x ∈ tubeSupport P T q b,
        ((unionCell P T q b).filter (R x)).card := by
  classical
  rw [← sum_attachedCell_card P T q]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro l hl
  obtain ⟨hlT, hlq⟩ := mem_filter.mp hl
  have hxP := (mem_tubeSupport.mp hx).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hxP, hlT⟩, hlq⟩,
    hR x hxP l hlT⟩

/-- Local bounds can be summed with their full point-support multiplicity.
The local coefficient may depend arbitrarily on the actual tube cell. -/
theorem union_lower_of_local_bounds (P : Finset X) (T : X → Finset Y) (q : Y → B)
    (w : B → ℝ)
    (hlocal : ∀ b ∈ (P.biUnion T).image q,
      w b * (tubeSupport P T q b).card ≤ ((unionCell P T q b).card : ℝ)) :
    (∑ b ∈ (P.biUnion T).image q, w b * (tubeSupport P T q b).card) ≤
      ((P.biUnion T).card : ℝ) := by
  calc
    _ ≤ ∑ b ∈ (P.biUnion T).image q, ((unionCell P T q b).card : ℝ) := sum_le_sum hlocal
    _ = _ := by exact_mod_cast sum_unionCell_card P T q

/-- Cauchy--Schwarz retains the total actual coarse incidence population,
and hence the full common occupied fibre count. -/
theorem tubeSupport_second_moment (P : Finset X) (T : X → Finset Y) (q : Y → B)
    (f : ℕ) (hcount : ∀ x ∈ P, ((T x).image q).card = f) :
    ((P.card : ℝ) * f) ^ 2 ≤ (((P.biUnion T).image q).card : ℝ) *
      ∑ b ∈ (P.biUnion T).image q, ((tubeSupport P T q b).card : ℝ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (P.biUnion T).image q) (f := fun b => ((tubeSupport P T q b).card : ℝ))
  have heq : (∑ b ∈ (P.biUnion T).image q, ((tubeSupport P T q b).card : ℝ)) =
      (P.card : ℝ) * f := by
    exact_mod_cast sum_tubeSupport_card_of_uniform P T q f hcount
  rwa [heq] at h

/-- Extract the positive common cell population and the positive common
occupied count from the exact regularity premise. All subsequent restricted
graphs have that cell population as their exact attached degree. -/
theorem exists_common_cell_data {P : Finset X} {T : X → Finset Y} {q : Y → B}
    {m : ℕ} (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q z = q l)).card =
        ((T y).filter (fun z => q z = q l')).card) :
    ∃ p f : ℕ, 0 < p ∧ 0 < f ∧ m = f * p ∧
      (∀ x ∈ P, ((T x).image q).card = f) ∧
      (∀ b : B, ∀ x ∈ tubeSupport P T q b, (attachedCell T q x b).card = p) ∧
      (∑ b ∈ (P.biUnion T).image q, (tubeSupport P T q b).card) = P.card * f := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP
  have hnon x (hx : x ∈ P) : (T x).Nonempty :=
    card_pos.mp (by rw [hcard x hx]; exact hm)
  obtain ⟨l₀, hl₀⟩ := hnon x₀ hx₀
  let p := ((T x₀).filter (fun z => q z = q l₀)).card
  let f := ((T x₀).image q).card
  have hp : 0 < p := card_pos.mpr ⟨l₀, mem_filter.mpr ⟨hl₀, rfl⟩⟩
  have hf : 0 < f := card_pos.mpr ((hnon x₀ hx₀).image q)
  have hpop x (hx : x ∈ P) l (hl : l ∈ T x) :
      ((T x).filter (fun z => q z = q l)).card = p := hreg x hx x₀ hx₀ l hl l₀ hl₀
  have hfactor : m = f * p := by
    rw [← hcard x₀ hx₀]
    exact Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
      (T x₀) q l₀ hl₀ (fun l hl => hpop x₀ hx₀ l hl)
  have hcount x (hx : x ∈ P) : ((T x).image q).card = f := by
    exact image_card_eq_of_common_population (hnon x hx) (hnon x₀ hx₀)
      ((hcard x hx).trans (hcard x₀ hx₀).symm)
      (hreg x hx x hx) (hreg x₀ hx₀ x₀ hx₀) (hreg x hx x₀ hx₀)
  exact ⟨p, f, hp, hf, hfactor, hcount,
    fun _ _ hx => attachedCell_card hpop hx,
    sum_tubeSupport_card_of_uniform P T q f hcount⟩

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
