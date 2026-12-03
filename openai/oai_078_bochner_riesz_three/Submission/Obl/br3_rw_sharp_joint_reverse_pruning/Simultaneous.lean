/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Simultaneous.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CellGraph
import Submission.Obl.br3_critical_sparse_of_kt.Finite

/-!
# Deleting rich cells at several meshes

Deletion is charged to the original fine incidence graph. No regularity of
the remaining rows is assumed or asserted.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Pruning

variable {X Y B I : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq B] [DecidableEq I]

/-- Keep an assigned line only if none of its specified cells was deleted. -/
noncomputable def avoidCells (K : Finset I) (T : X → Finset Y)
    (label : I → Y → B) (bad : I → Finset B) (x : X) : Finset Y :=
  (T x).filter (fun l => ∀ k ∈ K, label k l ∉ bad k)

theorem avoidCells_subset (K : Finset I) (T : X → Finset Y)
    (label : I → Y → B) (bad : I → Finset B) (x : X) :
    avoidCells K T label bad x ⊆ T x := filter_subset _ _

/-- A union bound counts each deleted fine edge at most once on the left. -/
theorem avoidCells_card_loss (K : Finset I) (T : X → Finset Y)
    (label : I → Y → B) (bad : I → Finset B) (x : X) :
    (T x).card ≤ (avoidCells K T label bad x).card +
      ∑ k ∈ K, ((T x).filter (fun l => label k l ∈ bad k)).card := by
  classical
  let keep : Y → Prop := fun l => ∀ k ∈ K, label k l ∉ bad k
  have hsub : (T x).filter (fun l => ¬ keep l) ⊆
      K.biUnion (fun k => (T x).filter (fun l => label k l ∈ bad k)) := by
    intro l hl
    obtain ⟨hlT, hlbad⟩ := mem_filter.mp hl
    dsimp [keep] at hlbad
    push Not at hlbad
    obtain ⟨k, hk, hkl⟩ := hlbad
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hlT, hkl⟩⟩
  have hloss := (card_le_card hsub).trans card_biUnion_le
  have hpartition := card_filter_add_card_filter_not (s := T x) keep
  change (T x).card ≤ ((T x).filter keep).card + _
  omega

/-- Sum the deleted fractions in their original incidence populations. -/
theorem avoidCells_mass {P : Finset X} {m : ℕ} (K : Finset I)
    (T : X → Finset Y) (label : I → Y → B) (bad : I → Finset B)
    (loss : I → ℝ) (hcard : ∀ x ∈ P, (T x).card = m)
    (hmass : ∀ k ∈ K,
      (∑ x ∈ P, (((T x).filter (fun l => label k l ∈ bad k)).card : ℝ)) ≤
        loss k * (P.card : ℝ) * m) :
    (1 - ∑ k ∈ K, loss k) * (P.card : ℝ) * m ≤
      ∑ x ∈ P, ((avoidCells K T label bad x).card : ℝ) := by
  classical
  have htotal : (P.card : ℝ) * m ≤
      (∑ x ∈ P, ((avoidCells K T label bad x).card : ℝ)) +
        ∑ k ∈ K, ∑ x ∈ P,
          (((T x).filter (fun l => label k l ∈ bad k)).card : ℝ) := by
    calc
      _ = ∑ x ∈ P, ((T x).card : ℝ) := by
        symm
        calc
          _ = ∑ _x ∈ P, (m : ℝ) := sum_congr rfl (fun x hx => by rw [hcard x hx])
          _ = _ := by simp
      _ ≤ ∑ x ∈ P, (((avoidCells K T label bad x).card : ℝ) +
          ∑ k ∈ K, (((T x).filter (fun l => label k l ∈ bad k)).card : ℝ)) := by
        apply sum_le_sum
        intro x _
        exact_mod_cast avoidCells_card_loss K T label bad x
      _ = _ := by rw [sum_add_distrib, sum_comm]
  have hsum := sum_le_sum hmass
  have heq : (∑ k ∈ K, loss k * (P.card : ℝ) * m) =
      (∑ k ∈ K, loss k) * (P.card : ℝ) * m := by rw [sum_mul, sum_mul]
  rw [heq] at hsum
  nlinarith

/-- Exact occupied-cell populations preserve the same deleted fraction
when coarse assigned edges are replaced by fine assigned edges. -/
theorem fine_mass_of_coarse_mass {P : Finset X} {T : X → Finset X}
    {label : X → B} {m : ℕ} {q : ℝ}
    (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => label z = label l)).card =
        ((T y).filter (fun z => label z = label l')).card)
    {x₀ : X} (hx₀ : x₀ ∈ P) (H : Finset B)
    (hmass : (∑ x ∈ P, ((((T x).image label) ∩ H).card : ℝ)) ≤
      q * (P.card : ℝ) * ((T x₀).image label).card) :
    (∑ x ∈ P, (((T x).filter (fun l => label l ∈ H)).card : ℝ)) ≤
      q * (P.card : ℝ) * m := by
  classical
  obtain ⟨p, F, hp, hF, hmF, hcount, hpop, _⟩ :=
    exists_common_cell_data hP hm hcard hreg
  have hrow x (hx : x ∈ P) :
      ((T x).filter (fun l => label l ∈ H)).card = (((T x).image label) ∩ H).card * p := by
    have hh := Submission.Obl.br3_critical_sparse_of_kt.filter_image_card_mul
      (T x) label (fun b => b ∈ H) p (fun b hb =>
        hpop b x (mem_filter.mpr ⟨hx, hb⟩))
    simpa only [filter_mem_eq_inter] using hh
  calc
    _ = (∑ x ∈ P, ((((T x).image label) ∩ H).card : ℝ)) * p := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [hrow x hx, Nat.cast_mul]
    _ ≤ (q * (P.card : ℝ) * ((T x₀).image label).card) * p :=
      mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg p)
    _ = _ := by rw [hcount x₀ hx₀, hmF, Nat.cast_mul]; ring

/-- Bound a retained cell by its original supporting rows and the original
per-row cell cap. This also applies to a graph with nonuniform row degrees. -/
theorem retained_cell_mass_le {P : Finset X} {T G : X → Finset Y}
    (label : Y → B) (b : B) {M : ℝ}
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hcap : ∀ x ∈ tubeSupport P T label b,
      (((T x).filter (fun l => label l = b)).card : ℝ) ≤ M) :
    (∑ x ∈ P, (((G x).filter (fun l => label l = b)).card : ℝ)) ≤
      ((tubeSupport P T label b).card : ℝ) * M := by
  classical
  have hzero x (hx : x ∈ P) (hnot : x ∉ tubeSupport P T label b) :
      (G x).filter (fun l => label l = b) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro l hl hlb
    exact hnot (mem_filter.mpr ⟨hx, mem_image.mpr ⟨l, hGT x hx hl, hlb⟩⟩)
  calc
    _ = ∑ x ∈ tubeSupport P T label b,
        (((G x).filter (fun l => label l = b)).card : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hnot
      rw [hzero x hx hnot, card_empty, Nat.cast_zero]
    _ ≤ ∑ _x ∈ tubeSupport P T label b, M := by
      apply sum_le_sum
      intro x hx
      have hxP : x ∈ P := (mem_filter.mp hx).1
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hGT x hxP)))).trans
        (hcap x hx)
    _ = _ := by simp

/-- Retaining a fraction of the fine edges forces at least that fraction
of the original coarse edges to meet the retained line union. -/
theorem coarse_mass_of_retained_fine_mass {P : Finset X} {T G : X → Finset X}
    {label : X → B} {m : ℕ} {q : ℝ}
    (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => label z = label l)).card =
        ((T y).filter (fun z => label z = label l')).card)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hmass : q * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((G x).card : ℝ))
    {x₀ : X} (hx₀ : x₀ ∈ P) :
    q * (P.card : ℝ) * ((T x₀).image label).card ≤
      ∑ x ∈ P, ((((T x).image label) ∩ ((P.biUnion G).image label)).card : ℝ) := by
  classical
  obtain ⟨p, F, hp, hF, hmF, hcount, hpop, _⟩ :=
    exists_common_cell_data hP hm hcard hreg
  let H := (P.biUnion G).image label
  have hrow x (hx : x ∈ P) :
      (G x).card ≤ (((T x).image label) ∩ H).card * p := by
    calc
      _ = ∑ b ∈ (G x).image label, ((G x).filter (fun l => label l = b)).card :=
        card_eq_sum_card_image label (G x)
      _ ≤ ∑ _b ∈ (G x).image label, p := by
        apply sum_le_sum
        intro b hb
        have hbT : b ∈ (T x).image label := image_subset_image (hGT x hx) hb
        have hpT := hpop b x (mem_filter.mpr ⟨hx, hbT⟩)
        exact (card_le_card (filter_subset_filter _ (hGT x hx))).trans hpT.le
      _ = ((G x).image label).card * p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (by
        intro b hb
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
        exact mem_inter.mpr ⟨mem_image_of_mem label (hGT x hx hl),
          mem_image_of_mem label (mem_biUnion.mpr ⟨x, hx, hl⟩)⟩))
  have htotal : (∑ x ∈ P, ((G x).card : ℝ)) ≤
      (∑ x ∈ P, ((((T x).image label) ∩ H).card : ℝ)) * p := by
    rw [sum_mul]
    exact sum_le_sum (fun x hx => by exact_mod_cast hrow x hx)
  rw [hcount x₀ hx₀]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < p)).mp
  have htotal' := hmass.trans htotal
  rw [hmF, Nat.cast_mul] at htotal'
  nlinarith

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
