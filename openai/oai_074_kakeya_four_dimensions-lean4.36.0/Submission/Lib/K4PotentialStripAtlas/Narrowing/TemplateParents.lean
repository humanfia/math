/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/Narrowing/TemplateParents.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripAtlas

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4XInterface Submission.Lib.K4FinitePlankAtlases
open scoped BigOperators

noncomputable section

/-- A whole-trajectory plane predicate is selected before midpoint bins.
Priority is among these actual predicates, rather than among velocity strips
that need not carry the plane certificate. -/
def templateParent {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ))) (a : α × Fin m) : StripParent W T where
  world := (p a.1).world
  timeIndex := (p a.1).timeIndex
  center := (p a.1).center
  velocity := (p a.1).velocity
  frame := (p a.1).frame
  test := (p a.1).test
  trajectories := firstAssignment (S a.1) a.2
  incidences := (p a.1).incidences ∩ Prod.fst ⁻¹' firstAssignment (S a.1) a.2

theorem templateParent_subset {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ)))
    (hS : ∀ b i, S b i ⊆ (p b).trajectories) (a : α × Fin m) :
    (templateParent p S a).trajectories ⊆ (p a.1).trajectories := by
  intro l hl
  exact hS a.1 a.2 hl.1

theorem templateParent_disjoint {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ)))
    (hS : ∀ b i, S b i ⊆ (p b).trajectories)
    (hdisj : ∀ b b', b ≠ b' → (p b).world = (p b').world →
      (p b).timeIndex = (p b').timeIndex → Disjoint (p b).trajectories (p b').trajectories)
    {a a' : α × Fin m} (hne : a ≠ a')
    (hw : (templateParent p S a).world = (templateParent p S a').world)
    (ht : (templateParent p S a).timeIndex = (templateParent p S a').timeIndex) :
    Disjoint (templateParent p S a).trajectories (templateParent p S a').trajectories := by
  by_cases hb : a.1 = a'.1
  · have hi : a.2 ≠ a'.2 := fun h => hne (Prod.ext hb h)
    change Disjoint (firstAssignment (S a.1) a.2) (firstAssignment (S a'.1) a'.2)
    rw [← hb]
    exact firstAssignment_disjoint _ hi
  · exact (hdisj a.1 a'.1 hb hw ht).mono
      (templateParent_subset p S hS a) (templateParent_subset p S hS a')

/-- Arbitrary finite polynomial plane predicates retain linear atom count
under the whole-trajectory priority rule. -/
theorem templateParent_assignment_format {α : Type} {W T m Ds : ℕ} {H : ℝ}
    (p : α → StripParent W T) (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ)))
    (hfmt : ∀ b i copy, gfmt 6 H Ds {z | (copy, z) ∈ S b i})
    (a : α × Fin m) (copy : ℕ) :
    gfmt 6 ((m : ℝ) * H) Ds {z | (copy, z) ∈ (templateParent p S a).trajectories} := by
  have hh := Submission.Lib.K4ScalarCoreTools.Finalization.fmt_rule_uniform
    (fun i : Fin m => {z | (copy, z) ∈ S a.1 i}) H (fun i => hfmt a.1 i copy)
    (fun t => t a.2 ∧ ∀ j, j < a.2 → ¬t j)
  change gfmt 6 ((Fintype.card (Fin m) : ℝ) * H) Ds
    {z | (copy, z) ∈ S a.1 a.2 ∧ ∀ j, j < a.2 → (copy, z) ∉ S a.1 j} at hh
  simpa only [Fintype.card_fin, templateParent, firstAssignment, Set.mem_ofPred_eq] using hh

/-- The original native polynomial and whole block survive the formatted
plane restriction. The original law is not normalized or changed. -/
theorem templateParent_valid {α : Type} {W T m M M' D Ds : ℕ} {N κ depth H : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)}
    (p : α → StripParent W T) (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ)))
    (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (hN : 1 ≤ N) (hM : M ≤ M') (hκ : 0 < κ) (hB : ∀ w, 0 ≤ B w)
    (hS : ∀ b i, S b i ⊆ (p b).trajectories)
    (hSm : ∀ b i, MeasurableSet (S b i))
    (hfmt : ∀ b i copy, gfmt 6 H Ds {z | (copy, z) ∈ S b i})
    (hbudget : N ^ M + (m : ℝ) * H ≤ N ^ M') (a : α × Fin m) :
    (templateParent p S a).Valid N M' (max D Ds) κ depth B E := by
  have hA : MeasurableSet (firstAssignment (S a.1) a.2) :=
    measurableSet_firstAssignment _ (hSm a.1) a.2
  have hF : MeasurableSet (p a.1).incidences := (hold a.1).2.2.2.2.2.2.2.1
  have hFA : ∀ copy, gfmt 6 ((m : ℝ) * H) Ds
      {z | (copy, z) ∈ firstAssignment (S a.1) a.2} :=
    templateParent_assignment_format p S hfmt a
  have hAm : (m : ℝ) * H ≤ N ^ M' := by
    have hpow : (0 : ℝ) ≤ N ^ M := by positivity
    linarith
  have hfmt' (copy : ℕ) :
      gfmt 6 (N ^ M') (max D Ds) {z | (copy, z) ∈ firstAssignment (S a.1) a.2} ∧
      gfmt 7 (N ^ M') (max D Ds) {z : Fin 7 → ℝ |
        ((copy, fun i : Fin 6 => z i.castSucc), z 6) ∈
          ((p a.1).incidences ∩ Prod.fst ⁻¹' firstAssignment (S a.1) a.2)} := by
    refine ⟨gfmt_mono hAm (le_max_right _ _) (hFA copy), ?_⟩
    have hLift := Submission.Lib.K4PotentialStripAtlas.affine_format_preimage
      (hFA copy) (fun i : Fin 6 => (MvPolynomial.X i.castSucc : MvPolynomial (Fin 7) ℝ))
      (fun _ => by simp)
    have hOld := ((hold a.1).2.2.2.2.2.2.2.2.1 copy).2
    have h := gfmt_inter hOld hLift
    have hdeg : max D (1 * Ds) = max D Ds := by simp
    apply gfmt_mono hbudget (le_of_eq hdeg)
    convert h using 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, MvPolynomial.eval_X]
  have hm := gchart_mono (hold a.1) hN hM (le_max_left D Ds) hκ le_rfl (hB _) (fun _ => True.intro)
  apply gchart_restrict hm (templateParent_subset p S hS a) inter_subset_left
    (fun _ h => h.2) hA (hF.inter (hA.preimage measurable_fst)) hfmt' True.intro

/-- Priority plane templates retain EXACTLY the original mass of their
covered trajectories. There is no posterior denominator or template-count
loss in this identity. -/
theorem sum_templateParent_incidence_measure {α : Type} {W T m : ℕ}
    (p : α → StripParent W T) (S : α → Fin m → Set (ℕ × (Fin 6 → ℝ)))
    (hSm : ∀ b i, MeasurableSet (S b i)) (hFm : ∀ b, MeasurableSet (p b).incidences)
    (μ : Measure ((ℕ × (Fin 6 → ℝ)) × ℝ)) (b : α) :
    (∑ i, μ (templateParent p S (b, i)).incidences) =
      μ ((p b).incidences ∩ Prod.fst ⁻¹' (⋃ i, S b i)) := by
  classical
  have hUnion : (⋃ i : Fin m, (templateParent p S (b, i)).incidences) =
      (p b).incidences ∩ Prod.fst ⁻¹' (⋃ i, S b i) := by
    change (⋃ i, (p b).incidences ∩ Prod.fst ⁻¹' firstAssignment (S b) i) = _
    rw [← Set.inter_iUnion, ← Set.preimage_iUnion, iUnion_firstAssignment]
  rw [← hUnion, measure_iUnion]
  · exact (tsum_fintype _).symm
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (firstAssignment_disjoint (S b) hij) hx.2 hy.2
  · intro i
    exact (hFm b).inter
      ((measurableSet_firstAssignment _ (hSm b) i).preimage measurable_fst)

end

end Submission.Lib.K4PotentialStripAtlas.Narrowing
