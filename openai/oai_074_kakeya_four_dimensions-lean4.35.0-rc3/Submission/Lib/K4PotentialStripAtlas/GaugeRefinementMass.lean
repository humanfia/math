/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GaugeRefinementMass.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- Literal whole-row certificates in the fixed finite palette cover the
original source by the ACTUAL priority parents, with no palette-count loss. -/
theorem source_mass_le_parents {α : Type} {W T m M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (S : α → Set Event) (hS : ∀ b, S b ⊆ (p b).incidences)
    (hcert : ∀ b x, x ∈ S b → ∃ i : Fin 2, ∃ c ∈ codes,
      x.1 ∈ CoarsePlaneAssignments.assignment
        (PlaneTemplateRefinement.nativeFrame (gauge (p b) i)) (P b i) q slope (ε b i) K c)
    (μ : Measure Event) (b : α) :
    μ (S b) ≤ ∑ i, μ (parent p P q slope ε K codes (b, i)).incidences := by
  rw [sum_parent_measure p P q hP slope ε K codes
    (fun b => (hold b).2.2.2.2.2.2.1) (fun b => (hold b).2.2.2.2.2.2.2.1)]
  apply measure_mono
  intro x hx
  have hxold := hS b hx
  have hline := ((hold b).2.2.2.2.2.2.2.2.2.2.1 x hxold).2.1
  obtain ⟨i, c, hc, hgood⟩ := hcert b x hx
  let ci : Fin codes.card := codes.equivFin ⟨c, hc⟩
  have hdecode : PlaneTemplateRefinement.decode codes ci = c := by
    exact congrArg Subtype.val (codes.equivFin.symm_apply_apply ⟨c, hc⟩)
  let j : Fin (2 * codes.card) := finProdFinEquiv (i, ci)
  have hsplit : split codes j = (i, ci) := finProdFinEquiv.symm_apply_apply (i, ci)
  refine ⟨hxold, mem_iUnion.mpr ⟨j, ?_⟩⟩
  change x.1 ∈ (p b).trajectories ∩ CoarsePlaneAssignments.assignment
    (PlaneTemplateRefinement.nativeFrame (gauge (p b) (split codes j).1))
    (P b (split codes j).1) q slope (ε b (split codes j).1) K
    (PlaneTemplateRefinement.decode codes (split codes j).2)
  rw [hsplit, hdecode]
  exact ⟨hline, hgood⟩

/-- The complete original weighted source survives the actual two-gauge
velocity and midpoint refinement. All denominators and world laws are the
original ones; no factor for the number of codes or bins appears. -/
theorem source_mass_le_refined {α : Type} [Fintype α]
    {W T m M D Mg Dg : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K U : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ)
    (holdG : ∀ a, (parent p P q slope ε K codes a).Valid N Mg Dg κ depth B E)
    (hK : 0 < K) (hU : 0 ≤ U) (hbins : κ ≤ (bins : ℝ) * K⁻¹)
    (hvel : ∀ b i l, l ∈ (p b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame (gauge (p b) i)).normTraj l).2 3| ≤ U)
    (S : α → Set Event) (hS : ∀ b, S b ⊆ (p b).incidences)
    (hcert : ∀ b x, x ∈ S b → ∃ i : Fin 2, ∃ c ∈ codes,
      x.1 ∈ CoarsePlaneAssignments.assignment
        (PlaneTemplateRefinement.nativeFrame (gauge (p b) i)) (P b i) q slope (ε b i) K c)
    (ω : Fin W → ℝ) (μ : Fin W → Measure Event) :
    (∑ b, ENNReal.ofReal (ω (p b).world) * μ (p b).world (S b)) ≤
      ∑ a : (refinement (α := α) K U codes bins).Label,
        ENNReal.ofReal (ω (parent p P q slope ε K codes a.1).world) *
          μ (parent p P q slope ε K codes a.1).world
            ((refinement K U codes bins).incidence (parent p P q slope ε K codes) a) := by
  let d := refinement (α := α) K U codes bins
  rw [d.sum_weighted_incidence (parent p P q slope ε K codes) holdG
    (inv_pos.mpr hK) (fun _ _ => CoarsePlaneAssignments.norm_normal _ _) hbins]
  dsimp only [d]
  simp_rw [coveredIncidences_eq p P q slope ε K U codes bins hK hU hvel]
  rw [Fintype.sum_prod_type]
  simp only [parent_world, ← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul' le_rfl
    (source_mass_le_parents p hold P q hP slope ε K codes S hS hcert (μ (p b).world) b)

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
