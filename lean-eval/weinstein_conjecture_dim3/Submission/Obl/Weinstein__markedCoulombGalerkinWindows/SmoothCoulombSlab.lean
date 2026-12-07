-- Adapted from this LOT tree, o070/x0171 at deb4397, SmoothCoulombSlab.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, SmoothCoulombSlab.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, SmoothCoulombSlab.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ExactCoulombSource
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalCoulombSlab
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombRows
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderField
import Submission.Obl.Weinstein__perturbedRampUpperLimit.SpatialPath

/-! # Graph control of a smooth Coulomb solution in its physical gauge -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "S" => onSmooth g scalarBlock

local instance : (exactConnections g).HasOrthogonalProjection := by
  let : CompleteSpace (exactConnections g) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat]
    using congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) e

/-- The exact-gradient column is independent of the reference connection. -/
theorem reference_scalar_column (v : Domain g) : A (S v) = referenceHessian g (S v) := by
  apply field_injective g
  funext x
  rw [CoulombAction.reference_rows,referenceHessian_blocks]
  refine Prod.ext (by rfl) (Prod.ext ?_ (by rfl))
  have dh := (reference_solves g h).2.2.1 x
  change g.frame.dirac (g.frame.components h) (fun _ => (0 : Spinor)) x = 0 at dh
  have dz := (reference_solves g (0 : OneForm I (M := M))).2.2.1 x
  change g.frame.dirac (fun _ _ => 0) (fun _ => (0 : Spinor)) x = 0 at dz
  exact dh.trans dz.symm

/-- At the perturbed reference the Coulomb linear term still has no exact
connection component, because its connection row is the same curl. -/
theorem exactProjection_reference (u : Domain g) (s : ∀ y, (field g u y).2.2 = 0) :
    exactProjection g (smoothAsLp g (A u)) = 0 := by
  apply exactProjection_coclosed
  have forms : (fun y => (field g (A u) y).1) = fun y => (field g (referenceHessian g u) y).1 := by
    funext y
    rw [CoulombAction.reference_rows,referenceHessian_blocks]
  rw [forms]
  exact reference_coclosed g u s

private theorem quadratic_at_test (u : Domain g) :
    graphBilinear g h₀ 0 1 quadraticFiber (G u) (G u) = smoothAsLp g (quadraticDomain g u) := by
  apply Lp.ext
  filter_upwards [graphBilinear_test g h₀ 0 1 quadraticFiber u u,smoothAsLp_ae g (quadraticDomain g u)] with x hx hu
  rw [hx,hu]
  exact (fiberEquiv.apply_symm_apply _).symm

/-- A bound for every smooth path satisfying the actual based scalar equation
on a normalized slab. Only the external field needs a Lipschitz bound. -/
theorem smooth_graph_bound (spinCap fieldCap speed : ℝ≥0) :
    ∃ R : ℝ, ∀ (u z : ℝ → Domain g) (β : ℝ → SectionL2 g),
      Continuous (fun t => G (u t)) → LipschitzWith speed β →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t, HasDerivAt (fun s => smoothAsLp g (u s))
        (-(smoothAsLp g (A (u t)) + (smoothAsLp g (quadraticDomain g (u t)) + β t) +
          smoothAsLp g (A (S (z t))) +
          σ (smoothAsL4 g (u t)) (smoothAsLp g (A (S (z t)))))) t) →
      (∀ t, |t| ≤ 1 → ‖u t‖ ≤ fieldCap ∧ ‖β t‖ ≤ fieldCap ∧
        ∀ x, ‖(field g (u t) x).2.1‖ ≤ spinCap) → ‖G (u 0)‖ ≤ R := by
  let C := (exactConnections g)ᗮ.starProjection
  let P := exactProjection g
  obtain ⟨b⟩ := hessian_resolution_of_weak_eigen g h₀ 0 1
    (fun e _ he => weakEigen_smooth_rep g 0 _ 1 e h₀ he)
  obtain ⟨R,est⟩ := physical_graph_bound g h₀ 0 1 b (fun _ => C) (fun _ => P)
    (fun _ => Submodule.starProjection_norm_le _) (fun _ => Submodule.starProjection_norm_le _)
    spinCap fieldCap speed
  refine ⟨R,?_⟩
  intro u z β cu lip scalar div vel bd
  let v (t : ℝ) := G (u t)
  let Q := graphBilinear g h₀ 0 1 quadraticFiber
  let H (t : ℝ) := Q (v t) (v t) + β t
  let f (t : ℝ) := H t - P (H t) - σ (L (v t)) (P (H t))
  have cH : Continuous H := ((Q.continuous.comp cu).clm_apply cu).add lip.continuous
  have cf : Continuous f := (cH.sub (P.continuous.comp cH)).sub
    (((σ).continuous.comp ((L).continuous.comp cu)).clm_apply (P.continuous.comp cH))
  have V (t : ℝ) : J (v t) = smoothAsLp g (u t) :=
    (graphValue_test g h₀ 0 1 _).trans (physicalEquiv_coe g _)
  have Tt (t : ℝ) : T (v t) = smoothAsLp g (A (u t)) :=
    (graphAction_test g h₀ 0 1 _).trans (physicalEquiv_coe g _)
  have Lv (t : ℝ) : L (v t) = smoothAsL4 g (u t) := graphL4_test g h₀ 0 1 _
  have Ht (t : ℝ) : H t = smoothAsLp g (quadraticDomain g (u t)) + β t := by
    exact congrArg (fun x => x + β t) (quadratic_at_test g h (u t))
  have flow := projected_velocity g h₀ 0 1 (fun t => L (v t))
    (fun t => J (v t)) (fun t => T (v t)) H (fun t => smoothAsLp g (A (S (z t))))
    (fun t => (congrArg P (V t)).trans (exactProjection_coclosed g _ (div t)))
    (fun t => (congrArg P (Tt t)).trans (exactProjection_reference g h _ (scalar t)))
    (fun t => by rw [reference_scalar_column,exact_projection_scalar])
    (fun t => by simp only [V,Tt,Ht,Lv]; exact vel t)
  have eq (t : ℝ) : f t = CoulombForcing.lower C P (σ (L (v t))) (H t) :=
    (continuum_lower g h₀ 0 1 _ _).symm
  apply est 0 v β f cu cf lip (fun t _ => eq t)
  · intro t
    rw [eq]
    exact (flow t).2
  · intro t ht
    obtain ⟨hu,hβ,hψ⟩ := bd t ht
    refine ⟨?_,hβ,?_⟩
    · rw [V,← physicalEquiv_coe,LinearIsometryEquiv.norm_map,Completion.norm_coe]
      exact hu
    · rw [Lv]
      filter_upwards [smoothAsL4_ae g (u t)] with x hx
      rw [hx]
      exact hψ x

set_option maxHeartbeats 450000 in
omit [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- The reference action with connection h depends jointly smoothly on time
and space whenever the input field does. -/
theorem smooth_reference_action (u : ℝ → Domain g)
    (hu : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2)) :
    TimePath.Smooth I (fun p : ℝ × M => field g (A (u p.1)) p.2) := by
  let F (p : ℝ × M) := field g (u p.1) p.2
  have hB : TimePath.Smooth I (fun p => (F p).1) := formPart.contDiff.contMDiff.comp hu
  have hψ : TimePath.Smooth I (fun p => (F p).2.1) := spinPart.contDiff.contMDiff.comp hu
  have hz : TimePath.Smooth I (fun p => (F p).2.2) := gaugePart.contDiff.contMDiff.comp hu
  have hh : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components h) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j)
  simp_rw [CoulombAction.reference_rows]
  refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space ?_ ?_)
  · apply contMDiff_pi_module_iff.mpr
    intro j
    exact (contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame (B := fun p => (F p).1) hB) j).sub
      (TimePath.smooth_space_deriv g.frame hz j)
  · have dir := TimePath.smooth_dirac g.frame (B := fun p => g.frame.components h p.2)
      («S» := fun p => (F p).2.1) (hh.comp contMDiff_snd) hψ
    exact dir
  · exact TimePath.smooth_divergence g.frame (B := fun p => (F p).1) hB

/-- Pointwise smooth evolution with the true based spatial phase gives the
measured scalar equation. Only the potential at each time is used. -/
theorem strong_coulomb_velocity (u z β : ℝ → Domain g)
    (hu : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2))
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x)
      (-(field g (A (u t)) x + (field g (quadraticDomain g (u t)) x + field g (β t) x) +
        field g (A (S (z t))) x + (0,(field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z t))) x).2.2 •
          (Complex.I • (field g (u t) x).2.1),0))) t) (t : ℝ) :
    HasDerivAt (fun s => smoothAsLp g (u s))
      (-(smoothAsLp g (A (u t)) + (smoothAsLp g (quadraticDomain g (u t)) + smoothAsLp g (β t)) +
        smoothAsLp g (A (S (z t))) + σ (smoothAsL4 g (u t)) (smoothAsLp g (A (S (z t)))))) t := by
  let d := TimePath.sectionAt g (TimePath.smooth_dt hu)
  have du := CylinderField.strong_field g u d hu.continuous (TimePath.smooth_dt hu).continuous
    (TimePath.hasDerivAt_slice hu) t
  simp only [physicalEquiv_coe] at du
  refine du.congr_deriv ?_
  let b := A (u t)+(quadraticDomain g (u t)+β t)+A (S (z t))
  have hp : σ (smoothAsL4 g (u t)) (smoothAsLp g (A (S (z t)))) =
      smoothAsLp g (-(d t+b)) := by
    apply Lp.ext
    filter_upwards [GaugePrimitive.phaseMap_test_action g h₀ 0 1 (S (z t)) (u t),
      smoothAsLp_ae g (-(d t+b))] with x hσ hb
    rw [hσ,hb]
    apply congrArg fiberEquiv
    have differential : field g (d t) x = _ := (ode t x).deriv
    change _ = -(field g (d t) x+
      (field g (A (u t)) x+(field g (quadraticDomain g (u t)) x+field g (β t) x)+field g (A (S (z t))) x))
    rw [differential]
    abel
  rw [hp]
  simp only [b,map_add,map_neg]
  abel

/-- The true pointwise smooth Coulomb equations control the graph norm at
every center, with one radius for all paths and all centered slabs. -/
theorem pointwise_graph_bound (spinCap fieldCap speed : ℝ≥0) :
    ∃ R : ℝ, ∀ (u z β : ℝ → Domain g),
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) →
      LipschitzWith speed (fun t => smoothAsLp g (β t)) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x)
        (-(field g (A (u t)) x+(field g (quadraticDomain g (u t)) x+field g (β t) x)+
          field g (A (S (z t))) x+(0,(field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z t))) x).2.2 •
            (Complex.I • (field g (u t) x).2.1),0))) t) →
      ∀ t, (∀ s, |s-t| ≤ 1 → ‖u s‖ ≤ fieldCap ∧ ‖β s‖ ≤ fieldCap ∧
        ∀ x, ‖(field g (u s) x).2.1‖ ≤ spinCap) → ‖G (u t)‖ ≤ R := by
  obtain ⟨R,est⟩ := smooth_graph_bound g h spinCap fieldCap speed
  refine ⟨R,?_⟩
  intro u z β hu lip scalar div ode t bound
  let τ (s : ℝ) := s+t
  have cτ : Continuous τ := continuous_id.add continuous_const
  have cv := CylinderField.continuous_testGraph g A u hu.continuous (smooth_reference_action g h u hu).continuous
  have lp : LipschitzWith speed (fun s => smoothAsLp g (β (τ s))) := by
    intro v w
    simpa only [edist_add_right,τ] using lip (τ v) (τ w)
  have hh := est (fun s => u (τ s)) (fun s => z (τ s)) (fun s => smoothAsLp g (β (τ s)))
    (cv.comp cτ) lp (fun s => scalar (τ s)) (fun s => div (τ s))
    (fun s => (strong_coulomb_velocity g h u z β hu ode (τ s)).comp_add_const s t)
    (fun s hs => by
      obtain ⟨bd,force,spin⟩ := bound (τ s) (by simpa only [τ,add_sub_cancel_right] using hs)
      refine ⟨bd,?_,spin⟩
      rwa [← physicalEquiv_coe,LinearIsometryEquiv.norm_map,Completion.norm_coe])
  simpa only [τ,zero_add] using hh

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
