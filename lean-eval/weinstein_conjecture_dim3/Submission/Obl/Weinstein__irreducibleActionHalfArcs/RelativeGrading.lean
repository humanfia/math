-- Adapted from this LOT tree, o027/x0053 at e231066, RelativeGrading.lean.
import Submission.Lib.MonopoleGradePerturbation
import Submission.Lib.MonopoleLpAction
import Submission.Obl.Weinstein__hessianSpectralWindows

/-! # Stability of the physical grading under Sobolev perturbations -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert
open MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal NNReal VariationHilbert Submission.Lib.MonopoleLpAction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- A gap at zero of a smooth physical endpoint gives a ball in its operator
graph norm on which the comparison of every certified degree is exact. -/
theorem physical_grade_stability {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hgap : inGap g r u 1 0) :
    ∃ δ > 0, ∀ (s : ℝ) (w : Configuration I M), 0 < s →
      ∀ hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor,
      (∀ v : Domain g, ‖operator g hw s 1 v - operator g hu r 1 v‖ ≤
        δ * (‖v‖ + ‖operator g hu r 1 v‖)) →
      ∀ d, HasGrading g r u d ↔ HasGrading g s w d := by
  obtain ⟨basis⟩ := hessian_resolution_of_weak_eigen g hu r 1
    (fun e _ he => weakEigen_smooth_rep g r u 1 e hu he)
  obtain ⟨η, hη, hlow⟩ := basis.gap_lower (operator_symmetric g hu r 1)
    ((gap_iff g hu r 1 0).mpr hgap)
  simp only [zero_smul, sub_zero] at hlow
  obtain ⟨δ, hδ, h⟩ := Submission.Lib.MonopoleGradePerturbation.grading_stable_in_graph_norm
    g (Submission.Weinstein.hessianSpectralWindows E H I M a c g) hr hu (field g) (field_injective g)
    (fun _ hv => ⟨ofSmooth g hv, rfl⟩) (operator g hu r 1) (fun _ _ => rfl) hη hlow
  exact ⟨δ, hδ, fun s w hs hw => h s w hs hw (operator g hw s 1) (fun _ _ => rfl)⟩

abbrev HessianCoefficient := (Fin 3 → ℝ) × Spinor

private def connectionAction (j : Fin 3) : Variation →L[ℝ] Variation :=
  let read := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))
  let put := (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (Spinor × ℝ)).comp
    (ContinuousLinearMap.inl ℝ Spinor ℝ)
  put.comp (((Complex.I • cliffL j).restrictScalars ℝ).comp read)

private def potentialMap : HessianCoefficient →L[ℝ] Variation →L[ℝ] Variation :=
  (∑ j : Fin 3, ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) Spinor)).smulRight (connectionAction j)) +
  spinorMassForm.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor)

private theorem potentialMap_apply (b : HessianCoefficient) (v : Variation) :
    potentialMap b v = hessianPotential b.1 b.2 v := by
  have hs := HessianEnergy.potential_rescale_add b.1 b.2 v 1 1
  simp only [one_smul, one_mul] at hs
  rw [hs]
  simp only [potentialMap, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_apply,
    spinorMassForm_apply]
  apply congrArg (· + hessianPotential 0 b.2 v)
  have hcl (j : Fin 3) : cliff j (0 : Spinor) = 0 :=
    (cliffL_apply j 0).symm.trans (map_zero _)
  change ∑ j : Fin 3, b.1 j • ((0, Complex.I • cliffL j v.2.1, 0) : Variation) = _
  simp [hessianPotential, hcl, realPair, cliffL_apply, Fin.sum_univ_three]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M] in
/-- At the endpoint the exact change of the differential operator is algebraic
in the changes of the potential and the physically scaled spinor. -/
theorem hessian_endpoint_sub (r s : ℝ) (u w : Configuration I M) (v : M → Variation) (x : M) :
    hessian g s w 1 v x - hessian g r u 1 v x =
      hessianPotential (g.frame.components w.potential x - g.frame.components u.potential x)
        (Real.sqrt (2*s) • w.spinor x - Real.sqrt (2*r) • u.spinor x) (v x) := by
  rw [hessian_of_coefficients, hessian_of_coefficients, add_sub_add_left_eq_sub,
    ← potentialMap_apply, ← potentialMap_apply, ← sub_apply, ← map_sub, potentialMap_apply]
  simp only [coefficients, one_smul, one_mul, Prod.fst_sub, Prod.snd_sub]

private def physicalPotential : HessianCoefficient →L[ℝ] Fiber →L[ℝ] Fiber :=
  ((fiberEquiv.toContinuousLinearMap.postcomp Fiber).comp
    (fiberEquiv.symm.toContinuousLinearMap.precomp Variation)).comp potentialMap

private theorem physicalPotential_apply (b : HessianCoefficient) (v : Variation) :
    physicalPotential b (fiberEquiv v) = fiberEquiv (hessianPotential b.1 b.2 v) := by
  change fiberEquiv (potentialMap b (fiberEquiv.symm (fiberEquiv v))) = _
  rw [fiberEquiv.symm_apply_apply, potentialMap_apply]

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    using congrArg (fun n : ℝ≥0 => (n : ℝ≥0∞)) h

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

/-- The physical smooth field as an element of the measured L⁴ space. -/
def smoothTestL4 (v : Domain g) : Lp Fiber 4 g.vol :=
  ContinuousMap.toLp 4 g.vol ℝ (asContinuous g v)

private def continuousCoefficients (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : C(M,HessianCoefficient) :=
  ⟨coefficients g r u 1, by
    have hB : Continuous (g.frame.components u.potential) := continuous_pi fun j =>
      (Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)).continuous
    exact (hB.const_smul (1 : ℝ)).prodMk (hu.continuous.const_smul (1 * Real.sqrt (2*r)))⟩

/-- The complete zeroth-order coefficient of a physical endpoint, measured in L⁴. -/
def endpointL4 (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    Lp HessianCoefficient 4 g.vol := ContinuousMap.toLp 4 g.vol ℝ (continuousCoefficients g r hu)

omit [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
  [I.Boundaryless] in
theorem endpointL4_ae (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    (fun x => endpointL4 g r hu x) =ᵐ[g.vol] coefficients g r u 1 :=
  ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) g.vol (continuousCoefficients g r hu)

private abbrev multiplication := physicalPotential.holderL g.vol 4 4 2

omit [T2Space M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] in
/-- The difference of smooth physical Hessians is exactly L⁴-by-L⁴ multiplication
of the difference of their coefficients with the smooth test field. -/
private theorem operator_sub_eq_multiplication (r s : ℝ) {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    (v : Domain g) :
    smoothAsLp g (operator g hw s 1 v - operator g hu r 1 v) =
      multiplication g (endpointL4 g s hw - endpointL4 g r hu) (smoothTestL4 g v) := by
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (operator g hw s 1 v - operator g hu r 1 v),
    physicalPotential.coeFn_holder (r := 2) (endpointL4 g s hw - endpointL4 g r hu) (smoothTestL4 g v),
    Lp.coeFn_sub (endpointL4 g s hw) (endpointL4 g r hu), endpointL4_ae g s hw, endpointL4_ae g r hu,
    ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) g.vol (asContinuous g v)] with x hout hm hd hw' hu' hv
  change multiplication g (endpointL4 g s hw - endpointL4 g r hu) (smoothTestL4 g v) x = _ at hm
  change smoothTestL4 g v x = fiberEquiv (field g v x) at hv
  rw [hout, hm, hd, Pi.sub_apply, hw', hu', hv, map_sub, Pi.sub_apply, operator_field,
    operator_field, hessian_of_coefficients, hessian_of_coefficients, add_sub_add_left_eq_sub, map_sub]
  simp only [sub_apply, physicalPotential_apply, map_sub]

omit [T2Space M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] in
/-- The L⁴ multiplication estimate controls the physical endpoint graph norm. -/
private theorem operator_sub_le_L4 (r s : ℝ) {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    (v : Domain g) :
    ‖operator g hw s 1 v - operator g hu r 1 v‖ ≤
      ‖physicalPotential‖ * ‖endpointL4 g s hw - endpointL4 g r hu‖ * ‖smoothTestL4 g v‖ := by
  rw [← norm_smoothAsLp g, operator_sub_eq_multiplication]
  exact (multiplication g).le_of_opNorm₂_le_of_le physicalPotential.norm_holderL_le le_rfl le_rfl

/-- If the central physical graph norm bounds the L⁴ norm of smooth variations,
the L⁴ distance of the connection and scaled spinor alone controls the grading. -/
theorem physical_grade_stability_L4 {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hgap : inGap g r u 1 0)
    {K : ℝ} (hS : ∀ v : Domain g,
      ‖smoothTestL4 g v‖ ≤ K * (‖v‖ + ‖operator g hu r 1 v‖)) :
    ∃ ε > 0, ∀ (s : ℝ) (w : Configuration I M), 0 < s →
      ∀ hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor, ‖endpointL4 g s hw - endpointL4 g r hu‖ < ε →
      ∀ d, HasGrading g r u d ↔ HasGrading g s w d := by
  obtain ⟨δ, hδ, h⟩ := physical_grade_stability g hr hu hgap
  let L := max 1 (‖physicalPotential‖ * K)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨δ/L, div_pos hδ hL, ?_⟩
  intro s w hs hw hc
  apply h s w hs hw
  intro v
  let N := ‖v‖ + ‖operator g hu r 1 v‖
  let D := ‖endpointL4 g s hw - endpointL4 g r hu‖
  have hD : 0 ≤ D := norm_nonneg _
  have hd' : L * D ≤ δ := by simpa only [mul_comm L] using ((lt_div_iff₀ hL).mp hc).le
  calc
    _ ≤ ‖physicalPotential‖ * D * ‖smoothTestL4 g v‖ := operator_sub_le_L4 g r s hu hw v
    _ ≤ ‖physicalPotential‖ * D * (K*N) := by gcongr; apply hS
    _ = (‖physicalPotential‖ * K * D) * N := by ring
    _ ≤ δ*N := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right (le_max_right ..) hD).trans hd'

/-- A family of smooth representatives whose physical coefficients are continuous
in L⁴ has locally constant certified degree at each regular positive coupling. -/
theorem locally_constant_degree_L4 {X : Type*} [TopologicalSpace X] {y : X}
    (ρ : X → ℝ) (hρ : ∀ᶠ t in 𝓝 y, 0 < ρ t) (u : X → Configuration I M)
    (hu : ∀ t, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u t).spinor)
    (hc : ContinuousAt (fun t => endpointL4 g (ρ t) (hu t)) y)
    (hgap : inGap g (ρ y) (u y) 1 0)
    {K : ℝ} (hS : ∀ v : Domain g,
      ‖smoothTestL4 g v‖ ≤ K * (‖v‖ + ‖operator g (hu y) (ρ y) 1 v‖)) :
    ∀ᶠ t in 𝓝 y, ∀ d, HasGrading g (ρ y) (u y) d ↔ HasGrading g (ρ t) (u t) d := by
  obtain ⟨ε, hε, h⟩ := physical_grade_stability_L4 g hρ.self_of_nhds (hu y) hgap hS
  filter_upwards [hρ, hc (Metric.ball_mem_nhds _ hε)] with t ht hdist
  exact h _ _ ht (hu t) (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hdist)

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
