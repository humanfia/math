-- Adapted from this LOT tree, o058/x0147 at 8dc74d5, HessianDisplacement.lean.
-- The coefficient multiplication estimate is adapted from this LOT tree,
-- o019/x0134, ApproximateGrading.lean. We use the central endpoint graph.
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PerturbedSlice

/-! The physical coefficient displacement controls the difference of endpoint Hessians. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient Filter Module MeasureTheory Set
open scoped Manifold ContDiff VariationHilbert GraphHilbert Topology ENNReal NNReal
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (graphTestL4 smoothAsL4 smoothAsL4_ae displacement displacement_smooth)

private def connectionColumn (j : Fin 3) : Variation →L[ℝ] Variation :=
  (0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod
    ((((Complex.I • cliffL j).restrictScalars ℝ).comp spinPart).prod 0)

/-- Bilinear variation of the endpoint Hessian in the physical fields. -/
private def mass : Variation →L[ℝ] Variation →L[ℝ] Variation :=
  (∑ j : Fin 3, ((ContinuousLinearMap.proj j).comp formPart).smulRight (connectionColumn j)) +
    spinorMassForm.comp spinPart

private theorem mass_apply (z v : Variation) : mass z v = hessianPotential z.1 z.2.1 v := by
  simp only [mass, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_apply, spinorMassForm_apply,
    Fin.sum_univ_three, connectionColumn, ContinuousLinearMap.prod_apply, zero_apply, hessianPotential]
  apply Prod.ext
  · funext j
    simp [smul_zero]
  · apply Prod.ext <;> simp [formPart, add_assoc]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
private theorem hessian_mass_sub (r s : ℝ) (u w : Configuration I M) (v : M → Variation) (x : M) :
    hessian g s w 1 v x - hessian g r u 1 v x = mass (displacement g r u s w x) (v x) := by
  let Z (t : ℝ) (U : Configuration I M) : Variation :=
    (g.frame.components U.potential x, Real.sqrt (2*t) • U.spinor x, 0)
  have hZ : displacement g r u s w x = Z s w - Z r u := by simp [Z, displacement, Prod.sub_def]
  rw [hZ, map_sub, sub_apply, mass_apply, mass_apply, hessian_of_coefficients,
    hessian_of_coefficients, add_sub_add_left_eq_sub]
  simp only [coefficients, one_smul, one_mul, Z]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0), ← ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0),
      ← ENNReal.coe_add]
    norm_num

/-- L⁴ distance between the coefficients that determine two actual endpoint
operators, in physical spinor units. -/
def coefficientDistance {u w : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r : ℝ) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ) : ℝ :=
  ‖smoothAsL4 g (ofSmooth g (displacement_smooth g hu hw (r := r) (s := s)))‖

/-- Hölder's inequality and the graph Sobolev estimate give a relative
operator bound even when the coefficients converge only in L⁴. -/
theorem endpoint_graph_bound {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r : ℝ) : ∃ K ≥ (1:ℝ), ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
      (s : ℝ) (v : Domain g), ‖operator g hw s 1 v - operator g hu r 1 v‖ ≤
        K * coefficientDistance g hu r hw s * (‖v‖ + ‖operator g hu r 1 v‖) := by
  let m := (fiberEquiv.toContinuousLinearMap.postcomp Variation).comp mass
  let L := m.holderL g.vol 4 4 2
  let G := graphTestL4 g hu r 1
  refine ⟨max 1 (‖L‖ * ‖G‖), le_max_left .., ?_⟩
  intro w hw s v
  let ξ := ofSmooth g (displacement_smooth g hu hw (r := r) (s := s))
  let y := operator g hw s 1 v - operator g hu r 1 v
  have he : smoothAsLp g y = L (smoothAsL4 g ξ) (smoothAsL4 g v) := by
    apply Lp.ext
    filter_upwards [smoothAsLp_ae g y, m.coeFn_holder (r := 2) (smoothAsL4 g ξ) (smoothAsL4 g v),
      smoothAsL4_ae g ξ, smoothAsL4_ae g v] with x hy hl hξ hv
    apply hy.trans
    apply Eq.trans _ hl.symm
    rw [hξ, hv]
    change fiberEquiv (hessian g s w 1 (field g v) x - hessian g r u 1 (field g v) x) =
      fiberEquiv (mass (displacement g r u s w x) (field g v x))
    rw [hessian_mass_sub]
  let v' := (GraphHilbert.value (operator g hu r 1)).symm v
  have hG : ‖smoothAsL4 g v‖ ≤ ‖G‖ * ‖v'‖ := G.le_opNorm v'
  have hgraph : ‖v'‖ ≤ ‖v‖ + ‖operator g hu r 1 v‖ := by
    have h : ‖v'‖^2 = ‖v‖^2 + ‖operator g hu r 1 v‖^2 := GraphHilbert.norm_sq _ v'
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [h, add_sq]
    linarith only [mul_nonneg (norm_nonneg v) (norm_nonneg (operator g hu r 1 v))]
  change ‖y‖ ≤ _
  rw [← norm_smoothAsLp g y, he]
  calc
    _ ≤ (‖L‖ * ‖smoothAsL4 g ξ‖) * ‖smoothAsL4 g v‖ := L.le_opNorm₂ _ _
    _ ≤ (‖L‖ * ‖smoothAsL4 g ξ‖) * (‖G‖ * (‖v‖ + ‖operator g hu r 1 v‖)) :=
      mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hgraph G.opNorm_nonneg)) (by positivity)
    _ ≤ _ := by
      change _ ≤ max 1 (‖L‖ * ‖G‖) * ‖smoothAsL4 g ξ‖ * _
      calc
        _ = (‖L‖ * ‖G‖) * ‖smoothAsL4 g ξ‖ * (‖v‖ + ‖operator g hu r 1 v‖) := by ring
        _ ≤ _ := by gcongr; exact le_max_right ..

-- Segment endpoint identifications adapted from o028/x0135, GradingLimits.lean.
def segment (u w : Configuration I M) (t : ℝ) : Configuration I M :=
  ⟨u.potential + t • (w.potential - u.potential), u.curvature + t • (w.curvature - u.curvature),
    u.spinor + t • (w.spinor - u.spinor)⟩

theorem segment_zero (a b : Configuration I M) : segment a b 0 = a := by
  change Configuration.mk _ _ _ = Configuration.mk a.potential a.curvature a.spinor
  congr 1
  · ext x v
    change a.potential x v + 0 * (b.potential x v - a.potential x v) = a.potential x v
    ring
  · ext x v t
    change a.curvature x v t + 0 * (b.curvature x v t - a.curvature x v t) = a.curvature x v t
    ring
  · simp

theorem segment_one (a b : Configuration I M) : segment a b 1 = b := by
  change Configuration.mk _ _ _ = Configuration.mk b.potential b.curvature b.spinor
  congr 1
  · ext x v
    change a.potential x v + 1 * (b.potential x v - a.potential x v) = b.potential x v
    ring
  · ext x v t
    change a.curvature x v t + 1 * (b.curvature x v t - a.curvature x v t) = b.curvature x v t
    ring
  · simp

/-- The coefficient displacement along a smooth affine edge is the corresponding
fraction of its endpoint displacement. -/
theorem coefficientDistance_line {u w : Configuration I M} (r : ℝ) (t : ℝ)
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    (ht : ContMDiff I 𝓘(ℝ,Spinor) ∞ (segment u w t).spinor) :
    coefficientDistance g hu r ht r = |t| * coefficientDistance g hu r hw r := by
  let ξ := ofSmooth g (displacement_smooth g hu hw (r := r) (s := r))
  have eqn : ofSmooth g (displacement_smooth g hu ht (r := r) (s := r)) = t • ξ := by
    apply field_injective g
    funext x
    change displacement g r u r (segment u w t) x =
      t • displacement g r u r w x
    apply Prod.ext
    · funext j
      change g.frame.components u.potential x j + t * (g.frame.components w.potential x j -
        g.frame.components u.potential x j) - g.frame.components u.potential x j =
        t * (g.frame.components w.potential x j - g.frame.components u.potential x j)
      ring
    · apply Prod.ext
      · change Real.sqrt (2*r) • (u.spinor x + t • (w.spinor x - u.spinor x)) -
          Real.sqrt (2*r) • u.spinor x =
          t • (Real.sqrt (2*r) • w.spinor x - Real.sqrt (2*r) • u.spinor x)
        rw [smul_add,add_sub_cancel_left,smul_comm,smul_sub]
      · exact (smul_zero t).symm
  unfold coefficientDistance
  rw [eqn,map_smul,norm_smul,Real.norm_eq_abs]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
