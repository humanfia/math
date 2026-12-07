import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ProjectionChart

/-! # The scalar row on divergence-free representatives -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice

open Function Set Filter MeasureTheory ContinuousLinearMap
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleSliceCover Submission.Lib.MonopoleProjection
open Submission.Lib.FramedWeitzenbock (spinPair spinPair_value frame_deriv_linear)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Manifold ContDiff Topology RealInnerProductSpace

private def pairToScalar : Spinor →L[ℝ] Fiber →L[ℝ] Fiber :=
  let inj := fiberEquiv.toContinuousLinearMap.comp ((inr ℝ (Fin 3 → ℝ) (Spinor × ℝ)).comp
    (inr ℝ Spinor ℝ))
  let π := HessianGradient.spinPart.comp fiberEquiv.symm.toContinuousLinearMap
  (inj.postcomp Fiber).comp (spinPair.bilinearComp (ContinuousLinearMap.id ℝ Spinor) π)

private theorem pairToScalar_apply (p : Spinor) (v : Fiber) :
    pairToScalar p v = fiberEquiv (0,0,realPair p (fiberEquiv.symm v).2.1) := by
  change fiberEquiv (0,0,spinPair p (fiberEquiv.symm v).2.1) = _
  rw [spinPair_value]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c} {F : CurlFamily g}

abbrev SpaceAt (o : Point F) := GraphHilbert.Space (operator g o.irreducible.1.1 o.coupling 1)

def coords (o z : Point F) : Parameters × (SpaceAt o × ℝ) :=
  let v := ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
    (r := o.coupling) (s := z.coupling))
  (z.parameter - o.parameter, GraphHilbert.testGraph _ v, z.coupling - o.coupling)

def CoClosed (z : Point F) : Prop :=
  ∀ x, g.frame.divergence (g.frame.components z.config.potential) x = 0

private def phaseSpin (o : Point F) : C(M,Spinor) :=
  ⟨fun x => Complex.I • (Real.sqrt (2*o.coupling) • o.config.spinor x),
    (o.irreducible.1.1.continuous.const_smul (Real.sqrt (2*o.coupling))).const_smul Complex.I⟩

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

private def coefficient (o : Point F) : Lp Spinor ⊤ g.vol :=
  ContinuousMap.toLp ⊤ g.vol ℝ (phaseSpin o)

def scalarRow (o : Point F) : (SpaceAt o × ℝ) →L[ℝ] SectionL2 g :=
  let H := graphValue g o.irreducible.1.1 o.coupling 1
  ((pairToScalar.holderL g.vol ⊤ 2 2 (coefficient o)).comp H).comp (fst ℝ _ ℝ)

theorem scalarRow_compact [I.Boundaryless] (o : Point F) : IsCompactOperator (scalarRow o) :=
  ((physical_graph_compact g o.irreducible.1.1 o.coupling 1).clm_comp
    (pairToScalar.holderL g.vol ⊤ 2 2 (coefficient o))).comp_clm _

private theorem scalarRow_ae (o : Point F) (v : SpaceAt o × ℝ) :
    (fun x => scalarRow o v x) =ᵐ[g.vol] fun x => fiberEquiv (0,0,
      realPair (phaseSpin o x) (fiberEquiv.symm (graphValue g o.irreducible.1.1 o.coupling 1 v.1 x)).2.1) := by
  let H := graphValue g o.irreducible.1.1 o.coupling 1
  change ⇑(pairToScalar.holder 2 (coefficient o) (H v.1)) =ᵐ[g.vol] _
  filter_upwards [pairToScalar.coeFn_holder (r := 2) (coefficient o) (H v.1),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := ⊤) g.vol (phaseSpin o)] with x hx hp
  rw [hx,pairToScalar_apply]
  exact congrArg (fun s => fiberEquiv (0,0,realPair s (fiberEquiv.symm (H v.1 x)).2.1)) hp

theorem scalarRow_orthogonal (o : Point F) (v : SpaceAt o × ℝ) (m : Domain g)
    (hz : ∀ x, (field g m x).2.2 = 0) :
    inner ℝ (scalarRow o v) (physicalEquiv g (m : L2 g)) = 0 := by
  rw [MeasureTheory.L2.inner_def,physicalEquiv_coe]
  apply integral_eq_zero_of_ae
  filter_upwards [scalarRow_ae o v, smoothAsLp_ae g m] with x hx hm
  rw [hx,hm,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) _ + (inner ℝ (0 : WithLp 2 Spinor) _ +
    inner ℝ _ (field g m x).2.2) = 0
  simp [hz]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] in
private theorem div_displacement (o z : Point F) (ho : CoClosed o) (hz : CoClosed z) (x : M) :
    g.frame.divergence (fun y => (displacement g o.coupling o.config z.coupling z.config y).1) x = 0 := by
  let B (w : Point F) := g.frame.components w.config.potential
  have hb (w : Point F) (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => B w y j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply _ _
  have der (j : Fin 3) : g.frame.deriv j (fun y => B z y j - B o y j) x =
      g.frame.deriv j (fun y => B z y j) x - g.frame.deriv j (fun y => B o y j) x := by
    exact DFunLike.congr_fun (((hb z j).mdifferentiable (by simp) x).hasMFDerivAt.sub
      ((hb o j).mdifferentiable (by simp) x).hasMFDerivAt).mfderiv _
  change g.frame.divergence (fun y j => B z y j - B o y j) x = 0
  have he : g.frame.divergence (fun y j => B z y j - B o y j) x =
      g.frame.divergence (B z) x - g.frame.divergence (B o) x := by
    simp only [Frame.divergence,der,mul_sub,Finset.sum_sub_distrib]
    abel
  rw [he,hz x,ho x,sub_self]

theorem equation [I.Boundaryless] (o z : Point F) (ho : CoClosed o) (hz : CoClosed z) :
    monopoleResidual g o.irreducible.1.1 o.coupling (coords o z).2 =
      measuredForce g F (coords o z).1 + scalarRow o (coords o z).2 := by
  let v := ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
    (r := o.coupling) (s := z.coupling))
  have hV : graphValue g o.irreducible.1.1 o.coupling 1 (GraphHilbert.testGraph _ v) = smoothAsLp g v :=
    (graphValue_test g o.irreducible.1.1 o.coupling 1 v).trans (physicalEquiv_coe g v)
  apply Lp.ext
  filter_upwards [monopoleResidual_test g o.irreducible.1.1 o.coupling v (z.coupling-o.coupling),
    Lp.coeFn_add (measuredForce g F (coords o z).1) (scalarRow o (coords o z).2),
    measuredForce_ae g F (z.parameter-o.parameter),scalarRow_ae o (coords o z).2,
    smoothAsLp_ae g v] with x hx hadd hy hc hv
  rw [hadd]
  change graphValue g o.irreducible.1.1 o.coupling 1 (GraphHilbert.testGraph _ v) = _ at hV
  change scalarRow o (coords o z).2 x = fiberEquiv (0,0,realPair (phaseSpin o x)
    (fiberEquiv.symm (graphValue g o.irreducible.1.1 o.coupling 1 (GraphHilbert.testGraph _ v) x)).2.1) at hc
  rw [hV,hv,fiberEquiv.symm_apply_apply] at hc
  change _ = measuredForce g F (z.parameter-o.parameter) x + _
  rw [hy,hc]
  refine hx.trans ?_
  rw [← fiberEquiv.map_add]
  apply congrArg fiberEquiv
  change sliceResidual g (u := o.config) o.coupling (displacement g o.coupling o.config z.coupling z.config)
      (z.coupling-o.coupling) x = _
  rw [sliceResidual_displacement g (zero_lt_one.trans o.above_one).le (zero_lt_one.trans z.above_one).le
    o.irreducible.1 z.irreducible.1, map_sub]
  simp only [ContinuousMap.sub_apply,F.force_eq,Prod.mk_add_mk, add_zero,zero_add,
    hessian,one_mul,div_displacement o z ho hz x]
  rfl

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice
