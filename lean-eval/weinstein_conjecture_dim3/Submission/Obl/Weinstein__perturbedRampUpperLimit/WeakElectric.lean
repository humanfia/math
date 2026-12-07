import Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended
import Submission.Obl.Weinstein__perturbedRampUpperLimit.SlabTest

/-! # Weak tests of the curvature in the time direction -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert SpectralBands HessianGradient MeasureTheory Set UniformSpace Filter
open scoped Manifold ContDiff Interval RealInnerProductSpace Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def ref : Configuration I M := ⟨a,frameExterior g.frame a,0⟩
omit [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem href : ContMDiff I 𝓘(ℝ,Spinor) ∞ (ref g).spinor := contMDiff_const
local notation "A" => operator g (href g) 0 0

abbrev path {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (t : ℝ) : L2 g :=
  (TimePath.sectionAt g hF t : L2 g)

private def form (Z : ℝ × M → Fin 3 → ℝ) (p : ℝ × M) : Variation := (Z p,0,0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M] [I.Boundaryless] in
private theorem hform {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) : TimePath.Smooth I (form Z) :=
  hZ.prodMk_space contMDiff_const

private theorem pair_form (w : Variation) (v : Fin 3 → ℝ) :
    fiberPair w (v,0,0) = ∑ j, w.1 j*v j := by simp [fiberPair_apply,variationPair,realPair]

omit [T2Space M] [I.Boundaryless] in
private theorem inner_form (d : Domain g) {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) (t : ℝ) :
    inner ℝ d (TimePath.sectionAt g (hform hZ) t) = ∫ x, ∑ j, (field g d x).1 j * Z (t,x) j ∂g.vol := by
  change (∫ x, fiberPair (field g d x) (Z (t,x),0,0) ∂g.vol) = _
  simp only [pair_form]

omit [T2Space M] [I.Boundaryless] in
private theorem slabPair_form {F : ℝ × M → Variation} {Z : ℝ × M → Fin 3 → ℝ}
    (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z) :
    slabPair g.vol (fun p => (F p).1) Z =
      ∫ t in (0:ℝ)..1, inner ℝ (path g hF t) (path g (hform hZ) t) := by
  simp only [path,Completion.inner_coe]
  exact intervalIntegral.integral_congr fun t _ => (inner_form g (TimePath.sectionAt g hF t) hZ t).symm

omit [T2Space M] [CompactSpace M] [BorelSpace M] [MeasurableSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem smooth_electric (f : Frame I M) {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) :
    TimePath.Smooth I (electric f F) := by
  apply contMDiff_pi_module_iff.mpr
  intro j
  have hB : TimePath.Smooth I (fun p => (F p).1) := formPart.contDiff.contMDiff.comp hF
  have hz : TimePath.Smooth I (fun p => (F p).2.2) := gaugePart.contDiff.contMDiff.comp hF
  exact (TimePath.smooth_dt ((contMDiff_pi_module_iff.mp hB) j)).sub (TimePath.smooth_space_deriv f hz j)

private def scalarAdjoint {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) (t : ℝ) : Domain g :=
  ScalarRow.project g (A (TimePath.sectionAt g (hform hZ) t))

omit [I.Boundaryless] in
private theorem adjoint_continuous {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) :
    Continuous (fun t => (scalarAdjoint g hZ t : L2 g)) := by
  have h := TimePath.smooth_action g (href g) (hform hZ)
  let H (p : ℝ × M) : Variation := (0,0,(field g (A (TimePath.sectionAt g (hform hZ) p.1)) p.2).2.2)
  have hs : TimePath.Smooth I H := contMDiff_const.prodMk_space
    (contMDiff_const.prodMk_space (gaugePart.contDiff.contMDiff.comp h))
  exact (TimePath.smooth_L2 g hs).continuous

omit [I.Boundaryless] in
private theorem electric_slice {F : ℝ × M → Variation} {Z : ℝ × M → Fin 3 → ℝ}
    (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z) (t : ℝ) :
    (∫ x, ∑ j, electric g.frame F (t,x) j * Z (t,x) j ∂g.vol) =
      inner ℝ (path g (TimePath.smooth_dt hF) t) (path g (hform hZ) t) +
      inner ℝ (path g hF t) (scalarAdjoint g hZ t : L2 g) := by
  let X := TimePath.sectionAt g hF t
  let DX := TimePath.sectionAt g (TimePath.smooth_dt hF) t
  let T := TimePath.sectionAt g (hform hZ) t
  change _ = inner ℝ (DX : L2 g) (T : L2 g) + inner ℝ (X : L2 g) (ScalarRow.project g (A T) : L2 g)
  simp only [Completion.inner_coe]
  rw [← ScalarRow.symmetric g X,← operator_symmetric g (href g) 0 0 (ScalarRow.project g X) T,
    ← inner_add_left,show T = TimePath.sectionAt g (hform hZ) t from rfl,inner_form g _ hZ t]
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h := (((ContinuousLinearMap.proj j).comp formPart : Variation →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (TimePath.hasDerivAt_slice hF t x)).deriv
  rw [map_add,Pi.add_apply,ScalarRow.action_value]
  change deriv (fun s => (F (s,x)).1 j) t - g.frame.deriv j (fun y => (F (t,y)).2.2) x =
    (TimePath.dt F (t,x)).1 j + -_
  exact congrArg (fun a => a - _) h

omit [I.Boundaryless] in
/-- A weak curvature test uses endpoint values and space-time tests of the
undifferentiated extended field. -/
private theorem electric_parts {F : ℝ × M → Variation} {Z : ℝ × M → Fin 3 → ℝ}
    (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z) :
    slabPair g.vol (electric g.frame F) Z =
      inner ℝ (path g hF 1) (path g (hform hZ) 1) -
      inner ℝ (path g hF 0) (path g (hform hZ) 0) -
      (∫ t in (0:ℝ)..1, inner ℝ (path g hF t) (path g (TimePath.smooth_dt (hform hZ)) t)) +
      ∫ t in (0:ℝ)..1, inner ℝ (path g hF t) (scalarAdjoint g hZ t : L2 g) := by
  rw [slabPair]
  simp_rw [electric_slice g hF hZ]
  have hd := (TimePath.smooth_L2 g (TimePath.smooth_dt hF)).continuous
  have ht := (TimePath.smooth_L2 g (hform hZ)).continuous
  rw [intervalIntegral.integral_add (f := fun t => inner ℝ (path g (TimePath.smooth_dt hF) t)
    (path g (hform hZ) t)) (g := fun t => inner ℝ (path g hF t) (scalarAdjoint g hZ t : L2 g))
    ((hd.inner ht).intervalIntegrable _ _)
    (((TimePath.smooth_L2 g hF).continuous.inner (adjoint_continuous g hZ)).intervalIntegrable _ _)]
  rw [SlabTest.parts (TimePath.hasDerivAt_L2 g hF) (TimePath.hasDerivAt_L2 g (hform hZ)) hd
    (TimePath.smooth_L2 g (TimePath.smooth_dt (hform hZ))).continuous]

omit [I.Boundaryless] in
/-- Continuity of a test of the connection itself. -/
theorem potential_tendsto {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : TendstoUniformlyOn (fun n => path g (hF n)) (path g hW) atTop (Icc (0:ℝ) 1))
    {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) :
    Tendsto (fun n => slabPair g.vol (fun p => (F n p).1) Z) atTop
      (𝓝 (slabPair g.vol (fun p => (W p).1) Z)) := by
  simp_rw [slabPair_form g (hF _) hZ,slabPair_form g hW hZ]
  exact SlabTest.integral (fun n => (TimePath.smooth_L2 g (hF n)).continuous) (TimePath.smooth_L2 g hW).continuous
    (TimePath.smooth_L2 g (hform hZ)).continuous hc

omit [I.Boundaryless] in
/-- Uniform physical convergence of the full fields on the unit interval
passes the curvature test against any smooth prescribed form. -/
theorem electric_tendsto {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : TendstoUniformlyOn (fun n => path g (hF n)) (path g hW) atTop (Icc (0:ℝ) 1))
    {Z : ℝ × M → Fin 3 → ℝ} (hZ : TimePath.Smooth I Z) :
    Tendsto (fun n => slabPair g.vol (electric g.frame (F n)) Z) atTop
      (𝓝 (slabPair g.vol (electric g.frame W) Z)) := by
  simp_rw [electric_parts g (hF _) hZ,electric_parts g hW hZ]
  have h1 := hc.tendsto_at (show (1:ℝ) ∈ Icc 0 1 by simp)
  have h0 := hc.tendsto_at (show (0:ℝ) ∈ Icc 0 1 by simp)
  have hX (n) := (TimePath.smooth_L2 g (hF n)).continuous
  have hY := (TimePath.smooth_L2 g hW).continuous
  exact (((h1.inner tendsto_const_nhds).sub (h0.inner tendsto_const_nhds)).sub
    (SlabTest.integral hX hY (TimePath.smooth_L2 g (TimePath.smooth_dt (hform hZ))).continuous hc)).add
    (SlabTest.integral hX hY (adjoint_continuous g hZ) hc)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended
