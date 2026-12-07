-- Adapted from this LOT tree, o027/x0053 at e231066, GaugeResidual.lean.
-- Adapted from this LOT tree, o008/x0017 at 8330884, GaugeResidual.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PerturbedSlice
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence

/-! # Vanishing of the infinitesimal gauge action in the extended monopole equation -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Lib.FramedHessianL2
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.MonopoleActionArcs
open MeasureTheory Set HessianGradient
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem divergence_add_smul (f : Frame I M) {F G : M → Fin 3 → ℝ}
    (hF : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => F x j) (hG : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => G x j)
    (b : ℝ) (x : M) :
    f.divergence (fun x j => F x j+b*G x j) x = f.divergence F x + b*f.divergence G x := by
  have hrow (j : Fin 3) : f.deriv j (fun y => F y j+b*G y j) x =
      f.deriv j (fun y => F y j) x + b*f.deriv j (fun y => G y j) x := by
    change f.deriv j (fun y => F y j+b • G y j) x = _
    have hsm : ContMDiff I 𝓘(ℝ) ∞ (fun y => b • G y j) := (b • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp (hG j)
    rw [frame_deriv_add f (hF j) hsm,deriv_const_smul b (hG j)]
    rfl
  simp only [Frame.divergence,hrow,Fin.sum_univ_three]
  ring

omit [IsManifold I ∞ M] in
private theorem moments_smooth {ψ : M → Spinor} (hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => moment j (ψ x)) := by
  let L := ((-Complex.I) • cliffL j).restrictScalars ℝ
  have he (x : M) : moment j (ψ x) = spinPair (L (ψ x)) (ψ x) := by
    rw [spinPair_value,moment]
    change realPair _ _ = realPair ((-Complex.I) • cliffL j (ψ x)) _
    rw [cliffL_apply]
  simp_rw [he]
  exact spinPair_smooth (L.contDiff.contMDiff.comp hψ) hψ

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [T2Space M] [CompactSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [I.Boundaryless] in
/-- A smooth extended solution with a divergence-free magnetic source has zero
  gauge action everywhere. This includes points where its spinor vanishes. -/
theorem extended_gauge_vanishes (A F : M → Fin 3 → ℝ) {ψ : M → Spinor} {z : M → ℝ}
    (hF : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => F x j) (divF : ∀ x, g.frame.divergence F x = 0)
    (hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (mag : ∀ x j, g.frame.deriv j z x = F x j - moment j (ψ x)/2)
    (dir : ∀ x, g.frame.dirac A ψ x = -(z x • (Complex.I • ψ x))) :
    (∀ x j, g.frame.deriv j z x = 0) ∧ (∀ x, z x • (Complex.I • ψ x) = 0) := by
  let f := g.frame
  let B := fun x j => f.deriv j z x
  let G := fun x j => moment j (ψ x)
  let ψI := fun x => Complex.I • ψ x
  let W := fun x => spinPair (ψI x) (ψI x)
  have hB (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => B x j) := frame_deriv_smooth f hz j
  have hψI : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψI := (((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).contDiff.contMDiff.comp hψ)
  have hW : Continuous W := (spinPair.continuous.comp hψI.continuous).clm_apply hψI.continuous
  have hW₀ (x : M) : 0 ≤ W x := spinPair_nonneg _
  have heq : B = fun x j => F x j + (-1/2:ℝ)*G x j := by
    funext x j
    exact (mag x j).trans (by dsimp [G]; ring)
  have hlap (x : M) : f.divergence B x = z x * W x := by
    rw [heq,divergence_add_smul f hF (moments_smooth hψ),divF,zero_add]
    have h := dirac_phase_component f A hψ x
    rw [dir] at h
    change 2 * spinPair (-(z x • ψI x)) (ψI x) = f.divergence G x at h
    have hp : spinPair (-(z x • ψI x)) (ψI x) = -(z x * W x) := by
      rw [map_neg spinPair,map_smul spinPair (z x) (ψI x)]
      rfl
    rw [hp] at h
    linarith only [h]
  let e := fun x => (∑ j, (B x j)^2) + (z x)^2 * W x
  have ec : Continuous e := (continuous_finsetSum _ fun j _ => (hB j).continuous.pow 2).add ((hz.continuous.pow 2).mul hW)
  have ep (x : M) : 0 ≤ e x := add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (B x j)) (mul_nonneg (sq_nonneg _) (hW₀ x))
  have ident (x : M) : f.divergence (fun y j => z y*B y j) x = e x := by
    rw [frame_divergence_mul f hz hB,hlap]
    simp [e,B,pow_two,mul_assoc]
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have iz : (∫ x, e x ∂g.vol) = 0 := by
    calc
      _ = ∫ x, f.divergence (fun y j => z y*B y j) x ∂g.vol := integral_congr_ae (.of_forall fun x => (ident x).symm)
      _ = 0 := framed_integral_divergence g _ (fun j => hz.mul (hB j))
  have hzloc := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg ep
    (ec.integrable_of_hasCompactSupport (.of_compactSpace _))).mp iz) ec continuous_zero
  have paired (x : M) : (∑ j, (B x j)^2) = 0 ∧ (z x)^2*W x = 0 :=
    (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (B x j)) (mul_nonneg (sq_nonneg _) (hW₀ x))).mp (congrFun hzloc x)
  constructor
  · intro x j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (B x i))).mp (paired x).1 j (Finset.mem_univ _))
  · intro x
    have hp := (paired x).2
    rcases mul_eq_zero.mp hp with h | h
    · rw [sq_eq_zero_iff.mp h,zero_smul]
    · have hn := spin_norm_le (ψI x)
      change ‖ψI x‖ ≤ Real.sqrt (W x) at hn
      rw [h,Real.sqrt_zero,norm_le_zero_iff] at hn
      exact congrArg (z x • ·) hn |>.trans (smul_zero _)

private theorem phase_eq (z : ℝ) (s : Spinor) : (Complex.I*(z:ℂ)) • s = z • (Complex.I • s) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) z,smul_smul,mul_comm]
  rfl

variable {h : OneForm I (M := M)} {r η : ℝ} {u : Configuration I M} {v : M → Variation}

/-- At a smooth zero of the centered graph equation both components of the
  actual infinitesimal gauge action vanish pointwise. -/
theorem slice_gauge_vanishes (hu : Solves g h r u) (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (eqn : ∀ x, sliceResidual g (u := u) r v η x = 0) :
    (∀ x j, g.frame.deriv j (fun y => (v y).2.2) x = 0) ∧
    (∀ x, (Complex.I*((v x).2.2:ℂ)) • (Real.sqrt (2*r) • u.spinor x + (v x).2.1) = 0) := by
  let f := g.frame
  let b := fun x => (v x).1
  let z := fun x => (v x).2.2
  let Φ := (Real.sqrt (2*r)) • u.spinor
  let ψ := fun x => Φ x + (v x).2.1
  let A := fun x j => f.components u.potential x j+b x j
  have hb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b := formPart.contDiff.contMDiff.comp hv
  have hbj := contMDiff_pi_module_iff.mp hb
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := gaugePart.contDiff.contMDiff.comp hv
  have hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ :=
    ((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1
  have hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ := hΦ.add (spinPart.contDiff.contMDiff.comp hv)
  have dΦ (x : M) : f.dirac (f.components u.potential) Φ x = 0 := by
    rw [dirac_const_smul _ _ hu.1,hu.2.2.1,smul_zero]
  let G := fun y j => moment j (Φ y)
  let H := fun y j => f.curl b y j + (1/2:ℝ)*G y j
  let F := fun y j => H y j + η*f.components a y j
  have hcB := HessianEnergy.smooth_curl_coefficients f hbj
  have hG := moments_smooth hΦ
  have hH (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => H y j) :=
    (hcB j).add (contMDiff_const.mul (hG j))
  have ha (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => f.components a y j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (f.vec j)
  have hF (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => F y j) := (hH j).add (contMDiff_const.mul (ha j))
  have divF (x : M) : f.divergence F x = 0 := by
    have hcurl : f.divergence (f.curl b) x = 0 := by
      have hh := framed_divergence_curl_zero g (oneFormOfComponents f b hbj) x
      change f.divergence (f.curl (f.components _)) x = 0 at hh
      rwa [components_oneFormOfComponents] at hh
    have hm : f.divergence G x = 0 := by
      change f.divergence (fun y j => moment j (Φ y)) x = 0
      rw [← dirac_phase_component f (f.components u.potential) hΦ,dΦ,map_zero]
      simp
    dsimp only [F]
    rw [divergence_add_smul f hH ha]
    dsimp only [H]
    have contact : f.divergence (f.components a) x = 0 := framed_contact_divergence_zero g x
    rw [divergence_add_smul f hcB (show ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y => G y j) from hG),hcurl,hm,contact]
    ring
  have mag (x : M) (j : Fin 3) : f.deriv j z x = F x j-moment j (ψ x)/2 := by
    have hh := congrArg (fun w : Variation => w.1 j) (eqn x)
    change f.curl b x j - (moment j (ψ x) - moment j (Φ x))/2 + η*f.components a x j - f.deriv j z x = 0 at hh
    dsimp only [F,H,G]
    linarith only [hh]
  have dir (x : M) : f.dirac A ψ x = -(z x • (Complex.I • ψ x)) := by
    have hh := congrArg (fun w : Variation => w.2.1) (eqn x)
    change f.dirac A ψ x - f.dirac (f.components u.potential) Φ x + (Complex.I*(z x:ℂ)) • ψ x = 0 at hh
    rw [dΦ,sub_zero,phase_eq] at hh
    exact eq_neg_of_add_eq_zero_left hh
  obtain ⟨dg,zψ⟩ := extended_gauge_vanishes g A F hF divF hψ hz mag dir
  exact ⟨dg,fun x => (phase_eq (z x) (ψ x)).trans (zψ x)⟩

/-- Add the smooth one-form part of a variation to the base potential. -/
def slicePotential (u : Configuration I M) (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : OneForm I (M := M) :=
  u.potential + oneFormOfComponents g.frame (fun x => (v x).1)
    (contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp hv))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem slicePotential_components (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    g.frame.components (slicePotential g u hv) = fun y j => g.frame.components u.potential y j + (v y).1 j := by
  let hb := contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp hv)
  let b := fun x => (v x).1
  funext x j
  change g.frame.components u.potential x j + g.frame.components (oneFormOfComponents g.frame b hb) x j = _
  exact congrArg (g.frame.components u.potential x j + ·) (congrFun (congrFun (components_oneFormOfComponents g.frame b hb) x) j)

/-- Reconstruct a configuration, in the original spinor normalization, from
  the physical field displacement. Its curvature is the exterior derivative. -/
def sliceConfiguration (r : ℝ) (u : Configuration I M) (s : ℝ) (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : Configuration I M :=
  let P := slicePotential g u hv
  { potential := P
    curvature := frameExterior g.frame P
    spinor := (Real.sqrt (2*s))⁻¹ • fun x => Real.sqrt (2*r) • u.spinor x + (v x).2.1 }

/-- Each smooth zero of the centered extended equation is a genuine solution
  at its new coupling. No irreducibility assumption is needed. -/
theorem sliceConfiguration_solves {s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hu : Solves g h r u)
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (eqn : ∀ x, sliceResidual g (u := u) r v (s-r) x = 0) :
    Solves g h s (sliceConfiguration g r u s hv) := by
  let f := g.frame
  let b := fun y => (v y).1
  let hb := contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp hv)
  let Q := oneFormOfComponents f b hb
  let P := slicePotential g u hv
  let Φ := (Real.sqrt (2*r)) • u.spinor
  let ψ := fun x => Φ x + (v x).2.1
  let α := Real.sqrt (2*s)
  let w := sliceConfiguration g r u s hv
  have hQ : f.components Q = b := components_oneFormOfComponents f b hb
  have hP : f.components P = fun y j => f.components u.potential y j + b y j := slicePotential_components g hv
  have hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ := ((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1
  have hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ := hΦ.add (spinPart.contDiff.contMDiff.comp hv)
  have hα : α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have physical (x : M) : α • w.spinor x = ψ x := smul_inv_smul₀ hα (ψ x)
  obtain ⟨dz,zψ⟩ := slice_gauge_vanishes g hu hv eqn
  refine ⟨(α⁻¹ • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hψ,
    frameExterior_derivative f P,?_,?_⟩
  · intro x
    change f.dirac (f.components P) (α⁻¹ • ψ) x = 0
    rw [dirac_const_smul _ _ hψ,hP]
    have hh := congrArg (fun k : Variation => k.2.1) (eqn x)
    change f.dirac (fun y j => f.components u.potential y j + b y j) ψ x - f.dirac (f.components u.potential) Φ x + _ = 0 at hh
    have dΦ : f.dirac (f.components u.potential) Φ x = 0 := by rw [dirac_const_smul _ _ hu.1,hu.2.2.1,smul_zero]
    rw [dΦ,zψ x,sub_zero,add_zero] at hh
    rw [hh,smul_zero]
  · intro x j
    change f.magnetic (frameExterior f P) x j = s*(moment j (w.spinor x)-f.components a x j) + f.curl (f.components h) x j
    rw [frame_magnetic_curl f (frameExterior_derivative f P)]
    have cp : f.curl (f.components P) x j = f.curl (f.components u.potential) x j + f.curl b x j := by
      have hc := curl_add_smul (f := f) u.potential Q 1 x j
      rw [one_smul,one_mul,hQ] at hc
      exact hc
    have cb : f.curl (f.components u.potential) x j = r*(moment j (u.spinor x)-f.components a x j) + f.curl (f.components h) x j :=
      (frame_magnetic_curl f hu.2.1 x j).symm.trans (hu.2.2.2 x j)
    have wm : moment j (ψ x) = (2*s)*moment j (w.spinor x) := by
      rw [←physical x,moment_real_smul,show α^2 = 2*s from Real.sq_sqrt (by positivity)]
    have um : moment j (Φ x) = (2*r)*moment j (u.spinor x) := by
      change moment j (Real.sqrt (2*r) • u.spinor x) = _
      rw [moment_real_smul,Real.sq_sqrt (by positivity)]
    have hh := congrArg (fun k : Variation => k.1 j) (eqn x)
    change f.curl b x j - (moment j (ψ x)-moment j (Φ x))/2 + (s-r)*f.components a x j - _ = 0 at hh
    rw [dz x j,wm,um] at hh
    rw [cp,cb]
    linarith only [hh]

/-- A graph zero with a smooth representative satisfies the centered equation
  at every point, including the affine Coulomb row. -/
theorem sliceResidual_of_graph_zero (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (y : GraphHilbert.Space (operator g hu r 1)) (d : Domain g) (rep : graphValue g hu r 1 y = smoothAsLp g d)
    (zero : monopoleResidual g hu r (y,η) = 0) :
    ∀ x, sliceResidual g (u := u) r (field g d) η x = 0 := by
  have inj : Function.Injective (graphValue g hu r 1) :=
    (physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r 1))
  have hy : y = GraphHilbert.testGraph _ d := inj (rep.trans ((graphValue_test g hu r 1 d).trans (physicalEquiv_coe g d)).symm)
  subst y
  let s := fun x => fiberEquiv (sliceResidual g (u := u) r (field g d) η x)
  have ha : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components a) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)
  have ha' : Continuous (fun x : M => fiberEquiv (g.frame.components a x,0,0)) :=
    fiberEquiv.continuous.comp (ha.continuous.prodMk (continuous_const.prodMk continuous_const))
  have hd := (field_smooth g d).continuous
  let D := fun x => fiberEquiv (hessian g r u 1 (field g d) x)
  let A := fun x => η • fiberEquiv (g.frame.components a x,0,0)
  let Q := fun x => quadraticFiber (field g d x) (field g d x)
  have hD : Continuous D := fiberEquiv.continuous.comp (HessianEnergy.hessian_smooth g hu r 1 (field_smooth g d)).continuous
  have hA : Continuous A := ha'.const_smul η
  have hQ : Continuous Q := (quadraticFiber.continuous.comp hd).clm_apply hd
  have he : s = fun x => D x + A x + Q x := funext (sliceResidual_eq g hu r (field_smooth g d) η)
  have hc : Continuous s := he.symm ▸ (hD.add hA).add hQ
  have hae := monopoleResidual_test g hu r d η
  rw [zero] at hae
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have hf : s = 0 := Measure.eq_of_ae_eq (hae.symm.trans (Lp.coeFn_zero (p := 2) (E := Fiber) (μ := g.vol))) hc continuous_zero
  intro x
  exact fiberEquiv.injective ((congrFun hf x).trans fiberEquiv.map_zero.symm)

/-- Reconstruct a genuine smooth monopole at the physical coupling from an
  analytic graph zero as soon as its measured field has a smooth representative. -/
theorem solves_of_smooth_graph_zero {s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hu : Solves g h r u)
    (y : GraphHilbert.Space (operator g hu.1 r 1)) (d : Domain g) (rep : graphValue g hu.1 r 1 y = smoothAsLp g d)
    (zero : monopoleResidual g hu.1 r (y,s-r) = 0) :
    Solves g h s (sliceConfiguration g r u s (field_smooth g d)) :=
  sliceConfiguration_solves g hr hs hu (field_smooth g d) (sliceResidual_of_graph_zero g hu.1 y d rep zero)

omit [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
/-- Recovering the physical field removes only its auxiliary gauge scalar. -/
theorem displacement_sliceConfiguration {s : ℝ} (hs : 0 < s) (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    displacement g r u s (sliceConfiguration g r u s hv) x = ((v x).1,(v x).2.1,0) := by
  have hP := congrFun (slicePotential_components (u := u) g hv) x
  apply Prod.ext
  · funext j
    change g.frame.components (slicePotential g u hv) x j - g.frame.components u.potential x j = (v x).1 j
    rw [congrFun hP j]
    abel
  · refine Prod.ext ?_ rfl
    let α := Real.sqrt (2*s)
    have hα : α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    change α • (α⁻¹ • (Real.sqrt (2*r) • u.spinor x+(v x).2.1)) - Real.sqrt (2*r) • u.spinor x = _
    rw [smul_inv_smul₀ hα,add_sub_cancel_left]

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
