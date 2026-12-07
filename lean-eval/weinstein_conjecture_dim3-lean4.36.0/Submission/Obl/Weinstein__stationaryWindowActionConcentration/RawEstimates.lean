import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphValues
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.Representatives

/-! # From the pointwise monopole defects to the physical graph norm -/

noncomputable section
set_option maxHeartbeats 600000
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open HessianGradient SpectralBands Set Filter MeasureTheory CoulombAction
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "U" => referenceConfig g h
local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "T" => graphAction g h₀ 0 1
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber

def state (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : Domain g :=
  ofSmooth g (displacement_smooth g h₀ hu (r := 0) (s := r))

theorem state_field (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (x : M) :
    field g (state g h r hu) x =
      (g.frame.components u.potential x-g.frame.components h x,Real.sqrt (2*r) • u.spinor x,0) := by
  change (_,Real.sqrt (2*r) • u.spinor x - Real.sqrt (2*0) • (0 : Spinor),0) = _
  simp [referenceConfig]

private theorem residual_field {r K δ : ℝ} (hr : 0 ≤ r) {u : Configuration I M} (hu : NearSolution g h r K δ u)
    (hd : ∀ x, g.frame.divergence (fun y => g.frame.components u.potential y-g.frame.components h y) x = 0)
    (x : M) : sliceResidual g (u := U) 0 (field g (state g h r hu.smooth)) r x =
      (fun j => g.frame.magnetic u.curvature x j - r * (moment j (u.spinor x)-g.frame.components a x j) -
        g.frame.curl (g.frame.components h) x j,
       Real.sqrt (2*r) • g.frame.dirac (g.frame.components u.potential) u.spinor x,0) := by
  let f := g.frame
  let b := fun y => f.components u.potential y - f.components h y
  let α := Real.sqrt (2*r)
  let ψ := α • u.spinor
  have hB : (fun y j => f.components h y j + b y j) = f.components u.potential := by
    funext y j
    change f.components h y j + (f.components u.potential y j - f.components h y j) = f.components u.potential y j
    abel
  have curl (j : Fin 3) : f.curl b x j = f.magnetic u.curvature x j - f.curl (f.components h) x j := by
    have eq : b = f.components (u.potential + (-1:ℝ) • h) := by
      funext y j
      change f.components u.potential y j - f.components h y j =
        f.components u.potential y j + (-1:ℝ)*f.components h y j
      ring
    rw [eq,curl_add_smul,← frame_magnetic_curl f hu.exterior]
    ring
  have dz (j : Fin 3) : f.deriv j (fun _ : M => (0:ℝ)) x = 0 := by rw [Frame.deriv,mfderiv_const]; rfl
  have D := (reference_solves g h).2.2.1 x
  change f.dirac (f.components h) (fun _ => 0) x = 0 at D
  rw [show field g (state g h r hu.smooth) = fun y => (b y,ψ y,0) from funext (state_field g h r hu.smooth)]
  change (fun j => f.curl b x j - (moment j ((Real.sqrt (2*0) • (0 : Spinor)) + ψ x) -
        moment j (Real.sqrt (2*0) • (0 : Spinor)))/2 + r*f.components a x j - f.deriv j (fun _ => 0) x,
      f.dirac (fun y j => f.components h y j + b y j) (fun y => Real.sqrt (2*0) • (0:Spinor) + ψ y) x -
        f.dirac (f.components h) (fun _ => Real.sqrt (2*0) • (0:Spinor)) x +
          (Complex.I*(0:ℂ)) • (Real.sqrt (2*0) • (0:Spinor) + ψ x),
      f.divergence b x + realPair (Complex.I • (Real.sqrt (2*0) • (0:Spinor))) (ψ x)) = _
  have m0 (j : Fin 3) : moment j (0 : Spinor) = 0 := by simp [moment,realPair]
  simp only [smul_zero,zero_add,m0,sub_zero,dz,hB,D,mul_zero,zero_smul,add_zero,
    realPair,Prod.fst_zero,Prod.snd_zero,star_zero,Complex.zero_re,zero_mul]
  apply Prod.ext
  · funext j
    change f.curl b x j - moment j (α • u.spinor x) / 2 + r * f.components a x j = _
    rw [curl,moment_real_smul,show α^2 = 2*r from Real.sq_sqrt (by positivity)]
    ring
  · change (f.dirac (f.components u.potential) ψ x, f.divergence b x) =
        (α • f.dirac (f.components u.potential) u.spinor x, 0)
    rw [show f.divergence b x = 0 from hd x]
    exact congrArg (fun y : Spinor => (y,(0:ℝ))) (dirac_const_smul (f := f) _ α hu.smooth x)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

/-- The physical L² norm of the full residual is bounded by a fixed multiple of the frozen defect. -/
theorem residual_bound {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ (0:ℝ), ∀ {K δ : ℝ} {u : Configuration I M} (hu : NearSolution g h r K δ u),
      0 ≤ δ → (∀ x, g.frame.divergence (fun y => g.frame.components u.potential y - g.frame.components h y) x = 0) →
      ‖monopoleResidual g h₀ 0 (G (state g h r hu.smooth),r)‖ ≤ C*δ := by
  let one := (memLp_const (μ := g.vol) (p := 2) (1:ℝ)).toLp (fun _ => (1:ℝ))
  let F := ‖fiberEquiv.toContinuousLinearMap‖
  let b := max 1 (Real.sqrt (2*r))
  have hb : 1 ≤ b := le_max_left .. 
  refine ⟨F*b*‖one‖,mul_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans hb)) (norm_nonneg _),?_⟩
  intro K δ u hu hδ hd
  let d := state g h r hu.smooth
  have hnorm : ‖monopoleResidual g h₀ 0 (G d,r)‖ ≤ (F*(b*δ))*‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [monopoleResidual_test g h₀ 0 d r,(memLp_const (μ := g.vol) (p := 2) (1:ℝ)).coeFn_toLp]
      with x hx hone
    change one x = 1 at hone
    rw [hx,hone,norm_one,mul_one]
    apply (fiberEquiv.toContinuousLinearMap.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [residual_field g h hr hu hd]
    change max ‖_‖ (max ‖_‖ ‖(0:ℝ)‖) ≤ b * δ
    have h0 : 0 ≤ b*δ := mul_nonneg (zero_le_one.trans hb) hδ
    refine max_le ((pi_norm_le_iff_of_nonneg h0).mpr fun j => (hu.magnetic x j).trans ?_)
      (max_le ?_ (by simpa using h0))
    · exact le_mul_of_one_le_left hδ hb
    · rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (le_max_right ..) (hu.dirac x) (norm_nonneg _) (zero_le_one.trans hb)
  exact hnorm.trans_eq (by ring)

private theorem quadratic_bound (d : Domain g) {S : ℝ} (hS : ∀ x, ‖(field g d x).2.1‖ ≤ S) :
    ‖Q (G d) (G d)‖ ≤ (‖quadraticFiber‖*S)*‖d‖ := by
  rw [← norm_smoothAsLp g d]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [graphBilinear_test g h₀ 0 1 quadraticFiber d d,smoothAsLp_ae g d] with x hq hd
  rw [hq,hd]
  let v := field g d x
  have hs : ‖((0,v.2.1,(0:ℝ)) : Variation)‖ ≤ S := by simpa [Prod.norm_def] using hS x
  have hv : ‖v‖ ≤ ‖fiberEquiv v‖ := le_of_sq_le_sq (by rw [physical_norm_sq]; exact norm_sq_le_metric v) (norm_nonneg _)
  change ‖quadraticFiber ((0,v.2.1,0) : Variation) v‖ ≤ _
  exact quadraticFiber.le_of_opNorm₂_le_of_le le_rfl hs hv

private theorem state_norm_bound {r K δ L : ℝ} {u : Configuration I M} (hu : NearSolution g h r K δ u)
    (hb : (∫ x, ∑ j, (g.frame.components u.potential x j-g.frame.components h x j)^2 ∂g.vol) ≤ L) :
    ‖state g h r hu.smooth‖ ≤ Real.sqrt (L + g.vol.real univ * (Real.sqrt (2*r)^2 * K)) := by
  let α := Real.sqrt (2*r)
  let d := state g h r hu.smooth
  let P := fun x => ∑ j, (g.frame.components u.potential x j-g.frame.components h x j)^2
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro j _
    exact (((Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)).continuous.sub
      (Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j)).continuous).pow 2)
  let H := fun x => fiberPair (field g d x) (field g d x)
  have hH := (fiberPair.continuous.comp (field_smooth g d).continuous).clm_apply (field_smooth g d).continuous
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_eq]
  calc
    (∫ x, H x ∂g.vol) ≤ ∫ x, P x + α^2*K ∂g.vol := by
      apply integral_mono (hH.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hP.add continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
      intro x
      change fiberPair (field g d x) (field g d x) ≤ _
      rw [state_field,fiberPair_apply]
      change (∑ j, (g.frame.components u.potential x j-g.frame.components h x j) *
        (g.frame.components u.potential x j-g.frame.components h x j)) +
        realPair (α • u.spinor x) (α • u.spinor x) + (0:ℝ)*0 ≤ P x + α^2*K
      simp only [← sq]
      rw [realPair_smul_self]
      change P x + α^2 * realPair (u.spinor x) (u.spinor x) + (0:ℝ)^2 ≤ _
      linarith only [mul_le_mul_of_nonneg_left (hu.spin x) (sq_nonneg α)]
    _ ≤ _ := by
      rw [integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
        integral_const,smul_eq_mul]
      exact add_le_add_left hb _

/-- The full reference graph norm is uniformly bounded for all Coulomb
representatives with the prescribed spinor, connection and defect bounds. -/
theorem state_graph_bound {r K : ℝ} (hr : 0 ≤ r) (L : ℝ) :
    ∃ R : ℝ, ∀ {δ : ℝ} {u : Configuration I M} (hu : NearSolution g h r K δ u),
      0 ≤ δ → δ ≤ 1 → (∀ x, g.frame.divergence (fun y => g.frame.components u.potential y - g.frame.components h y) x = 0) →
      (∫ x, ∑ j, (g.frame.components u.potential x j - g.frame.components h x j)^2 ∂g.vol) ≤ L →
      ‖G (state g h r hu.smooth)‖ ≤ R := by
  let V := Real.sqrt (L + g.vol.real univ * (Real.sqrt (2*r)^2*K))
  let S := Real.sqrt (2*r) * Real.sqrt K
  obtain ⟨C,hC,est⟩ := residual_bound g h hr
  refine ⟨V + (C+‖couplingColumn g r‖ + (‖quadraticFiber‖*S)*V),?_⟩
  intro δ u hu hδ hδ' hd hb
  let d := state g h r hu.smooth
  have hv : ‖d‖ ≤ V := state_norm_bound g h hu hb
  have hspin (x : M) : ‖(field g d x).2.1‖ ≤ S := by
    rw [state_field,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hK := hu.spin x
    rw [realPair_self_eq_sq_norms] at hK
    rw [Prod.norm_def]
    exact max_le (Real.le_sqrt_of_sq_le (by linarith only [hK,sq_nonneg ‖(u.spinor x).2‖]))
      (Real.le_sqrt_of_sq_le (by linarith only [hK,sq_nonneg ‖(u.spinor x).1‖]))
  have hQ := quadratic_bound g h d hspin
  have hT : ‖T (G d)‖ ≤ C + ‖couplingColumn g r‖ + (‖quadraticFiber‖*S)*V := by
    let res := monopoleResidual g h₀ 0 (G d,r)
    have hres : ‖res‖ ≤ C := (est hu hδ hd).trans (by simpa using mul_le_mul_of_nonneg_left hδ' hC)
    have eq : T (G d) = res - couplingColumn g r - Q (G d) (G d) := by
      change T (G d) = T (G d) + couplingColumn g r + Q (G d) (G d) - couplingColumn g r - Q (G d) (G d)
      abel
    rw [eq]
    apply (norm_sub_le ..).trans
    exact add_le_add ((norm_sub_le ..).trans (add_le_add_left hres _)) (hQ.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg (ContinuousLinearMap.opNorm_nonneg quadraticFiber) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
  have eq := GraphHilbert.completed_norm_sq A (G d)
  rw [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe] at eq
  have hT' := graphAction_test g h₀ 0 1 d
  have eqT := congrArg norm hT'
  rw [(physicalEquiv g).norm_map,UniformSpace.Completion.norm_coe] at eqT
  apply le_trans (b := ‖d‖+‖A d‖)
  · exact le_of_sq_le_sq (by nlinarith only [eq,mul_nonneg (norm_nonneg d) (norm_nonneg (A d))]) (by positivity)
  · exact add_le_add hv (eqT ▸ hT)

end Submission.Obl.Weinstein__stationaryWindowActionConcentration
