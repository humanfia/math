-- Adapted from this LOT tree, o070/x0171 at deb4397, StationaryEnergy.lean.
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Obl.Weinstein__hessianSpectralWindows.SpinorVariation
import Submission.Obl.Weinstein__hessianSpectralWindows.FramedVolume
import Submission.Obl.Weinstein__spatialDefectActionApproximation.Measurements

/-! The integrated Dirac square bounds the fourth spinor moment in terms of
the two spatial equation errors, uniformly over all smooth connections. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet
open Submission.Obl.Weinstein__framedPrimitivePairing (spinor_moment_norm)
open Submission.Obl.Weinstein__spatialDefectActionApproximation (magneticRow defectDensity Measured)
open Set MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M]

private def lowerOrder (f : Frame I M) (h : OneForm I (M := M)) (x : M)
    (J : CylinderJet) : Spinor :=
  cylinderError f h x J - ∑ i, ∑ j, f.christoffel i i j x • J.1.2 j

private theorem lowerOrder_bound (f : Frame I M) (h : OneForm I (M := M)) :
    ∃ K ≥ (0 : ℝ), ∀ x J, ‖lowerOrder f h x J‖ ≤ K * ‖J‖ := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K,hK,herr⟩ := cylinderError_bound f h
  have bounds (i j : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (f := f.christoffel i i j) (((frame_bracket_smooth f i i j).sub
      (frame_bracket_smooth f i j i)).add (frame_bracket_smooth f j i i) |>.div_const 2).continuous.continuousOn
  choose B hB using bounds
  refine ⟨K + ∑ i, ∑ j, |B i j|, by positivity, fun x J => ?_⟩
  apply (norm_sub_le ..).trans
  rw [add_mul,Finset.sum_mul]
  refine add_le_add (herr x J) ((norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact mul_le_mul ((hB i j x (mem_univ x)).trans (le_abs_self _))
    (((norm_le_pi_norm J.1.2 j).trans (norm_snd_le J.1)).trans (norm_fst_le J))
    (norm_nonneg _) (abs_nonneg _)

private theorem magnetic_pair (m : Fin 3 → ℝ) (s : Spinor) :
    spinPair (spinCliffImag m s) s = -∑ j, m j * moment j s := by
  have term (j : Fin 3) : spinPair (imagCoeff (m j) • cliffL j s) s = -(m j * moment j s) := by
    simp [spinPair_value,imagCoeff_apply,moment,realPair,Complex.add_re,Complex.mul_re,
      Complex.mul_im,smul_eq_mul]
    ring
  simp only [spinCliffImag,sum_apply,smul_apply,map_sum,term,Finset.sum_neg_distrib]

private def current (f : Frame I M) (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) (j : Fin 3) :=
  spinPair (spinCov f b j s x) (s x)

private theorem current_smooth (f : Frame I M) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => current f b s x j) := by
  let := FiniteDimensional.completeSpace ℝ E
  exact spinPair_smooth (spinCov_smooth f hb hs j) hs

private theorem current_divergence (f : Frame I M) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    let v j := spinCov f b j s x
    f.divergence (current f b s) x = spinPair (spinRoughLap f b s x) (s x) +
      ∑ j, spinPair (v j) (v j) - spinPair (∑ i, ∑ j, f.christoffel i i j x • v j) (s x) := by
  let := FiniteDimensional.completeSpace ℝ E
  dsimp only
  simp only [Frame.divergence,current,spinPair_deriv f b (spinCov_smooth f hb hs _) hs,
    spinRoughLap,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

variable [I.Boundaryless] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem radial_identity (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M)
    (hc : IsExteriorDerivative I u.potential u.curvature)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (x : M) :
    let f := g.frame
    let s := u.spinor
    let b := f.components u.potential
    let d := f.dirac b s
    let z := spinPair (s x) (s x)
    let v j := spinCov f b j s x
    f.divergence (current f b s) x + spinPair (f.dirac b d x) (s x) =
      (∑ j, spinPair (v j) (v j)) + r*z^2 -
      r * (∑ j, f.components a x j * moment j (s x)) +
      (∑ j, magneticRow g h r u x j * moment j (s x)) +
      spinPair (lowerOrder f h x ((s x,v),-(d x))) (s x) := by
  let f := g.frame
  let b := f.components u.potential
  let s := u.spinor
  let v j := spinCov f b j s x
  let d := f.dirac b s
  let m j := moment j (s x)
  have hsq := spin_laplace_dirac_principal f h hc hs x
  have hp := congrArg (fun w : Spinor => spinPair w (s x)) hsq
  change spinPair (spinRoughLap f b s x + diracPrincipal f b d x) (s x) =
    spinPair (diracRemainder f h x (s x,v) + spinCliffImag (f.curl (f.components h) x) (s x) -
      spinCliffImag (f.magnetic u.curvature x) (s x)) (s x) at hp
  simp only [map_add,add_apply,map_sub,sub_apply,magnetic_pair] at hp
  have hb (j : Fin 3) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (f.vec j)
  have hm : ∑ j, m j ^ 2 = (spinPair (s x) (s x))^2 := by
    rw [spinPair_value]; exact spinor_moment_norm _
  have he : (∑ j, f.magnetic u.curvature x j * m j) -
      (∑ j, f.curl (f.components h) x j * m j) =
      r * (spinPair (s x) (s x))^2 - r * (∑ j, f.components a x j * m j) +
      (∑ j, magneticRow g h r u x j * m j) := by
    rw [← hm, Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [magneticRow,f,m,s]
    ring
  have div := current_divergence f (b := b) (s := s) hb hs x
  dsimp only [f,b,s,v,d,m] at hp he div ⊢
  rw [div,dirac_decomposition g.frame (g.frame.components u.potential)
    (g.frame.dirac (g.frame.components u.potential) u.spinor) x]
  simp only [lowerOrder,cylinderError,Prod.fst,Prod.snd,map_neg,map_sub,sub_apply,map_add,add_apply,
    sub_neg_eq_add]
  linarith only [hp,he]

private theorem mixed_bound (e : Fin 3 → ℝ) (s : Spinor) :
    -(∑ j, e j * moment j s) ≤ (∑ j, e j ^ 2) + (spinPair s s)^2/4 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show -(e j * moment j s) ≤ e j ^ 2 + (moment j s)^2/4 from
      by nlinarith only [sq_nonneg (e j + moment j s / 2)])
  simpa only [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    spinor_moment_norm,spinPair_value] using h

private theorem absorb_geometry {e G K z : ℝ} (hz : 0 ≤ z)
    (err : -e ≤ 2*(K*(Real.sqrt z + G))*Real.sqrt z) :
    -e ≤ G^2 + (2*K+K^2)*z := by
  nlinarith only [err,sq_nonneg (G-K*Real.sqrt z),
    show K*(Real.sqrt z)^2 = K*z by rw [Real.sq_sqrt hz],
    show K^2*(Real.sqrt z)^2 = K^2*z by rw [Real.sq_sqrt hz]]

private theorem absorb_radial {div op v d G geom z r contact magnetic errors dn T K : ℝ}
    (hi : div + op = v + r*z^2 - r*contact + magnetic + geom)
    (hG : G^2 = v+d) (hg : -geom ≤ G^2+(2*K+K^2)*z)
    (hm : -magnetic ≤ errors+z^2/4) (hc : r*contact ≤ T*z)
    (hr : z^2 ≤ r*z^2) (hd : d ≤ 2*dn) (he : 0 ≤ errors) :
    z^2 ≤ 4*div + 4*(op-d) + 16*(dn+errors) + 4*(T+2*K+K^2)^2 := by
  nlinarith only [hi,hG,hg,hm,hc,hr,hd,he,sq_nonneg (z-(T+2*K+K^2)),
    sq_nonneg (T+2*K+K^2)]

set_option maxHeartbeats 1200000 in
private theorem fourth_pointwise (h : OneForm I (M := M)) {T K : ℝ} (hK : 0 ≤ K)
    (bd : ∀ x J, ‖lowerOrder g.frame h x J‖ ≤ K*‖J‖)
    {r : ℝ} (hr : 1 ≤ r) (hT : r ≤ T) (u : Configuration I M)
    (hc : IsExteriorDerivative I u.potential u.curvature)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (x : M) :
    let f := g.frame
    let b := f.components u.potential
    let s := u.spinor
    let d := f.dirac b s
    let z := spinPair (s x) (s x)
    z^2 ≤ 4*f.divergence (current f b s) x +
      4*(spinPair (f.dirac b d x) (s x) - spinPair (d x) (d x)) +
      16*(‖d x‖^2 + ∑ j, (magneticRow g h r u x j)^2) + 4*(T+2*K+K^2)^2 := by
  let f := g.frame
  let b := f.components u.potential
  let s := u.spinor
  let d := f.dirac b s
  let v j := spinCov f b j s x
  let z := spinPair (s x) (s x)
  let μ := magneticRow g h r u x
  let J : CylinderJet := ((s x,v),-(d x))
  let G := Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair (d x) (d x))
  have Gsq : G^2 = (∑ j, spinPair (v j) (v j)) + spinPair (d x) (d x) :=
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => spinPair_nonneg _) (spinPair_nonneg _))
  have jet : ‖J‖ ≤ Real.sqrt z + G := by
    simpa only [J,z,G, map_neg,neg_apply,neg_neg] using jet_norm_bound (s x) v (-(d x))
  have err : -spinPair (lowerOrder f h x J) (s x) ≤ 2*(K*(Real.sqrt z + G))*Real.sqrt z :=
    (neg_le_abs _).trans ((spinPair_bound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ((bd x J).trans (mul_le_mul_of_nonneg_left jet hK)) (by norm_num))
      (spin_norm_le _) (norm_nonneg _) (mul_nonneg (by norm_num)
        (mul_nonneg hK (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))))
  have hz : 0 ≤ z := spinPair_nonneg _
  have geom := absorb_geometry hz err
  have sect : (∑ j, f.components a x j * moment j (s x)) ≤ z := by
    simpa only [z,spinPair_value] using
      (le_abs_self _).trans (moment_contraction_le _ (g.unit x) (s x))
  have contact : r * (∑ j, f.components a x j * moment j (s x)) ≤ T*z :=
    (mul_le_mul_of_nonneg_left sect (zero_le_one.trans hr)).trans (mul_le_mul_of_nonneg_right hT hz)
  have reaction : z^2 ≤ r*z^2 := le_mul_of_one_le_left (sq_nonneg _) hr
  have dd : spinPair (d x) (d x) ≤ 2*‖d x‖^2 := by
    simpa only [sq,mul_assoc] using (le_abs_self _).trans (spinPair_bound (d x) (d x))
  have he := mixed_bound μ (s x)
  have hi := radial_identity g h r u hc hs x
  have herrSq : 0 ≤ ∑ j, μ j^2 := Finset.sum_nonneg fun j _ => sq_nonneg (μ j)
  dsimp only [J,μ,z,d,v,s,b,f] at hi he Gsq geom contact reaction dd herrSq ⊢
  exact absorb_radial hi Gsq geom he contact reaction dd herrSq

variable [T2Space M] [BorelSpace M]

theorem density_continuous (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hc : IsExteriorDerivative I u.potential u.curvature) : Continuous (defectDensity g h r u) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn (spinPair_smooth hs hs).continuous.continuousOn
  have measured : Measured g h r K (∫ x, defectDensity g h r u x ∂g.vol) u := ⟨hs,hc,fun x =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,spinPair_value] using hK x (mem_univ x)),le_rfl⟩
  exact Measured.continuous_density g h measured

/-- A bounded physical squared residual at couplings in [1,T] controls the raw
fourth moment uniformly, even when the potential has large harmonic part. -/
theorem fourth_moment (h : OneForm I (M := M)) (T : ℝ) :
    ∃ S ≥ (0 : ℝ), ∀ {r : ℝ}, 1 ≤ r → r ≤ T → ∀ (u : Configuration I M),
      ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor → IsExteriorDerivative I u.potential u.curvature →
      (∫ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖^2 +
        ∑ j, (magneticRow g h r u x j)^2 ∂g.vol) ≤ 1 →
      (∫ x, ‖u.spinor x‖^4 ∂g.vol) ≤ S := by
  let := FiniteDimensional.completeSpace ℝ E
  let := framed_volume_finite g
  obtain ⟨K,hK,bd⟩ := lowerOrder_bound g.frame h
  let H := 4*(T+2*K+K^2)^2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨16+g.vol.real univ*H,by positivity,?_⟩
  intro r hr hT u hs hc defect
  let f := g.frame
  let b := f.components u.potential
  let s := u.spinor
  let d := f.dirac b s
  let U := current f b s
  let e (x : M) := ‖d x‖^2 + ∑ j, (magneticRow g h r u x j)^2
  have hInt {v : M → ℝ} (hv : Continuous v) : Integrable v g.vol :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (j : Fin 3) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (f.vec j)
  have hd : ContMDiff I 𝓘(ℝ,Spinor) ∞ d := ContactSpinConnection.dirac_smooth f hb hs
  have hd' : ContMDiff I 𝓘(ℝ,Spinor) ∞ (f.dirac b d) := ContactSpinConnection.dirac_smooth f hb hd
  have hU (j : Fin 3) := current_smooth f hb hs j
  let v := f.divergence U
  let p (x : M) := spinPair (f.dirac b d x) (s x)
  let q (x : M) := spinPair (d x) (d x)
  have hdiv : Integrable v g.vol := framed_divergence_integrable g U hU
  have i₁ : Integrable p g.vol := hInt (spinPair_smooth hd' hs).continuous
  have i₂ : Integrable q g.vol := hInt (spinPair_smooth hd hd).continuous
  have ie : Integrable e g.vol := hInt (density_continuous g h r u hs hc)
  have localbound (x : M) : ‖s x‖^4 ≤ 4*f.divergence U x +
      4*(spinPair (f.dirac b d x) (s x)-spinPair (d x) (d x)) + 16*e x + H := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (spin_norm_le (s x)) 2
    rw [Real.sq_sqrt (spinPair_nonneg _)] at hsq
    have h4 := pow_le_pow_left₀ (sq_nonneg ‖s x‖) hsq 2
    exact (by simpa only [← pow_mul] using h4 : ‖s x‖^4 ≤ _).trans (fourth_pointwise g h hK bd hr hT u hc hs x)
  have bound := integral_mono (hInt (hs.continuous.norm.pow 4))
    ((((hdiv.const_mul 4).add ((i₁.sub i₂).const_mul 4)).add (ie.const_mul 16)).add
      (integrable_const H)) localbound
  have adj : (∫ x, p x ∂g.vol) = ∫ x, q x ∂g.vol := by
    simpa only [p,q,f,b,d,s,spinPair_value] using
      frame_dirac_formal_adjoint g b (fun j => (hb j).continuous) hd hs
  have zerodiv : (∫ x, v x ∂g.vol) = 0 := framed_integral_divergence g U hU
  change (∫ x, ‖s x‖^4 ∂g.vol) ≤ ∫ x, 4*v x+4*(p x-q x)+16*e x+H ∂g.vol at bound
  rw [integral_add (f := fun x => 4*v x+4*(p x-q x)+16*e x)
      (((hdiv.const_mul 4).add ((i₁.sub i₂).const_mul 4)).add (ie.const_mul 16)) (integrable_const H),
    integral_add (f := fun x => 4*v x+4*(p x-q x)) ((hdiv.const_mul 4).add ((i₁.sub i₂).const_mul 4))
      (ie.const_mul 16),
    integral_add (g := fun x => 4*(p x-q x)) (hdiv.const_mul 4) ((i₁.sub i₂).const_mul 4),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_sub i₁ i₂,
    zerodiv,adj,sub_self,mul_zero,zero_add,integral_const,smul_eq_mul] at bound
  change (∫ x, e x ∂g.vol) ≤ 1 at defect
  linarith only [bound,defect]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy
