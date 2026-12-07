import Submission.Obl.Weinstein__perturbedRampUpperLimit.Cylinder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugeCovariance

/-! # The extended fields: physical mass and the full evolution defect -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert SpectralBands HessianGradient MeasureTheory Set
open scoped Manifold ContDiff Interval RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The curvature in the time direction in a gauge with time component z. -/
def electric (f : Frame I M) (F : ℝ × M → Variation) (p : ℝ × M) (j : Fin 3) :=
  deriv (fun t => (F (t,p.2)).1 j) p.1 - f.deriv j (fun y => (F (p.1,y)).2.2) p.2

def residual (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (F : ℝ × M → Variation) (p : ℝ × M) : Variation :=
  let B := fun y => (F (p.1,y)).1
  let S := fun y => (F (p.1,y)).2.1
  let Z := fun y => (F (p.1,y)).2.2
  ((fun j => electric g.frame F p j + g.frame.curl B p.2 j - moment j (S p.2) / 2 +
      ρ p.1*g.frame.components a p.2 j - g.frame.curl (g.frame.components h) p.2 j),
   TimePath.dt (fun q => (F q).2.1) p + g.frame.dirac B S p.2 + (Complex.I*(Z p.2:ℂ)) • S p.2,
   TimePath.dt (fun q => (F q).2.2) p + g.frame.divergence B p.2)

def fieldMass (F : ℝ × M → Variation) (t : ℝ) := ∫ x, fiberPair (F (t,x)) (F (t,x)) ∂g.vol

def gauged (Q : Lorenz.Angle I M) (u : Cylinder I M) (p : ℝ × M) : Variation :=
  (Q.translate g.frame u.B p,Q.rotate u.Φ p,Q.z p)

omit [T2Space M] [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem smooth_gauged (Q : Lorenz.Angle I M) (u : Cylinder I M) : TimePath.Smooth I (gauged g Q u) :=
  (Q.smooth_translate g.frame u.smoothB).prodMk_space ((Q.smooth_rotate u.smoothΦ).prodMk_space Q.hz)

omit [T2Space M] [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] in
theorem electric_gauged (Q : Lorenz.Angle I M) (u : Cylinder I M) (t : ℝ) (x : M) (j : Fin 3) :
    electric g.frame (gauged g Q u) (t,x) j = u.velocity (t,x) j :=
  Q.form_velocity g.frame u.smoothB t x j

omit [T2Space M] [CompactSpace M] [BorelSpace M] in
theorem residual_gauged (Q : Lorenz.Angle I M) (u : Cylinder I M) (h : OneForm I (M := M))
    (ρ : ℝ → ℝ) (t : ℝ) (x : M) :
    let R := residual g h ρ (gauged g Q u) (t,x)
    (∀ j, R.1 j = u.velocity (t,x) j + u.curl g (t,x) j - moment j (u.Φ (t,x))/2 +
      ρ t*g.frame.components a x j - g.frame.curl (g.frame.components h) x j) ∧
    ‖R.2.1‖ = ‖u.spinVelocity (t,x) + g.frame.dirac (fun y => u.B (t,y)) (fun y => u.Φ (t,y)) x‖ ∧
    R.2.2 = Q.residual g.frame u.B (t,x) := by
  refine ⟨fun j => ?_, Q.spin_defect g.frame u.B u.smoothΦ t x, rfl⟩
  dsimp only [residual,gauged, Cylinder.curl]
  rw [electric_gauged, Q.curl_translate g.frame u.smoothB, Q.rotate_moment]

omit [T2Space M] [I.Boundaryless] in
private theorem integrable_scalar (F : ℝ × M → ℝ) (hF : Continuous F) (t : ℝ) :
    Integrable (fun x => F (t,x)) g.vol := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  exact (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [I.Boundaryless] [T2Space M] in
theorem gauged_mass (Q : Lorenz.Angle I M) (u : Cylinder I M) {K : ℝ}
    (hK : ∀ p, realPair (u.Φ p) (u.Φ p) ≤ K) (t : ℝ) :
    fieldMass g (gauged g Q u) t ≤ Q.mass g u.B t + g.vol.real univ * K := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let N (p : ℝ × M) := (∑ j, (Q.translate g.frame u.B p j)^2) + (Q.z p)^2
  have hn : Continuous N := (continuous_finsetSum _ (fun i _ =>
    ((contMDiff_pi_module_iff.mp (Q.smooth_translate g.frame u.smoothB) i).continuous.pow 2))).add (Q.hz.continuous.pow 2)
  have ni : Integrable (fun x => N (t,x)) g.vol :=
    (hn.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : (∫ x, N (t,x)+K ∂g.vol) = Q.mass g u.B t + g.vol.real univ * K := by
    rw [integral_add ni (integrable_const K),integral_const]
    rfl
  rw [← hi]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => fiberPair_nonneg _)
    (ni.add (integrable_const K))
  filter_upwards with x
  change fiberPair (gauged g Q u (t,x)) (gauged g Q u (t,x)) ≤ N (t,x)+K
  rw [fiberPair_self]
  change _ + (‖(Q.rotate u.Φ (t,x)).1‖^2 + ‖(Q.rotate u.Φ (t,x)).2‖^2) + _ ≤ _
  rw [← realPair_self_eq_sq_norms,Q.rotate_length]
  dsimp only [N,gauged]
  linarith only [hK (t,x)]

/-- A pointwise connection and spinor defect, together with the L² scalar
error, give a bound for the full physical squared defect on the time slice. -/
theorem residual_mass (Q : Lorenz.Angle I M) (u : Cylinder I M) {h : OneForm I (M := M)}
    {ρ : ℝ → ℝ} {K δ ε : ℝ} (ha : u.Approximate g h ρ K δ) (t : ℝ)
    (hs : (∫ x, (Q.residual g.frame u.B (t,x))^2 ∂g.vol) ≤ ε^2) :
    fieldMass g (residual g h ρ (gauged g Q u)) t ≤ g.vol.real univ * (5*δ^2) + ε^2 := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let R := residual g h ρ (gauged g Q u)
  let z (x : M) := Q.residual g.frame u.B (t,x)
  have hz : TimePath.Smooth I (Q.residual g.frame u.B) :=
    (TimePath.smooth_dt Q.hz).add (TimePath.smooth_divergence g.frame (B := Q.translate g.frame u.B)
      (Q.smooth_translate g.frame u.smoothB))
  have zi : Integrable (fun x => (z x)^2) g.vol :=
    integrable_scalar g _ (hz.continuous.pow 2) t
  have hi : (∫ x, 5*δ^2+(z x)^2 ∂g.vol) ≤ g.vol.real univ * (5*δ^2) + ε^2 := by
    rw [integral_add (integrable_const _) zi,integral_const]
    exact add_le_add le_rfl hs
  apply le_trans _ hi
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => fiberPair_nonneg _)
    ((integrable_const _).add zi)
  filter_upwards with x
  change fiberPair (R (t,x)) (R (t,x)) ≤ 5*δ^2+(z x)^2
  obtain ⟨hm,hd,hz'⟩ := residual_gauged g Q u h ρ t x
  have hcoeff (j : Fin 3) : ((R (t,x)).1 j)^2 ≤ δ^2 := by
    have hp : |(R (t,x)).1 j| ≤ δ := (hm j) ▸ ha.connection t x j
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hS : ‖(R (t,x)).2.1‖ ≤ δ := hd.trans_le (ha.dirac t x)
  have h₁ := (norm_fst_le (R (t,x)).2.1).trans hS
  have h₂ := (norm_snd_le (R (t,x)).2.1).trans hS
  have hc : (∑ j, ((R (t,x)).1 j)^2) ≤ 3*δ^2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoeff j)
  rw [fiberPair_self]
  change _ + (_ + _) + ((R (t,x)).2.2)^2 ≤ _
  rw [show (R (t,x)).2.2 = z x from hz']
  linarith only [hc,pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended
