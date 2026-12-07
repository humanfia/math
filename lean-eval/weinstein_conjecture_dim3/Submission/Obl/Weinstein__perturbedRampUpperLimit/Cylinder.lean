import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedRampEstimate.CylinderJet
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianAdjoint

/-! # Smooth cylinders and tests of their increments -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerContinuationData Submission.Lib.FramedFloerTransport
open MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

structure Cylinder (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  B : ℝ × M → Fin 3 → ℝ
  Φ : ℝ × M → Spinor
  smoothB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B
  smoothΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Spinor) ∞ Φ

namespace Cylinder

variable (u : Cylinder I M)

def velocity (z : ℝ × M) (j : Fin 3) := deriv (fun t => u.B (t,z.2) j) z.1

def spinVelocity (z : ℝ × M) := deriv (fun t => u.Φ (t,z.2)) z.1

variable [IsManifold I ∞ M]

theorem smooth_velocity : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ u.velocity := by
  apply contMDiff_pi_module_iff.mpr
  intro j
  exact Submission.Lib.FramedRampEstimate.smooth_time_derivative _
    ((contMDiff_pi_module_iff.mp u.smoothB) j)

theorem smooth_spinVelocity : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Spinor) ∞ u.spinVelocity :=
  Submission.Lib.FramedRampEstimate.smooth_time_derivative _ u.smoothΦ

variable [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def curl (z : ℝ × M) := g.frame.curl (fun y => u.B (z.1,y)) z.2

def kinetic (z : ℝ × M) : ℝ :=
  (∑ j, (u.velocity z j)^2) + realPair (u.spinVelocity z) (u.spinVelocity z)

def gain (ρ : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ x, -(∑ j, (u.velocity (t,x) j)^2) +
    deriv ρ t / 2 * ∑ j, g.frame.components a x j * u.curl g (t,x) j ∂g.vol

structure Approximate (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (K δ : ℝ) : Prop where
  spinBound : ∀ z, realPair (u.Φ z) (u.Φ z) ≤ K
  kineticBound : ∀ T : ℝ, 0 ≤ T → (∫ t in -T..T, ∫ x, u.kinetic (t,x) ∂g.vol) ≤ K
  connection : ∀ t x j, |u.velocity (t,x) j + u.curl g (t,x) j - moment j (u.Φ (t,x)) / 2 +
    ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j| ≤ δ
  dirac : ∀ t x, ‖u.spinVelocity (t,x) +
    g.frame.dirac (fun y => u.B (t,y)) (fun y => u.Φ (t,y)) x‖ ≤ δ

theorem mem_approximateGains_iff {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K δ v : ℝ} :
    v ∈ approximateGains g h ρ K δ ↔ ∃ u : Cylinder I M, u.Approximate g h ρ K δ ∧
      v = u.gain g ρ := by
  constructor
  · rintro ⟨B,Φ,hB,hΦ,hs,hK,hc,hd,hv⟩
    exact ⟨⟨B,Φ,hB,hΦ⟩,⟨hs,hK,hc,hd⟩,hv⟩
  · rintro ⟨u,h,hv⟩
    exact ⟨u.B,u.Φ,u.smoothB,u.smoothΦ,h.spinBound,h.kineticBound,h.connection,h.dirac,hv⟩

theorem gain_mem {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {p q K : ℝ} (hρ : UnitRamp p q ρ)
    (hu : u.Approximate g h ρ K 0) : u.gain g ρ ∈ rampGains g h p q := by
  refine ⟨ρ,u.B,u.Φ,hρ.1,hρ.2.1,hρ.2.2.1,hρ.2.2.2,u.smoothB,u.smoothΦ,⟨K,hu.spinBound⟩,?_,?_,rfl⟩
  · intro t x j
    change u.velocity (t,x) j = -u.curl g (t,x) j + _ - _ + _
    linarith only [(abs_nonpos_iff.mp (hu.connection t x j))]
  · intro t x
    exact eq_neg_of_add_eq_zero_left (norm_le_zero_iff.mp (hu.dirac t x))

end Cylinder

/-- The space-time pairing on the moving interval. -/
def slabPair [MeasurableSpace M] (μ : Measure M) (U V : ℝ × M → Fin 3 → ℝ) :=
  ∫ t in (0:ℝ)..1, ∫ x, ∑ j, U (t,x) j * V (t,x) j ∂μ

def contactTest [IsManifold I ∞ M] [MeasurableSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (ρ : ℝ → ℝ)
    (z : ℝ × M) (j : Fin 3) := deriv ρ z.1 * g.frame.components a z.2 j

section Pairing

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem continuous_pair {U V : ℝ × M → Fin 3 → ℝ} (hU : Continuous U) (hV : Continuous V) :
    Continuous (fun z : ℝ × M => ∑ j, U z j * V z j) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hU).mul ((continuous_apply j).comp hV)

private theorem spaceIntegral_continuous {F : ℝ × M → ℝ} (hF : Continuous F) :
    Continuous (fun t : ℝ => ∫ x, F (t,x) ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) (f := fun t x => F (t,x)) hF isCompact_univ)

private theorem slice_integrable {F : ℝ × M → ℝ} (hF : Continuous F) (t : ℝ) :
    Integrable (fun x => F (t,x)) μ :=
  (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The affine upper bound on minus the kinetic energy obtained by testing the
velocity against a fixed comparison velocity. -/
theorem slabPair_tangent {U V : ℝ × M → Fin 3 → ℝ} (hU : Continuous U) (hV : Continuous V) :
    2 * slabPair μ U V - slabPair μ V V ≤ slabPair μ U U := by
  let P (b d : ℝ × M → Fin 3 → ℝ) (z : ℝ × M) := ∑ j, b z j * d z j
  let S (F : ℝ × M → ℝ) (t : ℝ) := ∫ x, F (t,x) ∂μ
  have hP {b d} (hb : Continuous b) (hd : Continuous d) : Continuous (P b d) := continuous_pair hb hd
  have hI {F : ℝ × M → ℝ} (hc : Continuous F) : IntervalIntegrable (S F) volume 0 1 :=
    (spaceIntegral_continuous μ hc).intervalIntegrable ..
  change 2 * (∫ t in (0:ℝ)..1, S (P U V) t) - (∫ t in (0:ℝ)..1, S (P V V) t) ≤ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hI (hP hU hV)).const_mul _) (hI (hP hV hV))]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((hI (hP hU hV)).const_mul _).sub (hI (hP hV hV))) (hI (hP hU hU))
  intro t _
  dsimp only [S]
  rw [← integral_const_mul, ← integral_sub ((slice_integrable μ (hP hU hV) t).const_mul 2)
    (slice_integrable μ (hP hV hV) t)]
  apply integral_mono (((slice_integrable μ (hP hU hV) t).const_mul 2).sub
    (slice_integrable μ (hP hV hV) t)) (slice_integrable μ (hP hU hU) t)
  intro x
  dsimp only [P, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (U (t,x) j - V (t,x) j)]

end Pairing

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] in
theorem contactTest_continuous {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : Continuous (contactTest g ρ) := by
  apply continuous_pi
  intro j
  exact ((hρ.continuous_deriv (by simp)).comp continuous_fst).mul
    ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).continuous.comp continuous_snd)

/-- Curl is self-adjoint and the contact form has curl twice itself. This
identity applies to any continuous physical time curvature. -/
theorem gain_integral_eq_test {B V : ℝ × M → Fin 3 → ℝ} {ρ : ℝ → ℝ}
    (hB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B) (hV : Continuous V) (hρ : ContDiff ℝ ∞ ρ) :
    (∫ t in (0:ℝ)..1, ∫ x, -(∑ j, (V (t,x) j)^2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j ∂g.vol) =
      slabPair g.vol B (contactTest g ρ) - slabPair g.vol V V := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hA (j) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)
  have hc := continuous_pair hB.continuous (contactTest_continuous g hρ)
  have hk := continuous_pair hV hV
  rw [slabPair,slabPair,← intervalIntegral.integral_sub
    ((spaceIntegral_continuous g.vol hc).intervalIntegrable ..)
    ((spaceIntegral_continuous g.vol hk).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro t _
  have hs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => B (t,x)) :=
    hB.comp (contMDiff_const.prodMk contMDiff_id)
  have hcurl (j) := Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy.smooth_curl_coefficients
    g.frame (contMDiff_pi_module_iff.mp hs) j
  have hmag : Integrable (fun x => ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j) g.vol :=
    (continuous_finsetSum _ fun j _ => (hA j).continuous.mul (hcurl j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have adj := Submission.Obl.Weinstein__hessianSpectralWindows.framed_curl_adjoint g (b := g.frame.components a) hA
    (contMDiff_pi_module_iff.mp hs)
  simp_rw [pow_two]
  rw [integral_add (f := fun x => -(∑ j, V (t,x) j * V (t,x) j))
    (g := fun x => deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j)
    ((slice_integrable g.vol hk t).neg) (hmag.const_mul _),integral_neg,integral_const_mul]
  change _ + deriv ρ t / 2 * (∫ x, ∑ j, g.frame.components a x j *
    g.frame.curl (fun y => B (t,y)) x j ∂g.vol) = _
  rw [adj, ← integral_const_mul]
  suffices (∫ x, deriv ρ t / 2 * (∑ j, B (t,x) j * g.frame.curl (g.frame.components a) x j) ∂g.vol) =
      ∫ x, ∑ j, B (t,x) j * contactTest g ρ (t,x) j ∂g.vol by linarith
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [g.adapted]
  dsimp only [contactTest]
  ring

theorem Cylinder.gain_eq (u : Cylinder I M) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    u.gain g ρ = slabPair g.vol u.B (contactTest g ρ) - slabPair g.vol u.velocity u.velocity :=
  gain_integral_eq_test g u.smoothB u.smooth_velocity.continuous hρ

/-- Weak convergence against the contact test and the limiting velocity
suffices for the upper limit. The kinetic energies need no strong convergence. -/
theorem gain_eventually_le {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (u : ℕ → Cylinder I M) (w : Cylinder I M)
    (hb : Tendsto (fun n => slabPair g.vol (u n).B (contactTest g ρ)) atTop
      (𝓝 (slabPair g.vol w.B (contactTest g ρ))))
    (hv : Tendsto (fun n => slabPair g.vol (u n).velocity w.velocity) atTop
      (𝓝 (slabPair g.vol w.velocity w.velocity))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (u n).gain g ρ ≤ w.gain g ρ + η := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have h := (hb.sub ((tendsto_const_nhds (x := (2:ℝ))).mul hv)).add
    (tendsto_const_nhds (x := slabPair g.vol w.velocity w.velocity))
  rw [Cylinder.gain_eq g w hρ]
  filter_upwards [h.eventually_lt tendsto_const_nhds (by linarith :
    _ < slabPair g.vol w.B (contactTest g ρ) - slabPair g.vol w.velocity w.velocity + η)] with n hn
  rw [Cylinder.gain_eq g (u n) hρ]
  have hkin := slabPair_tangent g.vol (u n).smooth_velocity.continuous w.smooth_velocity.continuous
  linarith

end Submission.Obl.Weinstein__perturbedRampUpperLimit
