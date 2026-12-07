-- Adapted from this LOT tree, o060/x0157 at 85118ab, CylinderEnergy.lean.
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedRampEstimate.CylinderJet
import Submission.Lib.FramedRampEstimate.ContinuationEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.Dissipation

/-! # Kinetic bounds from the regularized physical action -/

noncomputable section

namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedFloerTransport Submission.Lib.FloerContinuationData
open Submission.Lib.FramedExterior Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_stokes)
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Joint smoothness of the temporal-gauge fields used in the frozen gain set. -/
structure Cylinder (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  B : ℝ × M → Fin 3 → ℝ
  Φ : ℝ × M → Spinor
  smoothB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B
  smoothΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Spinor) ∞ Φ

namespace Cylinder

variable (V : Cylinder I M)

def β (t : ℝ) (x : M) (j : Fin 3) := deriv (fun s => V.B (s,x) j) t
def ψ (t : ℝ) (x : M) := deriv (fun s => V.Φ (s,x)) t

private theorem component_smooth (j : Fin 3) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => V.B p j) :=
  (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp V.smoothB

variable [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def curlB (t : ℝ) := g.frame.curl (fun x => V.B (t,x))

def connectionKinetic (t : ℝ) := ∫ x, ∑ j, V.β t x j ^ 2 ∂g.vol
def spinorKinetic (t : ℝ) := ∫ x, realPair (V.ψ t x) (V.ψ t x) ∂g.vol
def kinetic (t : ℝ) := V.connectionKinetic g t + V.spinorKinetic g t

def work (ρ : ℝ → ℝ) (t : ℝ) :=
  deriv ρ t / 2 * ∫ x, ∑ j, g.frame.components a x j * V.curlB g t x j ∂g.vol

def connectionDefect (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (t : ℝ) (x : M) (j : Fin 3) :=
  V.β t x j + V.curlB g t x j - moment j (V.Φ (t,x)) / 2 +
    ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j

def spinorDefect (t : ℝ) (x : M) :=
  V.ψ t x + g.frame.dirac (fun y => V.B (t,y)) (fun y => V.Φ (t,y)) x

omit [MeasurableSpace M] in
private theorem beta_continuous (j : Fin 3) : Continuous (fun p : ℝ × M => V.β p.1 p.2 j) :=
  (smooth_time_derivative _ (V.component_smooth j)).continuous

omit [MeasurableSpace M] in
private theorem psi_continuous : Continuous (Function.uncurry V.ψ) :=
  (smooth_time_derivative _ V.smoothΦ).continuous

omit [MeasurableSpace M] in
private theorem connection_density_continuous :
    Continuous (fun p : ℝ × M => ∑ j, V.β p.1 p.2 j ^ 2) :=
  continuous_finsetSum _ fun j _ => (V.beta_continuous j).pow 2

omit [MeasurableSpace M] in
private theorem spinor_density_continuous :
    Continuous (fun p : ℝ × M => realPair (V.ψ p.1 p.2) (V.ψ p.1 p.2)) := by
  simp only [← spinPair_value]
  exact (spinPair.continuous.comp V.psi_continuous).clm_apply V.psi_continuous

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol]

private theorem integrate_continuous {f : ℝ → M → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂g.vol) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := g.vol) (f := f) hf isCompact_univ)

private theorem slice_integrable {f : ℝ × M → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => f (t,x)) g.vol :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem kinetic_continuous : Continuous (V.kinetic g) :=
  (integrate_continuous g (f := fun t x => ∑ j, V.β t x j ^ 2)
    V.connection_density_continuous).add (integrate_continuous g
      (f := fun t x => realPair (V.ψ t x) (V.ψ t x)) V.spinor_density_continuous)

theorem kinetic_eq (t : ℝ) : V.kinetic g t =
    ∫ x, (∑ j, V.β t x j ^ 2) + realPair (V.ψ t x) (V.ψ t x) ∂g.vol :=
  (integral_add (slice_integrable g V.connection_density_continuous t)
    (slice_integrable g V.spinor_density_continuous t)).symm

theorem kinetic_nonneg (t : ℝ) : 0 ≤ V.kinetic g t := by
  rw [V.kinetic_eq g, ← funext₂ spinPair_value]
  exact integral_nonneg fun x => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (spinPair_nonneg _)

private def formAt (t : ℝ) : OneForm I (M := M) :=
  oneFormOfComponents g.frame (fun x => V.B (t,x))
    (fun j => (V.component_smooth j).comp (contMDiff_const.prodMk contMDiff_id))

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol] in
private theorem components_at (t : ℝ) : g.frame.components (V.formAt g t) = fun x => V.B (t,x) :=
  components_oneFormOfComponents ..

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Stokes moves the spatial derivative in the contact work onto the fixed
contact form. In this expression time continuity only uses the potential. -/
theorem work_eq (ρ : ℝ → ℝ) (t : ℝ) : V.work g ρ t = deriv ρ t / 2 *
    ∫ x, ∑ j, V.B (t,x) j * (2 * g.frame.components a x j) ∂g.vol := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := framed_stokes g (isExteriorDerivative_frame g.frame a)
    (isExteriorDerivative_frame g.frame (V.formAt g t))
  unfold pairing at h
  simp_rw [magnetic_eq_curl _ (isExteriorDerivative_frame g.frame (V.formAt g t)),
    V.components_at g t, magnetic_eq_curl _ (isExteriorDerivative_frame g.frame a), g.adapted] at h
  exact congrArg (deriv ρ t / 2 * ·) h

theorem work_continuous {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : Continuous (V.work g ρ) := by
  simp_rw [funext (V.work_eq g ρ)]
  apply ((hρ.continuous_deriv (by simp)).div_const 2).mul
  apply integrate_continuous
  exact continuous_finsetSum _ fun j _ => (V.component_smooth j).continuous.mul
    (continuous_const.mul ((component_continuous g a j).comp continuous_snd))

omit [T2Space M] in
/-- The connection-defect estimate and a spinor bound absorb half the kinetic
cost. The work constant is independent of the cylinder, its endpoints, and
the chosen regularization below the stated defect bound. -/
theorem work_le_half_kinetic (h : OneForm I (M := M)) {p q L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hp : |p| ≤ L) (hq : |q| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ (V : Cylinder I M) (ρ : ℝ → ℝ), UnitRamp p q ρ →
      (∀ z, realPair (V.Φ z) (V.Φ z) ≤ S) →
      (∀ t x j, |V.connectionDefect g h ρ t x j| ≤ 1) →
      ∀ t, V.work g ρ t ≤ V.kinetic g t / 2 + C := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let dh := frameExteriorDerivative g.frame h
  let D := 2 * |p-q|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := g.vol.real univ * (D^2 + 2*D*(S/2 + L) + 2) + 2*D*|pairing g a dh|
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro W ρ hρ hspin hdef t
  let P := W.formAt g t
  let F := frameExteriorDerivative g.frame P
  let u : Configuration I M := ⟨P,F,fun x => W.Φ (t,x)⟩
  let R := magneticResidual g dh (ρ t) u u.spinor
  let b := W.β t
  have hforce (x : M) (j : Fin 3) : |b x j + R x j| ≤ 1 := by
    change |b x j + (g.frame.magnetic F x j - _ / 2 + _ - g.frame.magnetic dh x j)| ≤ _
    rw [magnetic_eq_curl _ (isExteriorDerivative_frame g.frame P),
      magnetic_eq_curl _ (isExteriorDerivative_frame g.frame h), W.components_at]
    convert hdef t x j using 2
    dsimp [connectionDefect, curlB, u, b]
    ring
  have below (x : M) : ∑ j, R x j ^ 2 ≤ 2*(∑ j, b x j ^ 2) + 6 := by
    have hj (j : Fin 3) : R x j ^ 2 ≤ 2*b x j ^ 2 + 2 := by
      have hz := sq_le_sq₀ (abs_nonneg (b x j + R x j)) zero_le_one |>.2 (hforce x j)
      rw [sq_abs,one_pow] at hz
      nlinarith only [hz, sq_nonneg (2*b x j + R x j)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
    norm_num [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hb := slice_integrable g W.connection_density_continuous t
  have hsq := integral_mono_of_nonneg (μ := g.vol)
    (ae_of_all _ fun x => Finset.sum_nonneg (f := fun j => R x j ^ 2) fun _ _ => sq_nonneg _)
    ((hb.const_mul 2).add (integrable_const 6)) (ae_of_all _ below)
  simp only [Pi.add_apply] at hsq
  rw [integral_add (hb.const_mul 2) (integrable_const 6), integral_const_mul, integral_const,
    smul_eq_mul] at hsq
  let v := deriv ρ t
  have hs := continuation_rate_le g dh (ρ t) (4*v) u u.spinor
    (W.smoothΦ.comp (contMDiff_const.prodMk contMDiff_id)).continuous (fun x => hspin (t,x))
  have hcurv : ∀ x j, g.frame.magnetic F x j = W.curlB g t x j := by
    intro x j
    rw [magnetic_eq_curl _ (isExteriorDerivative_frame g.frame P), W.components_at]
    rfl
  have hen : energy g 0 u = -(∫ x, ∑ j, g.frame.components a x j * W.curlB g t x j ∂g.vol) := by
    simp only [energy, zero_sub, pairing, u, hcurv]
  change -(∫ x, ∑ j, R x j ^ 2 ∂g.vol) - _ ≤ _ at hs
  rw [hen] at hs
  have hv : |v| ≤ D := (hρ.2.2.2 t).2
  have hrl : |ρ t| ≤ L := abs_le.mpr ⟨(le_min (abs_le.mp hp).1 (abs_le.mp hq).1).trans
    (hρ.2.2.2 t).1.1, (hρ.2.2.2 t).1.2.trans (max_le (abs_le.mp hp).2 (abs_le.mp hq).2)⟩
  have hv₂ : v^2 ≤ D^2 := by simpa using (sq_le_sq₀ (abs_nonneg v) hD).mpr hv
  have hforceBound : |v| * (S/2 + |ρ t|) ≤ D * (S/2 + L) :=
    mul_le_mul hv (by linarith) (by positivity) hD
  have hprod : v * pairing g a dh ≤ D * |pairing g a dh| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at hs
  have hvn := measureReal_nonneg (μ := g.vol) (s := univ)
  have hspin₀ : 0 ≤ W.spinorKinetic g t := by
    simp only [spinorKinetic, ← spinPair_value]
    exact integral_nonneg fun x => spinPair_nonneg _
  change (∫ x, ∑ j, R x j ^ 2 ∂g.vol) ≤ 2 * W.connectionKinetic g t + g.vol.real univ * 6 at hsq
  change v/2 * _ ≤ (W.connectionKinetic g t + W.spinorKinetic g t)/2 + C
  have hwork :
      g.vol.real univ * ((4*v)^2/16 + 4*|v|/2*(S/2+|ρ t|)) ≤
        g.vol.real univ * (D^2 + 2*D*(S/2 + L)) := by
    apply mul_le_mul_of_nonneg_left _ hvn
    nlinarith only [hv₂,hforceBound]
  dsimp only [C]
  have hbudget : 0 ≤ g.vol.real univ * (D^2 + 2*D*(S/2 + L)) := by positivity
  have hpert : 0 ≤ D * |pairing g a dh| := by positivity
  linarith only [hs,hsq,hwork,hprod,hspin₀,hvn,hbudget,hpert]

omit [T2Space M] in
private theorem curl_pair_integrable (t : ℝ) :
    Integrable (fun x => ∑ j, g.frame.components a x j * V.curlB g t x j) g.vol := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F := frameExteriorDerivative g.frame (V.formAt g t)
  have hcurl : g.frame.magnetic F = V.curlB g t := by
    funext x j
    rw [magnetic_eq_curl _ (isExteriorDerivative_frame g.frame (V.formAt g t)), V.components_at]
    rfl
  rw [← hcurl]
  exact (continuous_finsetSum _ fun j _ => (component_continuous g a j).mul
    (magnetic_continuous g F j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space M] in
private theorem gain_density_eq (ρ : ℝ → ℝ) (t : ℝ) :
    V.work g ρ t - V.connectionKinetic g t = ∫ x, -(∑ j, V.β t x j ^ 2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * V.curlB g t x j ∂g.vol := by
  have hA := V.curl_pair_integrable g t
  rw [integral_add (f := fun x => -(∑ j, V.β t x j ^ 2))
    (slice_integrable g V.connection_density_continuous t).neg (hA.const_mul (deriv ρ t / 2)),
    integral_neg, integral_const_mul]
  unfold work connectionKinetic
  ring

omit [T2Space M] in
/-- The physical upper rate in a forced crossing is parameter work minus
the sum of the two kinetic terms. -/
theorem action_rate_eq (ρ : ℝ → ℝ) (t : ℝ) :
    (∫ x, -(∑ j, V.β t x j ^ 2) - realPair (V.ψ t x) (V.ψ t x) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * V.curlB g t x j ∂g.vol) =
      V.work g ρ t - V.kinetic g t := by
  have hk := (slice_integrable g V.connection_density_continuous t).neg
  have hψ := slice_integrable g V.spinor_density_continuous t
  have hB := (V.curl_pair_integrable g t).const_mul (deriv ρ t / 2)
  rw [integral_add (f := fun x => -(∑ j, V.β t x j ^ 2) - realPair (V.ψ t x) (V.ψ t x)) (hk.sub hψ) hB,
    integral_sub (f := fun x => -(∑ j, V.β t x j ^ 2)) hk hψ,integral_neg,integral_const_mul]
  dsimp only [work,kinetic,connectionKinetic,spinorKinetic]
  ring

/-- The same kinetic bound works for every regularization of the ordered pair.
An action for the regularized flow dissipates on the autonomous ends. Its
explicit time derivative on the ramp contributes at most ε to the increment. -/
theorem bounded_gain_of_rates (h : OneForm I (M := M)) {p q L S H₀ : ℝ}
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hp : |p| ≤ L) (hq : |q| ≤ L) :
    ∃ K ≥ S, ∀ (V : Cylinder I M) (ρ A : ℝ → ℝ) (left right ε γ : ℝ),
      UnitRamp p q ρ → (∀ z, realPair (V.Φ z) (V.Φ z) ≤ S) →
      (∀ t x j, |V.connectionDefect g h ρ t x j| ≤ min 1 γ) →
      (∀ t x, ‖V.spinorDefect g t x‖ ≤ γ) →
      left ≤ H₀ → -H₀ ≤ right → ε ≤ 1 → Differentiable ℝ A →
      Tendsto A atBot (𝓝 left) → Tendsto A atTop (𝓝 right) →
      (∀ t, t < 0 ∨ 1 < t → deriv A t + V.kinetic g t ≤ 0) →
      (∀ t ∈ Ioo (0 : ℝ) 1, deriv A t + V.kinetic g t ≤ V.work g ρ t + ε) →
      ∃ v ∈ approximateGains g h ρ K γ, right ≤ left + v + ε := by
  obtain ⟨C, _, hC⟩ := work_le_half_kinetic g h hL hS hp hq
  let K := max S (2*(2*H₀ + C + 1))
  refine ⟨K, le_max_left .., ?_⟩
  intro W ρ A left right ε γ hρ hs hmag hdir hleftBound hrightBound hε hA hl hr hends hstep
  have hwork := hC W ρ hρ hs (fun t x j => (hmag t x j).trans (min_le_left ..))
  have hkin := kinetic_bound_of_rates hA (W.kinetic_continuous g) (W.kinetic_nonneg g) hl hr
    hends (C := C + 1) (fun t ht => by linarith only [hwork t, hstep t ht, hε])
  let G (t : ℝ) := W.work g ρ t - W.connectionKinetic g t
  have hG : Continuous G := (W.work_continuous g hρ.1).sub (integrate_continuous g
    (f := fun t x => ∑ j, W.β t x j ^ 2) W.connection_density_continuous)
  refine ⟨∫ t in (0 : ℝ)..1, G t, ?_, gain_bound_of_rates hA hG hl hr
    (fun t ht => by linarith only [hends t ht, W.kinetic_nonneg g t]) ?_⟩
  · refine ⟨W.B, W.Φ, W.smoothB, W.smoothΦ, (fun z => (hs z).trans (le_max_left ..)),
      ?_, (fun t x j => (hmag t x j).trans (min_le_right ..)), hdir, ?_⟩
    · intro T hT
      have h := hkin T hT
      simp_rw [W.kinetic_eq] at h
      exact h.trans ((by linarith : 2*(left-right+(C+1)) ≤ 2*(2*H₀+C+1)).trans (le_max_right ..))
    · simp_rw [G, W.gain_density_eq]
      rfl
  · intro t ht
    have hs₀ : 0 ≤ W.spinorKinetic g t := by
      simp only [spinorKinetic, ← spinPair_value]
      exact integral_nonneg fun x => spinPair_nonneg _
    have h := hstep t ht
    dsimp only [kinetic] at h
    dsimp only [G]
    linarith

end Cylinder

end Submission.Obl.Weinstein__forcedCrossingSlabBudget
