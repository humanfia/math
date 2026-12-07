-- Adapted from this LOT tree, o008/x0033 at 46a7429, PerturbationKernel.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge

/-! # Testing the Hessian kernel against exact curvature perturbations -/

noncomputable section

namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.PerturbationKernel

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge ContactSpinConnection
open MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a h : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Orthogonality of the connection component to all exact curvature perturbations. -/
def KillsPerturbations (b : M → Fin 3 → ℝ) : Prop :=
  ∀ k : OneForm I (M := M), (∫ x, ∑ j, b x j * g.frame.curl (g.frame.components k) x j ∂g.vol) = 0

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [BorelSpace M]

/-- The annihilator of the curvature perturbations consists precisely of closed one-forms. -/
theorem killsPerturbations_iff {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y => b y j)) :
    KillsPerturbations g b ↔ g.frame.curl b = 0 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  constructor
  · intro h
    let d := g.frame.curl b
    have hd (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => d y j) := HessianEnergy.smooth_curl_coefficients _ hb j
    have he := h (oneFormOfComponents g.frame d hd)
    rw [components_oneFormOfComponents, framed_curl_adjoint g hb hd] at he
    change (∫ x, ∑ j, d x j * d x j ∂g.vol) = 0 at he
    have hs : Continuous (fun x => ∑ j, d x j * d x j) :=
      continuous_finsetSum _ fun j _ => (hd j).continuous.mul (hd j).continuous
    have hp (x : M) : 0 ≤ ∑ j, d x j * d x j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hae := (integral_eq_zero_iff_of_nonneg hp
      (hs.integrable_of_hasCompactSupport (.of_compactSpace _))).mp he
    have hall := Measure.eq_of_ae_eq hae hs continuous_zero
    funext x j
    have hj := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (d x i)) (Finset.mem_univ j)
    have hsum : ∑ i, d x i * d x i = 0 := congrFun hall x
    exact mul_self_eq_zero.mp ((hj.trans_eq hsum).antisymm (mul_self_nonneg _))
  · intro h k
    rw [framed_curl_adjoint g (d := g.frame.components k) hb (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply k (g.frame.vec j)), h]
    simp

/-- Exact gauge variations are orthogonal to the kernel of the extended Hessian. -/
theorem eq_zero_of_gauge_in_kernel {r : ℝ} {u : Configuration I M} {v : M → Variation}
    (hv : Eigen g r u 1 0 v) {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (heq : v = gauge g.frame (scaledSpinor r u) z) : v = 0 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have hz' : ContMDiff I 𝓘(ℝ,Variation) ∞ (scalar z) :=
    contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hz)
  have htest := framed_hessian_green g r u 1 hz' hv.1
  have hn (x : M) : hessian g r u 1 v x = 0 := (hv.2 x).trans (zero_smul _ _)
  simp_rw [hessian_scalar, ← heq, hn, ← HessianEnergy.pair_value, map_zero, sub_zero] at htest
  have hc := (HessianEnergy.pair.continuous.comp hv.1.continuous).clm_apply hv.1.continuous
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => HessianEnergy.pair_nonneg (v x))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp htest
  have he := Measure.eq_of_ae_eq hae hc continuous_zero
  exact funext fun x => (HessianEnergy.pair_eq_zero _).mp (congrFun he x)

theorem spinPair_self_ne_zero {s : Spinor} (hs : s ≠ 0) : spinPair s s ≠ 0 := by
  intro he
  have hh := spin_norm_le s
  rw [he, Real.sqrt_zero] at hh
  exact hs (norm_le_zero_iff.mp hh)

/-- The real Clifford coupling to a nonzero spinor detects every component of a one-form. -/
theorem coefficients_eq_zero {s : Spinor} (hs : s ≠ 0) {b : Fin 3 → ℝ}
    (h : ∑ j, b j • (Complex.I • cliff j s) = 0) : b = 0 := by
  let w : Variation := (b,0,0)
  have he : hessianPotential 0 s w = 0 := by
    simp [hessianPotential, w, h, realPair]
    rfl
  have hsq := hessian_spinor_mass_sq s w
  rw [he] at hsq
  have hz : hessianPotential 0 s 0 = 0 := by
    simp [hessianPotential, realPair]
    rfl
  have hmass : realPair s s ≠ 0 := (spinPair_value s s) ▸ spinPair_self_ne_zero hs
  exact congrArg Prod.fst ((smul_eq_zero.mp (hsq.symm.trans hz)).resolve_left hmass)

def phaseRatio (Φ s : Spinor) := spinPair s (Complex.I • Φ) / spinPair Φ Φ

/-- The three linearized moment equations force the varied spinor into the one real
gauge direction at every nonzero background spinor. -/
theorem spinor_is_phase {Φ : Spinor} (hn : Φ ≠ 0) {s : Spinor}
    (hp : ∀ j, realPair (Complex.I • cliff j Φ) s = 0) :
    s = phaseRatio Φ s • (Complex.I • Φ) := by
  have h := spinor_expansion Φ s
  change (∑ j, spinPair s (Complex.I • cliff j Φ) • (Complex.I • cliff j Φ)) +
    spinPair s (Complex.I • Φ) • (Complex.I • Φ) = spinPair Φ Φ • s at h
  have h0 (j : Fin 3) : spinPair s (Complex.I • cliff j Φ) = 0 :=
    (spinPair_comm ..).trans ((spinPair_value ..).trans (hp j))
  simp only [h0,zero_smul,Finset.sum_const_zero,zero_add] at h
  unfold phaseRatio
  rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ (spinPair_self_ne_zero hn)]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [BorelSpace M] in
theorem scaled_spinor_smooth {r : ℝ} {u : Configuration I M}
    (hu : Solves g h r u) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (scaledSpinor r u) :=
  (Real.sqrt (2*r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [BorelSpace M] in
theorem imag_scaled_dirac_zero {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)
    (x : M) : g.frame.dirac (g.frame.components u.potential)
      (fun y => Complex.I • scaledSpinor r u y) x = 0 := by
  rw [dirac_complex_smul g.frame _ (scaled_spinor_smooth g hu)]
  change Complex.I • g.frame.dirac _ (fun y => Real.sqrt (2*r) • u.spinor y) x = 0
  rw [dirac_smul g.frame _ (z := fun _ => Real.sqrt (2*r)) contMDiff_const hu.1, hu.2.2.1]
  have hd (j : Fin 3) : g.frame.deriv j (fun _ : M => Real.sqrt (2*r)) x = 0 := by
    simp only [Frame.deriv, mfderiv_const]
    rfl
  simp only [hd, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]

variable [ConnectedSpace M] [I.Boundaryless]

/-- The two physical rows of a zero mode annihilating curvature perturbations. -/
theorem kernel_rows {r : ℝ} (hr : 0 < r) {u : Configuration I M} (hu : Solves g h r u)
    (hirr : ∃ x, u.spinor x ≠ 0) {v : M → Variation} (hv : Eigen g r u 1 0 v)
    (hk : KillsPerturbations g (fun y => (v y).1)) (x : M) :
    (∀ j, realPair (Complex.I • cliff j (scaledSpinor r u x)) (v x).2.1 = 0) ∧
    g.frame.dirac (g.frame.components u.potential) (fun y => (v y).2.1) x +
      ∑ j, (v x).1 j • (Complex.I • cliff j (scaledSpinor r u x)) = 0 := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => (v y).1 j) :=
    ((ContinuousLinearMap.proj j).comp P).contDiff.contMDiff.comp hv.1
  have hsc := funext (kernel_scalar_zero g hr hu hirr hv)
  have hcurl := (killsPerturbations_iff g hb).mp hk
  have hH := (hv.2 x).trans (zero_smul _ _)
  constructor
  · intro j
    have he := congrArg (fun w : Variation => w.1 j) hH
    change g.frame.curl (fun y => (v y).1) x j +
      realPair (Complex.I • cliff j ((1 * Real.sqrt (2*r)) • u.spinor x)) (v x).2.1 -
      g.frame.deriv j (fun y => (v y).2.2) x = 0 at he
    rw [hsc, hcurl, one_mul] at he
    have hd : g.frame.deriv j (fun _ : M => (0 : ℝ)) x = 0 := by
      simp only [Frame.deriv, mfderiv_const]
      rfl
    simpa only [Pi.zero_apply, zero_add, hd, sub_zero, scaledSpinor] using he
  · have he := congrArg (fun w : Variation => w.2.1) hH
    have hz := kernel_scalar_zero g hr hu hirr hv x
    simpa only [hessian,one_mul,Prod.snd_zero,Prod.fst_zero,hz,Complex.ofReal_zero,mul_zero,zero_smul,add_zero,scaledSpinor] using he

/-- If the spinor part of an annihilating zero mode has a smooth global phase
coefficient, the full variation is gauge and hence zero. The connection equation
extends from the dense nonvanishing locus by continuity. -/
theorem kernel_zero_of_phase {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : Solves g h r u) (hdense : Dense {x | u.spinor x ≠ 0}) {v : M → Variation}
    (hv : Eigen g r u 1 0 v) {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (hs : ∀ x, (v x).2.1 = z x • (Complex.I • scaledSpinor r u x)) : v = 0 := by
  let Φ := scaledSpinor r u
  let b (x : M) := (v x).1
  have hb : Continuous b := continuous_fst.comp hv.1.continuous
  have hirr : ∃ x, u.spinor x ≠ 0 := hdense.nonempty
  have hsc := kernel_scalar_zero g hr hu hirr hv
  have hI : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y => Complex.I • Φ y) :=
    ((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).contDiff.contMDiff.comp
      (scaled_spinor_smooth g hu)
  have hcomp (x : M) (hx : u.spinor x ≠ 0) (j : Fin 3) : b x j = -g.frame.deriv j z x := by
    have he := congrArg (fun w : Variation => w.2.1) ((hv.2 x).trans (zero_smul _ _))
    change g.frame.dirac (fun y j => 1 * g.frame.components u.potential y j) (fun y => (v y).2.1) x +
        (∑ i, b x i • (Complex.I • cliff i ((1 * Real.sqrt (2*r)) • u.spinor x))) +
        (Complex.I * ((v x).2.2 : ℂ)) • ((1 * Real.sqrt (2*r)) • u.spinor x) = 0 at he
    simp only [one_mul,hsc x,Complex.ofReal_zero,mul_zero,zero_smul,add_zero,funext hs] at he
    rw [dirac_smul g.frame _ hz hI, imag_scaled_dirac_zero g hu, smul_zero, add_zero] at he
    have hcl (i : Fin 3) (t : Spinor) : cliff i (Complex.I • t) = Complex.I • cliff i t := by
      simpa only [cliffL_apply] using (cliffL i).map_smul Complex.I t
    have hf : Φ x ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)).ne' hx
    have hsum : ∑ i, (g.frame.deriv i z x + b x i) • (Complex.I • cliff i (Φ x)) = 0 := by
      simpa only [add_smul, Finset.sum_add_distrib, hcl, Φ, scaledSpinor] using he
    have hzero := congrFun (coefficients_eq_zero hf hsum) j
    exact eq_neg_of_add_eq_zero_right hzero
  have hbz (x : M) (j : Fin 3) : b x j = -g.frame.deriv j z x := by
    have he : {x | u.spinor x ≠ 0}.EqOn (fun y => b y j) (fun y => -g.frame.deriv j z y) :=
      fun y hy => hcomp y hy j
    exact he.closure ((continuous_apply j).comp hb)
      (frame_deriv_smooth g.frame hz j).continuous.neg (hdense x)
  apply eq_zero_of_gauge_in_kernel g hv hz
  exact funext fun x => Prod.ext (funext (hbz x)) (Prod.ext (hs x) (hsc x))

/-- For a nowhere-vanishing spinor the exact one-form perturbations detect every
nonzero smooth cokernel vector of the critical point equations. -/
theorem annihilator_zero_of_nowhere_zero {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : Solves g h r u) (hn : ∀ x, u.spinor x ≠ 0) {v : M → Variation}
    (hv : Eigen g r u 1 0 v) (hk : KillsPerturbations g (fun y => (v y).1)) : v = 0 := by
  let Φ := scaledSpinor r u
  let s (y : M) := (v y).2.1
  have hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ := scaled_spinor_smooth g hu
  have hI : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y => Complex.I • Φ y) :=
    ((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).contDiff.contMDiff.comp hΦ
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s :=
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv.1
  have hf (y : M) : Φ y ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)).ne' (hn y)
  have hdense : Dense {x | u.spinor x ≠ 0} := by
    rw [Set.eq_univ_of_forall (s := {x | u.spinor x ≠ 0}) hn]
    exact dense_univ
  let z (y : M) := phaseRatio (Φ y) (s y)
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := (spinPair_smooth hs hI).div₀
    (spinPair_smooth hΦ hΦ) (fun y => spinPair_self_ne_zero (hf y))
  apply kernel_zero_of_phase g hr hu hdense hv hz
  intro x
  apply spinor_is_phase (hf x)
  exact (kernel_rows g hr hu hdense.nonempty hv hk x).1

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.PerturbationKernel
