-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianGap.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy

/-! # A spectral gap on the large-mass part of a contact spinor path -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite)
open Set MeasureTheory
open scoped Manifold ContDiff

theorem potential_symmetric (b : Fin 3 → ℝ) (s : Spinor) (v w : Variation) :
    pair (hessianPotential b s v) w = pair v (hessianPotential b s w) := by
  simp only [pair_value, hessianPotential_symmetric]

def mass {X : Type*} (s : X → Spinor) (v : X → Variation) (x : X) :=
  hessianPotential 0 (s x) (v x)

/-- Polarizing the mass-square identity gives the exact mixed zero-order term. -/
theorem mixed_mass_pair (σ ψ : Spinor) (v : Variation) :
    pair (hessianPotential 0 ψ v) (hessianPotential 0 σ v) = realPair σ ψ * pair v v := by
  have square (s : Spinor) : pair (spinorMassForm s v) (spinorMassForm s v) =
      spinPair s s * pair v v := by simp only [pair_value,spinPair_value,hessian_spinor_mass_pair,spinorMassForm_apply]
  have h := square (σ+ψ)
  simp only [map_add, add_apply, pair_comm (spinorMassForm σ v) (spinorMassForm ψ v),
    spinPair_comm ψ σ, square] at h
  rw [← spinPair_value, ← spinorMassForm_apply, ← spinorMassForm_apply]
  linarith only [h]

/-- The cross term of an arbitrary connection coefficient with a unit spinor
mass is bounded linearly in the size of the coefficient. -/
theorem connection_mass_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Fin 3 → ℝ) (s : Spinor), realPair s s = 1 → ∀ v : Variation,
      let P := hessianPotential b 0
      let Q := hessianPotential 0 s
      |pair (P v) (Q v) + pair v (P (Q v))| ≤ K * ‖b‖ * pair v v := by
  obtain ⟨C,hC,est⟩ := hessianPotential_bound
  let K := 2*‖pair‖*(C ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max 1 K,le_max_left ..,?_⟩
  intro b s hs v P Q
  rw [← potential_symmetric b 0, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsn : ‖((0 : Fin 3 → ℝ),s)‖ ≤ 1 := by
    rw [Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨zero_le_one, (spin_norm_le _).trans (by rw [spinPair_value, hs, Real.sqrt_one])⟩
  have hp : ‖P v‖ ≤ C*‖b‖*‖v‖ := by
    simpa [Prod.norm_def] using est b (0 : Spinor) v
  have hq : ‖Q v‖ ≤ C*‖v‖ := (est 0 s v).trans (by
    simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsn hC.le) (norm_nonneg v))
  calc
    _ ≤ 2*(‖pair‖*‖P v‖*‖Q v‖) := by gcongr; exact pair_bound ..
    _ ≤ 2*(‖pair‖*(C*‖b‖*‖v‖)*(C*‖v‖)) := by gcongr
    _ = K*‖b‖*‖v‖^2 := by dsimp [K]; ring
    _ ≤ max 1 K*‖b‖*pair v v := by gcongr <;> first | exact norm_sq_le_pair v | exact le_max_right ..

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

variable [CompactSpace M]

omit [FiniteDimensional ℝ E] in
/-- The fixed potential contributes a bounded quadratic cross term, independently
of the parameter multiplying the spinor. -/
theorem potential_cross_bound (u : Configuration I M)
    (hn : ∀ x, realPair (u.spinor x) (u.spinor x) = 1) :
    ∃ K ≥ (0:ℝ), ∀ x v,
      let P := hessianPotential (g.frame.components u.potential x) 0
      let Q := hessianPotential 0 (u.spinor x)
      |pair (P v) (Q v) + pair v (P (Q v))| ≤ K * pair v v := by
  obtain ⟨K,hK,est⟩ := connection_mass_bound
  have hb : Continuous (g.frame.components u.potential) := continuous_pi fun j =>
    (contMDiff_oneForm_apply u.potential (g.frame.vec j)).continuous
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  have k₀ := zero_le_one.trans hK
  refine ⟨K*max 0 B,by positivity,?_⟩
  intro x v
  exact (est _ _ (hn x) v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hB x (mem_univ x)).trans (le_max_right ..)) k₀) (pair_nonneg v))

variable [T2Space M] [BorelSpace M]

omit [T2Space M] in
private theorem norm_integral_eq_zero {v : M → Variation} (hv : Continuous v)
    (h : (∫ x, pair (v x) (v x) ∂g.vol) = 0) : v = 0 := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have hc := (pair.continuous.comp hv).clm_apply hv
  have hint := hc.integrable_of_hasCompactSupport (μ := g.vol) (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => pair_nonneg (v x)) hint).mp h
  have he := Measure.eq_of_ae_eq hae hc continuous_zero
  exact funext fun x => (pair_eq_zero (v x)).mp (congrFun he x)

/-- A lower bound obtained by testing against a unit spinor mass excludes
all smaller absolute eigenvalues, by the Green identity on the closed manifold. -/
theorem inGap_of_mass_test {σ : M → Spinor} (hσ : ContMDiff I 𝓘(ℝ,Spinor) ∞ σ)
    (hn : ∀ x, realPair (σ x) (σ x) = 1) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {r t ev cutoff : ℝ} (he : |ev| < cutoff)
    (hlo : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∀ x,
      2*cutoff*pair (v x) (v x) ≤ pair (hessian g r u t v x) (mass σ v x) +
        pair (v x) (hessian g r u t (mass σ v) x)) : inGap g r u t ev := by
  intro v hv
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let w := mass σ v
  let H := hessian g r u t
  let N (x : M) := pair (v x) (v x)
  let T (x : M) := pair (H v x) (w x) - pair (v x) (H w x)
  have hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w := mass_smooth hσ hv.1
  have hgreen := framed_hessian_green g r u t hv.1 hw
  have hT : (∫ x, T x ∂g.vol) = 0 := by simpa only [T,H,pair_value] using hgreen
  have hpoint (x : M) : T x ≤ (2*(|ev|-cutoff))*N x := by
    have low := hlo v hv.1 x
    have eqv : pair (H v x) (w x) = ev * pair (v x) (w x) := by
      dsimp only [H]; rw [hv.2 x]; simp
    have cross : ev * pair (v x) (w x) ≤ |ev| * N x := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mass_pair_bound (hn x) (v x)) (abs_nonneg ev)
    change 2*cutoff*N x ≤ pair (H v x) (w x) + pair (v x) (H w x) at low
    dsimp only [T]
    linarith only [low,eqv,cross]
  have hNc : Continuous N := (pair.continuous.comp hv.1.continuous).clm_apply hv.1.continuous
  have hTc : Continuous T :=
    ((pair.continuous.comp (hessian_smooth g hu r t hv.1).continuous).clm_apply hw.continuous).sub
      ((pair.continuous.comp hv.1.continuous).clm_apply (hessian_smooth g hu r t hw).continuous)
  have hi {f : M → ℝ} (hc : Continuous f) : Integrable f g.vol :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz := integral_mono (hi hTc) (hi (hNc.const_mul (2*(|ev|-cutoff)))) hpoint
  rw [hT,integral_const_mul] at hz
  apply norm_integral_eq_zero g hv.1.continuous
  change (∫ x, N x ∂g.vol) = 0
  exact le_antisymm (nonpos_of_mul_nonneg_right hz (by linarith)) (integral_nonneg fun x => pair_nonneg (v x))

/-- Only the real projection onto the fixed unit spinor contributes to the
mixed mass term. The reference anticommutator and the connection supply the two errors. -/
theorem gap_of_mixed_anticommutator {σ : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ σ)
    (hn : ∀ x, realPair (σ x) (σ x) = 1) (u : Configuration I M)
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {C K r t ev a₀ : ℝ} (ht : 0 ≤ t)
    (hanti : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∀ x,
      let D := diagonal g.frame (fun _ _ => 0)
      |pair (D (mass σ v) x + mass σ (D v) x) (v x)| ≤ C*pair (v x) (v x))
    (hpot : ∀ x v, let P := hessianPotential (g.frame.components u.potential x) 0
      let Q := hessianPotential 0 (σ x)
      |pair (P v) (Q v) + pair v (P (Q v))| ≤ K*pair v v)
    (hproj : ∀ x, a₀ ≤ realPair (σ x) (u.spinor x))
    (large : 2*|ev| + C + t*K < 2*(t*Real.sqrt (2*r))*a₀) : inGap g r u t ev := by
  let weight := t*Real.sqrt (2*r)
  have hw₀ : 0 ≤ weight := mul_nonneg ht (Real.sqrt_nonneg _)
  apply inGap_of_mass_test g hs hn hu (cutoff := weight*a₀-(C+t*K)/2) (by dsimp [weight]; linarith)
  intro v hv x
  let V := v x
  let W := mass σ v x
  let D := diagonal g.frame (fun _ _ => 0)
  let P := hessianPotential (g.frame.components u.potential x) 0
  let Q := hessianPotential 0 (σ x)
  let U := hessianPotential 0 (u.spinor x)
  have da := (abs_le.mp (hanti v hv x)).1
  change -(C*pair V V) ≤ pair (D (mass σ v) x + Q (D v x)) V at da
  rw [map_add,add_apply,potential_symmetric 0 (σ x),pair_comm (D (mass σ v) x) V] at da
  have pa := mul_le_mul_of_nonneg_left (abs_le.mp (hpot x V)).1 ht
  change t*(-(K*pair V V)) ≤ t*(pair (P V) W + pair V (P W)) at pa
  have mix : pair (U V) W = realPair (σ x) (u.spinor x) * pair V V := mixed_mass_pair ..
  have mix' : pair V (U W) = realPair (σ x) (u.spinor x) * pair V V :=
    (potential_symmetric 0 (u.spinor x) V W).symm.trans mix
  have proj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hproj x) (pair_nonneg V)) hw₀
  rw [hessian_split,hessian_split]
  change _ ≤ pair (D v x + t • P V + weight • U V) W +
    pair V (D (mass σ v) x + t • P W + weight • U W)
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,mix,mix']
  change -(C*pair V V) ≤ pair V (D (mass σ v) x) + pair (D v x) W at da
  change (2*(weight*a₀-(C+t*K)/2))*pair V V ≤ _
  linarith only [da,pa,proj]

/-- The spinor mass opens a linear gap once the quadratic form of its
anticommutator with the reference first-order operator is bounded. -/
theorem gap_of_anticommutator (u : Configuration I M)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hn : ∀ x, realPair (u.spinor x) (u.spinor x) = 1)
    {C : ℝ}
    (hanti : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∀ x,
      let D := diagonal g.frame (fun _ _ => 0)
      |pair (D (mass u.spinor v) x + mass u.spinor (D v) x) (v x)| ≤ C*pair (v x) (v x)) :
    ∃ L : ℝ, ∀ r t ev, t ∈ Icc (0:ℝ) 1 → |ev| + L < t*Real.sqrt (2*r) →
      inGap g r u t ev := by
  obtain ⟨K,hK,hpot⟩ := potential_cross_bound g u hn
  refine ⟨(C+K)/2,?_⟩
  intro r t ev ht hlarge
  apply gap_of_mixed_anticommutator g hs hn u hs ht.1 hanti hpot (a₀ := 1)
    (fun x => (hn x).ge)
  nlinarith only [hlarge,mul_le_mul_of_nonneg_right ht.2 hK]

omit [T2Space M] [BorelSpace M] in
/-- A fixed smooth mass has bounded anticommutator with the diagonal reference operator. -/
theorem smooth_mass_anticommutator {σ : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ σ) :
    ∃ C > (0 : ℝ), ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∀ x,
      let D := diagonal g.frame (fun _ _ => 0)
      |pair (D (mass σ v) x + mass σ (D v) x) (v x)| ≤ C*pair (v x) (v x) := by
  obtain ⟨C,hC,est⟩ := hessian_mass_anticommutator_bound g hs
  refine ⟨C,hC,?_⟩
  intro v hv x
  let u : Configuration I M := ⟨a,frameExterior g.frame a,σ⟩
  have h := est 0 u hv x
  have hD (w : M → Variation) (y : M) :
      hessian g 0 u 0 w y = diagonal g.frame (fun _ _ => 0) w y := by
    simp only [hessian_split, zero_smul, zero_mul, add_zero]
  dsimp only
  rw [pair_comm (_+_) (v x), pair_value, pair_value]
  simp only [hD] at h
  exact h

/-- A uniform spectral estimate for every configuration whose spinor has positive
real projection onto a fixed smooth unit spinor and whose potential is bounded. -/
theorem positive_projection_gap {σ : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ σ)
    (hn : ∀ x, realPair (σ x) (σ x) = 1) :
    ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧ ∀ (r t ev B m : ℝ) (u : Configuration I M),
      0 ≤ t → ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor →
      (∀ x, ‖g.frame.components u.potential x‖ ≤ B) →
      (∀ x, m ≤ realPair (σ x) (u.spinor x)) →
      2*|ev|+C+t*(K*B) < 2*(t*Real.sqrt (2*r))*m → inGap g r u t ev := by
  obtain ⟨C,hC,anti⟩ := smooth_mass_anticommutator g hs
  obtain ⟨K,hK,bound⟩ := connection_mass_bound
  refine ⟨C,K,hC,hK,?_⟩
  intro r t ev B m u ht hu hb hm large
  apply gap_of_mixed_anticommutator g hs hn u hu ht anti _ hm large
  intro x v
  exact (bound _ _ (hn x) v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x) (zero_le_one.trans hK)) (pair_nonneg v))

/-- For every fixed smooth unit spinor and smooth potential, the actual extended
Hessian has no eigenvalues of absolute size below the spin mass minus a fixed constant. -/
theorem fixed_unit_spinor_gap (u : Configuration I M)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hn : ∀ x, realPair (u.spinor x) (u.spinor x) = 1) :
    ∃ L : ℝ, ∀ r t ev, t ∈ Icc (0:ℝ) 1 → |ev| + L < t*Real.sqrt (2*r) →
      inGap g r u t ev := by
  obtain ⟨_,_,hC⟩ := smooth_mass_anticommutator g hs
  exact gap_of_anticommutator g u hs hn hC

/-- A distinguished contact solution with a uniform gap along its large-mass path. -/
theorem distinguished_solution_with_gap [I.Boundaryless] {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hn : ∀ x, realPair (s x) (s x) = 1)
    (hm : ∀ x j, moment j (s x) = g.frame.components a x j) :
    ∃ (P : OneForm I (M := M)) (u : Configuration I M) (L : ℝ),
      (∀ r, Solves g P r u) ∧ (∀ x, alpha g u x = 1 ∧ beta g u x = 0) ∧
      ∀ r t ev, t ∈ Icc (0:ℝ) 1 → |ev| + L < t*Real.sqrt (2*r) → inGap g r u t ev := by
  obtain ⟨P,u,_,hspin,hlen,hsol⟩ := ContactSpinConnection.distinguished_solution g hs hn hm
  obtain ⟨L,hL⟩ := fixed_unit_spinor_gap g u (hspin ▸ hs) (hspin ▸ hn)
  exact ⟨P,u,L,hsol,hlen,hL⟩

end Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
