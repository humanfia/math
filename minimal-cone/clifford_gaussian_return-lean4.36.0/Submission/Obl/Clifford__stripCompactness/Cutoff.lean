import Mathlib
import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordTriangle

/-! # The triangle, a monotone cutoff and the margins of a glued function

The triangle `domain` is the closure of its open core, so smooth functions that
agree on it have the same derivatives of every order there. The cutoff `chi δ`
equals one on the triangle, is supported in a `2δ`-neighbourhood of it, is even
in `q`, and for fixed `r` does not increase with `|q|`. For a function `Et`
bounded above by `c₀`, the function `c₀ + chi δ * (Et - c₀)` keeps a positive
lower bound and a positive slope `∂q (q ·)` on the whole plane as soon as `Et`
has them on the support of the cutoff.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dt)
open Submission.Lib.CliffordTriangle.Triangle (time Data)
open Submission.Lib.CliffordStripTrials (domain)

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__stripCompactness

/-! ### The triangle -/

/-- The open triangle. -/
def core : Set (ℝ × ℝ) := {p | |p.2| < p.1 ∧ p.1 < 1}

theorem core_open : IsOpen core :=
  (isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)

theorem core_subset : core ⊆ domain := fun _ hp => ⟨hp.1.le, hp.2.le⟩

theorem domain_subset_closure : domain ⊆ closure core := by
  intro p hp
  let f : ℝ → ℝ × ℝ := fun t => ((1 - t) * p.1 + t/2, (1 - t) * p.2)
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = p := by simp [f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨h1, h2⟩ := hp
  have ha := abs_nonneg p.2
  constructor
  · change |(1 - t) * p.2| < (1 - t) * p.1 + t/2
    rw [abs_mul, abs_of_pos (by linarith [ht.2] : (0:ℝ) < 1 - t)]
    nlinarith [ht.1, ht.2]
  · change (1 - t) * p.1 + t/2 < 1
    nlinarith [ht.1, ht.2]

theorem domain_compact : IsCompact domain := by
  have hc : IsClosed domain :=
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset hc ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have := abs_le.mp h1
  exact ⟨⟨(abs_nonneg _).trans h1, h2⟩, ⟨by linarith, by linarith⟩⟩

theorem strip_mem {r z : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1) : (r, r*z) ∈ domain := by
  refine ⟨?_, hr1⟩
  change |r*z| ≤ r
  rw [abs_mul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hz

theorem eqOn_iteratedFDeriv {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn f g domain) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) domain := by
  have hU : EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) core := by
    intro p hp
    have he : f =ᶠ[𝓝 p] g := by
      filter_upwards [core_open.mem_nhds hp] with y hy using h (core_subset hy)
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds
  exact hU.of_subset_closure
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    core_subset domain_subset_closure

theorem eqOn_fderiv {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn f g domain) : EqOn (fderiv ℝ f) (fderiv ℝ g) domain := by
  have hU : EqOn (fderiv ℝ f) (fderiv ℝ g) core := by
    intro p hp
    have he : f =ᶠ[𝓝 p] g := by
      filter_upwards [core_open.mem_nhds hp] with y hy using h (core_subset hy)
    exact he.fderiv_eq
  exact hU.of_subset_closure (hf.continuous_fderiv (by simp)).continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn core_subset domain_subset_closure

/-! ### The slope -/

theorem dt_time {B : Function2} {z : ℝ × ℝ} (hB : DifferentiableAt ℝ B z) :
    dt (time B) z = B z + z.2 * dt B z := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => p.2 * B p)
      (z.2 • fderiv ℝ B z + B z • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd.mul hB.hasFDerivAt
  have e : time B = fun p : ℝ × ℝ => p.2 * B p := rfl
  unfold dt
  rw [e, h.fderiv]
  simp
  ring

theorem data_const : Data (fun _ : ℝ × ℝ => (1/2 : ℝ)) := by
  refine ⟨contDiff_const, fun _ _ => rfl, ⟨1/2, by norm_num, fun _ => le_rfl⟩, fun z => ?_,
    fun r q hq hr => ?_⟩
  · rw [dt_time (differentiableAt_const _)]
    have : dt (fun _ : ℝ × ℝ => (1/2 : ℝ)) z = 0 := by
      unfold dt
      simp
    rw [this]
    norm_num
  · have : |q| ≤ 1 := hq.trans hr
    norm_num
    linarith

/-! ### The cutoff -/

def eta (x : ℝ) : ℝ := Real.smoothTransition (1 - x)

theorem eta_smooth : ContDiff ℝ ∞ eta :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem eta_nonneg (x : ℝ) : 0 ≤ eta x := Real.smoothTransition.nonneg _
theorem eta_le_one (x : ℝ) : eta x ≤ 1 := Real.smoothTransition.le_one _

theorem eta_one {x : ℝ} (hx : x ≤ 0) : eta x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_zero {x : ℝ} (hx : 1 ≤ x) : eta x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eta_antitone : Antitone eta := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem eta_deriv_nonpos (x : ℝ) : deriv eta x ≤ 0 := eta_antitone.deriv_nonpos

def chi (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  eta ((p.1 - 1)/δ) * eta (-p.1/δ) * eta ((p.2^2 - p.1^2)/δ^2)

theorem chi_smooth (δ : ℝ) : ContDiff ℝ ∞ (chi δ) :=
  ((eta_smooth.comp ((contDiff_fst.sub contDiff_const).div_const δ)).mul
    (eta_smooth.comp (contDiff_fst.neg.div_const δ))).mul
    (eta_smooth.comp (((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).div_const (δ^2)))

theorem chi_nonneg (δ : ℝ) (p : ℝ × ℝ) : 0 ≤ chi δ p :=
  mul_nonneg (mul_nonneg (eta_nonneg _) (eta_nonneg _)) (eta_nonneg _)

theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

theorem chi_le_one (δ : ℝ) (p : ℝ × ℝ) : chi δ p ≤ 1 :=
  mul_le_one_aux (mul_le_one_aux (eta_le_one _) (eta_nonneg _) (eta_le_one _)) (eta_nonneg _)
    (eta_le_one _)

theorem chi_even (δ r q : ℝ) : chi δ (r,-q) = chi δ (r,q) := by
  simp [chi]

theorem chi_one {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ domain) : chi δ p = 1 := by
  obtain ⟨h1, h2⟩ := hp
  have h0 : 0 ≤ p.1 := (abs_nonneg _).trans h1
  have hsq : p.2^2 ≤ p.1^2 := sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
  unfold chi
  rw [eta_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    eta_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    eta_one (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
  norm_num

theorem chi_supp {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : chi δ p ≠ 0) :
    -δ < p.1 ∧ p.1 < 1 + δ ∧ p.2^2 < p.1^2 + δ^2 := by
  have h1 : (p.1 - 1)/δ < 1 := by
    by_contra h
    exact hp (by simp [chi, eta_zero (not_lt.mp h)])
  have h2 : -p.1/δ < 1 := by
    by_contra h
    exact hp (by simp [chi, eta_zero (not_lt.mp h)])
  have h3 : (p.2^2 - p.1^2)/δ^2 < 1 := by
    by_contra h
    exact hp (by simp [chi, eta_zero (not_lt.mp h)])
  have hδ2 : 0 < δ^2 := by positivity
  rw [div_lt_one hδ] at h1 h2
  rw [div_lt_one hδ2] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem chi_compact {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (chi δ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-δ) (1+δ) ×ˢ Icc (-(1+2*δ)) (1+2*δ)) (isCompact_Icc.prod isCompact_Icc) ?_
  intro p hp
  obtain ⟨h1, h2, h3⟩ := chi_supp hδ hp
  have hq : |p.2| < 1 + 2*δ := by
    apply abs_lt_of_sq_lt_sq _ (by linarith)
    nlinarith [mul_pos (show 0 < p.1 + δ by linarith) (show 0 < 1 + δ - p.1 by linarith)]
  have := abs_lt.mp hq
  exact ⟨⟨h1.le, h2.le⟩, ⟨by linarith, by linarith⟩⟩

theorem chi_bound {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (chi δ) x‖ ≤ C :=
  ((chi_smooth δ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    ((chi_compact hδ).iteratedFDeriv j)

theorem chi_q (δ : ℝ) (p : ℝ × ℝ) : p.2 * dt (chi δ) p ≤ 0 := by
  let a : ℝ := eta ((p.1 - 1)/δ) * eta (-p.1/δ)
  have ha0 : 0 ≤ a := mul_nonneg (eta_nonneg _) (eta_nonneg _)
  have hin : HasDerivAt (fun q : ℝ => (q^2 - p.1^2)/δ^2) (2*p.2/δ^2) p.2 := by
    have := ((hasDerivAt_pow 2 p.2).sub_const (p.1^2)).div_const (δ^2)
    simpa using this
  have hη : HasDerivAt eta (deriv eta ((p.2^2 - p.1^2)/δ^2)) ((p.2^2 - p.1^2)/δ^2) :=
    (eta_smooth.differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun q : ℝ => eta ((q^2 - p.1^2)/δ^2))
      (deriv eta ((p.2^2 - p.1^2)/δ^2) * (2*p.2/δ^2)) p.2 :=
    HasDerivAt.comp (h₂ := eta) p.2 hη hin
  have h1 : HasDerivAt (fun q : ℝ => chi δ (p.1,q))
      (a * (deriv eta ((p.2^2 - p.1^2)/δ^2) * (2*p.2/δ^2))) p.2 := hcomp.const_mul a
  have h2 : HasDerivAt (fun q : ℝ => chi δ (p.1,q)) (fderiv ℝ (chi δ) p (0,1)) p.2 := by
    have hc := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact (((chi_smooth δ).differentiable (by simp) (p.1,p.2)).hasFDerivAt).comp_hasDerivAt p.2 hc
  have he : dt (chi δ) p = a * (deriv eta ((p.2^2 - p.1^2)/δ^2) * (2*p.2/δ^2)) := h2.unique h1
  rw [he]
  have hd := eta_deriv_nonpos ((p.2^2 - p.1^2)/δ^2)
  have e : p.2 * (a * (deriv eta ((p.2^2 - p.1^2)/δ^2) * (2*p.2/δ^2))) =
      a * deriv eta ((p.2^2 - p.1^2)/δ^2) * (2*p.2^2/δ^2) := by ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha0 hd) (by positivity)

theorem chi_near {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : chi δ p ≠ 0) :
    ∃ p₀ ∈ domain, ‖p - p₀‖ ≤ 2*δ := by
  obtain ⟨h1, h2, h3⟩ := chi_supp hδ hp
  obtain ⟨r₀, hr0, hr1, hrd⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ ≤ 1 ∧ |p.1 - r₀| ≤ δ := by
    rcases le_total p.1 0 with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [sub_zero, abs_of_nonpos h]; linarith⟩
    · rcases le_total p.1 1 with h' | h'
      · exact ⟨p.1, h, h', by simp [hδ.le]⟩
      · exact ⟨1, zero_le_one, le_rfl, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  have hq : |p.2| < r₀ + 2*δ := by
    have hp1 : |p.1| ≤ r₀ + δ := by
      have := abs_sub_abs_le_abs_sub p.1 r₀
      rw [abs_of_nonneg hr0] at this
      linarith
    have hsq : p.1^2 ≤ (r₀+δ)^2 := by
      rw [← sq_abs p.1]
      exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
    apply abs_lt_of_sq_lt_sq _ (by linarith)
    nlinarith [mul_nonneg hδ.le hr0, hδ]
  obtain ⟨q₀, hq0, hqd⟩ : ∃ q₀ : ℝ, |q₀| ≤ r₀ ∧ |p.2 - q₀| ≤ 2*δ := by
    have := abs_lt.mp hq
    rcases le_total p.2 (-r₀) with h | h
    · exact ⟨-r₀, by rw [abs_neg, abs_of_nonneg hr0], by rw [abs_le]; constructor <;> linarith⟩
    · rcases le_total p.2 r₀ with h' | h'
      · exact ⟨p.2, abs_le.mpr ⟨h, h'⟩, by simp [hδ.le]⟩
      · exact ⟨r₀, by rw [abs_of_nonneg hr0], by rw [abs_le]; constructor <;> linarith⟩
  refine ⟨(r₀,q₀), ⟨hq0, hr1⟩, ?_⟩
  rw [Prod.norm_def]
  exact max_le (hrd.trans (by linarith)) hqd

/-! ### Gluing with a constant -/

variable {Et χ : Function2} {c c₀ : ℝ}

theorem cutoff_lower (hχ1 : ∀ p, χ p ≤ 1)
    (hle : ∀ p, Et p ≤ c₀) (hlow : ∀ p, χ p ≠ 0 → c ≤ Et p) (p : ℝ × ℝ) :
    min c c₀ ≤ c₀ + χ p * (Et p - c₀) := by
  by_cases h : χ p = 0
  · rw [h, zero_mul, add_zero]
    exact min_le_right _ _
  · have h1 := hlow p h
    have h2 : Et p - c₀ ≤ χ p * (Et p - c₀) := by nlinarith [hχ1 p, hle p]
    exact (min_le_left _ _).trans (by linarith)

theorem cutoff_dt (hE : Differentiable ℝ Et) (hχ : Differentiable ℝ χ) (c₀ : ℝ) (p : ℝ × ℝ) :
    dt (time (fun p => c₀ + χ p * (Et p - c₀))) p =
      c₀ * (1 - χ p) + χ p * dt (time Et) p + (Et p - c₀) * (p.2 * dt χ p) := by
  have hB : HasFDerivAt (fun p : ℝ × ℝ => c₀ + χ p * (Et p - c₀))
      (χ p • fderiv ℝ Et p + (Et p - c₀) • fderiv ℝ χ p) p :=
    (((hχ p).hasFDerivAt).mul (((hE p).hasFDerivAt).sub_const c₀)).const_add c₀
  have hdt : dt (fun p : ℝ × ℝ => c₀ + χ p * (Et p - c₀)) p =
      χ p * dt Et p + (Et p - c₀) * dt χ p := by
    unfold dt
    rw [hB.fderiv]
    simp
  rw [dt_time hB.differentiableAt, hdt, dt_time (hE p)]
  ring

theorem cutoff_slope (hE : Differentiable ℝ Et) (hχ : Differentiable ℝ χ)
    (hχ1 : ∀ p, χ p ≤ 1) (hχ0 : ∀ p, 0 ≤ χ p) (hχq : ∀ p, p.2 * dt χ p ≤ 0)
    (hle : ∀ p, Et p ≤ c₀) (hslope : ∀ p, χ p ≠ 0 → c ≤ dt (time Et) p) (p : ℝ × ℝ) :
    min c c₀ ≤ dt (time (fun p => c₀ + χ p * (Et p - c₀))) p := by
  rw [cutoff_dt hE hχ]
  have h3 : 0 ≤ (Et p - c₀) * (p.2 * dt χ p) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [hle p]) (hχq p)
  by_cases h : χ p = 0
  · rw [h]
    have := min_le_right c c₀
    linarith
  · have h1 := hslope p h
    have hpos : 0 < χ p := lt_of_le_of_ne (hχ0 p) (Ne.symm h)
    have h4 : χ p * c ≤ χ p * dt (time Et) p := mul_le_mul_of_nonneg_left h1 hpos.le
    have h5 : min c c₀ ≤ c₀ * (1 - χ p) + χ p * c := by
      rcases le_total c c₀ with hcc | hcc
      · rw [min_eq_left hcc]
        nlinarith [hχ1 p]
      · rw [min_eq_right hcc]
        nlinarith [hχ1 p]
    linarith

theorem cutoff_data (hc : 0 < c) (hc₀ : 0 < c₀) (hE : ContDiff ℝ ∞ Et) (hχ : ContDiff ℝ ∞ χ)
    (hEe : ∀ r q : ℝ, Et (r,-q) = Et (r,q)) (hχe : ∀ r q : ℝ, χ (r,-q) = χ (r,q))
    (hχ1 : ∀ p, χ p ≤ 1) (hχ0 : ∀ p, 0 ≤ χ p) (hχD : ∀ p ∈ domain, χ p = 1)
    (hχq : ∀ p, p.2 * dt χ p ≤ 0) (hle : ∀ p, Et p ≤ c₀)
    (hlow : ∀ p, χ p ≠ 0 → c ≤ Et p) (hslope : ∀ p, χ p ≠ 0 → c ≤ dt (time Et) p)
    (hup : ∀ p ∈ domain, |p.2| * Et p^2 < 1) :
    Data (fun p => c₀ + χ p * (Et p - c₀)) := by
  refine ⟨contDiff_const.add (hχ.mul (hE.sub contDiff_const)),
    fun r q => by simp only [hEe, hχe],
    ⟨min c c₀, lt_min hc hc₀, cutoff_lower hχ1 hle hlow⟩,
    fun z => (lt_min hc hc₀).trans_le
      (cutoff_slope (hE.differentiable (by simp)) (hχ.differentiable (by simp))
        hχ1 hχ0 hχq hle hslope z),
    fun r q hq hr => ?_⟩
  have hp : (r,q) ∈ domain := ⟨hq, hr⟩
  have h := hup (r,q) hp
  simp only [hχD _ hp, one_mul, add_sub_cancel]
  exact h

/-- Margins on the triangle spread to the support of the cutoff when the first
two derivatives are bounded and the cutoff is thin. -/
theorem margins_near {M₁ M₂ δ : ℝ} (hE : ContDiff ℝ ∞ Et)
    (h1 : ∀ p, ‖fderiv ℝ Et p‖ ≤ M₁) (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ Et) p‖ ≤ M₂)
    (hlow : ∀ p ∈ domain, c ≤ Et p) (hslope : ∀ p ∈ domain, c ≤ dt (time Et) p)
    (hδ : 0 < δ) (hsmall : (2*M₁ + M₂) * (2*δ) ≤ c/2)
    {p : ℝ × ℝ} (hp : chi δ p ≠ 0) : c/2 ≤ Et p ∧ c/2 ≤ dt (time Et) p := by
  obtain ⟨p₀, hp₀, hd⟩ := chi_near hδ hp
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 p)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Et) p)).trans (h2 p)
  have hdiff : Differentiable ℝ Et := hE.differentiable (by simp)
  have hdiff' : Differentiable ℝ (fderiv ℝ Et) :=
    (hE.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  -- values
  have e1 : ‖Et p - Et p₀‖ ≤ M₁ * ‖p - p₀‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ => hdiff x)
      (fun x _ => h1 x) convex_univ (mem_univ _) (mem_univ _)
  have e2 : ‖fderiv ℝ Et p - fderiv ℝ Et p₀‖ ≤ M₂ * ‖p - p₀‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ => hdiff' x)
      (fun x _ => h2 x) convex_univ (mem_univ _) (mem_univ _)
  have hv : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp [Prod.norm_def]
  have e3 : |dt Et p - dt Et p₀| ≤ M₂ * ‖p - p₀‖ := by
    have : dt Et p - dt Et p₀ = (fderiv ℝ Et p - fderiv ℝ Et p₀) (0,1) := rfl
    rw [this]
    have := (fderiv ℝ Et p - fderiv ℝ Et p₀).le_opNorm ((0:ℝ),(1:ℝ))
    rw [hv, mul_one, Real.norm_eq_abs] at this
    exact this.trans e2
  have e4 : |dt Et p| ≤ M₁ := by
    have := (fderiv ℝ Et p).le_opNorm ((0:ℝ),(1:ℝ))
    rw [hv, mul_one, Real.norm_eq_abs] at this
    exact this.trans (h1 p)
  have e5 : |p.2 - p₀.2| ≤ ‖p - p₀‖ := norm_snd_le (p - p₀)
  have e6 : |p₀.2| ≤ 1 := hp₀.1.trans hp₀.2
  have hn : 0 ≤ ‖p - p₀‖ := norm_nonneg _
  rw [Real.norm_eq_abs] at e1
  have b1 : M₁ * ‖p - p₀‖ ≤ M₁ * (2*δ) := mul_le_mul_of_nonneg_left hd hM₁
  have b2 : M₂ * ‖p - p₀‖ ≤ M₂ * (2*δ) := mul_le_mul_of_nonneg_left hd hM₂
  constructor
  · have := hlow p₀ hp₀
    have := abs_le.mp e1
    nlinarith [mul_nonneg hM₁ hδ.le, mul_nonneg hM₂ hδ.le]
  · have hs := hslope p₀ hp₀
    rw [dt_time (hdiff p₀)] at hs
    rw [dt_time (hdiff p)]
    -- the three differences
    have t1 := abs_le.mp e1
    have t2 : |(p.2 - p₀.2) * dt Et p| ≤ (2*δ) * M₁ := by
      rw [abs_mul]
      exact mul_le_mul (e5.trans hd) e4 (abs_nonneg _) (by linarith)
    have t3 : |p₀.2 * (dt Et p - dt Et p₀)| ≤ 1 * (M₂ * (2*δ)) := by
      rw [abs_mul]
      exact mul_le_mul e6 (e3.trans b2) (abs_nonneg _) zero_le_one
    have t2' := abs_le.mp t2
    have t3' := abs_le.mp t3
    have key : Et p + p.2 * dt Et p = (Et p₀ + p₀.2 * dt Et p₀) + (Et p - Et p₀) +
        (p.2 - p₀.2) * dt Et p + p₀.2 * (dt Et p - dt Et p₀) := by ring
    rw [key]
    nlinarith [mul_nonneg hM₁ hδ.le, mul_nonneg hM₂ hδ.le]

end Submission.Obl.Clifford__stripCompactness
