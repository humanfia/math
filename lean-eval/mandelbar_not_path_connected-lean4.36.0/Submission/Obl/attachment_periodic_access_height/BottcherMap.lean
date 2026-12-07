import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherGlobal

/-!
# The fibrewise Böttcher map

`rpsi c u = u * rkappa c u` on `rdom c`. It vanishes only at `0`, satisfies
`rpsi c (reciprocalMap c u) = conj (rpsi c u) ^ 2`, `‖rpsi c u‖ = exp (- green c u⁻¹)`, is
odd, and is injective on `rdom c`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap reciprocalMap_eq_inv
  reciprocalMap_ne_zero)

namespace Submission.Obl.attachment_periodic_access_height

/-- The reciprocal Böttcher map. -/
noncomputable def rpsi (c u : ℂ) : ℂ := u * rkappa c u

lemma green_neg (c w : ℂ) : green c (-w) = green c w := by
  have h1 := green_tantibar c (-w)
  have h2 := green_tantibar c w
  have : Tantibar c (-w) = Tantibar c w := by simp [Tantibar]
  rw [this] at h1
  linarith

lemma neg_mem_rdom {c u : ℂ} (hu : u ∈ rdom c) : -u ∈ rdom c := by
  rcases hu with rfl | ⟨hu0, hg⟩
  · left; simp
  · right; exact ⟨neg_ne_zero.mpr hu0, by rwa [inv_neg, green_neg]⟩

lemma rdom_ne_zero_dynamics {c u : ℂ} (hu : u ∈ rdom c) (hu0 : u ≠ 0) :
    1 + c * conj u ^ 2 ≠ 0 := by
  rcases hu with h | ⟨_, hg⟩
  · exact absurd h hu0
  intro h0
  have hT : Tantibar c u⁻¹ = 0 := by
    rw [tantibar_inv_eq hu0, h0, zero_div]
  have := green_tantibar c u⁻¹
  rw [hT] at this
  have hg0 := green_nonneg c 0
  linarith

lemma rdom_one_add_conj_ne_zero {c u : ℂ} (hu : u ∈ rdom c) : 1 + conj c * u ^ 2 ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  intro h0
  apply rdom_ne_zero_dynamics hu hu0
  have := congrArg conj h0
  simpa using this

lemma reciprocalMap_mem_rdom {c u : ℂ} (hu : u ∈ rdom c) : reciprocalMap c u ∈ rdom c := by
  by_cases hu0 : u = 0
  · subst hu0; left; simp [reciprocalMap]
  have hd := rdom_ne_zero_dynamics hu hu0
  have hr0 := reciprocalMap_ne_zero hu0 hd
  right
  refine ⟨hr0, ?_⟩
  rw [reciprocalMap_eq_inv hu0, inv_inv, green_tantibar]
  rcases hu with h | ⟨_, hg⟩
  · exact absurd h hu0
  have := green_nonneg c 0
  linarith

lemma rpsi_zero (c : ℂ) : rpsi c 0 = 0 := by simp [rpsi]

lemma norm_rpsi {c u : ℂ} (hu : u ∈ rdom c) (hu0 : u ≠ 0) :
    ‖rpsi c u‖ = Real.exp (- green c u⁻¹) :=
  (rbott_rkappa c).norm u hu hu0

lemma rpsi_ne_zero {c u : ℂ} (hu : u ∈ rdom c) (hu0 : u ≠ 0) : rpsi c u ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_rpsi hu hu0]
  exact (Real.exp_pos _).ne'

/-- The functional equation of the reciprocal Böttcher map. -/
theorem rpsi_reciprocalMap {c u : ℂ} (hu : u ∈ rdom c) :
    rpsi c (reciprocalMap c u) = conj (rpsi c u) ^ 2 := by
  by_cases hu0 : u = 0
  · subst hu0; simp [rpsi, reciprocalMap]
  have hfeq := (rbott_rkappa c).feq u hu (reciprocalMap_mem_rdom hu)
  have hd := rdom_ne_zero_dynamics hu hu0
  have hk : rkappa c (reciprocalMap c u) = (1 + c * conj u ^ 2) * conj (rkappa c u) ^ 2 := by
    have := congrArg conj hfeq
    rw [Complex.conj_conj] at this
    rw [this]
    simp [map_mul, map_add, map_pow]
  have hd' : 1 + conj u ^ 2 * c ≠ 0 := by rwa [mul_comm] at hd
  unfold rpsi
  rw [hk]
  unfold reciprocalMap
  rw [map_mul, mul_pow]
  field_simp

lemma differentiableOn_rpsi (c : ℂ) : DifferentiableOn ℂ (rpsi c) (rdom c) :=
  differentiableOn_id.mul (rbott_rkappa c).diff

lemma isOpen_rdom (c : ℂ) : IsOpen (rdom c) := (rbott_rkappa c).isOpen

lemma isPreconnected_rdom (c : ℂ) : IsPreconnected (rdom c) := (rbott_rkappa c).isPreconnected

lemma zero_mem_rdom (c : ℂ) : (0 : ℂ) ∈ rdom c := Or.inl rfl

/-- `rkappa c` is even. -/
lemma rkappa_neg {c u : ℂ} (hu : u ∈ rdom c) : rkappa c (-u) = rkappa c u := by
  have hR := rbott_rkappa c
  have hneg : MapsTo (fun v : ℂ => -v) (rdom c) (rdom c) := fun v hv => neg_mem_rdom hv
  have hcont1 : ContinuousOn (fun v => rkappa c (-v)) (rdom c) :=
    hR.diff.continuousOn.comp continuous_neg.continuousOn hneg
  have hsq : EqOn ((fun v => rkappa c (-v)) ^ 2) ((rkappa c) ^ 2) (rdom c) := by
    intro v hv
    simp only [Pi.pow_apply]
    have h1 := hR.feq v hv (reciprocalMap_mem_rdom hv)
    have h2 := hR.feq (-v) (neg_mem_rdom hv) (reciprocalMap_mem_rdom (neg_mem_rdom hv))
    have hr : reciprocalMap c (-v) = reciprocalMap c v := by simp [reciprocalMap]
    rw [hr, neg_sq] at h2
    have hd := rdom_one_add_conj_ne_zero hv
    have := h1.symm.trans h2
    exact (mul_left_cancel₀ hd this).symm
  rcases (isPreconnected_rdom c).eq_or_eq_neg_of_sq_eq hcont1 hR.diff.continuousOn hsq
    (fun hv => hR.ne_zero _ hv) with h | h
  · exact h hu
  · exfalso
    have := h (zero_mem_rdom c)
    simp only [neg_zero, Pi.neg_apply] at this
    rw [hR.at_zero] at this
    norm_num at this

lemma rpsi_neg {c u : ℂ} (hu : u ∈ rdom c) : rpsi c (-u) = - rpsi c u := by
  unfold rpsi; rw [rkappa_neg hu]; ring

/-- Two points of the domain with the same image under the reciprocal map and the same
Böttcher coordinate coincide. -/
lemma eq_of_reciprocalMap_eq {c v₁ v₂ : ℂ} (h₁ : v₁ ∈ rdom c) (h₂ : v₂ ∈ rdom c)
    (hr : reciprocalMap c v₁ = reciprocalMap c v₂) (hp : rpsi c v₁ = rpsi c v₂) : v₁ = v₂ := by
  have hd₁ : 1 + c * conj v₁ ^ 2 ≠ 0 := by
    by_cases h0 : v₁ = 0
    · subst h0; simp
    exact rdom_ne_zero_dynamics h₁ h0
  have hd₂ : 1 + c * conj v₂ ^ 2 ≠ 0 := by
    by_cases h0 : v₂ = 0
    · subst h0; simp
    exact rdom_ne_zero_dynamics h₂ h0
  have hsq : v₁ ^ 2 = v₂ ^ 2 := by
    unfold reciprocalMap at hr
    rw [div_eq_div_iff hd₁ hd₂] at hr
    have : conj v₁ ^ 2 = conj v₂ ^ 2 := by linear_combination hr
    have := congrArg conj this
    simpa using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · subst h
    rw [rpsi_neg h₂] at hp
    have hz : rpsi c v₂ = 0 := by linear_combination -hp / 2
    by_cases h0 : v₂ = 0
    · simp [h0]
    exact absurd hz (rpsi_ne_zero h₂ h0)

/-- Local injectivity at `0`. -/
lemma exists_injOn_ball_rpsi (c : ℂ) : ∃ ε > 0, InjOn (rpsi c) (ball 0 ε) := by
  have hR := rbott_rkappa c
  have han : AnalyticAt ℂ (rpsi c) 0 :=
    (differentiableOn_rpsi c).analyticAt ((isOpen_rdom c).mem_nhds (zero_mem_rdom c))
  have hderiv : HasDerivAt (rpsi c) 1 0 := by
    have hk : HasDerivAt (rkappa c) (deriv (rkappa c) 0) 0 :=
      ((hR.diff 0 (zero_mem_rdom c)).differentiableAt
        ((isOpen_rdom c).mem_nhds (zero_mem_rdom c))).hasDerivAt
    have := (hasDerivAt_id (0 : ℂ)).mul hk
    simp only [id_eq, one_mul, zero_mul, add_zero, hR.at_zero] at this
    exact this
  have hstrict : HasStrictDerivAt (rpsi c) 1 0 := by
    have := han.hasStrictDerivAt
    rwa [hderiv.deriv] at this
  have hF : HasStrictFDerivAt (rpsi c)
      ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) 0 := by
    have := hstrict.hasStrictFDerivAt
    convert this using 1
    ext; simp
  let e := hF.toOpenPartialHomeomorph (rpsi c)
  have h0 : (0 : ℂ) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  refine ⟨ε, hε, fun x hx y hy hxy => e.injOn (hball hx) (hball hy) ?_⟩
  simpa [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hxy

lemma reciprocalMap_iterate_eq_inv {c u : ℂ} (hu : u ∈ rdom c) (hu0 : u ≠ 0) (n : ℕ) :
    (reciprocalMap c)^[n] u = ((Tantibar c)^[n] u⁻¹)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    have hmem : (reciprocalMap c)^[n] u ∈ rdom c := by
      clear ih
      induction n with
      | zero => exact hu
      | succ n ihn => rw [iterate_succ_apply']; exact reciprocalMap_mem_rdom ihn
    have hne : ((Tantibar c)^[n] u⁻¹)⁻¹ ≠ 0 := by
      intro h0
      rw [inv_eq_zero] at h0
      have := green_iterate c u⁻¹ n
      rw [h0] at this
      rcases hu with h | ⟨_, hg⟩
      · exact hu0 h
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := green_nonneg c 0
      nlinarith
    rw [reciprocalMap_eq_inv hne, inv_inv]

lemma rpsi_iterate {c u : ℂ} (hu : u ∈ rdom c) (n : ℕ) :
    rpsi c ((reciprocalMap c)^[n] u) = (fun z => conj z ^ 2)^[n] (rpsi c u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (reciprocalMap c)^[n] u ∈ rdom c := by
      clear ih
      induction n with
      | zero => exact hu
      | succ n ihn => rw [iterate_succ_apply']; exact reciprocalMap_mem_rdom ihn
    rw [iterate_succ_apply', rpsi_reciprocalMap hmem, ih, iterate_succ_apply']

lemma tendsto_reciprocalMap_iterate {c u : ℂ} (hu : u ∈ rdom c) :
    Tendsto (fun n => (reciprocalMap c)^[n] u) atTop (𝓝 0) := by
  by_cases hu0 : u = 0
  · subst hu0
    have : ∀ n, (reciprocalMap c)^[n] 0 = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih]; simp [reciprocalMap]
    simp [this]
  have hg : 0 < green c u⁻¹ := by
    rcases hu with h | ⟨_, hg⟩
    · exact absurd h hu0
    linarith [green_nonneg c 0]
  simp_rw [reciprocalMap_iterate_eq_inv hu hu0]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv]
  apply tendsto_inv_atTop_zero.comp
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((max (Real.log (max M 1) + 1) (T0 c)) / green c u⁻¹) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hg] at hN
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hgn : green c ((Tantibar c)^[n] u⁻¹) = 2 ^ n * green c u⁻¹ := green_iterate c u⁻¹ n
  have hpow : (2 : ℝ) ^ N * green c u⁻¹ ≤ 2 ^ n * green c u⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hg.le
  by_cases hv : escR c ≤ ‖(Tantibar c)^[n] u⁻¹‖
  · have habs := abs_green_sub_log_le hv
    rw [abs_le] at habs
    have hvpos : 0 < ‖(Tantibar c)^[n] u⁻¹‖ := by linarith [escR_pos c]
    have hlog : Real.log (max M 1) < Real.log ‖(Tantibar c)^[n] u⁻¹‖ := by
      have := le_max_left (Real.log (max M 1) + 1) (T0 c)
      linarith [habs.1]
    have := (Real.log_lt_log_iff (by positivity) hvpos).mp hlog
    linarith [le_max_left M 1]
  · push Not at hv
    have h1 := green_le_of_norm_lt hv
    have h2 := le_max_right (Real.log (max M 1) + 1) (T0 c)
    have hT0 : T0 c = Real.log (escR c) + greenConst c + 2 := rfl
    linarith

/-- The reciprocal Böttcher map is injective on its domain. -/
theorem injOn_rpsi (c : ℂ) : InjOn (rpsi c) (rdom c) := by
  intro u₁ h₁ u₂ h₂ hp
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_ball_rpsi c
  have ht₁ := tendsto_reciprocalMap_iterate h₁
  have ht₂ := tendsto_reciprocalMap_iterate h₂
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ht₁.eventually (ball_mem_nhds 0 hε)).and (ht₂.eventually (ball_mem_nhds 0 hε)))
  have hmem : ∀ {u : ℂ}, u ∈ rdom c → ∀ n, (reciprocalMap c)^[n] u ∈ rdom c := by
    intro u hu n
    induction n with
    | zero => exact hu
    | succ n ihn => rw [iterate_succ_apply']; exact reciprocalMap_mem_rdom ihn
  have hpsi : ∀ n, rpsi c ((reciprocalMap c)^[n] u₁) = rpsi c ((reciprocalMap c)^[n] u₂) := by
    intro n; rw [rpsi_iterate h₁, rpsi_iterate h₂, hp]
  have hN' := hN N le_rfl
  have htop : (reciprocalMap c)^[N] u₁ = (reciprocalMap c)^[N] u₂ :=
    hinj hN'.1 hN'.2 (hpsi N)
  -- descend
  have key : ∀ k ≤ N, (reciprocalMap c)^[N - k] u₁ = (reciprocalMap c)^[N - k] u₂ := by
    intro k hk
    induction k with
    | zero => simpa using htop
    | succ k ih =>
      have ih' := ih (by omega)
      have hNk : N - k = (N - (k + 1)) + 1 := by omega
      rw [hNk, iterate_succ_apply', iterate_succ_apply'] at ih'
      exact eq_of_reciprocalMap_eq (hmem h₁ _) (hmem h₂ _) ih' (hpsi _)
  simpa using key N le_rfl

end Submission.Obl.attachment_periodic_access_height
