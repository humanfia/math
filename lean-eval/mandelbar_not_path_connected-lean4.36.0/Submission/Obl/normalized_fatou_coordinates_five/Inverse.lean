import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Coordinate

/-!
# Injectivity of the Fatou coordinate and its inverse on a right half-plane

Under `Good G e R1 R K`:
* Cauchy's estimate gives `‖phi' - 1‖ ≤ K' / rho u` far out (`Good.deriv_bound`);
* `phi` is injective on `petal R` (`Good.phi_injOn`), using `phi ∘ F = phi + 1` and the
  injectivity of `F`;
* every `ξ` in a right half-plane is `phi u` for a point `u` far out (`Good.exists_phi_eq`);
* the inverse `chi` is holomorphic on the half-plane and tends to `∞` (`Good.exists_chi`).
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

section

variable {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}

/-- Cauchy's estimate for `phi - psi` gives the derivative of `phi` far out. -/
theorem Good.deriv_bound (h : Good G e R1 R K) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ u : ℂ, 2 * R < rho u →
      DifferentiableAt ℂ (phi G e) u ∧ ‖deriv (phi G e) u - 1‖ ≤ K' / rho u := by
  have hM := Mbound_nonneg h
  have hR := h.eight_le
  refine ⟨2 * |bcoef e| + 4 * Mbound K, by positivity, fun u hu => ?_⟩
  have hrho : 0 < rho u := by linarith
  have huP : u ∈ petal R := by rw [mem_petal]; linarith
  have hdiff : DifferentiableAt ℂ (phi G e) u :=
    h.differentiableOn_phi.differentiableAt ((isOpen_petal R).mem_nhds huP)
  refine ⟨hdiff, ?_⟩
  set E : ℂ → ℂ := fun v => phi G e v - psi e v with hE
  have hball : ∀ v ∈ closedBall u (rho u / 4), v ∈ petal R := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have h1 := (abs_le.mp (abs_rho_sub_le v u)).1
    rw [mem_petal]
    linarith
  have hEdiff : ∀ v ∈ closedBall u (rho u / 4), DifferentiableAt ℂ E v := fun v hv =>
    h.differentiableOn_phi_sub_psi.differentiableAt ((isOpen_petal R).mem_nhds (hball v hv))
  have hEbound : ∀ v ∈ closedBall u (rho u / 4), ‖E v‖ ≤ Mbound K := fun v hv =>
    h.norm_phi_sub_psi_le (hball v hv)
  have hcauchy := norm_deriv_le_of_closedBall (by positivity) hEdiff hEbound
  have hslit : u ∈ slitPlane := by
    apply mem_slitPlane_of_mem_petal (r := 0) le_rfl (u := u)
    · rw [mem_petal]; linarith
    · simp
  have hpsi : HasDerivAt (psi e) (1 - (bcoef e : ℂ) * u⁻¹) u :=
    (hasDerivAt_id' u).sub ((Complex.hasDerivAt_log hslit).const_mul (bcoef e : ℂ))
  have hsum := hpsi.add (hEdiff u (mem_closedBall_self (by positivity))).hasDerivAt
  have hfun : psi e + E = phi G e := by
    funext x; simp only [Pi.add_apply, hE]; ring
  rw [hfun] at hsum
  rw [hsum.deriv]
  have hu0 : u ≠ 0 := slitPlane_ne_zero hslit
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have h2 := rho_le_two_mul_norm u
  have hb : ‖(bcoef e : ℂ) * u⁻¹‖ ≤ 2 * |bcoef e| / rho u := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv,
      div_le_div_iff₀ hnorm hrho]
    nlinarith [abs_nonneg (bcoef e)]
  have hrho' : rho u ≠ 0 := hrho.ne'
  calc ‖1 - (bcoef e : ℂ) * u⁻¹ + deriv E u - 1‖ = ‖deriv E u - (bcoef e : ℂ) * u⁻¹‖ := by
        congr 1; ring
    _ ≤ ‖deriv E u‖ + ‖(bcoef e : ℂ) * u⁻¹‖ := norm_sub_le _ _
    _ ≤ Mbound K / (rho u / 4) + 2 * |bcoef e| / rho u := add_le_add hcauchy hb
    _ = (2 * |bcoef e| + 4 * Mbound K) / rho u := by field_simp; ring

/-- The region where `‖phi' - 1‖ ≤ 1/2`. -/
theorem Good.exists_good_region (h : Good G e R1 R K) :
    ∃ R' : ℝ, 2 * R + 1 ≤ R' ∧ ∀ u : ℂ, R' ≤ rho u →
      DifferentiableAt ℂ (phi G e) u ∧ ‖deriv (phi G e) u - 1‖ ≤ 1 / 2 := by
  obtain ⟨K', hK', hK⟩ := h.deriv_bound
  have hR := h.eight_le
  refine ⟨2 * R + 2 * K' + 1, by linarith, fun u hu => ?_⟩
  have hu2 : 2 * R < rho u := by linarith
  obtain ⟨hd, hb⟩ := hK u hu2
  refine ⟨hd, hb.trans ?_⟩
  have hrho : 0 < rho u := by linarith
  rw [div_le_iff₀ hrho]
  linarith

theorem Good.phi_injOn (h : Good G e R1 R K) : InjOn (phi G e) (petal R) := by
  obtain ⟨R', hR', hgood⟩ := h.exists_good_region
  intro u1 hu1 u2 hu2 heq
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / 3 * (|R' - u1.re| + |R' - u2.re|))
  have hmaps : MapsTo (Fmap G) (petal R) (petal R) := fun u hu => h.mapsG (h.mapsG hu)
  have hinj : InjOn (Fmap G) (petal R) := h.injF
  have hinjN := hinj.iterate hmaps N
  apply hinjN hu1 hu2
  have hconv : Convex ℝ {v : ℂ | R' < v.re} := convex_halfSpace_re_gt R'
  have hgoodH : ∀ v ∈ {v : ℂ | R' < v.re},
      DifferentiableAt ℂ (phi G e) v ∧ ‖deriv (phi G e) v - 1‖ ≤ 1 / 2 :=
    fun v hv => hgood v (le_trans (le_of_lt hv) (re_le_rho v))
  have hv1 : (Fmap G)^[N] u1 ∈ {v : ℂ | R' < v.re} := by
    have := h.iterate_re hu1 N
    have h3 := le_abs_self (R' - u1.re)
    have h4 := abs_nonneg (R' - u2.re)
    show R' < ((Fmap G)^[N] u1).re
    linarith
  have hv2 : (Fmap G)^[N] u2 ∈ {v : ℂ | R' < v.re} := by
    have := h.iterate_re hu2 N
    have h3 := le_abs_self (R' - u2.re)
    have h4 := abs_nonneg (R' - u1.re)
    show R' < ((Fmap G)^[N] u2).re
    linarith
  have key := norm_sub_le_two_mul_of_deriv hconv hgoodH hv1 hv2
  rw [h.phi_iterate hu1, h.phi_iterate hu2, heq, sub_self, norm_zero, mul_zero] at key
  exact sub_eq_zero.mp (norm_le_zero_iff.mp key)

/-- Surjectivity onto a right half-plane, with preimages deep in the good region. -/
theorem Good.exists_phi_eq (h : Good G e R1 R K) :
    ∃ R' R₀ : ℝ, 2 * R + 1 ≤ R' ∧ 0 ≤ R₀ ∧
      (∀ u : ℂ, R' ≤ rho u → DifferentiableAt ℂ (phi G e) u ∧ ‖deriv (phi G e) u - 1‖ ≤ 1 / 2) ∧
      ∀ ξ : ℂ, R₀ < ξ.re → ∃ u : ℂ, phi G e u = ξ ∧ R' + 2 ≤ rho u ∧ ‖ξ‖ / 2 ≤ ‖u‖ := by
  obtain ⟨R', hR', hgood⟩ := h.exists_good_region
  have hR := h.eight_le
  have hM : 0 ≤ Mbound K := Mbound_nonneg h
  have hb : 0 ≤ |bcoef e| := abs_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * |bcoef e| * Real.pi + 2 * Mbound K + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * A + R' + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 * |bcoef e| + B + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨R', max (R + 1) (c ^ 2), hR', le_max_of_le_left (by linarith), hgood, fun ξ hξ => ?_⟩
  have hξx : ξ.re ≤ ‖ξ‖ := Complex.re_le_norm ξ
  have hx1 : R + 1 < ‖ξ‖ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hξ hξx)
  have hxc : c ^ 2 < ‖ξ‖ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hξ hξx)
  have hxpos : 0 < ‖ξ‖ := by linarith
  have hξre : 0 ≤ ξ.re := by linarith [le_max_left (R + 1) (c ^ 2)]
  have hrhoξ : ‖ξ‖ ≤ rho ξ := norm_le_rho hξre
  have hξP : ξ ∈ petal R := by rw [mem_petal]; linarith
  -- `log ‖ξ‖ ≤ 2 √‖ξ‖`
  have hlogx : 0 ≤ Real.log ‖ξ‖ := Real.log_nonneg (by linarith)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ‖ξ‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hss : s * s = ‖ξ‖ := by rw [hs]; exact Real.mul_self_sqrt hxpos.le
  have hsc : c < s := by
    rw [hs, Real.lt_sqrt hc0.le]
    exact hxc
  have hlog_s : Real.log ‖ξ‖ ≤ 2 * s := by
    have h1 : Real.log ‖ξ‖ = 2 * Real.log s := by
      rw [hs, Real.log_sqrt hxpos.le]; ring
    have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  -- the main inequality `4 |b| log ‖ξ‖ + B ≤ ‖ξ‖`
  have hmain : 4 * |bcoef e| * Real.log ‖ξ‖ + B ≤ ‖ξ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlog_s hb
    have h2 : 8 * |bcoef e| * s + B ≤ s * s := by
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsc.le),
        mul_nonneg hB0.le (by linarith : (0 : ℝ) ≤ s - 1)]
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * (|bcoef e| * (Real.log ‖ξ‖ + Real.pi) + Mbound K) + 1 :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have h2r : 2 * r ≤ ‖ξ‖ - R' - 2 := by
    have : 2 * r = 4 * |bcoef e| * Real.log ‖ξ‖ + 2 * A := by rw [hr, hA]; ring
    linarith
  -- `phi ξ` is close to `ξ`
  have hclose : ‖ξ - phi G e ξ‖ ≤ r / 2 := by
    have h1 : ‖phi G e ξ - psi e ξ‖ ≤ Mbound K := h.norm_phi_sub_psi_le hξP
    have h2 : ‖ξ - psi e ξ‖ ≤ |bcoef e| * (Real.log ‖ξ‖ + Real.pi) := by
      have : ξ - psi e ξ = (bcoef e : ℂ) * log ξ := by unfold psi; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_log_le (by linarith)) hb
    calc ‖ξ - phi G e ξ‖ = ‖(ξ - psi e ξ) - (phi G e ξ - psi e ξ)‖ := by congr 1; ring
      _ ≤ ‖ξ - psi e ξ‖ + ‖phi G e ξ - psi e ξ‖ := norm_sub_le _ _
      _ ≤ |bcoef e| * (Real.log ‖ξ‖ + Real.pi) + Mbound K := add_le_add h2 h1
      _ ≤ r / 2 := by rw [hr]; linarith
  -- the closed ball around `ξ` lies deep in the good region
  have hballgood : ∀ v ∈ closedBall ξ r, R' + 2 ≤ rho v := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have h1 := (abs_le.mp (abs_rho_sub_le v ξ)).1
    linarith
  obtain ⟨u, hu, hphi⟩ := exists_eq_of_deriv hr0
    (fun v hv => hgood v (by linarith [hballgood v hv])) hclose
  refine ⟨u, hphi, hballgood u hu, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hu
  have h1 := norm_sub_norm_le ξ u
  rw [norm_sub_rev] at h1
  linarith

/-- The inverse of the Fatou coordinate on a right half-plane. -/
theorem Good.exists_chi (h : Good G e R1 R K) :
    ∃ (chi : ℂ → ℂ) (R₀ : ℝ),
      (∀ ξ : ℂ, R₀ < ξ.re → chi ξ ∈ petal R ∧ phi G e (chi ξ) = ξ) ∧
      DifferentiableOn ℂ chi {ξ : ℂ | R₀ < ξ.re} ∧
      Tendsto chi (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀ < ξ.re}) (cocompact ℂ) := by
  obtain ⟨R', R₀, hR', hR₀, hgood, hsurj⟩ := h.exists_phi_eq
  have hR := h.eight_le
  classical
  let chi : ℂ → ℂ := fun ξ => if hξ : R₀ < ξ.re then Classical.choose (hsurj ξ hξ) else 0
  have hchi : ∀ ξ : ℂ, R₀ < ξ.re →
      phi G e (chi ξ) = ξ ∧ R' + 2 ≤ rho (chi ξ) ∧ ‖ξ‖ / 2 ≤ ‖chi ξ‖ := by
    intro ξ hξ
    have := Classical.choose_spec (hsurj ξ hξ)
    simp only [chi, hξ, ↓reduceDIte]
    exact this
  have hchiP : ∀ ξ : ℂ, R₀ < ξ.re → chi ξ ∈ petal R := by
    intro ξ hξ
    rw [mem_petal]
    linarith [(hchi ξ hξ).2.1]
  have hUopen : IsOpen {ξ : ℂ | R₀ < ξ.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨chi, R₀, fun ξ hξ => ⟨hchiP ξ hξ, (hchi ξ hξ).1⟩, ?_, ?_⟩
  · intro ξ0 hξ0
    apply DifferentiableAt.differentiableWithinAt
    obtain ⟨hphi0, hrho0, -⟩ := hchi ξ0 hξ0
    have hball : ∀ v ∈ closedBall (chi ξ0) 1,
        DifferentiableAt ℂ (phi G e) v ∧ ‖deriv (phi G e) v - 1‖ ≤ 1 / 2 := by
      intro v hv
      apply hgood
      rw [mem_closedBall, dist_eq_norm] at hv
      have := (abs_le.mp (abs_rho_sub_le v (chi ξ0))).1
      linarith
    have hu0mem : chi ξ0 ∈ closedBall (chi ξ0) 1 := mem_closedBall_self zero_le_one
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUopen ξ0 hξ0
    have hlip : ∀ ξ, dist ξ ξ0 < min δ (1 / 2) →
        dist (chi ξ) (chi ξ0) ≤ 2 * dist ξ ξ0 := by
      intro ξ hξ
      have hξU : R₀ < ξ.re := hδU (mem_ball.mpr (lt_of_lt_of_le hξ (min_le_left _ _)))
      have hξ1 : ‖ξ - phi G e (chi ξ0)‖ ≤ 1 / 2 := by
        rw [hphi0, ← dist_eq_norm]
        exact (lt_of_lt_of_le hξ (min_le_right _ _)).le
      obtain ⟨u, hu, hphiu⟩ := exists_eq_of_deriv one_pos hball hξ1
      have huP : u ∈ petal R := by
        have hu' := hu
        rw [mem_closedBall, dist_eq_norm] at hu'
        rw [mem_petal]
        have := (abs_le.mp (abs_rho_sub_le u (chi ξ0))).1
        linarith
      have hu_eq : u = chi ξ :=
        h.phi_injOn huP (hchiP ξ hξU) (by rw [hphiu, (hchi ξ hξU).1])
      rw [← hu_eq, dist_eq_norm, dist_eq_norm]
      have := norm_sub_le_two_mul_of_deriv (convex_closedBall (chi ξ0) 1) hball hu hu0mem
      rw [hphiu, hphi0] at this
      exact this
    have hcont : ContinuousAt chi ξ0 :=
      continuousAt_of_locally_lipschitz (lt_min hδ (by norm_num)) 2 hlip
    have hne : deriv (phi G e) (chi ξ0) ≠ 0 := by
      intro h0
      have := (hball (chi ξ0) hu0mem).2
      rw [h0, zero_sub, norm_neg, norm_one] at this
      norm_num at this
    have hev : ∀ᶠ y in 𝓝 ξ0, phi G e (chi y) = y := by
      filter_upwards [hUopen.mem_nhds hξ0] with ξ hξ
      exact (hchi ξ hξ).1
    exact (HasDerivAt.of_local_left_inverse hcont (hball (chi ξ0) hu0mem).1.hasDerivAt
      hne hev).differentiableAt
  · apply tendsto_cocompact_of_norm
    have h1 : Tendsto (fun ξ : ℂ => ‖ξ‖) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀ < ξ.re}) atTop :=
      tendsto_norm_of_cocompact (f := fun ξ => ξ) (tendsto_id.mono_left inf_le_left)
    have h2 : Tendsto (fun ξ : ℂ => ‖ξ‖ / 2) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀ < ξ.re}) atTop :=
      h1.atTop_div_const two_pos
    refine tendsto_atTop_mono' _ ?_ h2
    show ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀ < ξ.re}, ‖ξ‖ / 2 ≤ ‖chi ξ‖
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun ξ hξ => (hchi ξ hξ).2.2

end

end Submission.Obl.normalized_fatou_coordinates_five
