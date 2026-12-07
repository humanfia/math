import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Flower_Abstract

/-!
# The flower: construction of the repelling data

We redo the construction of `Submission.Obl.normalized_fatou_coordinates_five.main_theorem`,
keeping the internal data: the attracting petal (whose points have bounded orbits) and the
repelling petal with its Fatou coordinate, and check the properties `FlowerRepData`.
-/

open Complex Filter Topology Set Polynomial
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five

/-! ## Bounded orbits -/

theorem flower_continuous_tantibar (c : ℂ) : Continuous (Tantibar c) := by
  unfold Tantibar
  exact (Complex.continuous_conj.pow 2).add continuous_const

/-- A point whose `f^[N * n]`-orbit is bounded lies in the filled Julia set. -/
theorem flower_mem_Kset_of_bounded {c w : ℂ} {N : ℕ} (hN : 0 < N) {M : ℝ}
    (h : ∀ n : ℕ, ‖(Tantibar c)^[N * n] w‖ ≤ M) : w ∈ Kset c := by
  have hcont : ∀ j : ℕ, Continuous ((Tantibar c)^[j]) := fun j =>
    (flower_continuous_tantibar c).iterate j
  have hK : IsCompact (⋃ j ∈ Finset.range N, (Tantibar c)^[j] '' Metric.closedBall (0 : ℂ) M) :=
    (Finset.range N).isCompact_biUnion (fun j _ => (isCompact_closedBall 0 M).image (hcont j))
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨B, fun m => ?_⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < N ∧ m = N * q + r :=
    ⟨m / N, m % N, Nat.mod_lt _ hN, (Nat.div_add_mod m N).symm⟩
  rw [add_comm, Function.iterate_add_apply]
  apply hB
  refine Set.mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
  exact ⟨_, by simpa using h q, rfl⟩

theorem flower_z_mem_Kset {c z : ℂ} (hData : DataHyp c z) : z ∈ Kset c := by
  apply flower_mem_Kset_of_bounded (N := 5) (by norm_num) (M := ‖z‖)
  intro n
  rw [Function.iterate_mul, Function.iterate_fixed hData.2.2.1]

/-- Points of a `G`-invariant set far out (in the coordinate `kap a z`) have bounded orbits. -/
theorem flower_mem_Kset_of_invariant {c z a : ℂ} (ha : a ≠ 0) {G : ℂ → ℂ}
    (hG : ∀ u : ℂ, G u = kap a z ((Tantibar c)^[5] (kapInv a z u)))
    {R1 : ℝ} (hR1 : 0 < R1) {A : Set ℂ} (hA : MapsTo G A A) (hAn : ∀ u ∈ A, R1 ≤ ‖u‖)
    (hne : ∀ u ∈ A, (Tantibar c)^[5] (kapInv a z u) ≠ z) {u : ℂ} (hu : u ∈ A) :
    kapInv a z u ∈ Kset c := by
  have key : ∀ n : ℕ, G^[n] u ∈ A ∧
      (Tantibar c)^[5 * n] (kapInv a z u) = kapInv a z (G^[n] u) := by
    intro n
    induction n with
    | zero => exact ⟨hu, by simp⟩
    | succ n ih =>
      refine ⟨by rw [Function.iterate_succ_apply']; exact hA ih.1, ?_⟩
      rw [show 5 * (n + 1) = 5 + 5 * n by ring, Function.iterate_add_apply, ih.2,
        Function.iterate_succ_apply' G n u, hG, kapInv_kap ha (hne _ ih.1)]
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  apply flower_mem_Kset_of_bounded (N := 5) (by norm_num) (M := ‖z‖ + 1 / (‖a‖ * R1))
  intro n
  rw [(key n).2]
  have h1 : ‖kapInv a z (G^[n] u) - z‖ ≤ 1 / (‖a‖ * R1) := by
    rw [norm_kapInv_sub]
    have := hAn _ (key n).1
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left this (norm_nonneg a)
  have h2 := norm_sub_norm_le (kapInv a z (G^[n] u)) z
  linarith

/-! ## Geometry of the petals -/

/-- Outside a petal `{rho > RA}`, far out, the real part of `-p` is comparable to `‖p‖`. -/
theorem flower_neg_re_ge {p : ℂ} {RA : ℝ} (h : rho p ≤ RA) (hp : RA < ‖p‖) :
    (‖-p‖ - RA) / 2 ≤ (-p).re := by
  rw [norm_neg, Complex.neg_re]
  unfold rho at h
  have h1 := Complex.norm_le_abs_re_add_abs_im p
  rcases le_or_gt 0 p.re with h0 | h0
  · rw [abs_of_nonneg h0] at h1
    linarith
  · rw [abs_of_neg h0] at h1
    linarith [abs_nonneg p.im]

/-- Far out in a sector `Re v ≥ (‖v‖ - RA) / 2`, the Fatou coordinate has large real part. -/
theorem flower_phi_re_large {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ} (hg : Good G e R1 R K)
    (RA T : ℝ) :
    ∃ N : ℝ, ∀ v : ℂ, (‖v‖ - RA) / 2 ≤ v.re → N ≤ ‖v‖ →
      v ∈ petal R ∧ T < (phi G e v).re := by
  set b := bcoef e with hb
  set M := Mbound K with hM
  set lam := 4 * |b| + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : 1 ≤ lam := by linarith [abs_nonneg b]
  refine ⟨max (max (2 * R + RA + 1) 1) (4 * (T + RA / 2 + |b| * Real.log lam + M) + 1),
    fun v hre hN => ?_⟩
  have hN1 : 2 * R + RA + 1 ≤ ‖v‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 1 ≤ ‖v‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 4 * (T + RA / 2 + |b| * Real.log lam + M) + 1 ≤ ‖v‖ :=
    le_trans (le_max_right _ _) hN
  have hvP : v ∈ petal R := by
    rw [mem_petal]
    have := re_le_rho v
    linarith
  refine ⟨hvP, ?_⟩
  have h1 := hg.norm_phi_sub_psi_le hvP
  have h2 : (psi e v).re - M ≤ (phi G e v).re := by
    have h3 := Complex.abs_re_le_norm (phi G e v - psi e v)
    rw [Complex.sub_re] at h3
    have := (abs_le.mp h3).1
    linarith
  have h3 : (psi e v).re = v.re - b * Real.log ‖v‖ := by
    simp only [psi, Complex.sub_re, Complex.re_ofReal_mul, Complex.log_re, hb]
  have hvpos : 0 < ‖v‖ := by linarith
  have hlog : Real.log ‖v‖ ≤ ‖v‖ / lam - 1 + Real.log lam := by
    have := Real.log_le_sub_one_of_pos (show 0 < ‖v‖ / lam by positivity)
    rw [Real.log_div hvpos.ne' hlam0.ne'] at this
    linarith
  have hlog0 : 0 ≤ Real.log ‖v‖ := Real.log_nonneg hN2
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg hlam1
  have h4 : b * Real.log ‖v‖ ≤ |b| * Real.log ‖v‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self b) hlog0
  have h6 : |b| * (‖v‖ / lam) ≤ ‖v‖ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hlam0 (by norm_num)]
    nlinarith [abs_nonneg b, norm_nonneg v]
  have h5 : |b| * Real.log ‖v‖ ≤ ‖v‖ / 4 + |b| * Real.log lam := by
    have := mul_le_mul_of_nonneg_left hlog (abs_nonneg b)
    nlinarith [abs_nonneg b]
  linarith

/-! ## The attracting petal -/

/-- The attracting petal: points with `rho (u - i σ) > RA` have bounded orbits. -/
theorem flower_attracting {c z a k e : ℂ} {R1 C : ℝ} (ha : a ≠ 0) {G : ℂ → ℂ}
    (hG : ∀ u : ℂ, G u = kap a z ((Tantibar c)^[5] (kapInv a z u)))
    (hk : k.re = 1 / 2) (hR1 : 1 ≤ R1) (hC : 0 ≤ C)
    (happrox : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hne : ∀ u : ℂ, R1 ≤ ‖u‖ → (Tantibar c)^[5] (kapInv a z u) ≠ z)
    (hd : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G v)) u) :
    ∃ RA : ℝ, 0 ≤ RA ∧ ∀ u : ℂ, RA < rho (u - ((k.im / 2 : ℝ) : ℂ) * I) →
      kapInv a z u ∈ Kset c := by
  obtain ⟨R1A, CA, hR1A, hshift⟩ := fatouHyp_shift hk hR1 hC happrox hd
  obtain ⟨KA, R0A, hgood⟩ := hshift.exists_good
  have hg := hgood R0A le_rfl
  refine ⟨R0A, by linarith [hg.eight_le], fun u hu => ?_⟩
  set p : ℂ := ((k.im / 2 : ℝ) : ℂ) * I with hp
  have hpn : ‖p‖ = |k.im| / 2 := by
    rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    norm_num
  set A : Set ℂ := {u : ℂ | u - p ∈ petal R0A} with hA
  have hAn : ∀ u ∈ A, R1 ≤ ‖u‖ := by
    intro u hu
    have h1 := hg.norm_gt (u - p) hu
    have h2 := norm_sub_le u p
    have : |k.im| / 2 ≤ |k.im| := by linarith [abs_nonneg k.im]
    linarith
  have hmaps : MapsTo G A A := by
    intro u hu
    have := hg.mapsG (show u - p ∈ petal R0A from hu)
    simp only [sub_add_cancel] at this
    exact this
  exact flower_mem_Kset_of_invariant ha hG (by linarith) hmaps hAn
    (fun u hu => hne u (hAn u hu)) hu

/-! ## The construction of `main_theorem`, keeping the data -/

/-- A holomorphic local inverse of a polynomial at a point where its derivative is nonzero,
which is also a left inverse near that point. -/
theorem flower_local_inverse (Q : ℂ[X]) (z : ℂ) (hq1 : Q.derivative.eval z ≠ 0) :
    ∃ (Qi : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ Qi (Q.eval z) = z ∧
      (∀ v : ℂ, ‖v - Q.eval z‖ < ε → Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v) ∧
      Tendsto Qi (𝓝 (Q.eval z)) (𝓝 z) ∧
      ∃ δ > 0, ∀ w : ℂ, ‖w - z‖ < δ → Qi (Q.eval w) = w := by
  have hA : AnalyticAt ℂ (fun x => Q.eval x) z :=
    AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
  have hd : deriv (fun x => Q.eval x) z ≠ 0 := by rwa [Polynomial.deriv]
  have hAi := hA.analyticAt_localInverse hd
  set Qi := hA.hasStrictDerivAt.localInverse _ _ _ hd
  have h0 : Qi (Q.eval z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hev : ∀ᶠ v in 𝓝 (Q.eval z), Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v :=
    (hA.hasStrictDerivAt.eventually_right_inverse hd).and
      (hAi.eventually_analyticAt.mono fun v hv => hv.differentiableAt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hleft : ∀ᶠ w in 𝓝 z, Qi (Q.eval w) = w :=
    hA.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hleft
  refine ⟨Qi, ε, hε, h0, fun v hv => hball (by rwa [dist_eq_norm]), ?_, δ, hδ,
    fun w hw => hδball (by rwa [dist_eq_norm])⟩
  have hc := hAi.continuousAt
  rw [ContinuousAt, h0] at hc
  exact hc

/-- The coordinate expression of `f^5` at the parabolic point, as in `main_theorem`. -/
theorem flower_setup {c z : ℂ} (hData : DataHyp c z) :
    ∃ (Q : ℂ[X]) (a k e : ℂ) (R1 C : ℝ), a ≠ 0 ∧ k.re = 1 / 2 ∧ 1 ≤ R1 ∧ 0 ≤ C ∧
      (∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w)) ∧ Q.eval z = conj z ∧
      Q.derivative.eval z ≠ 0 ∧
      (∀ u : ℂ, R1 ≤ ‖u‖ → conj (Q.eval (kapInv a z u)) ≠ z ∧
        ‖kap a z (conj (Q.eval (kapInv a z u))) - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2) ∧
      (∀ u : ℂ, R1 < ‖u‖ →
        DifferentiableAt ℂ (fun v => conj (kap a z (conj (Q.eval (kapInv a z v))))) u) := by
  obtain ⟨-, -, h_fix, -, h_d1, h_d2, -⟩ := hData
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hz : Q.eval z = conj z := by
    have h := hQ z
    rw [h_fix] at h
    have h' := congrArg conj h
    rw [Complex.conj_conj] at h'
    exact h'.symm
  have hd1 := deriv_iterate_ten hQ hz
  have hd2 := deriv_deriv_iterate_ten hQ hz
  obtain ⟨K, hK, hT⟩ := taylor_bound Q z
  set q1 := Q.derivative.eval z with hq1def
  set q2 := Q.derivative.derivative.eval z / 2 with hq2def
  set q3 := (taylor z Q).coeff 3 with hq3def
  have hq1 : q1 * conj q1 = 1 := by rw [← h_d1, hd1]
  set a := conj q2 * q1 ^ 2 + conj q1 * q2 with hadef
  have ha0 : a ≠ 0 := by
    intro h0
    apply h_d2
    rw [hd2]
    have e2 : Q.derivative.derivative.eval z = 2 * q2 := by rw [hq2def]; ring
    rw [e2, map_mul, map_ofNat]
    rw [hadef] at h0
    linear_combination 2 * h0
  have hT' : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Q.eval (z + h) - (conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3)‖ ≤ K * ‖h‖ ^ 4 := by
    intro h hh
    have := hT h hh
    rw [hz] at this
    exact this
  obtain ⟨R1, C, hR1, hC, hG0⟩ := G0_approx hq1 hadef ha0 hK hT'
  have hk : (a * conj q2 / conj a ^ 2).re = 1 / 2 := k_re hq1 hadef ha0
  have hq1ne : Q.derivative.eval z ≠ 0 := by
    intro h
    have h' : q1 = 0 := h
    rw [h', zero_mul] at hq1
    exact zero_ne_one hq1
  refine ⟨Q, a, a * conj q2 / conj a ^ 2,
    (a * conj q2 / conj a ^ 2) ^ 2 - a * conj q3 / conj a ^ 3, R1, C, ha0, hk, hR1, hC, hQ, hz,
    hq1ne, hG0, ?_⟩
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    linarith
  exact G0_diff ha0 hu0 (hG0 u hu.le).1

/-- The inverse branch `Gr u = -H (-u)` of the coordinate expression of `f^5`, as in
`main_theorem`, with the properties used for the repelling data. -/
theorem flower_Gr {c z a k e : ℂ} {Q : ℂ[X]} {R1 C : ℝ} (ha0 : a ≠ 0) (hR1 : 1 ≤ R1)
    (hC : 0 ≤ C) (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w)) (hz : Q.eval z = conj z)
    (hq1ne : Q.derivative.eval z ≠ 0)
    (hG0 : ∀ u : ℂ, R1 ≤ ‖u‖ →
      ‖kap a z (conj (Q.eval (kapInv a z u))) - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2) :
    ∃ (Gr : ℂ → ℂ) (R2 C2 : ℝ), 1 ≤ R2 ∧ 0 ≤ C2 ∧
      (∀ u : ℂ, R2 ≤ ‖u‖ →
        ‖Gr u - (conj u + conj k + (-conj e) / conj u)‖ ≤ C2 / ‖u‖ ^ 2) ∧
      (∀ u : ℂ, R2 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (Gr v)) u) ∧
      (∀ u : ℂ, R2 ≤ ‖u‖ → (Tantibar c)^[5] (kapInv a z (-(Gr u))) = kapInv a z (-u)) ∧
      (∃ δ > 0, ∀ w : ℂ, w ≠ z → (Tantibar c)^[5] w ≠ z → ‖w - z‖ < δ →
        Gr (-kap a z ((Tantibar c)^[5] w)) = -kap a z w) := by
  obtain ⟨Qi, ε, hε, -, hQi, hQit, δ₁, hδ₁, hleft⟩ := flower_local_inverse Q z hq1ne
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hR1pos : 0 < R1 := by linarith
  obtain ⟨δ, hδ, hδQi⟩ := Metric.tendsto_nhds_nhds.1 hQit (1 / (‖a‖ * R1)) (by positivity)
  set ρ := min ε δ with hρ
  have hρpos : 0 < ρ := lt_min hε hδ
  have hloc : ∀ v : ℂ, 2 / (‖a‖ * ρ) ≤ ‖v‖ →
      v ≠ 0 ∧ Q.eval (Qi (conj (kapInv a z v))) = conj (kapInv a z v) ∧
      DifferentiableAt ℂ Qi (conj (kapInv a z v)) ∧ Qi (conj (kapInv a z v)) ≠ z ∧
      R1 ≤ ‖kap a z (Qi (conj (kapInv a z v)))‖ := by
    intro v hv
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
    have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
    have hw : ‖kapInv a z v - z‖ < ρ := by
      rw [norm_kapInv_sub, div_lt_iff₀ (by positivity)]
      have h2 : 2 ≤ ‖a‖ * ρ * ‖v‖ := by
        have := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ ‖a‖ * ρ)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have hw' : ‖conj (kapInv a z v) - Q.eval z‖ < ρ := by
      rw [hz, ← map_sub, Complex.norm_conj]
      exact hw
    obtain ⟨hQQ, hQd⟩ := hQi _ (lt_of_lt_of_le hw' (min_le_left _ _))
    have hne : Qi (conj (kapInv a z v)) ≠ z := by
      intro h
      rw [h, hz] at hQQ
      have h' := congrArg conj hQQ
      simp only [Complex.conj_conj] at h'
      exact kapInv_ne ha0 hv0 h'.symm
    have hdist : ‖Qi (conj (kapInv a z v)) - z‖ < 1 / (‖a‖ * R1) := by
      have := hδQi (x := conj (kapInv a z v))
        (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (min_le_right _ _))
      rwa [dist_eq_norm] at this
    refine ⟨hv0, hQQ, hQd, hne, ?_⟩
    rw [norm_kap]
    have hpos : 0 < ‖Qi (conj (kapInv a z v)) - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hdist
    nlinarith
  set R1' := 2 / (‖a‖ * ρ) with hR1'
  set H : ℂ → ℂ := fun v => kap a z (Qi (conj (kapInv a z v))) with hH
  have hHinv : ∀ v : ℂ, R1' ≤ ‖v‖ →
      (fun u => kap a z (conj (Q.eval (kapInv a z u)))) (H v) = v ∧ R1 ≤ ‖H v‖ := by
    intro v hv
    obtain ⟨hv0, hQQ, -, hne, hR⟩ := hloc v hv
    refine ⟨?_, hR⟩
    simp only [hH]
    rw [kapInv_kap ha0 hne, hQQ, Complex.conj_conj, kap_kapInv ha0 hv0]
  obtain ⟨R2, C2, hR2', hR2, hC2, hHa⟩ :=
    inverse_approx (G := fun u => kap a z (conj (Q.eval (kapInv a z u)))) (H := H) hR1 hC
      hG0 hHinv
  set Gr : ℂ → ℂ := fun u => -(H (-u)) with hGr
  refine ⟨Gr, R2, C2, hR2, hC2, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h1 := hHa (-u) (by rwa [norm_neg])
    rw [norm_neg] at h1
    have : Gr u - (conj u + conj k + (-conj e) / conj u) =
        -(H (-u) - (conj (-u) - conj k - conj e / conj (-u))) := by
      simp only [hGr, map_neg]
      ring
    rw [this, norm_neg]
    exact h1
  · intro u hu
    obtain ⟨hv0, -, hQd, hne, -⟩ := hloc (-u) (by rw [norm_neg]; linarith)
    have h1 := H_diff ha0 hv0 hQd hne
    have h2 : DifferentiableAt ℂ
        (fun v => conj (kap a z (Qi (conj (kapInv a z (-v)))))) u :=
      h1.comp u differentiableAt_id.neg
    have h3 := h2.neg
    convert h3 using 1
    funext v
    simp only [hGr, hH, map_neg, Pi.neg_apply]
  · intro u hu
    obtain ⟨hv0, hQQ, -, hne, -⟩ := hloc (-u) (by rw [norm_neg]; linarith)
    show (Tantibar c)^[5] (kapInv a z (-(-(H (-u))))) = kapInv a z (-u)
    rw [neg_neg]
    simp only [hH]
    rw [kapInv_kap ha0 hne, hQ, hQQ, Complex.conj_conj]
  · refine ⟨δ₁, hδ₁, fun w hw hfw hwz => ?_⟩
    show -(H (-(-kap a z ((Tantibar c)^[5] w)))) = -kap a z w
    rw [neg_neg]
    congr 1
    simp only [hH]
    rw [kapInv_kap ha0 hfw, hQ, Complex.conj_conj, hleft w hwz]

/-! ## The repelling data -/

theorem flower_repelling {c z a k e : ℂ} {R2 C2 RA : ℝ} (hData : DataHyp c z) (ha : a ≠ 0)
    {Gr : ℂ → ℂ} (hk : k.re = 1 / 2) (hR2 : 1 ≤ R2) (hC2 : 0 ≤ C2)
    (happrox : ∀ u : ℂ, R2 ≤ ‖u‖ →
      ‖Gr u - (conj u + conj k + (-conj e) / conj u)‖ ≤ C2 / ‖u‖ ^ 2)
    (hd : ∀ u : ℂ, R2 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (Gr v)) u)
    (hinv : ∀ u : ℂ, R2 ≤ ‖u‖ → (Tantibar c)^[5] (kapInv a z (-(Gr u))) = kapInv a z (-u))
    (hloc : ∃ δ > 0, ∀ w : ℂ, w ≠ z → (Tantibar c)^[5] w ≠ z → ‖w - z‖ < δ →
        Gr (-kap a z ((Tantibar c)^[5] w)) = -kap a z w)
    (hA : ∀ u : ℂ, RA < rho (u - ((k.im / 2 : ℝ) : ℂ) * I) → kapInv a z u ∈ Kset c) :
    ∃ (Pr : Set ℂ) (φr : ℂ → ℂ), FlowerRepData c z a Gr Pr φr := by
  have hkr : (conj k).re = 1 / 2 := by rw [Complex.conj_re]; exact hk
  obtain ⟨R1R, CR, hR1R, hshift⟩ := fatouHyp_shift hkr hR2 hC2 happrox hd
  obtain ⟨KR, R0R, hgood⟩ := hshift.exists_good
  have hg := hgood R0R le_rfl
  set p' : ℂ := (((conj k).im / 2 : ℝ) : ℂ) * I with hp'
  set Gr' : ℂ → ℂ := fun u => Gr (u + p') - p' with hGr'
  have hp'n : ‖p'‖ = |k.im| / 2 := by
    rw [hp', norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      Complex.conj_im, abs_neg]
    norm_num
  have hR1R' : R2 + |k.im| ≤ R1R := by rwa [Complex.conj_im, abs_neg] at hR1R
  have hp'eq : p' = -(((k.im / 2 : ℝ) : ℂ) * I) := by
    rw [hp', Complex.conj_im]
    push_cast
    ring
  set Pr : Set ℂ := {s : ℂ | s - p' ∈ petal R0R} with hPr
  set φr : ℂ → ℂ := fun s => phi Gr' (-conj e) (s - p') with hφr
  have hGr'1 : ∀ s : ℂ, Gr' (s - p') = Gr s - p' := fun s => by
    simp only [hGr', sub_add_cancel]
  have hGr'2 : ∀ s : ℂ, Gr' (Gr' (s - p')) = Gr (Gr s) - p' := fun s => by
    simp only [hGr', sub_add_cancel]
  have hPn : ∀ s ∈ Pr, R2 ≤ ‖s‖ := by
    intro s hs
    have h1 := hg.norm_gt (s - p') hs
    have h2 := norm_sub_le s p'
    linarith [abs_nonneg k.im]
  have hGrP : ∀ s ∈ Pr, Gr s ∈ Pr := by
    intro s hs
    have := hg.mapsG (show s - p' ∈ petal R0R from hs)
    rw [hGr'1] at this
    exact this
  have hGrGrP : ∀ s ∈ Pr, Gr (Gr s) ∈ Pr := fun s hs => hGrP _ (hGrP s hs)
  refine ⟨Pr, φr, ?_⟩
  refine
    { a_ne := ha
      isOpen := (isOpen_petal R0R).preimage (continuous_id.sub continuous_const)
      maps := hGrGrP
      phi_step := ?_
      injOn := ?_
      diff := ?_
      zero_nmem := ?_
      absorb := ?_
      inv_branch := ?_
      local_rel := ?_
      cover := ?_ }
  · intro s hs
    show phi Gr' (-conj e) (Gr (Gr s) - p') = phi Gr' (-conj e) (s - p') + 1
    rw [← hGr'2]
    exact hg.phi_F hs
  · intro s1 hs1 s2 hs2 heq
    exact sub_left_inj.mp (hg.phi_injOn hs1 hs2 heq)
  · exact hg.differentiableOn_phi.comp (differentiableOn_id.sub_const p') (fun s hs => hs)
  · intro h0
    have := hPn 0 h0
    rw [norm_zero] at this
    linarith
  · -- absorbing
    intro s hs hst
    have hR := hg.eight_le
    have h1 : ∀ᶠ n in atTop, R0R / 2 + ‖p'‖ ≤ ‖s n‖ :=
      (tendsto_norm_of_cocompact hst).eventually (eventually_ge_atTop _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and h1)
    have hN' : ∀ n, N ≤ n → R0R / 2 ≤ ‖s n - p'‖ := by
      intro n hn
      have := (hN n hn).2
      have h2 := norm_sub_norm_le (s n) p'
      linarith
    have key : ∀ j : ℕ, (s N - p').re + 3 / 4 * (j : ℝ) ≤ (s (N + j) - p').re := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hN (N + j) (Nat.le_add_right N j)
        have h2 := hg.stepF_re (s (N + j) - p') (hN' _ (Nat.le_add_right N j))
        rw [hGr'2, ← hj.1] at h2
        rw [show N + (j + 1) = (N + j) + 1 by omega]
        push_cast
        linarith
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt ((R0R - (s N - p').re) * 4 / 3)
    rw [eventually_atTop]
    refine ⟨N + j₀, fun n hn => ?_⟩
    have hk' := key (n - N)
    rw [Nat.add_sub_cancel' (by omega)] at hk'
    have hj : (j₀ : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega)
    show s n - p' ∈ petal R0R
    rw [mem_petal]
    have := re_le_rho (s n - p')
    linarith
  · -- the inverse branch
    intro s hs
    have h1 := hPn s hs
    have h2 := hPn _ (hGrP s hs)
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hinv _ h2, hinv _ h1]
  · -- the local relation
    obtain ⟨δ₁, hδ₁, hrel1⟩ := hloc
    have hcont : ContinuousAt ((Tantibar c)^[5]) z :=
      ((flower_continuous_tantibar c).iterate 5).continuousAt
    have hfz : (Tantibar c)^[5] z = z := hData.2.2.1
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 hcont δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hFw hwz => ?_⟩
    have hF : (Tantibar c)^[10] w = (Tantibar c)^[5] ((Tantibar c)^[5] w) := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    have hw₁ : (Tantibar c)^[5] w ≠ z := by
      intro h
      apply hFw
      rw [hF, h, hfz]
    have hw₁z : ‖(Tantibar c)^[5] w - z‖ < δ₁ := by
      have := hδ₂' (show dist w z < δ₂ by
        rw [dist_eq_norm]; exact lt_of_lt_of_le hwz (min_le_right _ _))
      rw [hfz, dist_eq_norm] at this
      exact this
    rw [hF, hrel1 _ hw₁ (by rw [← hF]; exact hFw) hw₁z,
      hrel1 w hw hw₁ (lt_of_lt_of_le hwz (min_le_left _ _))]
  · -- the covering property
    intro T
    obtain ⟨N, hN⟩ := flower_phi_re_large hg RA T
    set N' := max N (RA + 1) + |k.im| / 2 with hN'
    have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    refine ⟨1 / (‖a‖ * (|N'| + 1)), by positivity, fun y hy hyK => ?_⟩
    have hyz : y ≠ z := fun h => hyK (h ▸ flower_z_mem_Kset hData)
    set u := kap a z y with hu
    set p : ℂ := ((k.im / 2 : ℝ) : ℂ) * I with hp
    have hpn : ‖p‖ = |k.im| / 2 := by
      rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
      norm_num
    have hrho : rho (u - p) ≤ RA := by
      refine not_lt.mp fun h => hyK ?_
      have := hA u h
      rwa [hu, kapInv_kap ha hyz] at this
    have hun : |N'| + 1 < ‖u‖ := by
      rw [hu, norm_kap]
      have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
      rw [dist_eq_norm] at hy
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hy
      nlinarith
    have hpn' : max N (RA + 1) ≤ ‖u - p‖ := by
      have := norm_sub_norm_le u p
      linarith [le_abs_self N']
    have hv := flower_neg_re_ge hrho (by linarith [le_max_right N (RA + 1)])
    have hvN : N ≤ ‖-(u - p)‖ := by
      rw [norm_neg]
      linarith [le_max_left N (RA + 1)]
    obtain ⟨hvP, hvT⟩ := hN _ hv hvN
    have hs : -kap a z y - p' = -(u - p) := by
      rw [hp'eq, hu]
      ring
    refine ⟨?_, ?_⟩
    · show -kap a z y - p' ∈ petal R0R
      rw [hs]
      exact hvP
    · show T < (phi Gr' (-conj e) (-kap a z y - p')).re
      rw [hs]
      exact hvT

/-- The repelling data exist. -/
theorem flower_exists_repData {c z : ℂ} (hData : DataHyp c z) :
    ∃ (a : ℂ) (Gr : ℂ → ℂ) (Pr : Set ℂ) (φr : ℂ → ℂ), FlowerRepData c z a Gr Pr φr := by
  obtain ⟨Q, a, k, e, R1, C, ha0, hk, hR1, hC, hQ, hz, hq1ne, hG0, hG0d⟩ := flower_setup hData
  obtain ⟨RA, -, hA⟩ := flower_attracting (e := e) ha0
    (G := fun u => kap a z (conj (Q.eval (kapInv a z u)))) (fun u => by rw [hQ]) hk hR1 hC
    (fun u hu => (hG0 u hu).2) (fun u hu => by rw [hQ]; exact (hG0 u hu).1) hG0d
  obtain ⟨Gr, R2, C2, hR2, hC2, hGra, hGrd, hinv, hloc⟩ :=
    flower_Gr ha0 hR1 hC hQ hz hq1ne (fun u hu => (hG0 u hu).2)
  obtain ⟨Pr, φr, hD⟩ := flower_repelling hData ha0 hk hR2 hC2 hGra hGrd hinv hloc hA
  exact ⟨a, Gr, Pr, φr, hD⟩

end Submission.Obl.root_essential_loop_component_classification
