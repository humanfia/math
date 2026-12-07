import Submission.Port.RealIrreducible
import Submission.Obl.transit_repelling_asymptotics.Fatou

/-!
# A Fatou coordinate with asymptotics, for an antiholomorphic map near `∞`

For `G u = conj u + k + e / conj u + O(|u|⁻²)` with `Re k = 1/2` (the hypotheses of o012's
`fatou_abstract`), there is a petal `P` and an injective holomorphic `φ` on `P` with
`φ ∘ G ∘ G = φ + 1`, absorbing every `G ∘ G` orbit tending to `∞`, such that
`φ v = v - b log v + C₁ + o(1)` as `Re v → ∞` in the sector `1 + |Im v| < Re v`
(`b = 2 Re e`), and every value far to the right in a horizontal strip is taken in that sector.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five

/-- `log y ≤ y / c + log c`. -/
theorem log_le_div_add_log {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ y / c + Real.log c := by
  have h1 : Real.log (y / c) ≤ y / c - 1 := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h1
  linarith

/-- A logarithm is eventually dominated. -/
theorem eventually_add_mul_log_lt (A B H₀ : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H₀) :
    ∀ᶠ x : ℝ in atTop, A + B * Real.log (x + H₀) < x := by
  set c : ℝ := 2 * B + 1 with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [eventually_gt_atTop (2 * A + H₀ + 2 * B * Real.log c),
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxH : 0 < x + H₀ := by linarith
  have h1 := log_le_div_add_log hxH hc0
  have h2 : B * Real.log (x + H₀) ≤ B * ((x + H₀) / c + Real.log c) :=
    mul_le_mul_of_nonneg_left h1 hB
  have h3 : B * ((x + H₀) / c) ≤ (x + H₀) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hc0 (by norm_num)]
    have : 0 ≤ x + H₀ := hxH.le
    nlinarith
  nlinarith

/-- `log (v - w) - log v` is small far to the right. -/
theorem norm_log_sub_shift_le {v w : ℂ} (hv1 : 1 ≤ v.re) (hvw : 2 * ‖w‖ ≤ v.re) :
    ‖log (v - w) - log v‖ ≤ (‖w‖ + 2 * ‖w‖ ^ 2) / v.re := by
  have hre : v.re ≤ ‖v‖ := Complex.re_le_norm v
  have hvpos : 0 < ‖v‖ := by linarith
  have hd : (v - w) - v = -w := by ring
  have hball : ∀ y : ℂ, ‖y - v‖ ≤ ‖(v - w) - v‖ → y ∈ slitPlane := by
    intro y hy
    rw [hd, norm_neg] at hy
    have h1 : |(y - v).re| ≤ ‖y - v‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have h2 := (abs_le.mp h1).1
    have hw0 := norm_nonneg w
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have huv : 2 * ‖(v - w) - v‖ ≤ ‖v‖ := by
    rw [hd, norm_neg]
    linarith
  have key := norm_log_sub_log_sub_le hball huv
  rw [hd, norm_neg] at key
  have hw0 := norm_nonneg w
  have hrepos : 0 < v.re := by linarith
  have h3 : ‖-w / v‖ ≤ ‖w‖ / v.re := by
    rw [norm_div, norm_neg]
    exact div_le_div_of_nonneg_left hw0 hrepos hre
  have h4 : 2 * ‖w‖ ^ 2 / ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 / v.re := by
    apply div_le_div_of_nonneg_left (by positivity) hrepos
    nlinarith
  calc ‖log (v - w) - log v‖ ≤ ‖log (v - w) - log v - -w / v‖ + ‖-w / v‖ := by
        have := norm_add_le (log (v - w) - log v - -w / v) (-w / v)
        rwa [sub_add_cancel] at this
    _ ≤ 2 * ‖w‖ ^ 2 / ‖v‖ ^ 2 + ‖w‖ / v.re := by
        linarith
    _ ≤ 2 * ‖w‖ ^ 2 / v.re + ‖w‖ / v.re := by linarith
    _ = (‖w‖ + 2 * ‖w‖ ^ 2) / v.re := by ring

/-- The Fatou coordinate package. -/
theorem fatou_package {G : ℂ → ℂ} {k e : ℂ} {R1 C : ℝ} (hk : k.re = 1 / 2) (hR1 : 1 ≤ R1)
    (hC : 0 ≤ C)
    (hG : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hGd : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G v)) u) :
    ∃ (P : Set ℂ) (φ : ℂ → ℂ) (C₁ : ℂ), IsOpen P ∧ (∀ v ∈ P, R1 < ‖v‖) ∧ MapsTo G P P ∧
      (∀ s : ℕ → ℂ, (∀ᶠ n in atTop, s (n + 1) = G (G (s n))) → Tendsto s atTop (cocompact ℂ) →
        ∀ᶠ n in atTop, s n ∈ P) ∧
      DifferentiableOn ℂ φ P ∧ InjOn φ P ∧ (∀ v ∈ P, φ (G (G v)) = φ v + 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ v : ℂ, 1 + |v.im| < v.re → M ≤ v.re →
        v ∈ P ∧ ‖φ v - (v - (bcoef e : ℂ) * log v) - C₁‖ < ε) ∧
      (∀ H M : ℝ, ∃ X : ℝ, ∀ η : ℂ, X ≤ η.re → |η.im| ≤ H →
        ∃ v ∈ P, φ v = η ∧ 1 + |v.im| < v.re ∧ M ≤ v.re) := by
  obtain ⟨R1', C', hR1', hshift⟩ := fatouHyp_shift hk hR1 hC hG hGd
  obtain ⟨K, R, hgood⟩ := hshift.exists_good
  set w : ℂ := ((k.im / 2 : ℝ) : ℂ) * I with hw
  set G' : ℂ → ℂ := fun u => G (u + w) - w with hG'
  have hGG : Good G' e R1' R K := hgood R le_rfl
  have hG'w : ∀ x, G' (x - w) = G x - w := fun x => by simp [hG']
  have hG'G' : ∀ x, G' (G' (x - w)) = G (G x) - w := fun x => by simp only [hG', sub_add_cancel]
  have hwn : ‖w‖ = |k.im| / 2 := by simp [hw]
  have hk0 := abs_nonneg k.im
  have hR := hGG.eight_le
  have hK := hGG.K_nonneg
  set W := ‖w‖ with hW
  set B := |bcoef e| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  refine ⟨{u | u - w ∈ petal R}, fun u => phi G' e (u - w), -w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact (isOpen_petal R).preimage (continuous_id.sub continuous_const)
  · intro u hu
    have h1 := hGG.norm_gt (u - w) hu
    have h2 : ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
    linarith
  · intro u hu
    have h1 := hGG.mapsG (show u - w ∈ petal R from hu)
    show G u - w ∈ petal R
    rw [← hG'w]
    exact h1
  · intro s hs hst
    have h1 : ∀ᶠ n in atTop, s (n + 1) - w = G' (G' (s n - w)) := by
      filter_upwards [hs] with n hn
      rw [hn, hG'G']
    have h2 : Tendsto (fun n => ‖s n - w‖) atTop atTop := by
      have h3 := tendsto_norm_of_cocompact hst
      have h4 : Tendsto (fun n => ‖s n‖ - ‖w‖) atTop atTop :=
        tendsto_atTop_add_const_right _ _ h3
      refine tendsto_atTop_mono (fun n => ?_) h4
      have := norm_sub_norm_le (s n) w
      linarith
    have h3 : ∀ᶠ n in atTop, R / 2 ≤ ‖s n - w‖ := h2.eventually (eventually_ge_atTop (R / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h3)
    have key : ∀ j : ℕ, (s N - w).re + 3 / 4 * (j : ℝ) ≤ (s (N + j) - w).re := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hN (N + j) (Nat.le_add_right N j)
        have h4 := hGG.stepF_re (s (N + j) - w) hj.2
        rw [show N + (j + 1) = (N + j) + 1 by omega, hj.1]
        push_cast
        linarith
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt ((R - (s N - w).re) * 4 / 3)
    rw [eventually_atTop]
    refine ⟨N + j₀, fun n hn => ?_⟩
    have hk' := key (n - N)
    rw [Nat.add_sub_cancel' (by omega)] at hk'
    have hj : (j₀ : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega)
    show s n - w ∈ petal R
    rw [mem_petal]
    have := re_le_rho (s n - w)
    linarith
  · exact hGG.differentiableOn_phi.comp (differentiableOn_id.sub_const w) (fun u hu => hu)
  · intro u1 hu1 u2 hu2 heq
    exact sub_left_inj.mp (hGG.phi_injOn hu1 hu2 heq)
  · intro u hu
    show phi G' e (G (G u) - w) = phi G' e (u - w) + 1
    rw [← hG'G']
    exact hGG.phi_F hu
  · -- asymptotics
    intro ε hε
    have hlim : Tendsto (fun x : ℝ => 16 * K / (2 * (x - W) - 1) + B * (W + 2 * W ^ 2) / x)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 2 * (x - W) - 1) atTop atTop := by
        have : Tendsto (fun x : ℝ => x - W) atTop atTop := tendsto_atTop_add_const_right _ _
          tendsto_id
        exact tendsto_atTop_add_const_right _ _ (this.const_mul_atTop two_pos)
      have h2 := (tendsto_const_nhds (x := 16 * K)).div_atTop h1
      have h3 := (tendsto_const_nhds (x := B * (W + 2 * W ^ 2))).div_atTop tendsto_id
      simpa using h2.add h3
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hε)).and
      ((eventually_ge_atTop (R + W + 1)).and ((eventually_ge_atTop 1).and
        (eventually_ge_atTop (2 * W)))))
    refine ⟨M, fun v hv hMv => ?_⟩
    obtain ⟨hlt, hx1, hx2, hx3⟩ := hM v.re hMv
    have hwre : |w.re| ≤ W := Complex.abs_re_le_norm w
    have hrho : v.re - W ≤ rho (v - w) := by
      have := re_le_rho (v - w)
      rw [Complex.sub_re] at this
      have := (abs_le.mp hwre).2
      linarith
    have hP : v - w ∈ petal R := by
      rw [mem_petal]
      linarith
    refine ⟨hP, ?_⟩
    have hA := good_norm_phi_sub_psi_le_rho hGG hP
    have hA' : 16 * K / (2 * rho (v - w) - 1) ≤ 16 * K / (2 * (v.re - W) - 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by linarith)
      linarith
    have hL := norm_log_sub_shift_le (w := w) hx2 hx3
    have hid : phi G' e (v - w) - (v - (bcoef e : ℂ) * log v) - -w =
        (phi G' e (v - w) - psi e (v - w)) - (bcoef e : ℂ) * (log (v - w) - log v) := by
      unfold psi
      ring
    show ‖phi G' e (v - w) - (v - (bcoef e : ℂ) * log v) - -w‖ < ε
    rw [hid]
    have hbl : ‖(bcoef e : ℂ) * (log (v - w) - log v)‖ ≤ B * (W + 2 * W ^ 2) / v.re := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hL hB0
    calc ‖(phi G' e (v - w) - psi e (v - w)) - (bcoef e : ℂ) * (log (v - w) - log v)‖
        ≤ ‖phi G' e (v - w) - psi e (v - w)‖ + ‖(bcoef e : ℂ) * (log (v - w) - log v)‖ :=
          norm_sub_le _ _
      _ ≤ 16 * K / (2 * (v.re - W) - 1) + B * (W + 2 * W ^ 2) / v.re := by linarith
      _ < ε := hlt
  · -- surjectivity with location
    intro H M
    obtain ⟨R', hR', hnear⟩ := good_exists_phi_eq_near hGG
    set H₀ := |H| with hH₀
    have hH0 : 0 ≤ H₀ := abs_nonneg H
    set Mb := Mbound K with hMb
    have hMb0 : 0 ≤ Mb := Mbound_nonneg hGG
    have hpi := Real.pi_pos
    -- the radius
    set r : ℝ → ℝ := fun x => 2 * (B * (Real.log (x + H₀) + Real.pi) + Mb) + 1 with hr
    have e1 := eventually_add_mul_log_lt (R' + 4 * B * Real.pi + 4 * Mb + 2) (4 * B) H₀
      (by positivity) hH0
    have e2 := eventually_add_mul_log_lt (1 + H₀ + 2 * W + 4 * B * Real.pi + 4 * Mb + 2)
      (4 * B) H₀ (by positivity) hH0
    have e3 := eventually_add_mul_log_lt (M + W + 2 * B * Real.pi + 2 * Mb + 1) (2 * B) H₀
      (by positivity) hH0
    obtain ⟨X, hX⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and
      ((eventually_ge_atTop 1).and (eventually_gt_atTop R)))))
    refine ⟨X, fun η hη hηim => ?_⟩
    obtain ⟨h1, h2, h3, hx1, hxR⟩ := hX η.re hη
    set x := η.re with hx
    have hηim' : |η.im| ≤ H₀ := hηim.trans (le_abs_self H)
    have hnorm : ‖η‖ ≤ x + H₀ := by
      have := Complex.norm_le_abs_re_add_abs_im η
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ η.re)] at this
      linarith
    have hnorm1 : 1 ≤ ‖η‖ := hx1.trans (Complex.re_le_norm η)
    have hrhoη : x ≤ rho η := re_le_rho η
    have hηP : η ∈ petal R := by
      rw [mem_petal]
      linarith
    have hlogn : Real.log ‖η‖ ≤ Real.log (x + H₀) :=
      Real.log_le_log (by linarith) hnorm
    have hlog0 : 0 ≤ Real.log (x + H₀) := Real.log_nonneg (by linarith)
    have hclose : 2 * ‖η - phi G' e η‖ ≤ r x := by
      have hA : ‖η - psi e η‖ ≤ B * (Real.log (x + H₀) + Real.pi) := by
        have : η - psi e η = (bcoef e : ℂ) * log η := by
          unfold psi
          ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_log_le hnorm1).trans ?_) hB0
        linarith
      have hB' : ‖psi e η - phi G' e η‖ ≤ Mb := by
        rw [norm_sub_rev]
        exact hGG.norm_phi_sub_psi_le hηP
      have : ‖η - phi G' e η‖ ≤ ‖η - psi e η‖ + ‖psi e η - phi G' e η‖ := by
        have := norm_add_le (η - psi e η) (psi e η - phi G' e η)
        rwa [sub_add_sub_cancel] at this
      simp only [hr]
      linarith
    have hr0 : 0 < r x := by
      simp only [hr]
      positivity
    have hR'r : R' + 2 * r x ≤ rho η := by
      simp only [hr]
      linarith
    obtain ⟨u, huP, hphi, hdist⟩ := hnear η (r x) hr0 hR'r hclose
    have hwre : |w.re| ≤ W := Complex.abs_re_le_norm w
    have hwim : |w.im| ≤ W := Complex.abs_im_le_norm w
    have hure : |(u - η).re| ≤ r x := (Complex.abs_re_le_norm _).trans hdist
    have huim : |(u - η).im| ≤ r x := (Complex.abs_im_le_norm _).trans hdist
    rw [Complex.sub_re] at hure
    rw [Complex.sub_im] at huim
    refine ⟨u + w, ?_, ?_, ?_, ?_⟩
    · show u + w - w ∈ petal R
      rw [add_sub_cancel_right]
      exact huP
    · show phi G' e (u + w - w) = η
      rw [add_sub_cancel_right]
      exact hphi
    · rw [Complex.add_re, Complex.add_im]
      have a1 := (abs_le.mp hure).1
      have a2 := (abs_le.mp hwre).1
      have a3 : |u.im + w.im| ≤ |u.im| + |w.im| := abs_add_le _ _
      have a4 : |u.im| ≤ |η.im| + r x := by
        have := abs_sub_abs_le_abs_sub u.im η.im
        linarith
      simp only [hr] at a1 a4 ⊢
      linarith
    · rw [Complex.add_re]
      have a1 := (abs_le.mp hure).1
      have a2 := (abs_le.mp hwre).1
      simp only [hr] at a1 ⊢
      linarith

end Submission.Obl.transit_repelling_asymptotics
