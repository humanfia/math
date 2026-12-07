import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicCritical

/-!
# Fatou's theorem at a parabolic fixed point of any multiplicity

Let `p` be a polynomial, `p ≠ X`, with `p q = q`, `p'(q) = 1` and a bounded basin of `q`. Then the
interior of the basin contains a critical point of `p`
(`exists_critical_point_in_parabolic_basin`); no Fatou coordinate is needed.

Write `p w = w + (w - q)^(k+1) R(w)` with `k ≥ 1`, `a = R(q) ≠ 0`, and `U(w) = -1/(a (w-q)^k)`, so
that `U(p w) = U(w) + G(w)` with `G(q) = k` (Leau–Fatou). Along an orbit `y_n = p^n(x)` in a petal
`{Re U > M₀}` with `U(x) = M₁` real, `Re U(y_n)` grows linearly and stays in a sector, so the disc
`B(y_n, ‖y_n - q‖ / 8k)` lies in the petal. If the basin component of `x` had no critical point,
`p` would be a covering of it and `p^n` would have an inverse branch on that disc with `y_n ↦ x`.
The Cauchy estimate then gives `‖(p^n)'(x)‖ ≳ ‖y_n - q‖`, i.e. `‖U'(y_n) (p^n)'(x)‖ ≳ Re U(y_n)`.
On the other hand `D_n = U'(y_n) (p^n)'(x)` satisfies `D_{n+1} = D_n + G'(y_n) (p^n)'(x)`, which
makes `‖D_n‖ / Re U(y_n)` decrease by a harmonic amount at each step: a contradiction.
-/

open Complex Filter Topology Set Function Metric Polynomial

namespace Submission.Obl.attachment_periodic_access_height

/-- At a parabolic fixed point, `p w = w + (w - q)^(k+1) R(w)` with `k ≥ 1` and `R(q) ≠ 0`. -/
lemma exists_parabolic_factor {p : ℂ[X]} {q : ℂ} (hq : p.eval q = q)
    (hd : p.derivative.eval q = 1) (hpX : p ≠ X) :
    ∃ k : ℕ, ∃ R : ℂ[X], 1 ≤ k ∧ R.eval q ≠ 0 ∧ ∀ w, p.eval w = w + (w - q) ^ (k + 1) * R.eval w := by
  have hg : p - X ≠ 0 := sub_ne_zero.mpr hpX
  obtain ⟨R, hR, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hg q
  have hm : 1 < (p - X).rootMultiplicity q := by
    rw [one_lt_rootMultiplicity_iff_isRoot hg]
    constructor
    · simp [IsRoot, hq]
    · simp [IsRoot, hd]
  obtain ⟨m, hm'⟩ : ∃ m, (p - X).rootMultiplicity q = m + 1 + 1 :=
    ⟨(p - X).rootMultiplicity q - 2, by omega⟩
  refine ⟨m + 1, R, by omega, fun h => hndvd (dvd_iff_isRoot.mpr h), ?_⟩
  intro w
  have h := congrArg (Polynomial.eval w) hR
  rw [hm'] at h
  simp only [eval_sub, eval_X, eval_mul, eval_pow, eval_C] at h
  linear_combination h

lemma norm_one_add_pow_sub_one_le (t : ℂ) (k : ℕ) :
    ‖(1 + t) ^ k - 1‖ ≤ (1 + ‖t‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (1 + t) ^ (k + 1) - 1 = ((1 + t) ^ k - 1) * (1 + t) + t := by ring
    rw [e]
    have h2 : ‖1 + t‖ ≤ 1 + ‖t‖ := (norm_add_le 1 t).trans (by rw [norm_one])
    have h3 : 0 ≤ (1 + ‖t‖) ^ k - 1 := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 1 + ‖t‖ by linarith [norm_nonneg t]) (n := k)
      linarith
    have h4 := mul_le_mul ih h2 (norm_nonneg _) h3
    calc ‖((1 + t) ^ k - 1) * (1 + t) + t‖ ≤ ‖(1 + t) ^ k - 1‖ * ‖1 + t‖ + ‖t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ((1 + ‖t‖) ^ k - 1) * (1 + ‖t‖) + ‖t‖ := by linarith
      _ = (1 + ‖t‖) ^ (k + 1) - 1 := by ring

lemma one_add_pow_le_of_mul_le {τ : ℝ} {k : ℕ} (hτ : 0 ≤ τ) (hkτ : k * τ ≤ 1 / 8) :
    (1 + τ) ^ k ≤ 8 / 7 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ8 : τ ≤ 1 / 8 := by nlinarith
  have h1 : 1 + (k : ℝ) * (-τ) ≤ (1 + -τ) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (1 + τ) ^ k * (1 - τ) ^ k ≤ 1 := by
    rw [← mul_pow]
    have h3 : 0 ≤ (1 + τ) * (1 - τ) := by nlinarith
    have h4 : (1 + τ) * (1 - τ) ≤ 1 := by nlinarith
    exact pow_le_one₀ h3 h4
  have h5 : (7 : ℝ) / 8 ≤ (1 - τ) ^ k := by
    have : (1 + -τ) = 1 - τ := by ring
    rw [this] at h1
    linarith
  have h6 : 0 ≤ (1 + τ) ^ k := by positivity
  nlinarith

/-! ### Inverse branches on discs through the basin covering -/

/-- One lifting step through the covering `p : U → U` on a disc. -/
lemma exists_lift_on_ball (p : ℂ[X]) {U : Set ℂ} (hmaps : MapsTo p.eval U U)
    (hcov : IsCoveringMap (hmaps.restrict p.eval U U))
    (hcrit : ∀ w ∈ U, p.derivative.eval w ≠ 0) {y : ℂ} {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hGU : ∀ ξ ∈ ball y r, G ξ ∈ U) (hGd : DifferentiableOn ℂ G (ball y r)) {e : ℂ}
    (he : e ∈ U) (hpe : p.eval e = G y) :
    ∃ G' : ℂ → ℂ, (∀ ξ ∈ ball y r, G' ξ ∈ U) ∧ DifferentiableOn ℂ G' (ball y r) ∧ G' y = e ∧
      ∀ ξ ∈ ball y r, p.eval (G' ξ) = G ξ := by
  set D : Set ℂ := ball y r with hD
  have hDo : IsOpen D := isOpen_ball
  have hyD : y ∈ D := mem_ball_self hr
  have : ContractibleSpace D := (convex_ball y r).contractibleSpace ⟨y, hyD⟩
  have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  have hgc : Continuous (fun ξ : D => G ξ) :=
    hGd.continuousOn.comp_continuous continuous_subtype_val (fun ξ => ξ.2)
  let gS : C(D, U) := ⟨fun ξ => ⟨G ξ, hGU _ ξ.2⟩, hgc.subtype_mk _⟩
  have he' : (hmaps.restrict p.eval U U) ⟨e, he⟩ = gS ⟨y, hyD⟩ := Subtype.ext hpe
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts gS ⟨y, hyD⟩ _ he'
  classical
  set G' : ℂ → ℂ := fun ξ => if h : ξ ∈ D then ((Λ ⟨ξ, h⟩ : U) : ℂ) else e with hG'def
  have hG'D : ∀ ξ (h : ξ ∈ D), G' ξ = ((Λ ⟨ξ, h⟩ : U) : ℂ) := fun ξ h => by
    rw [hG'def]
    exact dite_eq_left h
  have hG'U : ∀ ξ ∈ D, G' ξ ∈ U := fun ξ h => by
    rw [hG'D ξ h]
    exact (Λ ⟨ξ, h⟩).2
  have hG'F : ∀ ξ ∈ D, p.eval (G' ξ) = G ξ := by
    intro ξ h
    rw [hG'D ξ h]
    exact congrArg Subtype.val (congrFun hΛ ⟨ξ, h⟩)
  have hG'c : ContinuousOn G' D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict G' = fun ξ : D => ((Λ ξ : U) : ℂ) := by
      funext ξ
      exact hG'D ξ ξ.2
    rw [this]
    exact continuous_subtype_val.comp Λ.continuous
  have hG'd : DifferentiableOn ℂ G' D := by
    intro ξ hξ
    have hne := hcrit _ (hG'U ξ hξ)
    have hs := p.hasStrictDerivAt (G' ξ)
    have hLd := (HasStrictDerivAt.hasDerivAt (hs.to_localInverse hne)).differentiableAt
    have hgd : DifferentiableAt ℂ G ξ := hGd.differentiableAt (hDo.mem_nhds hξ)
    have heq : G' =ᶠ[𝓝 ξ] fun ξ' =>
        hs.localInverse p.eval (p.derivative.eval (G' ξ)) (G' ξ) hne (G ξ') := by
      have h1 := (hG'c.continuousAt (hDo.mem_nhds hξ)).eventually
        (hs.eventually_left_inverse hne)
      filter_upwards [h1, hDo.mem_nhds hξ] with ξ' h1 h2
      rw [← hG'F ξ' h2]
      exact h1.symm
    have hcomp : DifferentiableAt ℂ (fun ξ' =>
        hs.localInverse p.eval (p.derivative.eval (G' ξ)) (G' ξ) hne (G ξ')) ξ := by
      refine DifferentiableAt.comp ξ ?_ hgd
      rw [← hG'F ξ hξ]
      exact hLd
    exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
  exact ⟨G', hG'U, hG'd, by rw [hG'D y hyD, hΛ0], hG'F⟩

/-- An inverse branch of `p^n` on a disc around `p^n(x)` inside the covered set, sending
`p^n(x)` to `x`. -/
lemma exists_inverse_branch_on_ball (p : ℂ[X]) {U : Set ℂ} (hmaps : MapsTo p.eval U U)
    (hcov : IsCoveringMap (hmaps.restrict p.eval U U))
    (hcrit : ∀ w ∈ U, p.derivative.eval w ≠ 0) {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ball y r ⊆ U) (n : ℕ) {x : ℂ} (hx : x ∈ U) (hxy : p.eval^[n] x = y) :
    ∃ H : ℂ → ℂ, (∀ ξ ∈ ball y r, H ξ ∈ U) ∧ DifferentiableOn ℂ H (ball y r) ∧ H y = x ∧
      ∀ ξ ∈ ball y r, p.eval^[n] (H ξ) = ξ := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id] at hxy
    subst hxy
    exact ⟨id, fun ξ h => hball h, differentiableOn_id, rfl, fun ξ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hxy
    obtain ⟨H₀, hH₀U, hH₀d, hH₀y, hH₀inv⟩ := ih (hmaps hx) hxy
    obtain ⟨H, hHU, hHd, hHy, hHp⟩ :=
      exists_lift_on_ball p hmaps hcov hcrit hr hH₀U hH₀d hx hH₀y.symm
    refine ⟨H, hHU, hHd, hHy, fun ξ h => ?_⟩
    rw [Function.iterate_succ_apply, hHp ξ h, hH₀inv ξ h]

/-- The Cauchy estimate for an inverse branch: `‖(p^n)'(x)‖ ≥ r / (2 M)`. -/
lemma norm_deriv_iterate_ge (p : ℂ[X]) {U : Set ℂ} (hmaps : MapsTo p.eval U U)
    (hcov : IsCoveringMap (hmaps.restrict p.eval U U))
    (hcrit : ∀ w ∈ U, p.derivative.eval w ≠ 0) {M : ℝ} (hM : 0 < M)
    (hUM : ∀ w ∈ U, ‖w‖ ≤ M) {y : ℂ} {r : ℝ} (hr : 0 < r) (hball : ball y r ⊆ U) (n : ℕ)
    {x : ℂ} (hx : x ∈ U) (hxy : p.eval^[n] x = y) :
    r / (2 * M) ≤ ‖deriv (p.eval^[n]) x‖ := by
  obtain ⟨H, hHU, hHd, hHy, hHinv⟩ :=
    exists_inverse_branch_on_ball p hmaps hcov hcrit hr hball n hx hxy
  have hyb : y ∈ ball y r := mem_ball_self hr
  have hHda : HasDerivAt H (deriv H y) y :=
    (hHd.differentiableAt (isOpen_ball.mem_nhds hyb)).hasDerivAt
  have hpd : HasDerivAt (p.eval^[n]) (deriv (p.eval^[n]) x) (H y) := by
    rw [hHy]
    exact ((p.differentiable.iterate n) x).hasDerivAt
  have h1 : HasDerivAt (fun ξ => p.eval^[n] (H ξ)) (deriv (p.eval^[n]) x * deriv H y) y :=
    hpd.comp y hHda
  have h2 : HasDerivAt (fun ξ => p.eval^[n] (H ξ)) 1 y := by
    have : (fun ξ => p.eval^[n] (H ξ)) =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_ball.mem_nhds hyb] with ξ h
      exact hHinv ξ h
    exact (hasDerivAt_id y).congr_of_eventuallyEq this
  have hprod : deriv (p.eval^[n]) x * deriv H y = 1 := h1.unique h2
  have hcauchy : ‖deriv H y‖ ≤ M / (r / 2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hHd.diffContOnCl_ball (closedBall_subset_ball (by linarith))) ?_
    intro w hw
    have hwb : w ∈ ball y r := by
      rw [mem_sphere] at hw
      rw [mem_ball, hw]
      linarith
    exact hUM _ (hHU w hwb)
  have hHpos : 0 < ‖deriv H y‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  have hn : ‖deriv (p.eval^[n]) x‖ * ‖deriv H y‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have : M / (r / 2) = 2 * M / r := by field_simp
  rw [this] at hcauchy
  have h4 : 1 ≤ ‖deriv (p.eval^[n]) x‖ * (2 * M / r) := by
    rw [← hn]
    exact mul_le_mul_of_nonneg_left hcauchy (norm_nonneg _)
  calc r / (2 * M) = r / (2 * M) * 1 := by ring
    _ ≤ r / (2 * M) * (‖deriv (p.eval^[n]) x‖ * (2 * M / r)) := by gcongr
    _ = ‖deriv (p.eval^[n]) x‖ := by field_simp

/-! ### The Leau–Fatou coordinate -/

lemma leau_alg {A P E S Rw : ℂ} (hA : A ≠ 0) (hP : P ≠ 0) (hE : E ≠ 0)
    (hS : S * (P * Rw) = E - 1) :
    -1 / (A * (P * E)) = -1 / (A * P) + Rw * S / (A * E) := by
  rw [div_add_div _ _ (mul_ne_zero hA hP) (mul_ne_zero hA hE),
    div_eq_div_iff (mul_ne_zero hA (mul_ne_zero hP hE))
      (mul_ne_zero (mul_ne_zero hA hP) (mul_ne_zero hA hE))]
  linear_combination (-(A ^ 2 * P * E)) * hS

lemma hasDerivAt_leau {a q y : ℂ} {k : ℕ} (hk : 1 ≤ k) (ha : a ≠ 0) (hy : y ≠ q) :
    HasDerivAt (fun w => -1 / (a * (w - q) ^ k))
      (-(k : ℂ) * (-1 / (a * (y - q) ^ k)) / (y - q)) y := by
  have hyq : y - q ≠ 0 := sub_ne_zero.mpr hy
  have hg : HasDerivAt (fun w => a * (w - q) ^ k) (a * ((k : ℂ) * (y - q) ^ (k - 1) * 1)) y :=
    (((hasDerivAt_id y).sub_const q).pow k).const_mul a
  have hg0 : a * (y - q) ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hyq)
  have h := (hasDerivAt_const y (-1 : ℂ)).div hg hg0
  convert h using 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- A nonnegative sequence cannot decrease by `c / (A + B n)` at every step. -/
lemma not_harmonic_decrease {Λ : ℕ → ℝ} {c A B : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hΛ0 : ∀ n, 0 ≤ Λ n) (hdec : ∀ n : ℕ, Λ (n + 1) ≤ Λ n - c / (A + B * n)) : False := by
  have hsum : ∀ n, Λ n ≤ Λ 0 - c * ∑ i ∈ Finset.range n, 1 / (A + B * i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hdec n
      have e : c / (A + B * n) = c * (1 / (A + B * n)) := by ring
      linarith
  have hharm : ∀ n, (1 / (A + B)) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range n, 1 / (A + B * i) := by
    intro n
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1 : 0 < A + B * i := by positivity
    have h2 : A + B * i ≤ (A + B) * (i + 1) := by nlinarith
    calc 1 / (A + B) * (1 / ((i : ℝ) + 1)) = 1 / ((A + B) * (i + 1)) := by
          rw [one_div_mul_one_div]
      _ ≤ 1 / (A + B * i) := one_div_le_one_div_of_le h1 h2
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    ((Λ 0 + 1) * (A + B) / c)).exists
  have h1 := hsum n
  have h2 := hharm n
  have h3 := hΛ0 n
  have h5 : Λ 0 + 1 ≤ c * ∑ i ∈ Finset.range n, 1 / (A + B * i) := by
    have h6 : (Λ 0 + 1) * (A + B) / c * (c / (A + B)) = Λ 0 + 1 := by field_simp
    have h7 : c / (A + B) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) ≤
        c * ∑ i ∈ Finset.range n, 1 / (A + B * i) := by
      have := mul_le_mul_of_nonneg_left h2 hc.le
      calc c / (A + B) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) =
            c * (1 / (A + B) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) := by ring
        _ ≤ _ := this
    calc Λ 0 + 1 = (Λ 0 + 1) * (A + B) / c * (c / (A + B)) := h6.symm
      _ ≤ (∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) * (c / (A + B)) := by
          gcongr
      _ = c / (A + B) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) := by ring
      _ ≤ _ := h7
  linarith

set_option maxHeartbeats 1000000 in
/-- **Fatou's theorem at a parabolic fixed point of any multiplicity.** If `p ≠ X`, `p q = q`,
`p'(q) = 1` and the basin of `q` is bounded, then the interior of the basin contains a critical
point of `p`. -/
theorem exists_critical_point_in_parabolic_basin (p : ℂ[X]) {q : ℂ} (hq : p.eval q = q)
    (hd : p.derivative.eval q = 1) (hpX : p ≠ X) {M : ℝ}
    (hB : ∀ w ∈ basinOf p.eval q, ‖w‖ ≤ M) :
    ∃ w ∈ interior (basinOf p.eval q), p.derivative.eval w = 0 := by
  obtain ⟨k, R, hk, hRq, hfac⟩ := exists_parabolic_factor hq hd hpX
  set a : ℂ := R.eval q with ha_def
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr hRq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set e : ℂ → ℂ := fun w => (w - q) ^ k * R.eval w with he_def
  set G : ℂ → ℂ := fun w =>
    R.eval w * (∑ i ∈ Finset.range k, (1 + e w) ^ i) / (a * (1 + e w) ^ k) with hG_def
  set U : ℂ → ℂ := fun w => -1 / (a * (w - q) ^ k) with hU_def
  -- the Leau–Fatou identity
  have hpe : ∀ w, p.eval w - q = (w - q) * (1 + e w) := by
    intro w
    rw [hfac]
    simp only [he_def]
    ring
  have hUG : ∀ w, w ≠ q → 1 + e w ≠ 0 → U (p.eval w) = U w + G w := by
    intro w hw h1
    have hwq : w - q ≠ 0 := sub_ne_zero.mpr hw
    have hS := geom_sum_mul (1 + e w) k
    have hS' : (∑ i ∈ Finset.range k, (1 + e w) ^ i) * ((w - q) ^ k * R.eval w) =
        (1 + e w) ^ k - 1 := by
      rw [← hS]
      simp only [he_def]
      ring
    show -1 / (a * (p.eval w - q) ^ k) = -1 / (a * (w - q) ^ k) +
      R.eval w * (∑ i ∈ Finset.range k, (1 + e w) ^ i) / (a * (1 + e w) ^ k)
    rw [hpe w, mul_pow]
    exact leau_alg hRq (pow_ne_zero _ hwq) (pow_ne_zero _ h1) hS'
  have hnormU : ∀ w, w ≠ q → ‖U w‖ = 1 / (‖a‖ * ‖w - q‖ ^ k) := by
    intro w hw
    simp [hU_def, norm_div, norm_neg, norm_mul, norm_pow]
  -- continuity and differentiability of `e` and `G`
  have hed : Differentiable ℂ e := fun w =>
    ((differentiableAt_id.sub_const q).pow k).mul (R.differentiable w)
  have hnumd : Differentiable ℂ (fun w => R.eval w * (∑ i ∈ Finset.range k, (1 + e w) ^ i)) :=
    fun w => (R.differentiable w).mul (DifferentiableAt.fun_sum fun i _ =>
      ((differentiableAt_const 1).add (hed w)).pow i)
  have hGd : ∀ w, 1 + e w ≠ 0 → DifferentiableAt ℂ G w := by
    intro w hw
    exact (hnumd w).div ((differentiableAt_const a).mul
      (((differentiableAt_const 1).add (hed w)).pow k)) (mul_ne_zero hRq (pow_ne_zero _ hw))
  have heq0 : e q = 0 := by simp [he_def, zero_pow (by omega : k ≠ 0)]
  have hGq : G q = k := by
    simp only [hG_def, heq0, add_zero, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [← ha_def]
    field_simp
  have hGc : ContinuousAt G q := (hGd q (by rw [heq0, add_zero]; exact one_ne_zero)).continuousAt
  -- the radius `δ'`
  have hev : ∀ᶠ w in 𝓝 q, ‖e w‖ < 1 / (8 * k) ∧ ‖G w - k‖ < 1 / 4 := by
    have h1 : ∀ᶠ w in 𝓝 q, e w ∈ ball (0 : ℂ) (1 / (8 * k)) := by
      have := (hed q).continuousAt.tendsto
      rw [heq0] at this
      exact this.eventually_mem (ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ w in 𝓝 q, G w ∈ ball (k : ℂ) (1 / 4) := by
      have := hGc.tendsto
      rw [hGq] at this
      exact this.eventually_mem (ball_mem_nhds _ (by norm_num))
    filter_upwards [h1, h2] with w h1 h2
    exact ⟨by simpa using h1, by simpa [dist_eq_norm] using h2⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ' : ℝ := ε / 2 with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hnear : ∀ w, ‖w - q‖ < 2 * δ' → ‖e w‖ < 1 / (8 * k) ∧ ‖G w - k‖ < 1 / 4 := by
    intro w hw
    apply hεball
    rw [dist_eq_norm]
    linarith
  have he1 : ∀ w, ‖w - q‖ < 2 * δ' → 1 + e w ≠ 0 := by
    intro w hw h0
    have h1 := (hnear w hw).1
    have : e w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at h1
    have : (1 : ℝ) / (8 * k) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  -- a bound for `G'`
  have hGder : ∀ y, ‖y - q‖ < δ' → ‖deriv G y‖ ≤ (k + 1 / 4) / δ' := by
    intro y hy
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ'pos ?_ ?_
    · apply DifferentiableOn.diffContOnCl
      intro w hw
      apply (hGd w (he1 w ?_)).differentiableWithinAt
      rw [closure_ball y hδ'pos.ne', mem_closedBall, dist_eq_norm] at hw
      calc ‖w - q‖ = ‖(w - y) + (y - q)‖ := by ring_nf
        _ ≤ ‖w - y‖ + ‖y - q‖ := norm_add_le _ _
        _ < 2 * δ' := by linarith
    · intro w hw
      rw [mem_sphere, dist_eq_norm] at hw
      have hw' : ‖w - q‖ < 2 * δ' := by
        calc ‖w - q‖ = ‖(w - y) + (y - q)‖ := by ring_nf
          _ ≤ ‖w - y‖ + ‖y - q‖ := norm_add_le _ _
          _ < 2 * δ' := by linarith
      have h1 := (hnear w hw').2
      calc ‖G w‖ = ‖(G w - k) + k‖ := by ring_nf
        _ ≤ ‖G w - k‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ ≤ k + 1 / 4 := by rw [Complex.norm_natCast]; linarith
  -- the petal
  set δ : ℝ := δ' / 10 with hδ
  have hδpos : 0 < δ := by positivity
  set M₀ : ℝ := 1 / (‖a‖ * δ ^ k) with hM₀
  have hM₀pos : 0 < M₀ := by positivity
  set V : Set ℂ := {w | w ≠ q ∧ M₀ < (U w).re} with hV
  have hVclose : ∀ w ∈ V, ‖w - q‖ < δ := by
    intro w hw
    have h1 : M₀ < ‖U w‖ := lt_of_lt_of_le hw.2 (Complex.re_le_norm _)
    rw [hnormU w hw.1, hM₀, one_div_lt_one_div (by positivity)
      (mul_pos hapos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.1)) k))] at h1
    have h2 : ‖w - q‖ ^ k < δ ^ k := lt_of_mul_lt_mul_left h1 hapos.le
    exact lt_of_pow_lt_pow_left₀ k hδpos.le h2
  have hVnear : ∀ w ∈ V, ‖w - q‖ < 2 * δ' := fun w hw => by
    have := hVclose w hw
    rw [hδ] at this
    linarith
  -- one step in the petal
  have hVstep : ∀ w ∈ V, p.eval w ∈ V ∧ U (p.eval w) = U w + G w ∧ ‖G w - k‖ < 1 / 4 := by
    intro w hw
    have h1 := he1 w (hVnear w hw)
    have h2 := (hnear w (hVnear w hw)).2
    have hU := hUG w hw.1 h1
    have hre : (k : ℝ) - 1 / 4 ≤ (G w).re := by
      have h3 := Complex.abs_re_le_norm (G w - k)
      simp only [Complex.sub_re, Complex.natCast_re] at h3
      linarith [(abs_le.mp (h3.trans h2.le)).1]
    refine ⟨⟨?_, ?_⟩, hU, h2⟩
    · intro h0
      have := hpe w
      rw [h0, sub_self] at this
      exact (mul_ne_zero (sub_ne_zero.mpr hw.1) h1) this.symm
    · rw [hU, Complex.add_re]
      linarith [hw.2]
  have hVorbit : ∀ w ∈ V, ∀ n : ℕ, p.eval^[n] w ∈ V ∧
      (U w).re + (3 / 4) * n ≤ (U (p.eval^[n] w)).re := by
    intro w hw n
    induction n with
    | zero => simp [hw]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := hVstep _ ih.1
      refine ⟨h1, ?_⟩
      have hre : (k : ℝ) - 1 / 4 ≤ (G (p.eval^[n] w)).re := by
        have h4 := Complex.abs_re_le_norm (G (p.eval^[n] w) - k)
        simp only [Complex.sub_re, Complex.natCast_re] at h4
        linarith [(abs_le.mp (h4.trans h3.le)).1]
      rw [h2, Complex.add_re]
      push_cast
      linarith [ih.2]
  have hVo : IsOpen V := by
    have hUc : ContinuousOn U {w | w ≠ q} := by
      intro w hw
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      exact mul_ne_zero hRq (pow_ne_zero _ (sub_ne_zero.mpr hw))
    have : V = {w | w ≠ q} ∩ U ⁻¹' {z | M₀ < z.re} := rfl
    rw [this]
    exact hUc.isOpen_inter_preimage isOpen_ne (isOpen_lt continuous_const Complex.continuous_re)
  have hVB : V ⊆ basinOf p.eval q := by
    intro w hw
    show Tendsto (fun n => p.eval^[n] w) atTop (𝓝 q)
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro η hη
    have hu : Tendsto (fun n : ℕ => (U w).re + (3 / 4) * (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by norm_num)
        tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := (hu.eventually_gt_atTop (1 / (‖a‖ * η ^ k))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hVorbit w hw n
    have h3 : 1 / (‖a‖ * η ^ k) < ‖U (p.eval^[n] w)‖ :=
      lt_of_lt_of_le (hN n hn) (h2.trans (Complex.re_le_norm _))
    rw [hnormU _ h1.1, one_div_lt_one_div (by positivity)
      (mul_pos hapos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1.1)) k))] at h3
    have h4 : ‖p.eval^[n] w - q‖ ^ k < η ^ k := lt_of_mul_lt_mul_left h3 hapos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ k hη.le h4
  have hVI : V ⊆ interior (basinOf p.eval q) := interior_maximal hVB hVo
  -- discs in the petal
  have hdisc : ∀ y ∈ V, |(U y).im| ≤ (U y).re → 2 * M₀ < (U y).re →
      ball y (‖y - q‖ / (8 * k)) ⊆ V := by
    intro y hy him hre w hw
    have hyq : y - q ≠ 0 := sub_ne_zero.mpr hy.1
    set t : ℂ := (w - y) / (y - q) with ht
    have htn : ‖t‖ < 1 / (8 * k) := by
      rw [ht, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hyq)]
      rw [mem_ball, dist_eq_norm] at hw
      calc ‖w - y‖ < ‖y - q‖ / (8 * k) := hw
        _ = 1 / (8 * k) * ‖y - q‖ := by ring
    have hwq : w - q = (y - q) * (1 + t) := by
      rw [ht]
      field_simp
      ring
    have hpow : ‖(1 + t) ^ k - 1‖ ≤ 1 / 7 := by
      have h1 := norm_one_add_pow_sub_one_le t k
      have h2 := one_add_pow_le_of_mul_le (norm_nonneg t) (k := k)
        (by rw [mul_comm]; calc ‖t‖ * k ≤ 1 / (8 * k) * k := by gcongr
            _ = 1 / 8 := by field_simp)
      linarith
    have hpow' : 6 / 7 ≤ ‖(1 + t) ^ k‖ := by
      have := norm_sub_norm_le ((1 + t) ^ k) (-1 + (1 + t) ^ k - (1 + t) ^ k + 1)
      have h3 : ‖(1 : ℂ)‖ - ‖(1 + t) ^ k - 1‖ ≤ ‖(1 + t) ^ k‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - (1 + t) ^ k)
        have e1 : (1 : ℂ) - (1 - (1 + t) ^ k) = (1 + t) ^ k := by ring
        have e2 : ‖(1 : ℂ) - (1 + t) ^ k‖ = ‖(1 + t) ^ k - 1‖ := norm_sub_rev _ _
        rw [e1, e2] at this
        linarith
      rw [norm_one] at h3
      linarith
    have h1t : (1 + t) ^ k ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hpow'
      linarith
    have hUw : U w = U y / (1 + t) ^ k := by
      simp only [hU_def]
      rw [hwq, mul_pow]
      field_simp
    have hdiff : ‖U w - U y‖ ≤ ‖U y‖ / 6 := by
      rw [hUw]
      have e3 : U y / (1 + t) ^ k - U y = U y * (1 - (1 + t) ^ k) / (1 + t) ^ k := by
        field_simp
      rw [e3, norm_div, norm_mul, norm_sub_rev (1 : ℂ)]
      rw [div_le_iff₀ (by linarith)]
      calc ‖U y‖ * ‖(1 + t) ^ k - 1‖ ≤ ‖U y‖ * (1 / 7) := by gcongr
        _ ≤ ‖U y‖ / 6 * ‖(1 + t) ^ k‖ := by nlinarith [norm_nonneg (U y)]
    have hUy : ‖U y‖ ≤ 2 * (U y).re := by
      have := Complex.norm_le_abs_re_add_abs_im (U y)
      rw [abs_of_pos (by linarith : 0 < (U y).re)] at this
      linarith
    refine ⟨?_, ?_⟩
    · intro h0
      rw [h0, sub_self] at hwq
      have h1t' : (1 : ℂ) + t ≠ 0 := by
        intro h
        rw [h, zero_pow (by omega : k ≠ 0)] at h1t
        exact h1t rfl
      exact (mul_ne_zero hyq h1t') hwq.symm
    · have h4 := Complex.abs_re_le_norm (U w - U y)
      rw [Complex.sub_re] at h4
      have h5 := (abs_le.mp (h4.trans hdiff)).1
      linarith
  -- the starting point
  set M₁ : ℝ := 2 * M₀ + 1 with hM₁
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / (a * (M₁ : ℂ))) (by omega : 0 < k)
  have hM₁c : (M₁ : ℂ) ≠ 0 := by
    have : (0 : ℝ) < M₁ := by positivity
    exact_mod_cast this.ne'
  have hz₀0 : z₀ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : k ≠ 0)] at hz₀
    have h1 : -1 / (a * (M₁ : ℂ)) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hRq hM₁c)
    exact h1 hz₀.symm
  set x : ℂ := q + z₀ with hx
  have hxq : x - q = z₀ := by rw [hx]; ring
  have hUx : U x = M₁ := by
    simp only [hU_def]
    rw [hxq, hz₀]
    field_simp
  have hxV : x ∈ V := by
    refine ⟨fun h => hz₀0 (by rw [← hxq, h, sub_self]), ?_⟩
    rw [hUx, Complex.ofReal_re, hM₁]
    linarith
  -- the component of the basin through `x`
  set IB := interior (basinOf p.eval q) with hIB
  set Ust := connectedComponentIn IB x with hUst
  have hxI : x ∈ IB := hVI hxV
  have hxU : x ∈ Ust := mem_connectedComponentIn hxI
  have hdiscU : ∀ y ∈ Ust, y ∈ V → |(U y).im| ≤ (U y).re → 2 * M₀ < (U y).re →
      ball y (‖y - q‖ / (8 * k)) ⊆ Ust := by
    intro y hyU hyV him hre
    have hb := hdisc y hyV him hre
    have hyq : 0 < ‖y - q‖ / (8 * k) := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hyV.1)
      positivity
    have h1 := (convex_ball y _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hyq) (hb.trans hVI)
    rw [← connectedComponentIn_eq hyU] at h1
    exact h1
  have hpx : p.eval x ∈ Ust := by
    have hb := hdiscU x hxU hxV
      (by rw [hUx, Complex.ofReal_im, Complex.ofReal_re, abs_zero]; positivity)
      (by rw [hUx, Complex.ofReal_re, hM₁]; linarith)
    apply hb
    rw [mem_ball, dist_eq_norm]
    have h1 : p.eval x - x = (x - q) * e x := by
      have := hpe x
      linear_combination this
    rw [h1, norm_mul]
    have h2 := (hnear x (hVnear x hxV)).1
    have h3 : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxV.1)
    calc ‖x - q‖ * ‖e x‖ < ‖x - q‖ * (1 / (8 * k)) := by gcongr
      _ = ‖x - q‖ / (8 * k) := by ring
  have hopen : IsOpenMap p.eval :=
    isOpenMap_eval_of_derivative_ne_zero p (x := q) (by rw [hd]; exact one_ne_zero)
  have hmaps : MapsTo p.eval Ust Ust := mapsTo_basinComponent p.continuous hopen hxI hpx
  -- suppose there is no critical point
  by_contra hcon
  push Not at hcon
  have hcrit : ∀ w ∈ Ust, p.derivative.eval w ≠ 0 := fun w hw =>
    hcon w (connectedComponentIn_subset _ _ hw)
  have hUo : IsOpen Ust := isOpen_interior.connectedComponentIn
  have hMpos : 0 < M + 1 := by
    have hqB : q ∈ basinOf p.eval q := by
      show Tendsto _ _ _
      have : (fun n : ℕ => p.eval^[n] q) = fun _ => q :=
        funext fun n => Function.iterate_fixed hq n
      rw [this]
      exact tendsto_const_nhds
    have := hB q hqB
    linarith [norm_nonneg q]
  have hUM : ∀ w ∈ Ust, ‖w‖ ≤ M + 1 := fun w hw =>
    (hB w (interior_subset (connectedComponentIn_subset _ _ hw))).trans (by linarith)
  have hUb : Bornology.IsBounded Ust :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M + 1)).subset
      (fun w hw => mem_closedBall_zero_iff.mpr (hUM w hw))
  have hcl : ∀ w ∈ closure Ust, p.eval w ∈ Ust → w ∈ Ust := fun w hw hpw =>
    mem_basinComponent_of_closure p.continuous hw hpw
  have hnc : ∀ y : ℂ, p ≠ C y := by
    intro y hy
    rw [hy, derivative_C, eval_zero] at hd
    exact zero_ne_one hd
  have hfin : ∀ y : ℂ, (p.eval ⁻¹' {y}).Finite := fun y => by
    rw [preimage_eval_singleton (hnc y)]
    exact rootSet_finite _ _
  have hcov := isCoveringMap_restrict_eval p hUo hUb hmaps hcl hfin hcrit
  -- the orbit of `x`
  set y : ℕ → ℂ := fun n => p.eval^[n] x with hy
  set ρ : ℕ → ℝ := fun n => (U (y n)).re with hρ
  have horb : ∀ n : ℕ, y n ∈ V ∧ y n ∈ Ust ∧ M₁ + (3 / 4) * n ≤ ρ n ∧
      ρ n ≤ M₁ + (k + 1 / 4) * n ∧ |(U (y n)).im| ≤ n / 4 := by
    intro n
    induction n with
    | zero =>
      simp only [hy, hρ, Function.iterate_zero, id, hUx, Complex.ofReal_re, Complex.ofReal_im,
        CharP.cast_eq_zero, mul_zero, add_zero, abs_zero, zero_div, le_refl, and_true]
      exact ⟨hxV, hxU⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hs : y (n + 1) = p.eval (y n) := Function.iterate_succ_apply' _ _ _
      obtain ⟨h6, h7, h8⟩ := hVstep _ h1
      have hre := Complex.abs_re_le_norm (G (y n) - k)
      have him := Complex.abs_im_le_norm (G (y n) - k)
      simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im,
        sub_zero] at hre him
      have hre' := abs_le.mp (hre.trans h8.le)
      have him' := abs_le.mp (him.trans h8.le)
      refine ⟨by rw [hs]; exact h6, by rw [hs]; exact hmaps h2, ?_, ?_, ?_⟩
      · show M₁ + 3 / 4 * ((n + 1 : ℕ) : ℝ) ≤ (U (y (n + 1))).re
        rw [hs, h7, Complex.add_re]
        push_cast
        linarith [hre'.1]
      · show (U (y (n + 1))).re ≤ M₁ + (k + 1 / 4) * ((n + 1 : ℕ) : ℝ)
        rw [hs, h7, Complex.add_re]
        push_cast
        linarith [hre'.2]
      · rw [hs, h7, Complex.add_im]
        push_cast
        have := abs_add_le (U (y n)).im (G (y n)).im
        have h9 : |(G (y n)).im| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [him'.1], by linarith [him'.2]⟩
        linarith
  have hρpos : ∀ n, M₁ ≤ ρ n := fun n => by
    have := (horb n).2.2.1
    have : (0 : ℝ) ≤ 3 / 4 * n := by positivity
    linarith
  have hsector : ∀ n, |(U (y n)).im| ≤ (U (y n)).re := fun n => by
    have h1 := (horb n).2.2.2.2
    have h2 := (horb n).2.2.1
    have : (n : ℝ) / 4 ≤ M₁ + 3 / 4 * n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (0 : ℝ) < M₁ := by positivity
      linarith
    show |(U (y n)).im| ≤ ρ n
    linarith
  -- the derivative of `U`
  set Ud : ℂ → ℂ := fun w => -(k : ℂ) * U w / (w - q) with hUd_def
  have hUd : ∀ w, w ≠ q → HasDerivAt U (Ud w) w := fun w hw => hasDerivAt_leau hk hRq hw
  have hnormUd : ∀ w, w ≠ q → ‖Ud w‖ = k * ‖U w‖ / ‖w - q‖ := by
    intro w hw
    simp only [hUd_def, norm_div, norm_mul, norm_neg, Complex.norm_natCast]
  -- the chain rule along the orbit
  set Dp : ℕ → ℂ := fun n => deriv (p.eval^[n]) x with hDp
  have hDp_succ : ∀ n, Dp (n + 1) = p.derivative.eval (y n) * Dp n := by
    intro n
    simp only [hDp, hy]
    rw [Function.iterate_succ', deriv_comp x (p.differentiable _)
      ((p.differentiable.iterate n) x), Polynomial.deriv]
  have hchain : ∀ n, Ud (y (n + 1)) * p.derivative.eval (y n) = Ud (y n) + deriv G (y n) := by
    intro n
    have h1 := horb n
    have hyq : y n ≠ q := h1.1.1
    have hpy : p.eval (y n) ≠ q := (hVstep _ h1.1).1.1
    have hs : y (n + 1) = p.eval (y n) := Function.iterate_succ_apply' _ _ _
    have he1' : 1 + e (y n) ≠ 0 := he1 _ (hVnear _ h1.1)
    have hGdy : DifferentiableAt ℂ G (y n) := hGd _ he1'
    have hp' : HasDerivAt (fun w => p.eval w) (p.derivative.eval (y n)) (y n) :=
      p.hasDerivAt (y n)
    have hU' : HasDerivAt U (Ud (p.eval (y n))) (p.eval (y n)) := hUd _ hpy
    have hL : HasDerivAt (fun w => U (p.eval w)) (Ud (p.eval (y n)) * p.derivative.eval (y n))
        (y n) := HasDerivAt.comp (h := fun w => p.eval w) (y n) hU' hp'
    have hR : HasDerivAt (fun w => U w + G w) (Ud (y n) + deriv G (y n)) (y n) :=
      (hUd _ hyq).add hGdy.hasDerivAt
    have hev : (fun w => U (p.eval w)) =ᶠ[𝓝 (y n)] fun w => U w + G w := by
      have o1 : ∀ᶠ w in 𝓝 (y n), w ≠ q := isOpen_ne.mem_nhds hyq
      have o2 : ∀ᶠ w in 𝓝 (y n), ‖w - q‖ < 2 * δ' :=
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
          (hVnear _ h1.1)
      filter_upwards [o1, o2] with w hw1 hw2
      exact hUG w hw1 (he1 w hw2)
    rw [hs]
    exact hL.unique (hR.congr_of_eventuallyEq hev)
  set D : ℕ → ℂ := fun n => Ud (y n) * Dp n with hD
  have hDrec : ∀ n, D (n + 1) = D n + deriv G (y n) * Dp n := by
    intro n
    simp only [hD]
    rw [hDp_succ n, ← mul_assoc, hchain n]
    ring
  -- the upper recursion
  have hupper : ∀ n, ‖D (n + 1)‖ ≤ ‖D n‖ * (1 + 1 / (8 * ρ n)) := by
    intro n
    have h1 := horb n
    have hyq : y n ≠ q := h1.1.1
    have hyq' : 0 < ‖y n - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyq)
    have hρn : 0 < ρ n := lt_of_lt_of_le (by positivity) (hρpos n)
    have hUn : ρ n ≤ ‖U (y n)‖ := Complex.re_le_norm _
    have hUdn : ‖Ud (y n)‖ = k * ‖U (y n)‖ / ‖y n - q‖ := hnormUd _ hyq
    have hUdpos : 0 < ‖Ud (y n)‖ := by
      rw [hUdn]
      have : 0 < ‖U (y n)‖ := lt_of_lt_of_le hρn hUn
      positivity
    have hDp_eq : ‖Dp n‖ = ‖D n‖ / ‖Ud (y n)‖ := by
      simp only [hD, norm_mul]
      field_simp
    have hGb := hGder (y n) (by have := hVclose _ h1.1; rw [hδ] at this; linarith)
    have hclose : ‖y n - q‖ < δ := hVclose _ h1.1
    rw [hDrec n]
    have hfrac : (k + 1 / 4) / (10 * k * ρ n) ≤ 1 / (8 * ρ n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖D n + deriv G (y n) * Dp n‖ ≤ ‖D n‖ + ‖deriv G (y n)‖ * ‖Dp n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul (deriv G (y n))]
      _ ≤ ‖D n‖ + (k + 1 / 4) / δ' * (‖D n‖ * ‖y n - q‖ / (k * ‖U (y n)‖)) := by
          gcongr
          rw [hDp_eq, hUdn]
          apply le_of_eq
          field_simp
      _ ≤ ‖D n‖ + (k + 1 / 4) / δ' * (‖D n‖ * δ / (k * ρ n)) := by
          gcongr
      _ = ‖D n‖ * (1 + (k + 1 / 4) / (10 * k * ρ n)) := by
          rw [hδ]
          field_simp
      _ ≤ ‖D n‖ * (1 + 1 / (8 * ρ n)) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  -- the lower bound from the Cauchy estimate
  have hlower : ∀ n, ρ n / (16 * (M + 1)) ≤ ‖D n‖ := by
    intro n
    have h1 := horb n
    have hyq : y n ≠ q := h1.1.1
    have hyq' : 0 < ‖y n - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyq)
    have hr : 0 < ‖y n - q‖ / (8 * k) := by positivity
    have hball := hdiscU (y n) h1.2.1 h1.1 (hsector n)
      (by have := hρpos n; show 2 * M₀ < ρ n; linarith)
    have hc := norm_deriv_iterate_ge p hmaps hcov hcrit hMpos hUM hr hball n hxU rfl
    have hUdn : ‖Ud (y n)‖ = k * ‖U (y n)‖ / ‖y n - q‖ := hnormUd _ hyq
    have hUn : ρ n ≤ ‖U (y n)‖ := Complex.re_le_norm _
    simp only [hD, norm_mul]
    rw [hUdn]
    calc ρ n / (16 * (M + 1)) ≤ ‖U (y n)‖ / (16 * (M + 1)) := by gcongr
      _ = k * ‖U (y n)‖ / ‖y n - q‖ * (‖y n - q‖ / (8 * k) / (2 * (M + 1))) := by
          field_simp
          ring
      _ ≤ k * ‖U (y n)‖ / ‖y n - q‖ * ‖Dp n‖ := by gcongr
  -- the contradiction
  set L : ℝ := 1 / (16 * (M + 1)) with hL
  have hLpos : 0 < L := by positivity
  set Λ : ℕ → ℝ := fun n => ‖D n‖ / ρ n with hΛ
  have hΛL : ∀ n, L ≤ Λ n := by
    intro n
    have hρn : 0 < ρ n := lt_of_lt_of_le (by positivity) (hρpos n)
    simp only [hΛ, hL]
    rw [le_div_iff₀ hρn]
    have := hlower n
    calc 1 / (16 * (M + 1)) * ρ n = ρ n / (16 * (M + 1)) := by ring
      _ ≤ ‖D n‖ := this
  set A : ℝ := M₁ + 3 / 4 with hA
  set Bk : ℝ := k + 1 / 4 with hBk
  have hApos : 0 < A := by positivity
  have hBpos : 0 < Bk := by positivity
  have hdec : ∀ n, Λ (n + 1) ≤ Λ n - (5 / 8) * L / (A + Bk * n) := by
    intro n
    have hρn : 0 < ρ n := lt_of_lt_of_le (by positivity) (hρpos n)
    have hρs : ρ n + 3 / 4 ≤ ρ (n + 1) := by
      have h1 := horb n
      have hs : y (n + 1) = p.eval (y n) := Function.iterate_succ_apply' _ _ _
      obtain ⟨-, h7, h8⟩ := hVstep _ h1.1
      have hre := Complex.abs_re_le_norm (G (y n) - k)
      simp only [Complex.sub_re, Complex.natCast_re] at hre
      have hre' := abs_le.mp (hre.trans h8.le)
      show (U (y n)).re + 3 / 4 ≤ (U (y (n + 1))).re
      rw [hs, h7, Complex.add_re]
      linarith [hre'.1]
    have hρu : ρ n ≤ M₁ + Bk * n := (horb n).2.2.2.1
    have hup := hupper n
    have hΛn := hΛL n
    simp only [hΛ] at hΛn ⊢
    have h1 : ‖D (n + 1)‖ / ρ (n + 1) ≤ ‖D n‖ * (1 + 1 / (8 * ρ n)) / (ρ n + 3 / 4) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h2 : 0 ≤ ‖D n‖ * (1 + 1 / (8 * ρ n)) := by positivity
      nlinarith [norm_nonneg (D (n + 1))]
    have h3 : ‖D n‖ * (1 + 1 / (8 * ρ n)) / (ρ n + 3 / 4) =
        ‖D n‖ / ρ n - (5 / 8) * (‖D n‖ / ρ n) / (ρ n + 3 / 4) := by
      field_simp
      ring
    have h4 : (5 / 8) * L / (A + Bk * n) ≤ (5 / 8) * (‖D n‖ / ρ n) / (ρ n + 3 / 4) := by
      have h5 : ρ n + 3 / 4 ≤ A + Bk * n := by rw [hA]; linarith
      calc (5 / 8) * L / (A + Bk * n) ≤ (5 / 8) * L / (ρ n + 3 / 4) := by
            gcongr
        _ ≤ (5 / 8) * (‖D n‖ / ρ n) / (ρ n + 3 / 4) := by gcongr
    linarith
  exact not_harmonic_decrease (c := (5 / 8) * L) (by positivity) hApos hBpos
    (fun n => hLpos.le.trans (hΛL n)) hdec

end Submission.Obl.attachment_periodic_access_height
