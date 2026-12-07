import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BasinCrossing
import Submission.Obl.parabolic_basin_jordan_boundary.FilledJulia
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The glue of the split of o071

A transversal pre-parabolic point of the repelling equator gives one equator point whose
`f^{2n}`-image lies in the characteristic component `U₁`. Unique analytic access at the
parabolic point turns the same iterate into a self-overlap of the equator. Composing the overlap
five times turns the iterate `2n` into `10n`, the phase required by o071.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties normalized_fatou_coordinates_five

/-- Even iterates are holomorphic polynomials. -/
lemma differentiable_iterate_two_mul (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Tantibar c)^[2 * n]) := by
  have h : ((Tantibar c)^[2 * n]) =
      fun w => (parabolic_basin_jordan_boundary.evenPolynomial c n).eval w :=
    funext fun w => (parabolic_basin_jordan_boundary.eval_evenPolynomial c n w).symm
  rw [h]
  exact (parabolic_basin_jordan_boundary.evenPolynomial c n).differentiable

/-- An even iterate landing on the parabolic point is regular there: otherwise the critical
orbit would land on the periodic point `z`. -/
lemma deriv_iterate_two_mul_ne_zero {c z w : ℂ} {n : ℕ}
    (hi : Function.Injective (fun k : ℕ => (Tantibar c)^[k] 0))
    (hz : (Tantibar c)^[5] z = z) (hw : (Tantibar c)^[2 * n] w = z) :
    deriv ((Tantibar c)^[2 * n]) w ≠ 0 := by
  intro h0
  obtain ⟨j, hj, hj0⟩ := parabolic_basin_jordan_boundary.critical_even_iterate_hits_zero h0
  have hland : (Tantibar c)^[2 * n - j] 0 = z := by
    rw [← hj0, ← iterate_add_apply, Nat.sub_add_cancel hj.le]
    exact hw
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n - j = m + 1 := ⟨2 * n - j - 1, by omega⟩
  have h0c : Tantibar c 0 = c := by simp [Tantibar]
  rw [hm, iterate_succ_apply, h0c] at hland
  exact iterate_c_ne hi hz m hland

/-- `regular_real_curve_hits_petal`, with the real parameter as close to the crossing as we
like. -/
lemma regular_real_curve_hits_petal_near {E : ℂ → ℂ} {a z s d : ℂ} {t : ℝ} (R : ℝ)
    (ha : a ≠ 0) (hE : HasDerivAt E d (t : ℂ)) (ht : E t = z) (hd : d ≠ 0)
    (hR : rho (-s) ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, |x - t| < δ ∧ E x ≠ z ∧ kap a z (E x) - s ∈ petal R := by
  have hv : (-1 / (a * d) : ℂ) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero ha hd)
  have hdir : ∃ ε : ℝ, |ε| = 1 ∧ 0 < rho (-1 / (a * (d * (ε : ℂ)))) := by
    rcases positive_rho_direction hv with h | h
    · exact ⟨1, abs_one, by simpa using h⟩
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [ofReal_neg, ofReal_one, mul_neg, mul_one, neg_div, div_neg, neg_neg] using h
  obtain ⟨ε, hε1, hεdir⟩ := hdir
  have hε : ε ≠ 0 := by
    intro h
    rw [h, abs_zero] at hε1
    exact zero_ne_one hε1
  let L : ℂ → ℂ := fun w => E ((t : ℂ) + (ε : ℂ) * w)
  have hL : HasDerivAt L (d * (ε : ℂ)) 0 := by
    have harg : HasDerivAt (fun w : ℂ => (t : ℂ) + (ε : ℂ) * w) (ε : ℂ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add (t : ℂ))
    have hE' : HasDerivAt E d ((t : ℂ) + (ε : ℂ) * 0) := by simpa using hE
    exact HasDerivAt.comp (h := fun w : ℂ => (t : ℂ) + (ε : ℂ) * w) 0 hE' harg
  have hL0 : L 0 = z := by simpa [L] using ht
  have hdε : d * (ε : ℂ) ≠ 0 := mul_ne_zero hd (by exact_mod_cast hε)
  have hpole := reciprocal_curve_limit (s := s) ha hL hL0 hdε
  have hrho : Tendsto (fun r : ℝ => r * rho (kap a z (L r) - s)) (𝓝[>] (0 : ℝ))
      (𝓝 (rho (-1 / (a * (d * (ε : ℂ)))))) := by
    apply ((continuous_rho.tendsto _).comp hpole).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact rho_real_mul r (le_of_lt hr) _
  have hzero : Tendsto (fun r : ℝ => r * R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul_const R :
      Tendsto (fun r : ℝ => r * R) (𝓝[>] (0 : ℝ)) (𝓝 (0 * R)))
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      0 < r * rho (kap a z (L r) - s) - r * R := by
    apply (hrho.sub hzero).eventually
    change Ioi 0 ∈ 𝓝 (rho (-1 / (a * (d * (ε : ℂ)))) - 0)
    simpa only [sub_zero] using (isOpen_Ioi.mem_nhds hεdir)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr, hrd⟩, hpos⟩ := ((hrpos.and hrδ).and hpositive).exists
  have hpetal : R < rho (kap a z (L r) - s) := by nlinarith
  refine ⟨t + ε * r, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul, hε1, one_mul, abs_of_pos hr]
    exact hrd
  · intro heq
    have heq' : L r = z := by simpa [L] using heq
    rw [heq', kap_self, zero_sub] at hpetal
    exact (not_lt_of_ge hR) hpetal
  · simpa only [mem_petal, L, ofReal_add, ofReal_mul] using hpetal

/-- The glue of the split. A transversal pre-parabolic point of the equator (child B) and unique
analytic access at `z` (child C) give an equator point whose orbit under the tenth iterate enters
the characteristic component.

The crossing gives `f^{2n}(Ψ x₁) ∈ U₁`. The access gives the self-overlap: every `Ψ(y)`, `y < T`,
is `f^{2n}(Ψ t)` for some `t < -R - 2`. Composing, `f^{2nk + 10J}(Ψ x) ∈ U₁` for some `x` and `J`,
for every `k ≥ 1`; `k = 5` is the required phase. -/
theorem orbit_meets_basin_of_transversal_access {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hK : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hB : ∃ x₀ x₂ : ℝ, x₀ < -R - 2 ∧ x₂ < -R - 2 ∧ x₀ ≠ x₂ ∧ ∃ n : ℕ,
      (Tantibar c)^[2 * n] (Ψ (x₀ : ℂ)) = z ∧ ∀ t : ℝ, t ∈ uIcc x₀ x₂ → t ≠ x₀ →
        (Tantibar c)^[2 * n] (Ψ (t : ℂ)) ∉ closure (connectedComponentIn (interior
          {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c))
    (hC : ∀ (φ : ℂ → ℂ) (a b : ℝ), a ≠ b →
      (∀ t : ℝ, t ∈ uIcc a b → AnalyticAt ℂ φ (t : ℂ)) →
      φ (a : ℂ) = z → deriv φ (a : ℂ) ≠ 0 →
      (∀ t : ℝ, t ∈ uIcc a b → t ≠ a →
        φ (t : ℂ) ∈ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} ∧
        φ (t : ℂ) ∉ closure (connectedComponentIn (interior
          {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c)) →
      ∃ T : ℝ, ∀ y : ℝ, y < T → ∃ t : ℝ, t ∈ uIoo a b ∧ φ (t : ℂ) = Ψ (y : ℂ)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
  obtain ⟨x₀, x₂, hx₀, hx₂, hne, n, hland, hside⟩ := hB
  let φ : ℂ → ℂ := fun ξ => (Tantibar c)^[2 * n] (Ψ ξ)
  have hop : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt continuous_re continuous_const
  have hseg : ∀ t : ℝ, t ∈ uIcc x₀ x₂ → t < -R - 2 := by
    intro t ht'
    have hmax : t ≤ max x₀ x₂ := ht'.2
    exact lt_of_le_of_lt hmax (max_lt hx₀ hx₂)
  have hanalytic : ∀ ξ : ℂ, ξ.re < -R → AnalyticAt ℂ φ ξ := by
    intro ξ hξ
    have hΨa : AnalyticAt ℂ Ψ ξ := hΨ.analyticAt (hop.mem_nhds hξ)
    exact ((differentiable_iterate_two_mul c n).analyticAt (Ψ ξ)).comp hΨa
  have hx₀R : ((x₀ : ℂ)).re < -R := by
    rw [ofReal_re]
    linarith
  have hderiv : deriv φ (x₀ : ℂ) ≠ 0 := by
    have hΨd : DifferentiableAt ℂ Ψ (x₀ : ℂ) := hΨ.differentiableAt (hop.mem_nhds hx₀R)
    have hcomp : deriv φ (x₀ : ℂ) =
        deriv ((Tantibar c)^[2 * n]) (Ψ x₀) * deriv Ψ x₀ :=
      deriv_comp (x₀ : ℂ) ((differentiable_iterate_two_mul c n) _) hΨd
    rw [hcomp]
    exact mul_ne_zero (deriv_iterate_two_mul_ne_zero hi hz hland)
      (deriv_ne_zero_of_inj hop hΨ hiΨ hx₀R)
  -- One equator point near `x₀` is carried by `f^{2n}` into the characteristic component.
  obtain ⟨a, s, R', ha, hR', hsub⟩ := exists_wide_petal_in_characteristic hi hz hper hd1 hd2 ht
  have hφd : HasDerivAt φ (deriv φ (x₀ : ℂ)) (x₀ : ℂ) :=
    (hanalytic _ hx₀R).differentiableAt.hasDerivAt
  obtain ⟨x₁, hx₁near, hx₁z, hx₁petal⟩ :=
    regular_real_curve_hits_petal_near (δ := -R - 2 - x₀) R' ha hφd hland hderiv hR'
      (by linarith)
  have hx₁ : x₁ < -R - 2 := by
    have h := (abs_lt.mp hx₁near).2
    linarith
  have hx₁U : (Tantibar c)^[2 * n] (Ψ (x₁ : ℂ)) ∈ connectedComponentIn (interior
      {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
    have h := hsub ⟨hx₁z, hx₁petal⟩
    rwa [basin_returnMap] at h
  -- Unique analytic access: `f^{2n}` maps a piece of the equator onto a tail of it.
  have hsideC : ∀ t : ℝ, t ∈ uIcc x₀ x₂ → t ≠ x₀ →
      φ (t : ℂ) ∈ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} ∧
      φ (t : ℂ) ∉ closure (connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c) := by
    intro t ht' htne
    refine ⟨?_, hside t ht' htne⟩
    obtain ⟨M, hM⟩ := hK t (by linarith [hseg t ht'])
    refine ⟨M, fun m => ?_⟩
    change ‖(Tantibar c)^[m] ((Tantibar c)^[2 * n] (Ψ (t : ℂ)))‖ ≤ M
    rw [← iterate_add_apply]
    exact hM _
  obtain ⟨T, hT⟩ := hC φ x₀ x₂ hne
    (fun t ht' => hanalytic _ (by rw [ofReal_re]; linarith [hseg t ht'])) hland hderiv hsideC
  -- The phase: compose the self-overlap.
  have hstep : ∀ k : ℕ, ∃ x : ℝ, x < -R - 2 ∧ ∃ J : ℕ,
      (Tantibar c)^[2 * n * (k + 1) + 10 * J] (Ψ (x : ℂ)) ∈ connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
    intro k
    induction k with
    | zero => exact ⟨x₁, hx₁, 0, by simpa using hx₁U⟩
    | succ k ih =>
      obtain ⟨x, hx, J, hJ⟩ := ih
      obtain ⟨j, hj⟩ := exists_nat_gt (x - T)
      obtain ⟨t, htmem, htφ⟩ := hT (x - j) (by linarith)
      have ht2 : t < -R - 2 := by
        have hmax : t < max x₀ x₂ := htmem.2
        exact lt_trans hmax (max_lt hx₀ hx₂)
      have htrans : (returnMap c)^[j] (Ψ (((x - j : ℝ)) : ℂ)) = Ψ (x : ℂ) := by
        have h := iterate_translate (fun _ hξ => repelling_step he hξ) j
          (((x - j : ℝ)) : ℂ) (by rw [ofReal_re]; linarith)
        rw [h]
        congr 1
        push_cast
        ring
      refine ⟨t, ht2, J + j, ?_⟩
      have harith : 2 * n * (k + 1 + 1) + 10 * (J + j) =
          (2 * n * (k + 1) + 10 * J) + (10 * j + 2 * n) := by ring
      have hφt : (Tantibar c)^[2 * n] (Ψ (t : ℂ)) = Ψ (((x - j : ℝ)) : ℂ) := htφ
      rw [harith, iterate_add_apply (Tantibar c) (2 * n * (k + 1) + 10 * J) (10 * j + 2 * n),
        iterate_add_apply (Tantibar c) (10 * j) (2 * n), hφt, ← returnMap_iterate, htrans]
      exact hJ
  obtain ⟨x, hx, J, hJ⟩ := hstep 4
  refine ⟨x, hx, n + J, ?_⟩
  have h10 : 10 * (n + J) = 2 * n * (4 + 1) + 10 * J := by ring
  rw [h10]
  exact hJ

end Submission.Obl.repelling_equator_orbit_meets_basin
