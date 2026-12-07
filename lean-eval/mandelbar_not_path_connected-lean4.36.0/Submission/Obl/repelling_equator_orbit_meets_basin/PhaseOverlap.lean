import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Phase
import Submission.Obl.repelling_equator_orbit_meets_basin.AccessOverlap

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties normalized_fatou_coordinates_five

/-- An iterate that both enters a target and covers a left equator tail can be
composed ten times to obtain the required return phase. -/
lemma tenth_return_of_crossing_and_overlap {c : ℂ} {Ψ : ℂ → ℂ} {R T : ℝ}
    {V : Set ℂ} {m : ℕ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hcross : ∃ x : ℝ, x < -R - 2 ∧ (Tantibar c)^[m] (Ψ (x : ℂ)) ∈ V)
    (hover : ∀ y : ℝ, y < T → ∃ t : ℝ, t < -R - 2 ∧
      (Tantibar c)^[m] (Ψ (t : ℂ)) = Ψ (y : ℂ)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈ V := by
  have hstep : ∀ k : ℕ, ∃ x : ℝ, x < -R - 2 ∧ ∃ J : ℕ,
      (Tantibar c)^[m * (k + 1) + 10 * J] (Ψ (x : ℂ)) ∈ V := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x, hx, hV⟩ := hcross
      exact ⟨x, hx, 0, by simpa using hV⟩
    | succ k ih =>
      obtain ⟨x, hx, J, hJ⟩ := ih
      obtain ⟨j, hj⟩ := exists_nat_gt (x - T)
      obtain ⟨t, ht, htφ⟩ := hover (x - j) (by linarith)
      have htrans : (returnMap c)^[j] (Ψ (((x - j : ℝ)) : ℂ)) = Ψ (x : ℂ) := by
        rw [iterate_translate (fun _ hξ => repelling_step he hξ) j
          (((x - j : ℝ)) : ℂ) (by rw [ofReal_re]; linarith)]
        congr 1
        push_cast
        ring
      refine ⟨t, ht, J + j, ?_⟩
      have harith : m * (k + 1 + 1) + 10 * (J + j) =
          (m * (k + 1) + 10 * J) + (10 * j + m) := by ring
      rw [harith, iterate_add_apply (Tantibar c) (m * (k + 1) + 10 * J) (10 * j + m),
        iterate_add_apply (Tantibar c) (10 * j) m, htφ, ← returnMap_iterate, htrans]
      exact hJ
  obtain ⟨x, hx, J, hJ⟩ := hstep 9
  refine ⟨x, hx, m + J, ?_⟩
  have harith : 10 * (m + J) = m * (9 + 1) + 10 * J := by omega
  rw [harith]
  exact hJ

/-- Arbitrary even preparabolic time is sufficient when the returned analytic
arc has finite accumulating overlap with the equator. -/
lemma orbit_meets_basin_of_even_preparabolic_overlap {c z : ℂ}
    {Ψ : ℂ → ℂ} {R a : ℝ} {n : ℕ}
    (hi : Function.Injective (fun k : ℕ => (Tantibar c)^[k] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ k : ℕ, 0 < k → k < 5 → (Tantibar c)^[k] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun k : ℕ => (Tantibar c)^[5 * k] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z))
    (ha : a < -R - 2) (hland : (Tantibar c)^[2 * n] (Ψ (a : ℂ)) = z)
    (hover : ∀ ε > 0, ∀ X : ℝ, ∃ q < X, ∃ᶠ y : ℝ in 𝓝[≠] q,
      ∃ t : ℝ, |t - a| < ε ∧ (Tantibar c)^[2 * n] (Ψ (t : ℂ)) = Ψ (y : ℂ)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c := by
  let E : ℂ → ℂ := fun ξ => (Tantibar c)^[2 * n] (Ψ ξ)
  have hop : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt continuous_re continuous_const
  have hΨa : ∀ x : ℝ, x < -R → AnalyticAt ℂ Ψ (x : ℂ) :=
    fun x hx => hΨ.analyticAt (hop.mem_nhds hx)
  have haR : (a : ℂ).re < -R := by simpa using (show a < -R by linarith)
  have hEa : AnalyticAt ℂ E (a : ℂ) :=
    ((differentiable_iterate_two_mul c n).analyticAt _).comp (hΨa a haR)
  have hEd : deriv E (a : ℂ) ≠ 0 := by
    rw [show deriv E (a : ℂ) = deriv ((Tantibar c)^[2 * n]) (Ψ (a : ℂ)) *
        deriv Ψ (a : ℂ) from deriv_comp (a : ℂ)
          ((differentiable_iterate_two_mul c n) _) (hΨa a haR).differentiableAt]
    exact mul_ne_zero (deriv_iterate_two_mul_ne_zero hi hz hland)
      (deriv_ne_zero_of_inj hop hΨ hiΨ haR)
  let δ := -R - 2 - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, hT⟩ := analytic_access_contains_tail hΨa hΨt hEa hland hEd hover δ hδ
  have hsmall : ∀ t : ℝ, |t - a| < δ → t < -R - 2 := by
    intro t ht'
    have h := (abs_lt.mp ht').2
    dsimp [δ] at h
    linarith
  apply tenth_return_of_crossing_and_overlap (m := 2 * n) (T := T) he
  · obtain ⟨A, s, Q, hA, hQ, hsub⟩ := exists_wide_petal_in_characteristic hi hz hper hd1 hd2 ht
    obtain ⟨x, hx, hxz, hxpetal⟩ := regular_real_curve_hits_petal_near Q hA
      hEa.differentiableAt.hasDerivAt hland hEd hQ hδ
    refine ⟨x, hsmall x hx, ?_⟩
    have hm := hsub ⟨hxz, hxpetal⟩
    rwa [basin_returnMap] at hm
  · intro y hy
    obtain ⟨t, ht', heq⟩ := hT y hy
    exact ⟨t, hsmall t ht', heq⟩

/-- A compact bypass from a preparabolic access to the original equator,
together with accumulating equator cut points, resolves every even return phase. -/
lemma orbit_meets_basin_of_even_preparabolic_bypass {c z : ℂ}
    {Ψ : ℂ → ℂ} {R a b d : ℝ} {n : ℕ} {D : Set ℂ} {P : ℝ → Prop}
    (hi : Function.Injective (fun k : ℕ => (Tantibar c)^[k] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ k : ℕ, 0 < k → k < 5 → (Tantibar c)^[k] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun k : ℕ => (Tantibar c)^[5 * k] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z))
    (hK : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ k : ℕ, ‖(Tantibar c)^[k] (Ψ (x : ℂ))‖ ≤ M)
    (ha : a < -R - 2) (hb : b < -R - 2)
    (hland : (Tantibar c)^[2 * n] (Ψ (a : ℂ)) = z)
    (hne : ∀ t ∈ uIcc a b, t ≠ a → (Tantibar c)^[2 * n] (Ψ (t : ℂ)) ≠ z)
    (hD : IsPreconnected D) (hDc : IsCompact D)
    (hDK : D ⊆ {w : ℂ | ∃ M : ℝ, ∀ k : ℕ, ‖(Tantibar c)^[k] w‖ ≤ M})
    (hzD : z ∉ D) (hEb : (Tantibar c)^[2 * n] (Ψ (b : ℂ)) ∈ D)
    (hd : d < -R) (hΨd : Ψ (d : ℂ) ∈ D)
    (hcut : ∀ y < -R - 1, P y → ∀ C : Set ℂ,
      C ⊆ {w : ℂ | ∃ M : ℝ, ∀ k : ℕ, ‖(Tantibar c)^[k] w‖ ≤ M} →
      IsPreconnected C → z ∈ C → Ψ ((y + 1 : ℝ) : ℂ) ∈ C → Ψ (y : ℂ) ∈ C)
    (hacc : ∀ X : ℝ, ∃ q < X, ∃ᶠ y : ℝ in 𝓝[≠] q, P y) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c := by
  apply orbit_meets_basin_of_even_preparabolic_overlap hi hz hper hd1 hd2 ht hΨ hiΨ he
    hΨt ha hland
  have hec : ContinuousOn (fun x : ℝ => Ψ (x : ℂ)) (Iio (-R)) :=
    hΨ.continuousOn.comp continuous_ofReal.continuousOn (fun x hx => hx)
  have hei : InjOn (fun x : ℝ => Ψ (x : ℂ)) (Iio (-R)) := by
    intro x hx y hy heq
    exact Complex.ofReal_injective (hiΨ hx hy heq)
  have hseg : uIcc a b ⊆ Iio (-R) := by
    intro t ht'
    have htb : t ≤ max a b := ht'.2
    have hmax : max a b < -R - 2 := max_lt ha hb
    change t < -R
    linarith
  have hγ : ContinuousOn (fun t : ℝ => (Tantibar c)^[2 * n] (Ψ (t : ℂ))) (uIcc a b) :=
    ((differentiable_iterate_two_mul c n).continuous.comp_continuousOn (hec.mono hseg))
  have hγK : ∀ t ∈ uIcc a b,
      (Tantibar c)^[2 * n] (Ψ (t : ℂ)) ∈
        {w : ℂ | ∃ M : ℝ, ∀ k : ℕ, ‖(Tantibar c)^[k] w‖ ≤ M} := by
    intro t ht'
    obtain ⟨M, hM⟩ := hK t (hseg ht')
    refine ⟨M, fun k => ?_⟩
    rw [← iterate_add_apply]
    exact hM _
  have hover := access_overlap_of_bypass hec hei hK hΨt hγ hγK hland hne hD hDc
    hDK hzD hEb hd hΨd hcut hacc
  intro ε hε X
  obtain ⟨q, hq, hfreq⟩ := hover ε hε X
  exact ⟨q, hq, hfreq.mono fun y hy => by
    obtain ⟨t, ht', hnear, heq⟩ := hy
    exact ⟨t, hnear, heq⟩⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
