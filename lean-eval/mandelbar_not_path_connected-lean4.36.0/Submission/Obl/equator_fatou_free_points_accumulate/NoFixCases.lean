import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.CycleDisjoint
import Submission.Obl.equator_fatou_free_points_accumulate.ParabolicPetal

/-!
# No fixed point of `f` on `∂U₁`: the attracting and parabolic cases

Let `q` be a fixed point of `f = Tantibar c` on the frontier of the characteristic component
`U₁ = fcomp c c`. Then `q ∉ interior K` and `q ≠ 0`. The holomorphic map `f ∘ f` is the polynomial
`p = (X² + conj c)² + c`, with `p q = q` and multiplier `p'(q) = 4 q conj q = 4‖q‖²`.
* `4‖q‖² < 1`: `q` is attracting for `p`, a small disc around `q` is `p`-invariant, so it lies in
  `K` and `q ∈ interior K`, a contradiction.
* `4‖q‖² = 1`: `p ≠ X` is parabolic at `q`, so a nonempty open set `V` is attracted to `q`
  (`polynomial_parabolic_attracts_open`); `V ⊆ interior K`, and by `interior_tendsto_cycle` the
  limit `q` of `f^(10n) = p^(5n)` on `V` is a point `f^j z` of the parabolic cycle, which would
  then be fixed by `f`, contradicting the exact period 5.
* `4‖q‖² > 1`: excluded by the hypothesis `hrep` (proved in `NoFixRepelling`).
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A point whose orbit under the second iterate `f ∘ f` is bounded lies in `K`. -/
private lemma nfc_mem_filledJulia {c w : ℂ} {M : ℝ}
    (hM : ∀ n : ℕ,
      ‖(fun u => (Submission.Seed.Mandelbar.secondIterate c).eval u)^[n] w‖ ≤ M) :
    w ∈ filledJulia c := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M ^ 2 + ‖c‖ + M, fun n => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Submission.Seed.Mandelbar.iterate_two_mul]
    have := hM k
    nlinarith [norm_nonneg c]
  · rw [Submission.Seed.Mandelbar.iterate_two_mul_add_one]
    set u := (fun u => (Submission.Seed.Mandelbar.secondIterate c).eval u)^[k] w
    have hu : ‖u‖ ≤ M := hM k
    calc ‖Tantibar c u‖ = ‖(starRingEnd ℂ u) ^ 2 + c‖ := rfl
      _ ≤ ‖(starRingEnd ℂ u) ^ 2‖ + ‖c‖ := norm_add_le _ _
      _ = ‖u‖ ^ 2 + ‖c‖ := by rw [norm_pow, Complex.norm_conj]
      _ ≤ M ^ 2 + ‖c‖ + M := by nlinarith [norm_nonneg u]

/-- No fixed point of `f` on `∂U₁`, given the repelling case. -/
theorem noFix_of_repelling {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hrep : ∀ q : ℂ, Tantibar c q = q → q ∈ frontier (fcomp c c) → 1 < 4 * ‖q‖ ^ 2 → False) :
    ∀ q : ℂ, Tantibar c q = q → q ∉ frontier (fcomp c c) := by
  intro q hq hfr
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  -- `q` is not in `interior K`
  have hqK : q ∉ interior (filledJulia c) := by
    have h1 : q ∈ closure (fcomp c c) := frontier_subset_closure hfr
    have h2 : q ∉ fcomp c c := by
      intro h
      apply hfr.2
      rw [(isOpen_fcomp c c).interior_eq]
      exact h
    exact not_mem_interior_of_mem_closure_fcomp hc h1 h2
  -- the holomorphic second iterate
  set p : Polynomial ℂ := Submission.Seed.Mandelbar.secondIterate c with hp_def
  have hpq : p.eval q = q := by
    rw [hp_def, Submission.Seed.Mandelbar.eval_secondIterate, hq, hq]
  have hconj : q ^ 2 + starRingEnd ℂ c = starRingEnd ℂ q := by
    have h := congrArg (starRingEnd ℂ) hq
    simpa [Tantibar, map_add, map_pow] using h
  have hpd : p.derivative.eval q = ((4 * ‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp_def, Submission.Seed.Mandelbar.derivative_secondIterate]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_pow]
    rw [hconj, mul_assoc, Complex.mul_conj']
    push_cast
    ring
  rcases lt_trichotomy (4 * ‖q‖ ^ 2) 1 with hlt | heq | hgt
  · -- attracting case: a small disc around `q` is `p`-invariant, so `q ∈ interior K`
    set μ : ℝ := 4 * ‖q‖ ^ 2 with hμ
    have hμ0 : 0 ≤ μ := by positivity
    have hε : 0 < (1 - μ) / 2 := by linarith
    have hder := (Polynomial.hasDerivAt p q).isLittleO
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hder.def hε)
    have hinv : MapsTo (fun u => p.eval u) (ball q δ) (ball q δ) := by
      intro w hw
      have h1 := hball w hw
      rw [mem_ball, dist_eq_norm] at hw ⊢
      rw [hpq, hpd] at h1
      have h2 : ‖(w - q) • ((μ : ℝ) : ℂ)‖ = μ * ‖w - q‖ := by
        rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
        ring
      have h3 := norm_sub_norm_le (p.eval w - q) ((w - q) • ((μ : ℝ) : ℂ))
      have hwq := norm_nonneg (w - q)
      nlinarith
    have hballK : ball q δ ⊆ filledJulia c := by
      intro w hw
      refine nfc_mem_filledJulia (M := ‖q‖ + δ) (fun n => ?_)
      have hn := hinv.iterate n hw
      rw [mem_ball, dist_eq_norm] at hn
      have := norm_sub_norm_le ((fun u => p.eval u)^[n] w) q
      linarith
    exact hqK (interior_maximal hballK isOpen_ball (mem_ball_self hδ))
  · -- parabolic case: a petal at `q` would lie in `interior K`, forcing `q` into the cycle
    have hd1 : p.derivative.eval q = 1 := by
      rw [hpd, heq]
      simp
    have hpX : p ≠ Polynomial.X := by
      intro h
      have h4 := Submission.Seed.Mandelbar.natDegree_secondIterate c
      rw [← hp_def, h, Polynomial.natDegree_X] at h4
      norm_num at h4
    obtain ⟨V, hVo, ⟨w, hwV⟩, hV⟩ := polynomial_parabolic_attracts_open hpq hd1 hpX
    have hVK : V ⊆ filledJulia c := by
      intro v hv
      obtain ⟨C, hC⟩ :=
        isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hV v hv))
      exact nfc_mem_filledJulia (M := C) (fun n => hC _ ⟨n, rfl⟩)
    have hwI : w ∈ interior (filledJulia c) := interior_maximal hVK hVo hwV
    obtain ⟨j, hj, hjt⟩ := interior_tendsto_cycle hinj hfix hper hd hd2 ht hwI
    have h5 : Tendsto (fun n : ℕ => 5 * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hpt : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 q) := by
      have := (hV w hwV).comp h5
      refine this.congr fun n => ?_
      show p.eval^[5 * n] w = (Tantibar c)^[10 * n] w
      rw [show 10 * n = 2 * (5 * n) by ring, Submission.Seed.Mandelbar.iterate_two_mul]
    have hjq : (Tantibar c)^[j] z = q := tendsto_nhds_unique hjt hpt
    have hzq : z = q := by
      calc z = (Tantibar c)^[5] z := hfix.symm
        _ = (Tantibar c)^[5 - j] ((Tantibar c)^[j] z) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
        _ = q := by rw [hjq, Function.iterate_fixed hq]
    exact hper 1 one_pos (by norm_num) (by rw [hzq, Function.iterate_one, hq])
  · exact hrep q hq hfr hgt

end Submission.Obl.equator_fatou_free_points_accumulate
