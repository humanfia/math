import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.OrbitCompactness
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics
import Submission.Seed.MandelbrotConnected.Lemniscate

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Polynomial
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- The set of points with bounded forward orbit. -/
def filledJulia (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

/-- The polynomial representing an even iterate. -/
noncomputable def evenPolynomial (c : ℂ) (n : ℕ) : Polynomial ℂ :=
  (Submission.Seed.Mandelbar.secondIterate c).comp^[n] X

lemma eval_evenPolynomial (c : ℂ) (n : ℕ) (w : ℂ) :
    (evenPolynomial c n).eval w = (Tantibar c)^[2 * n] w := by
  simp only [evenPolynomial, Polynomial.iterate_comp_eval, Polynomial.eval_X,
    Submission.Seed.Mandelbar.iterate_two_mul]

lemma natDegree_evenPolynomial (c : ℂ) (n : ℕ) :
    (evenPolynomial c n).natDegree = 4 ^ n := by
  simp only [evenPolynomial, Polynomial.natDegree_iterate_comp,
    Submission.Seed.Mandelbar.natDegree_secondIterate, Polynomial.natDegree_X, mul_one]

lemma critical_even_iterate_hits_zero {c w : ℂ} {n : ℕ}
    (hw : deriv ((Tantibar c)^[2 * n]) w = 0) :
    ∃ j < 2 * n, (Tantibar c)^[j] w = 0 := by
  let q := Submission.Seed.Mandelbar.secondIterate c
  rw [Submission.Seed.Mandelbar.iterate_two_mul] at hw
  obtain ⟨k, hk, hk0⟩ :=
    parabolic_characteristic_component_properties.critical_of_iterate
      (Polynomial.differentiable q) n w hw
  let u := (fun v => q.eval v)^[k] w
  have hu : u = (Tantibar c)^[2 * k] w := by
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
  have hc : u = 0 ∨ u ^ 2 + conj c = 0 := by
    change deriv (fun v => q.eval v) u = 0 at hk0
    rw [Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate] at hk0
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_pow, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] using hk0
  rcases hc with h | h
  · exact ⟨2 * k, by omega, hu ▸ h⟩
  · refine ⟨2 * k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', ← hu]
    apply (starRingEnd ℂ).injective
    simpa only [Tantibar, map_add, map_pow, Complex.conj_conj, map_zero] using h

lemma critical_evenPolynomial_value_bound {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (n : ℕ) (w : ℂ) (hw : (evenPolynomial c n).derivative.eval w = 0) :
    ‖(evenPolynomial c n).eval w‖ ≤ 2 := by
  have hder : deriv ((Tantibar c)^[2 * n]) w = 0 := by
    have he : (fun w => (evenPolynomial c n).eval w) = (Tantibar c)^[2 * n] :=
      funext (eval_evenPolynomial c n)
    rw [← he, Polynomial.deriv]
    exact hw
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero hder
  rw [eval_evenPolynomial]
  have he : (Tantibar c)^[2 * n] w = (Tantibar c)^[2 * n - j] 0 := by
    rw [← hj0, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
  rw [he]
  exact norm_critical_orbit_le_two ht _

lemma norm_le_of_mem_filledJulia {c w : ℂ} (hw : w ∈ filledJulia c) :
    ‖w‖ ≤ ‖c‖ + 2 := by
  obtain ⟨M, hM⟩ := hw
  by_contra hn
  have hR : ‖c‖ + 2 ≤ ‖w‖ := (lt_of_not_ge hn).le
  obtain ⟨n, hnM⟩ := exists_nat_gt M
  have hg := parabolic_characteristic_component_properties.linear_escape hR n
  have hb := hM n
  nlinarith [norm_nonneg w]

lemma iterate_mem_filledJulia {c w : ℂ} (hw : w ∈ filledJulia c) (j : ℕ) :
    (Tantibar c)^[j] w ∈ filledJulia c := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨M, fun n => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hM _

lemma norm_le_of_norm_tantibar_le {c w : ℂ} (hw : ‖Tantibar c w‖ ≤ ‖c‖ + 2) :
    ‖w‖ ≤ ‖c‖ + 2 := by
  by_contra hn
  have hg := parabolic_characteristic_component_properties.escape_step (lt_of_not_ge hn).le
  linarith

lemma filledJulia_eq_iInter_even (c : ℂ) :
    filledJulia c = ⋂ n : ℕ, {w : ℂ | ‖(evenPolynomial c n).eval w‖ ≤ ‖c‖ + 2} := by
  apply Set.ext
  intro w
  constructor
  · intro hw
    exact mem_iInter.mpr fun n => by
      rw [mem_ofPred_eq, eval_evenPolynomial]
      exact norm_le_of_mem_filledJulia (iterate_mem_filledJulia hw _)
  · intro hw
    refine ⟨‖c‖ + 2, fun n => ?_⟩
    have he := mem_iInter.mp hw n
    rw [mem_ofPred_eq, eval_evenPolynomial] at he
    have hbound : ∀ k : ℕ, ∀ v : ℂ,
        ‖(Tantibar c)^[k] v‖ ≤ ‖c‖ + 2 → ‖v‖ ≤ ‖c‖ + 2 := by
      intro k
      induction k with
      | zero => intro v hv; exact hv
      | succ k ih =>
          intro v hv
          rw [Function.iterate_succ_apply] at hv
          exact norm_le_of_norm_tantibar_le (ih _ hv)
    apply hbound n ((Tantibar c)^[n] w)
    rw [← Function.iterate_add_apply, ← two_mul]
    exact he

lemma isClosed_filledJulia (c : ℂ) : IsClosed (filledJulia c) := by
  rw [filledJulia_eq_iInter_even]
  exact isClosed_iInter fun n =>
    Submission.Seed.MandelbrotConnected.Lemniscate.isClosed_lemniscate _ _

lemma isCompact_filledJulia (c : ℂ) : IsCompact (filledJulia c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_filledJulia c)
    (isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + 2, fun _ hw => norm_le_of_mem_filledJulia hw⟩)

lemma isConnected_filledJulia {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    IsConnected (filledJulia c) := by
  let K : ℕ → Set ℂ := fun n => {w | ‖(evenPolynomial c n).eval w‖ ≤ ‖c‖ + 2}
  have hdecr : ∀ n : ℕ, K (n + 1) ⊆ K n := by
    intro n w hw
    change ‖(evenPolynomial c n).eval w‖ ≤ ‖c‖ + 2
    rw [eval_evenPolynomial]
    change ‖(evenPolynomial c (n + 1)).eval w‖ ≤ ‖c‖ + 2 at hw
    rw [eval_evenPolynomial, show 2 * (n + 1) = 2 + 2 * n by omega,
      Function.iterate_add_apply] at hw
    exact norm_le_of_norm_tantibar_le (norm_le_of_norm_tantibar_le hw)
  have hconn : ∀ n : ℕ, IsConnected (K n) := by
    intro n
    apply Submission.Seed.MandelbrotConnected.Lemniscate.isConnected_lemniscate_of_criticalValue_le
    · positivity
    · rw [← Polynomial.natDegree_pos_iff_degree_pos, natDegree_evenPolynomial]
      positivity
    · intro w hw
      exact (critical_evenPolynomial_value_bound ht n w hw).trans (by linarith [norm_nonneg c])
  rw [filledJulia_eq_iInter_even]
  apply Submission.Seed.MandelbrotConnected.Topology.isConnected_iInter_of_sequence K hdecr hconn
  · have hK0 : K 0 = Metric.closedBall (0 : ℂ) (‖c‖ + 2) := by
      ext w
      simp [K, evenPolynomial, Metric.mem_closedBall, dist_eq_norm]
    rw [hK0]
    exact isCompact_closedBall _ _
  · exact fun n =>
      Submission.Seed.MandelbrotConnected.Lemniscate.isClosed_lemniscate _ _

end Submission.Obl.parabolic_basin_jordan_boundary
