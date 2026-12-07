import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Angles
import Submission.Obl.repelling_equator_orbit_meets_basin.Phase

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary basin_graph_saturation_local_equations

/-- The finite-angle conclusion at the marked parabolic point also holds at
any noncritical fixed point of the tenth iterate. -/
lemma finite_angles_at_regular_return_fixed {c z p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hp : (Tantibar c)^[10] p = p)
    (hpd : deriv ((Tantibar c)^[10]) p ≠ 0) :
    (anglesAt b p).Finite ∧ ∀ ξ ∈ anglesAt b p,
      ∃ n : ℕ, 0 < n ∧ ξ ^ (1024 ^ n) = ξ := by
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := differentiable_iterate_two_mul c 5
  obtain ⟨r, hr, hFinj⟩ := exists_injOn_ball_of_deriv_ne_zero hF hpd
  have hmap : MapsTo (fun ξ : ℂ => ξ ^ 1024) (anglesAt b p) (anglesAt b p) :=
    fun ξ hξ => hb.pow_mem_anglesAt hi hz hper hd1 hd2 ht hp hξ
  have hinj := hb.injOn_pow_anglesAt hi hz hper hd1 hd2 ht hr hFinj
  have hfin := finite_of_injOn_pow (by norm_num)
    (hb.isCompact_anglesAt hi hz hper hd1 hd2 ht p) (fun ξ hξ => hξ.1) hmap hinj
  exact ⟨hfin, exists_pow_period hfin hmap hinj⟩

/-- A fixed point of the original antiholomorphic map is regular for every even
iterate, because the critical orbit is injective. -/
lemma deriv_even_ne_zero_at_fixed {c p : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hp : Tantibar c p = p) (n : ℕ) : deriv ((Tantibar c)^[2 * n]) p ≠ 0 := by
  intro hd
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero hd
  have hjp : (Tantibar c)^[j] p = p := Function.IsFixedPt.iterate hp j
  have hp0 : p = 0 := hjp.symm.trans hj0
  have hcrit : (Tantibar c)^[1] 0 = (Tantibar c)^[0] 0 := by
    simpa only [iterate_one, iterate_zero_apply, hp0] using hp
  have := hi hcrit
  omega

lemma finite_angles_at_tantibar_fixed {c z p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hp : Tantibar c p = p) :
    (anglesAt b p).Finite ∧ ∀ ξ ∈ anglesAt b p,
      ∃ n : ℕ, 0 < n ∧ ξ ^ (1024 ^ n) = ξ :=
  finite_angles_at_regular_return_fixed hi hz hper hd1 hd2 ht hb
    (Function.IsFixedPt.iterate hp 10) (deriv_even_ne_zero_at_fixed hi hp 5)

end Submission.Obl.repelling_equator_orbit_meets_basin
