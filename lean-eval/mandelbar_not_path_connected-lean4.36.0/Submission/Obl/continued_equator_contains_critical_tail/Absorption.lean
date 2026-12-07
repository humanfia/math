import Submission.Port.RealIrreducible
import Submission.Obl.continued_equator_contains_critical_tail.Reflection
import Submission.Obl.marked_parabolic_fatou_reflection.Dynamics
import Submission.Obl.marked_parabolic_fatou_reflection.Absorption

open Complex Filter Topology Set Metric Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.continued_equator_contains_critical_tail

open marked_parabolic_fatou_reflection normalized_fatou_coordinates_five

/-- The symmetric chart absorbs every nonlanding forward orbit converging to its center. -/
lemma absorbs_planeChart {G B T : ℂ → ℂ} {a z s e : ℂ} {R1 : ℝ} {D : ℂ → Prop}
    (p : SymmetricPetal G B e R1 D) (ha : a ≠ 0)
    (hp : ∀ u ∈ petal p.R, u + s ≠ 0)
    (hG : ∀ u, G u = coord a z s (T (uncoord a z s u))) (hz : T z = z)
    {v : ℕ → ℂ} (ht : Tendsto v atTop (𝓝 z)) (hn : ∀ n, v n ≠ z)
    (hstep : ∀ n, v (n + 1) = T (T (v n))) :
    ∀ᶠ n in atTop, v n ∈ (p.planeChart (z := z) ha hp).source := by
  obtain ⟨hesc, hseq⟩ := coordinate_even_sequence ha hz hG ht hn hstep
  have hab := eventually_mem_good_halfplane p.good (Eventually.of_forall hseq) hesc p.H
  exact hab.mono fun n hmem => ⟨hn n, hmem⟩

lemma return_iterate (c w : ℂ) (n : ℕ) :
    (((Tantibar c)^[5])^[2])^[n] w = (Tantibar c)^[10 * n] w := by
  simp only [← iterate_mul]

lemma differentiable_return (c : ℂ) : Differentiable ℂ (((Tantibar c)^[5])^[2]) := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  rw [← iterate_mul, show 5 * 2 = 10 from rfl, iterate_ten_eq hQ]
  exact Polynomial.differentiable _

lemma even_step (c w : ℂ) (n : ℕ) :
    (Tantibar c)^[10 * (n + 1)] w =
      (Tantibar c)^[5] ((Tantibar c)^[5] ((Tantibar c)^[10 * n] w)) := by
  rw [show 10 * (n + 1) = 5 + (5 + 10 * n) by omega, iterate_add_apply, iterate_add_apply]

end Submission.Obl.continued_equator_contains_critical_tail
