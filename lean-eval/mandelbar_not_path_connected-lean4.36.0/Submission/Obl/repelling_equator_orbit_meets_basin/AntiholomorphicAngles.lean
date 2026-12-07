import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.PeriodicAngles

/-! The antiholomorphic action on finite external-ray fibers. -/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary basin_graph_saturation_local_equations

lemma antiholomorphic_maps_landing_angles {c z p ξ : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hξ : ξ ∈ anglesAt b p) :
    (conj ξ) ^ 2 ∈ anglesAt b (Tantibar c p) := by
  have hξ1 : ‖(conj ξ) ^ 2‖ = 1 := by rw [norm_pow, norm_conj, hξ.1, one_pow]
  obtain ⟨q, hq⟩ := hb.exists_landing hi hz hper hd1 hd2 ht hξ1
  refine ⟨hξ1, ?_⟩
  have hleft := ((parabolic_basin_jordan_boundary.continuous_tantibar c).tendsto p).comp hξ.2
  have hright := hq.comp (tendsto_pow_nhdsGT_one 2 (by norm_num))
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Tantibar c (b.symm ((s : ℂ) * ξ)) = b.symm (((s ^ 2 : ℝ) : ℂ) * (conj ξ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := by linarith [show (1 : ℝ) < s from hs]
    rw [hb.tantibar_symm (by rw [norm_real_mul_unit hs0 hξ.1]; exact hs),
      map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow]
  have hqp : Tantibar c p = q := tendsto_nhds_unique (hleft.congr' heq) hright
  rwa [hqp]

lemma injOn_conj_sq_of_injOn_pow {S : Set ℂ}
    (h : InjOn (fun ξ : ℂ => ξ ^ 1024) S) : InjOn (fun ξ : ℂ => (conj ξ) ^ 2) S := by
  intro ξ hξ η hη heq
  have h2 : ξ ^ 2 = η ^ 2 := by
    simpa only [map_pow, Complex.conj_conj] using congrArg (starRingEnd ℂ) heq
  apply h hξ hη
  have h1024 := congrArg (fun w : ℂ => w ^ 512) h2
  simpa only [← pow_mul] using h1024

lemma fixed_angles_permutation {c z p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hp : Tantibar c p = p) :
    ∃ σ : Equiv.Perm (anglesAt b p), ∀ ξ : anglesAt b p,
      (σ ξ : ℂ) = (conj (ξ : ℂ)) ^ 2 := by
  classical
  have hfin := (finite_angles_at_tantibar_fixed hi hz hper hd1 hd2 ht hb hp).1
  let : Finite (anglesAt b p) := hfin.to_subtype
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := differentiable_iterate_two_mul c 5
  obtain ⟨r, hr, hFinj⟩ := exists_injOn_ball_of_deriv_ne_zero hF (deriv_even_ne_zero_at_fixed hi hp 5)
  have hσinj := injOn_conj_sq_of_injOn_pow (hb.injOn_pow_anglesAt hi hz hper hd1 hd2 ht hr hFinj)
  have hmap : MapsTo (fun ξ : ℂ => (conj ξ) ^ 2) (anglesAt b p) (anglesAt b p) := by
    intro ξ hξ
    simpa only [hp] using antiholomorphic_maps_landing_angles hi hz hper hd1 hd2 ht hb hξ
  let σ : anglesAt b p → anglesAt b p := fun ξ => ⟨(conj (ξ : ℂ)) ^ 2, hmap ξ.property⟩
  have hσ : Function.Injective σ := by
    intro ξ η hξη
    apply Subtype.ext
    exact hσinj ξ.property η.property (congrArg Subtype.val hξη)
  refine ⟨Equiv.ofBijective σ ⟨hσ, Finite.surjective_of_injective hσ⟩, ?_⟩
  intro ξ
  rfl

end Submission.Obl.repelling_equator_orbit_meets_basin
