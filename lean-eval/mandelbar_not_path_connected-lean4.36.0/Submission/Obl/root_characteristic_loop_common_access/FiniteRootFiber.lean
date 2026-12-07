import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.RayDynamics
import Submission.Obl.root_characteristic_loop_common_access.FiniteExpansion

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The return angle map expands close pairs uniformly in the chordal metric. -/
lemma circle_return_locally_expanding :
    ∃ δ > (0 : ℝ), ∀ ξ η : Circle, dist ξ η < δ →
      2 * dist ξ η ≤ dist (ξ ^ 1024) (η ^ 1024) := by
  have ht : Tendsto (fun t : ℂ => ‖t⁻¹ * ((1 + t) ^ 1024 - 1)‖)
      (𝓝[≠] 0) (𝓝 (1024 : ℝ)) := by
    convert (hasDerivAt_pow 1024 (1 : ℂ)).tendsto_slope_zero.norm using 1 <;>
      norm_num [smul_eq_mul]
  have hev : {t : ℂ | 2 < ‖t⁻¹ * ((1 + t) ^ 1024 - 1)‖} ∈ 𝓝[≠] 0 :=
    ht (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 1024))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun ξ η hξη => ?_⟩
  by_cases he : ξ = η
  · simp [he]
  have hd : 0 < dist ξ η := dist_pos.mpr he
  have hnorm : ‖(ξ : ℂ) / (η : ℂ) - 1‖ = dist ξ η := by
    rw [div_sub_one (Circle.coe_ne_zero η), norm_div, Circle.norm_coe, div_one]
    exact (dist_eq_norm (ξ : ℂ) (η : ℂ)).symm
  have hpow : ‖((ξ : ℂ) / (η : ℂ)) ^ 1024 - 1‖ = dist (ξ ^ 1024) (η ^ 1024) := by
    rw [div_pow, div_sub_one (pow_ne_zero _ (Circle.coe_ne_zero η)), norm_div,
      norm_pow, Circle.norm_coe, one_pow, div_one]
    exact (dist_eq_norm ((ξ : ℂ) ^ 1024) ((η : ℂ) ^ 1024)).symm
  have hn : (ξ : ℂ) / (η : ℂ) - 1 ≠ 0 := by
    intro hn
    rw [hn, norm_zero] at hnorm
    linarith
  have hlt := hδbound (show (ξ : ℂ) / (η : ℂ) - 1 ∈ ball 0 δ ∩ ({0}ᶜ : Set ℂ) from
    ⟨by rwa [mem_ball_zero_iff, hnorm], hn⟩)
  change 2 < ‖((ξ : ℂ) / (η : ℂ) - 1)⁻¹ *
    ((1 + ((ξ : ℂ) / (η : ℂ) - 1)) ^ 1024 - 1)‖ at hlt
  rw [show 1 + ((ξ : ℂ) / (η : ℂ) - 1) = (ξ : ℂ) / (η : ℂ) by ring,
    norm_mul, norm_inv, hnorm, hpow, ← div_eq_inv_mul, lt_div_iff₀ hd] at hlt
  exact hlt.le

/-- Only finitely many external angles land at a noncritical fixed point of the return. -/
lemma BoettcherData.finite_root_landings {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hf : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z ≠ 0) :
    {ξ : Circle | externalLanding b.symm ξ = z}.Finite := by
  have hsc : IsCompact {ξ : Circle | externalLanding b.symm ξ = z} :=
    (isClosed_eq (hl.continuous_externalLanding h.inverse_continuousOn) continuous_const).isCompact
  have hf10 : (Tantibar c)^[10] z = z := by
    rw [show 10 = 5 + 5 by norm_num, iterate_add_apply, hf, hf]
  have hm : MapsTo (fun ξ : Circle => ξ ^ 1024)
      {ξ | externalLanding b.symm ξ = z} {ξ | externalLanding b.symm ξ = z} := by
    intro ξ hξ
    change externalLanding b.symm (ξ ^ 1024) = z
    rw [← h.landing_return hl, show externalLanding b.symm ξ = z from hξ, hf10]
  obtain ⟨δ, hδ, hexp⟩ := circle_return_locally_expanding
  exact finite_of_compact_injective_locally_expanding hsc (by fun_prop) hm
    (h.return_injOn_landing_fiber hl hd) hδ (fun ξ _ η _ hξη => hexp ξ η hξη)

lemma iterate_circle_return (ξ : Circle) (n : ℕ) :
    (fun θ : Circle => θ ^ 1024)^[n] ξ = ξ ^ (1024 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, ← pow_mul, pow_succ]

/-- Every root landing angle is periodic under some iterate of the return angle map.
This does not yet assert that its period is one. -/
lemma BoettcherData.root_landing_periodic {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hf : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z ≠ 0)
    {ξ : Circle} (hξ : externalLanding b.symm ξ = z) :
    ∃ n : ℕ, 0 < n ∧ ξ ^ (1024 ^ n) = ξ := by
  classical
  let S : Set Circle := {θ | externalLanding b.symm θ = z}
  letI := (h.finite_root_landings hl hf hd).fintype
  have hf10 : (Tantibar c)^[10] z = z := by
    rw [show 10 = 5 + 5 by norm_num, iterate_add_apply, hf, hf]
  have hm : ∀ θ ∈ S, θ ^ 1024 ∈ S := by
    intro θ hθ
    change externalLanding b.symm (θ ^ 1024) = z
    rw [← h.landing_return hl, show externalLanding b.symm θ = z from hθ, hf10]
  let f : S → S := fun θ => ⟨θ.val ^ 1024, hm θ.val θ.property⟩
  have hi : Injective f := by
    intro θ η he
    apply Subtype.ext
    exact h.return_injOn_landing_fiber hl hd θ.property η.property (congrArg Subtype.val he)
  obtain ⟨n, hn, he⟩ := mem_periodicPts.mp (hi.mem_periodicPts ⟨ξ, hξ⟩)
  have hs : Semiconj (Subtype.val : S → Circle) f (fun θ => θ ^ 1024) := fun _ => rfl
  refine ⟨n, hn, ?_⟩
  rw [← iterate_circle_return]
  have heval := congrArg (Subtype.val : S → Circle) he
  exact (hs.iterate_right n ⟨ξ, hξ⟩).symm.trans heval

end Submission.Obl.root_characteristic_loop_common_access
