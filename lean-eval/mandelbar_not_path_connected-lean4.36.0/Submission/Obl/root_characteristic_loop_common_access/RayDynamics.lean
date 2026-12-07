import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.RootLanding

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

lemma BoettcherData.inverse_return {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : 1 < ‖w‖) :
    (Tantibar c)^[10] (b.symm w) = b.symm (w ^ 1024) := by
  have hw' : w ∈ b.target := h.target.symm ▸ hw
  have hs := b.map_target hw'
  have hf := (h.iterate_source_iff (b.symm w) 10).mpr hs
  have he := congrArg b.symm (h.return_equation hs)
  rwa [b.left_inv hf, b.right_inv hw'] at he

lemma BoettcherData.inverse_half {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : 1 < ‖w‖) :
    (Tantibar c)^[5] (b.symm w) = b.symm ((conj w) ^ 32) := by
  have hw' : w ∈ b.target := h.target.symm ▸ hw
  have hs := b.map_target hw'
  have hf := (h.iterate_source_iff (b.symm w) 5).mpr hs
  have he := congrArg b.symm (h.half_equation hs)
  rwa [b.left_inv hf, b.right_inv hw'] at he

lemma BoettcherData.landing_half {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm) (ξ : Circle) :
    (Tantibar c)^[5] (externalLanding b.symm ξ) = externalLanding b.symm (ξ⁻¹ ^ 32) := by
  have hs : Semiconj (externalLanding b.symm) (fun ξ : Circle => ξ⁻¹ ^ 2) (Tantibar c) :=
    fun ξ => (hl.equation (fun _ hw => h.inverse_equation hw) ξ).symm
  have he := (hs.iterate_right 5 ξ).symm
  convert he using 1
  simp only [iterate_succ_apply', iterate_zero, id_eq, inv_pow, inv_inv, ← pow_mul]

lemma BoettcherData.landing_return {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm) (ξ : Circle) :
    (Tantibar c)^[10] (externalLanding b.symm ξ) = externalLanding b.symm (ξ ^ 1024) := by
  have hs : Semiconj (externalLanding b.symm) (fun ξ : Circle => ξ⁻¹ ^ 2) (Tantibar c) :=
    fun ξ => (hl.equation (fun _ hw => h.inverse_equation hw) ξ).symm
  have he := (hs.iterate_right 10 ξ).symm
  convert he using 1
  simp only [iterate_succ_apply', iterate_zero, id_eq, inv_pow, inv_inv, ← pow_mul]

/-- Univalence of the return germ makes its angle map injective on a landing fiber. -/
lemma BoettcherData.return_injOn_landing_fiber {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hd : deriv ((Tantibar c)^[10]) z ≠ 0) :
    InjOn (fun ξ : Circle => ξ ^ 1024) {ξ | externalLanding b.symm ξ = z} := by
  intro ξ hξ η hη he
  have hA : AnalyticAt ℂ ((Tantibar c)^[10]) z :=
    (parabolic_characteristic_component_properties.differentiable_returnMap c).analyticAt z
  let q := hA.hasStrictDerivAt.localInverse _ _ _ hd
  have hq : ∀ᶠ w in 𝓝 z, q ((Tantibar c)^[10] w) = w :=
    hA.hasStrictDerivAt.eventually_left_inverse hd
  let r : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 1 < r n := by
    intro n
    dsimp [r]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa only [r, add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hξlim := hl.tendsto_radial ξ hrt (Eventually.of_forall hr)
  have hηlim := hl.tendsto_radial η hrt (Eventually.of_forall hr)
  rw [show externalLanding b.symm ξ = z from hξ] at hξlim
  rw [show externalLanding b.symm η = z from hη] at hηlim
  obtain ⟨n, hnξ, hnη⟩ := ((hξlim.eventually hq).and (hηlim.eventually hq)).exists
  have hn (θ : Circle) : 1 < ‖(r n : ℂ) * (θ : ℂ)‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hr n] : 0 < r n)]
    exact hr n
  have he' : ((r n : ℂ) * (ξ : ℂ)) ^ 1024 = ((r n : ℂ) * (η : ℂ)) ^ 1024 := by
    simp only [mul_pow]
    exact congrArg (fun θ : Circle => (r n : ℂ) ^ 1024 * (θ : ℂ)) he
  have hphysical : b.symm ((r n : ℂ) * (ξ : ℂ)) = b.symm ((r n : ℂ) * (η : ℂ)) := by
    rw [← hnξ, ← hnη, h.inverse_return (hn ξ), h.inverse_return (hn η), he']
  have hexternal := b.symm.injOn
    (show (r n : ℂ) * (ξ : ℂ) ∈ b.target from h.target.symm ▸ hn ξ)
    (show (r n : ℂ) * (η : ℂ) ∈ b.target from h.target.symm ▸ hn η) hphysical
  apply Circle.coe_injective
  apply mul_left_cancel₀ (a := (r n : ℂ)) _ hexternal
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hr n] : 0 < r n))

end Submission.Obl.root_characteristic_loop_common_access
