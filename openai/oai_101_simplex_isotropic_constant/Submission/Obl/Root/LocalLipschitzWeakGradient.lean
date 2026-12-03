import Submission.Obl.Root.LipschitzDensityIBP
import Submission.Obl.Root.GaussianWeakGradient
import Submission.Lib.EntropyRemainder.GaussianDensity

open Set MeasureTheory ProbabilityTheory Filter Metric
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Compact integration by parts only needs local Lipschitz regularity. -/
theorem compact_ibp_of_locallyLipschitz {f g : E → ℝ} (hf : LocallyLipschitz f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) (v : E) :
    (∫ x, fderiv ℝ f x v*g x) = -(∫ x, f x*fderiv ℝ g x v) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hgK.isBounded
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R) hf.locallyLipschitzOn
  obtain ⟨F,hF,heq⟩ := hK.extend_real
  have he (x : E) (hx : x ∈ tsupport g) : f =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_ball.mem_nhds (hR hx)] with y hy
    exact heq (ball_subset_closedBall hy)
  have hleft : (fun x => fderiv ℝ f x v*g x) = fun x => fderiv ℝ F x v*g x := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [(he x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hright : (fun x => f x*fderiv ℝ g x v) = fun x => F x*fderiv ℝ g x v := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [(he x hx).eq_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  rw [hleft,hright]
  exact LipschitzDensityIBP.compact_ibp hF hg hgK v

/-- The classical a.e. derivative of a locally Lipschitz function is its
Gaussian weak derivative, with no global Lipschitz or growth assumption. -/
theorem hasWeakGradient_of_locallyLipschitz {f : E → ℝ} (hf : LocallyLipschitz f) :
    GaussianH1Duality.HasWeakGradient f
      (fun r x => fderiv ℝ f x (PiLp.single 2 r (1 : ℝ))) := by
  open Submission.Lib.EntropyRemainder in
  intro r z hz hzc
  let ρ : E → ℝ := gaussianDensity
  have hρ : ContDiff ℝ 1 ρ := gaussianDensity_contDiff
  have hz1 : ContDiff ℝ 1 z := hz.of_le
    (WithTop.coe_le_coe.mpr (le_top : (1 : ENat) ≤ ⊤))
  have hder (x : E) : fderiv ℝ (fun y => ρ y*z y) x (PiLp.single 2 r (1 : ℝ)) =
      ρ x*(fderiv ℝ z x (PiLp.single 2 r (1 : ℝ))-x r*z x) := by
    have he := ((hρ.differentiable one_ne_zero x).hasFDerivAt.mul
      (hz1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    erw [he]
    change ρ x*fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) +
      z x*fderiv ℝ gaussianDensity x (PiLp.single 2 r (1 : ℝ)) = _
    rw [fderiv_gaussianDensity]
    simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, mul_one]
    dsimp only [ρ]
    ring
  rw [gaussian_integral_eq,gaussian_integral_eq]
  calc
    (∫ x, ρ x*(fderiv ℝ f x (PiLp.single 2 r (1 : ℝ))*z x)) =
        ∫ x, fderiv ℝ f x (PiLp.single 2 r (1 : ℝ))*(ρ x*z x) := by
      congr 1
      funext x
      ring
    _ = -(∫ x, f x*fderiv ℝ (fun y => ρ y*z y) x (PiLp.single 2 r (1 : ℝ))) :=
      compact_ibp_of_locallyLipschitz hf (hρ.mul hz1) hzc.mul_left _
    _ = ∫ x, ρ x*(f x*(x r*z x-fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)))) := by
      rw [← integral_neg]
      simp_rw [hder]
      congr 1
      funext x
      ring

end Submission.Obl.Root
