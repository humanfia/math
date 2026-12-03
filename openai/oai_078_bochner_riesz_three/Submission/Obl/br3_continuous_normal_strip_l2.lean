import Mathlib
import ChallengeDeps
import Submission.Obl.br3_continuous_normal_strip_l2.Rectangle
import Submission.Obl.br3_continuous_normal_strip_l2.PhysicalKernel
set_option linter.unusedVariables false

/-!
# `Submission.br3_continuous_normal_strip_l2`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_continuous_normal_strip_l2`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_continuous_normal_strip_l2/`
belong to this obligation.
-/

theorem Submission.br3_continuous_normal_strip_l2 : match Fin with| F=>match EuclideanSpace ℝ (F 2) with| E=>match fun (U:E→ₗᵢ[ℝ] E) (z:E) (w₀ w₁:ℝ) (v:E)=>|(U (v-z)) 0|≤w₀∧|(U (v-z)) 1|≤w₁ with| Ξ=>match fun (a₀ a₁:ℝ) (A:ℕ→ℝ) (σ:ℝ) (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>(σ=1∨σ=-1)∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry (fun c=>Function.uncurry (Φ c)))∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (fderiv ℝ (ζ v) p u) w=inner ℝ u (fderiv ℝ (ζ v) p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (fderiv ℝ (ζ v) p u) u∧σ*inner ℝ (fderiv ℝ (ζ v) p u) u≤a₁*‖u‖^2)∧(∀(k:ℕ) (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry (fun v=>fderiv ℝ (ζ v))) q‖≤A k)∧(∀c∈Set.Icc (0:ℝ) 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v) with| Θ=>∀(R a₀ a₁:ℝ)(A:ℕ→ℝ),1≤R→0<a₀→∃C:ℝ,0<C∧∀(σ:ℝ)(ζ:E→E→E)(Φ:ℝ→E→E→ℝ),Θ a₀ a₁ A σ ζ Φ→∀(s d c:ℝ)(U:E→ₗᵢ[ℝ] E)(V X:E)(f:E→ℂ),0<s→s≤1→0<d→d≤1→c∈Set.Icc (0:ℝ) 1→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R∧|(U (v-V)) 1| ≤ s)→(∫x in {x|Ξ U X s d x},‖∫v,Complex.exp (Complex.I*((s^(-2:ℤ)*Φ c x v:ℝ):ℂ))*f v‖^2)≤C*d*s^3*(∫v,‖f v‖^2) := by
  intro F E Ξ Θ R a₀ a₁ A hR ha₀
  obtain ⟨B, hB0, hB⟩ :=
    Submission.Obl.br3_continuous_normal_strip_l2.physical_kernel_bound a₀ A ha₀
  refine ⟨4 * B * Real.pi, by positivity, ?_⟩
  intro σ ζ Φ hΘ s d c U V X f hs hs1 hd hd1 hc hf hfs
  obtain ⟨hσ, hΦ, hζ, hsym, hdef, hA, hgrad⟩ := hΘ
  have hk := hB σ ζ (Φ c) c hσ hζ (fun v p u => (hdef v p u).1) hA (hgrad c hc) s hs hs1 U
  exact Submission.Obl.br3_continuous_normal_strip_l2.phase_rectangle_l2_of_kernel_bound
    Φ hΦ U V X R c hs hd.le hB0.le
    Submission.Obl.br3_continuous_normal_strip_l2.tangentBump
    Submission.Obl.br3_continuous_normal_strip_l2.tangentBump.continuous.measurable
    Submission.Obl.br3_continuous_normal_strip_l2.tangentBump_abs_le_one
    Submission.Obl.br3_continuous_normal_strip_l2.tangentBump_one
    Submission.Obl.br3_continuous_normal_strip_l2.tangentBump_zero
    hk f hf hfs
