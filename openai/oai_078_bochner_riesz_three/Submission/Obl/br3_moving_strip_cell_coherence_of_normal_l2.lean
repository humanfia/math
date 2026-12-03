import Mathlib
import ChallengeDeps
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Assembly
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Moving
set_option linter.unusedVariables false

/-!
# `Submission.br3_moving_strip_cell_coherence_of_normal_l2`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_moving_strip_cell_coherence_of_normal_l2/`
belong to this obligation.
-/

theorem Submission.br3_moving_strip_cell_coherence_of_normal_l2 : match Fin with| F=>match Real.log with| ℒ=>match EuclideanSpace ℝ (F 2) with| E=>match fun (U:E→ₗᵢ[ℝ] E) (z:E) (w₀ w₁:ℝ) (v:E)=>|(U (v-z)) 0| ≤ w₀∧|(U (v-z)) 1| ≤ w₁ with| Ξ=>match fun (a₀ a₁:ℝ) (A:ℕ→ℝ) (σ:ℝ) (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>(σ=1∨σ=-1)∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry (fun c=>Function.uncurry (Φ c)))∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (fderiv ℝ (ζ v) p u) w=inner ℝ u (fderiv ℝ (ζ v) p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (fderiv ℝ (ζ v) p u) u∧σ*inner ℝ (fderiv ℝ (ζ v) p u) u≤a₁*‖u‖^2)∧(∀(k:ℕ) (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry (fun v=>fderiv ℝ (ζ v))) q‖≤A k)∧(∀c∈Set.Icc (0:ℝ) 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v) with| Θ=>match fun (R:ℝ) (M:ℕ→ℝ) (ψ:E→ℂ)=>ContDiff ℝ (⊤:ℕ∞) ψ∧(∀v,ψ v≠0→‖v‖≤R)∧∀k v,‖iteratedFDeriv ℝ k ψ v‖≤M k with| Ω=>(∀(R a₀ a₁:ℝ)(A:ℕ→ℝ),1≤R→0<a₀→∃C:ℝ,0<C∧∀(σ:ℝ)(ζ:E→E→E)(Φ:ℝ→E→E→ℝ),Θ a₀ a₁ A σ ζ Φ→∀(s d c:ℝ)(U:E→ₗᵢ[ℝ] E)(V X:E)(f:E→ℂ),0<s→s≤1→0<d→d≤1→c∈Set.Icc (0:ℝ) 1→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R∧|(U (v-V)) 1| ≤ s)→(∫x in {x|Ξ U X s d x},‖∫v,Complex.exp (Complex.I*((s^(-2:ℤ)*Φ c x v:ℝ):ℂ))*f v‖^2)≤C*d*s^3*(∫v,‖f v‖^2))→(∀(R a₀ a₁:ℝ)(A M:ℕ→ℝ)(J:ℕ),1≤R→0<a₀→0<J→∃C:ℝ,0<C∧∀(σ:ℝ)(ζ:E→E→E)(Φ:ℝ→E→E→ℝ),Θ a₀ a₁ A σ ζ Φ→∀(s ρ c₀:ℝ)(U:E→ₗᵢ[ℝ] E)(V X:E)(f:E→ℂ)(d:ℕ),0<s→s≤ρ→ρ≤1→c₀∈Set.Icc (0:ℝ) 1→d≤2→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R*ρ∧(d≠0→|(U (v-V)) 1| ≤ s)∧(d=2→‖v-V‖≤ s))→∀(m:ℕ)(c:Fin m→ℝ)(W Y:Fin m→E)(ψ:Fin m→E→ℂ)(χ:Fin m→Fin J),match s^2/ρ with| δ=>match fun O=>Y O+(c₀-c O)•W O with| P=>(∀O,c O∈Set.Icc (0:ℝ) 1∧|c O-c₀| ≤ (s/ρ)^2∧‖W O-V‖≤R*ρ∧Ω R M (ψ O)∧(d≠0→Ξ U X (if d=1 then s else δ) δ (P O)))→(∀O O',O≠O'→χ O=χ O'→ρ≤‖W O-W O'‖∨δ≤‖P O-P O'‖)→(∑O,‖((ρ⁻¹:ℝ):ℂ)*∫v,Complex.exp (Complex.I*((s^(-2:ℤ)*Φ (c O) (Y O) v:ℝ):ℂ))*ψ O (ρ⁻¹•(v-W O))*f v‖^2)≤C*(s/ρ)^d*(∫v,‖f v‖^2)) := by
  change Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.ContinuousNormalStrip →
    Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.MovingAnalysis
  intro hNormal
  exact Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.movingAnalysis_of_stripAnalysis
    (Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.stripAnalysis_of_continuousNormalStrip_direct hNormal)
