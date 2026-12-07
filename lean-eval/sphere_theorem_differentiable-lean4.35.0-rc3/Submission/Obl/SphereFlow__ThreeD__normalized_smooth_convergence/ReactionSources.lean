import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherCurvature
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherConnectionVariation

/-! The tensor sources in the differentiated tracefree Ricci reaction. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

inductive ReactionSource
  | tracefree
  | ricci
  | curvature (k : ℕ)
  | variation (k : ℕ)

abbrev ReactionIndex : ReactionSource → Type
  | .tracefree => Fin 3 × Fin 3
  | .ricci => Fin 3 × Fin 3
  | .curvature k => Fin 3 × (Fin 3 × (JetIndex (Fin 3) (Fin 3 × Fin 3) k × JetIndex (Fin 3) (Fin 3 × Fin 3) k))
  | .variation k => Fin 3 × (JetIndex (Fin 3) (Fin 3 × Fin 3) k × JetIndex (Fin 3) (Fin 3 × Fin 3) k)

scoped instance reactionIndexFintype (s : ReactionSource) : Fintype (ReactionIndex s) := by
  cases s <;> infer_instance

def reactionOffset : ReactionSource → ℕ
  | .variation _ => 1
  | _ => 0

variable {R : Type*} [CommRing R] [Algebra ℝ R]

noncomputable def reactionConnection (Γ : Fin 3 → Fin 3 → Fin 3 → R) :
    (s : ReactionSource) → Fin 3 → ReactionIndex s → ReactionIndex s → R
  | .tracefree => covTwoConnection Γ
  | .ricci => covTwoConnection Γ
  | .curvature k => jetConnection (endomorphismConnection (jetConnection (covTwoConnection Γ) Γ k)) Γ 2
  | .variation k => jetConnection (endomorphismConnection (jetConnection (covTwoConnection Γ) Γ k)) Γ 1

noncomputable def reactionSourceTensor (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (g Rc : Fin 3 → Fin 3 → R) (S : R) :
    (s : ReactionSource) → ReactionIndex s → R
  | .tracefree => Function.uncurry (tracefreeTensor g Rc S)
  | .ricci => Function.uncurry Rc
  | .curvature k => curvatureSection d (jetConnection (covTwoConnection Γ) Γ k)
  | .variation k => variationSection dt (jetConnection (covTwoConnection Γ) Γ k)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
