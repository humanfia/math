import Submission.Definitions.Def_Geometry_Equichordal_FanWords

namespace Geometry.Equichordal

/-- The unrescaled composition of the signed predecessor branches, in word order. -/
noncomputable def fanWordMap (b : ℂ) : List Bool → (ℂ × ℂ) → ℂ × ℂ
  | [] => id
  | s :: w => fanPredecessor b s ∘ fanWordMap b w

end Geometry.Equichordal
