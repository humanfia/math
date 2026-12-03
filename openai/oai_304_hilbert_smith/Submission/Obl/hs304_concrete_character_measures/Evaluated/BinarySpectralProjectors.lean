-- Adapted from internal LOT o004/x1206 (branch x0111), commit c96456a9.
-- Source: Submission/Obl/hs304_local_exclusion/BinarySpectralProjectors.lean. Namespace-only adaptation.
import Submission.Lib.HS304CategoricalForms.SpectralMeasure

set_option autoImplicit false

/-! Package one self-adjoint projector and its complement as a Boolean spectral family. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive] (A : D.Form)

def binaryProjector (e : A.obj ⟶ A.obj) (I : Set Bool) : A.obj ⟶ A.obj := by
  classical
  exact if false ∈ I then if true ∈ I then 𝟙 _ else e else if true ∈ I then 𝟙 _ - e else 0

/-- Only two complementary summands are needed to transport one projector class. -/
def binarySpectralProjectors (e : A.obj ⟶ A.obj) (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    SpectralProjectors A Bool := by
  classical
  have h0 : A.SelfAdjoint 0 := by
    change (0 : A.obj ⟶ A.obj) ≫ A.pairing.hom = A.pairing.hom ≫ D.map 0
    simp
  have h1 : A.SelfAdjoint (𝟙 _) := by
    change 𝟙 _ ≫ A.pairing.hom = A.pairing.hom ≫ D.map (𝟙 A.obj)
    simp [D.map_id]
  refine {
    projector := binaryProjector A e
    idempotent := ?_
    selfAdjoint := ?_
    empty := by simp [binaryProjector]
    univ := by simp [binaryProjector]
    union := ?_
    orthogonal := ?_ }
  · intro I
    unfold binaryProjector
    split_ifs <;> first | exact he | exact A.complement_idempotent e he | simp
  · intro I
    unfold binaryProjector
    split_ifs <;> first | exact hs | exact A.complement_selfAdjoint e hs | exact h0 | exact h1
  · intro I J hIJ
    have hf : ¬(false ∈ I ∧ false ∈ J) := fun h => Set.disjoint_left.mp hIJ h.1 h.2
    have ht : ¬(true ∈ I ∧ true ∈ J) := fun h => Set.disjoint_left.mp hIJ h.1 h.2
    by_cases hIf : false ∈ I <;> by_cases hIt : true ∈ I <;>
      by_cases hJf : false ∈ J <;> by_cases hJt : true ∈ J <;>
      simp_all [binaryProjector]
  · intro I J hIJ
    have hf : ¬(false ∈ I ∧ false ∈ J) := fun h => Set.disjoint_left.mp hIJ h.1 h.2
    have ht : ¬(true ∈ I ∧ true ∈ J) := fun h => Set.disjoint_left.mp hIJ h.1 h.2
    by_cases hIf : false ∈ I <;> by_cases hIt : true ∈ I <;>
      by_cases hJf : false ∈ J <;> by_cases hJt : true ∈ J <;>
      simp_all [binaryProjector, Preadditive.comp_sub, Preadditive.sub_comp]

omit [HasBinaryBiproducts C] in
theorem binarySpectralProjectors_false (e : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    (binarySpectralProjectors A e he hs).projector {false} = e := by
  simp [binarySpectralProjectors, binaryProjector]

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
