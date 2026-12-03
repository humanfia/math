-- Adapted from: here:o166
-- Source: o166/x0899, commit 2ed30d7, NeighborhoodIndependence.lean.
import Submission.Lib.HS304CharacterRefinement.QuotientRefinement

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Submission.Lib.HS304CharacterRefinement

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance independenceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance independenceTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance independenceLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (L : LocalizationSystem T) (X : CompactTest)
  (b : X.space.top) (A : (T.duality X.space).Form) {Γ : Type*}
  (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
    (elementaryForm (T.localTheory.duality (puncture X.space b))
      (restrictedForm T X.space b A)) Γ) (E : Set Γ)

/-- The integral class obtained by removing any specified contractible
neighborhood of the puncture point. -/
def neighborhoodProjectorClass (U : Opens X.space.top) (hb : b ∈ U) (hc : ContractibleSpace U) :
    WittGroup (T.duality X.space) := by
  let Q := L.localize X U ⟨b, hb⟩ hc
  letI := Q.supportTriangulated
  let G := L.germs X U ⟨b, hb⟩ hc
  exact Q.equivalence.symm (nativeProjectorClass Q.duality
    (Q.projection.toDualityFunctor.mapForm A) (G.mapProjectors Q b hb A P) E)

/-- Enlarging the contractible neighborhood leaves the integral class fixed. -/
theorem neighborhoodProjectorClass_mono (U V : Opens X.space.top)
    (hbU : b ∈ U) (hcU : ContractibleSpace U)
    (hbV : b ∈ V) (hcV : ContractibleSpace V) (hUV : U ≤ V) :
    neighborhoodProjectorClass T L X b A P E U hbU hcU =
      neighborhoodProjectorClass T L X b A P E V hbV hcV := by
  let Q := L.localize X U ⟨b, hbU⟩ hcU
  let Q' := L.localize X V ⟨b, hbV⟩ hcV
  letI := Q.supportTriangulated
  letI := Q'.supportTriangulated
  exact refinedProjectorClass_inverse T X.space U V hUV Q Q'
    (L.germs X U ⟨b, hbU⟩ hcU) (L.germs X V ⟨b, hbV⟩ hcV) b hbU A P E

/-- Any two contractible neighborhoods produce the same integral projector
class, by passing to a common smaller basis member. -/
theorem neighborhoodProjectorClass_independent (U V : Opens X.space.top)
    (hbU : b ∈ U) (hcU : ContractibleSpace U)
    (hbV : b ∈ V) (hcV : ContractibleSpace V) :
    neighborhoodProjectorClass T L X b A P E U hbU hcU =
      neighborhoodProjectorClass T L X b A P E V hbV hcV := by
  obtain ⟨W, hW, hbW, hWUV, hcW⟩ := X.basis b (U ∩ V)
    (U.isOpen.inter V.isOpen) ⟨hbU, hbV⟩
  let O : Opens X.space.top := ⟨W, hW⟩
  have hOU : O ≤ U := fun _ hx => (hWUV hx).1
  have hOV : O ≤ V := fun _ hx => (hWUV hx).2
  exact (neighborhoodProjectorClass_mono T L X b A P E O U hbW hcW hbU hcU hOU).symm.trans
    (neighborhoodProjectorClass_mono T L X b A P E O V hbW hcW hbV hcV hOV)

variable {p : ℕ} [Fact p.Prime] (C : Chart j p) (t : C(C.Orbit, X.space.top))
  (S : SpectralData T C X.space t)

/-- The fixed chart class can be computed using any contractible neighborhood
of the image of infinity. -/
theorem liftedClass_eq_neighborhoodProjectorClass (E : Set (CommGroup.primaryComponent Circle p))
    (U : Opens X.space.top) (hb : t C.infinity ∈ U) (hc : ContractibleSpace U) :
    liftedClass T L C X t S E =
      neighborhoodProjectorClass T L X (t C.infinity) (totalForm T C X.space t)
        S.projectors E U hb hc := by
  change neighborhoodProjectorClass T L X (t C.infinity) (totalForm T C X.space t)
      S.projectors E (neighborhood X (t C.infinity)) (mem_neighborhood X (t C.infinity))
      (neighborhood_contractible X (t C.infinity)) = _
  exact neighborhoodProjectorClass_independent T L X (t C.infinity) (totalForm T C X.space t)
    S.projectors E _ U _ _ hb hc

end

end Submission.Lib.HS304CharacterRefinement
