import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The full local inclusion sends the defined native projector to its
pinned ambient conjugate. -/
theorem nativeProjector_map {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (planeCoefficientMap T)]
    [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeProjector T C X t E) =
      (orbitToNativeIso T C X t).inv ≫ ambientOrbitProjector T C X t E ≫
        (orbitToNativeIso T C X t).hom := by
  exact (localInclusion (T.localData (puncture X (t C.infinity)))).map_preimage _

private theorem conjugate_intertwines {D : Type*} [Category* D] {A B : D}
    (e : A ≅ B) (P Q u : A ⟶ A) (h : P ≫ u = u ≫ Q) :
    (e.inv ≫ P ≫ e.hom) ≫ (e.inv ≫ u ≫ e.hom) =
      (e.inv ≫ u ≫ e.hom) ≫ (e.inv ≫ Q ≫ e.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc P u, h, Category.assoc]

/-- Conjugacy of the exact ambient projectors passes through the full
local inclusion and the canonical orbit-to-native comparison. -/
theorem nativeProjector_conjugacy {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (δ : CommGroup.primaryComponent Circle p)
    (f : (spectralForm T C X t).obj ⟶ (spectralForm T C X t).obj)
    (u : (restriction T X (t C.infinity)).obj (C.orbitObject X t) ⟶
      (restriction T X (t C.infinity)).obj (C.orbitObject X t))
    (hf : (localInclusion (T.localData (puncture X (t C.infinity)))).map f =
      (orbitToNativeIso T C X t).inv ≫ u ≫ (orbitToNativeIso T C X t).hom)
    (hu : ∀ E : Set (CommGroup.primaryComponent Circle p),
      ambientOrbitProjector T C X t ((fun z => δ * z) '' E) ≫ u =
        u ≫ ambientOrbitProjector T C X t E)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t ((fun z => δ * z) '' E) ≫ f =
      f ≫ nativeProjector T C X t E := by
  apply (localInclusion (T.localData (puncture X (t C.infinity)))).map_injective
  simpa only [Functor.map_comp, nativeProjector_map, hf] using
    conjugate_intertwines (orbitToNativeIso T C X t)
      (ambientOrbitProjector T C X t ((fun z => δ * z) '' E))
      (ambientOrbitProjector T C X t E) u (hu E)

/-- Only the native isometry and its precise ambient formula remain after
the sheaf conjugacy has been proved. The supplied spectral family is pinned. -/
theorem spectralData_conjugacy_of_ambient {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    (S : SpectralData T C X t) (δ : CommGroup.primaryComponent Circle p)
    (f : (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)).Isometry
        (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
          (spectralForm T C X t)))
    (u : (restriction T X (t C.infinity)).obj (C.orbitObject X t) ⟶
      (restriction T X (t C.infinity)).obj (C.orbitObject X t))
    (hf : letI := S.planeIso; letI := S.orbitIso; letI := S.collapseIso
      (localInclusion (T.localData (puncture X (t C.infinity)))).map f.iso.hom =
        (orbitToNativeIso T C X t).inv ≫ u ≫ (orbitToNativeIso T C X t).hom)
    (hu : ∀ E : Set (CommGroup.primaryComponent Circle p),
      ambientOrbitProjector T C X t ((fun z => δ * z) '' E) ≫ u =
        u ≫ ambientOrbitProjector T C X t E)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    S.projectors.projector ((fun z => δ * z) '' E) ≫ f.iso.hom =
      f.iso.hom ≫ S.projectors.projector E := by
  letI := S.planeIso
  letI := S.orbitIso
  letI := S.collapseIso
  have hD : S.projectors.projector ((fun z => δ * z) '' E) =
      nativeProjector T C X t ((fun z => δ * z) '' E) := S.projector_eq _
  have hE : S.projectors.projector E = nativeProjector T C X t E := S.projector_eq E
  exact (congrArg (fun a => a ≫ f.iso.hom) hD).trans
    ((nativeProjector_conjugacy T C X t δ f.iso.hom u hf hu E).trans
      (congrArg (fun a => f.iso.hom ≫ a) hE.symm))

end
end Submission.Obl.hs304_sheet_projector_conjugacy
