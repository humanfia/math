import Submission.Obl.hs304_simplicial_tensor_homology_congruence.CylinderChainMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open CategoryTheory.Limits
open scoped Simplicial

namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence

abbrev rationalMoore := normalizedMooreComplex (ModuleCat.{0} ℚ)

local instance rationalMooreFull : rationalMoore.Full := by
  change (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℚ)).functor.Full
  infer_instance

local instance rationalMooreFaithful : rationalMoore.Faithful := by
  change (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℚ)).functor.Faithful
  infer_instance

variable {X Y : SimplicialObject (ModuleCat.{0} ℚ)} {f g : X ⟶ Y}
variable (H : Homotopy (rationalAF.map f) (rationalAF.map g))

/-- Lift the interval chain map through the Dold--Kan equivalence. -/
def cylinderSimplicialMap : linearCylinder X ⟶ Y :=
  rationalMoore.preimage (inclusionOfMooreComplexMap (linearCylinder X) ≫
    cylinderChainMap H ≫ DoldKan.PInftyToNormalizedMooreComplex Y)

lemma cylinderSimplicialMap_endpoint (b : Fin 2) (k : X ⟶ Y)
    (hk : rationalAF.map (cylinderEndpoint X b) ≫ cylinderChainMap H = rationalAF.map k) :
    cylinderEndpoint X b ≫ cylinderSimplicialMap H = k := by
  apply rationalMoore.map_injective
  simp only [Functor.map_comp, cylinderSimplicialMap, Functor.map_preimage]
  have hn (a : X ⟶ linearCylinder X) :
      rationalMoore.map a ≫ inclusionOfMooreComplexMap (linearCylinder X) =
        inclusionOfMooreComplexMap X ≫ rationalAF.map a :=
    (inclusionOfMooreComplex (ModuleCat.{0} ℚ)).naturality a
  have hk' : rationalMoore.map k ≫ inclusionOfMooreComplexMap Y =
      inclusionOfMooreComplexMap X ≫ rationalAF.map k :=
    (inclusionOfMooreComplex (ModuleCat.{0} ℚ)).naturality k
  calc
    _ = (rationalMoore.map (cylinderEndpoint X b) ≫
        inclusionOfMooreComplexMap (linearCylinder X)) ≫
          cylinderChainMap H ≫ DoldKan.PInftyToNormalizedMooreComplex Y := by
      simp only [Category.assoc]
    _ = (inclusionOfMooreComplexMap X ≫ rationalAF.map (cylinderEndpoint X b)) ≫
          cylinderChainMap H ≫ DoldKan.PInftyToNormalizedMooreComplex Y := by rw [hn]
    _ = inclusionOfMooreComplexMap X ≫ rationalAF.map k ≫
          DoldKan.PInftyToNormalizedMooreComplex Y := by
      rw [Category.assoc, ← Category.assoc (rationalAF.map (cylinderEndpoint X b))
        (cylinderChainMap H) (DoldKan.PInftyToNormalizedMooreComplex Y), hk]
    _ = (rationalMoore.map k ≫ inclusionOfMooreComplexMap Y) ≫
          DoldKan.PInftyToNormalizedMooreComplex Y := by
      rw [hk']
      simp only [Category.assoc]
    _ = rationalMoore.map k := by
      have hi : inclusionOfMooreComplexMap Y ≫ DoldKan.PInftyToNormalizedMooreComplex Y =
          𝟙 (rationalMoore.obj Y) := (DoldKan.splitMonoInclusionOfMooreComplexMap Y).id
      rw [Category.assoc, hi, Category.comp_id]

/-- The converse to simplicial chain-homotopy invariance for rational modules.
The construction uses only the interval Alexander--Whitney formula and Dold--Kan. -/
def simplicialHomotopyOfChainHomotopy : SimplicialObject.Homotopy f g := by
  have h₀ : cylinderEndpoint X 0 ≫ cylinderSimplicialMap H = f :=
    cylinderSimplicialMap_endpoint H 0 f (cylinderChainMap_endpoint_zero H)
  have h₁ : cylinderEndpoint X 1 ≫ cylinderSimplicialMap H = g :=
    cylinderSimplicialMap_endpoint H 1 g (cylinderChainMap_endpoint_one H)
  simpa only [h₀, h₁] using (cylinderHomotopy X).postcomp (cylinderSimplicialMap H)

end Submission.Obl.hs304_simplicial_tensor_homology_congruence
