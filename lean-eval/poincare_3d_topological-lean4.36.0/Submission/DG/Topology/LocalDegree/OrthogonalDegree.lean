-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/SphereAntipodal.lean, DifferentialGeometry/Topology/LocalDegree/ReflectionDegree.lean, DifferentialGeometry/Topology/LocalDegree/OrthogonalDegree.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.Reduced.MayerVietorisNaturality
import Submission.DG.Topology.LocalDegree.SphereDegree
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Submission.DG.Topology.LocalDegree.LinearSphere
import Mathlib.Basic.Sign.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereAntipodal.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
namespace DifferentialGeometry.LocalDegree
open DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E]


def unitSphereAntipodal (E : Type u) [NormedAddCommGroup E] :
    C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1) :=
  ⟨fun x ↦ -x, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩


@[simp]
theorem unitSphereAntipodal_apply (x : Metric.sphere (0 : E) 1) :
    unitSphereAntipodal E x = -x := rfl


@[simp]
theorem unitSphereAntipodal_comp_self :
    (unitSphereAntipodal E).comp (unitSphereAntipodal E) =
      ContinuousMap.id (Metric.sphere (0 : E) 1) := by
  ext x
  exact neg_neg x.val

private theorem antipodal_maps_first (v : Metric.sphere (0 : E) 1) :
    Set.MapsTo (unitSphereAntipodal E)
      (poleComplement v : Set (Metric.sphere (0 : E) 1))
      (poleComplement (-v) : Set (Metric.sphere (0 : E) 1)) := by
  intro x hx
  change -x ≠ -v
  change x ≠ v at hx
  intro h
  apply hx
  simpa using congrArg Neg.neg h

private theorem antipodal_maps_second (v : Metric.sphere (0 : E) 1) :
    Set.MapsTo (unitSphereAntipodal E)
      (poleComplement (-v) : Set (Metric.sphere (0 : E) 1))
      (poleComplement v : Set (Metric.sphere (0 : E) 1)) := by
  intro x hx
  change -x ≠ v
  change x ≠ -v at hx
  intro h
  apply hx
  simpa using congrArg Neg.neg h


def poleOverlapAntipodal (v : Metric.sphere (0 : E) 1) :
    TopCat.of (poleIntersection v) ⟶ TopCat.of (poleIntersection v) :=
  relativeSubspaceMap (TopCat.ofHom (unitSphereAntipodal E))
    (fun _ hx ↦ ⟨antipodal_maps_second v hx.2, antipodal_maps_first v hx.1⟩)

variable [InnerProductSpace ℝ E]


theorem poleIntersectionHomotopyEquiv_inv_antipodal (v : Metric.sphere (0 : E) 1) :
    TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun ≫ poleOverlapAntipodal v =
      TopCat.ofHom (unitSphereAntipodal (ℝ ∙ (v : E))ᗮ) ≫
        TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun := by
  ext x
  change -(((poleIntersectionHomotopyEquiv v).symm x).val : E) =
    (((poleIntersectionHomotopyEquiv v).symm (-x)).val : E)
  rw [poleIntersectionHomotopyEquiv_symm_apply, poleIntersectionHomotopyEquiv_symm_apply]
  rfl

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem poleIntersectionHomologyIso_antipodal (v : Metric.sphere (0 : E) 1) (n : ℕ) :
    reducedSingularHomologyMap R (poleOverlapAntipodal v) n ≫
      (reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n).hom =
    (reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n).hom ≫
      reducedSingularHomologyMap R (TopCat.ofHom (unitSphereAntipodal (ℝ ∙ (v : E))ᗮ)) n := by
  let e : reducedSingularHomology R (TopCat.of (poleIntersection v)) n ≅
      reducedSingularHomology R (TopCat.of (EquatorialSphere v)) n :=
    reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n
  have hh := congrArg (fun g ↦ reducedSingularHomologyMap R g n) (poleIntersectionHomotopyEquiv_inv_antipodal v)
  simp only [reducedSingularHomologyMap_comp] at hh
  change e.inv ≫ reducedSingularHomologyMap R (poleOverlapAntipodal v) n =
    reducedSingularHomologyMap R (TopCat.ofHom (unitSphereAntipodal (ℝ ∙ (v : E))ᗮ)) n ≫ e.inv at hh
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (_ ≫ e.hom) = e.inv ≫ (e.hom ≫ _)
  rw [← Category.assoc, hh, Category.assoc, e.inv_hom_id, Category.comp_id,
    ← Category.assoc, e.inv_hom_id, Category.id_comp]

private theorem poleCover (v : Metric.sphere (0 : E) 1) : ∀ x : Metric.sphere (0 : E) 1,
    x ∈ (poleComplement v : Set (Metric.sphere (0 : E) 1)) ∨
      x ∈ (poleComplement (-v) : Set (Metric.sphere (0 : E) 1)) := by
  intro x
  have h : x ∈ (poleComplement v ⊔ poleComplement (-v)) := by
    rw [poleComplement_sup]
    trivial
  exact h

theorem reducedConnectingMap_of_coverExchange {X : TopCat.{u}} {s t : Set X} (f : X ⟶ X)
    (hs : Set.MapsTo f s t) (ht : Set.MapsTo f t s)
    (hsO : IsOpen s) (htO : IsOpen t) (hc : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    reducedSingularHomologyMap R f (n + 1) ≫
        reducedMayerVietorisConnectingMap R X s t hsO htO hc n =
      -(reducedMayerVietorisConnectingMap R X s t hsO htO hc n ≫
        reducedSingularHomologyMap R
          (relativeSubspaceMap f (show Set.MapsTo f (s ∩ t) (s ∩ t) from
            fun _ hx ↦ ⟨ht hx.2, hs hx.1⟩)) n) := by
  have h := reducedMayerVietorisConnectingMap_naturality R f hs ht hsO htO hc
    htO hsO (fun x ↦ (hc x).symm) n
  rw [reducedMayerVietorisConnectingMap_swap R X s t hsO htO hc n] at h
  have hh := congrArg (fun g ↦ g ≫ reducedSingularHomologyMap R
    (twoCoverIntersectionSwap X t s) n) h
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
    ← reducedSingularHomologyMap_comp, twoCoverIntersectionSwap_comp,
    reducedSingularHomologyMap_id, Category.comp_id] at hh
  exact neg_eq_iff_eq_neg.mp hh


theorem sphereEquatorReducedHomologyIso_antipodal (v : Metric.sphere (0 : E) 1) (n : ℕ) :
    reducedSingularHomologyMap R (TopCat.ofHom (unitSphereAntipodal E)) (n + 1) ≫
      (sphereEquatorReducedHomologyIso R v n).hom =
    -((sphereEquatorReducedHomologyIso R v n).hom ≫
      reducedSingularHomologyMap R (TopCat.ofHom (unitSphereAntipodal (ℝ ∙ (v : E))ᗮ)) n) := by
  have hs := contractibleSpace_poleComplement v
  have ht := contractibleSpace_poleComplement (-v)
  have h := reducedConnectingMap_of_coverExchange R (TopCat.ofHom (unitSphereAntipodal E))
    (antipodal_maps_first v) (antipodal_maps_second v)
    (poleComplement v).isOpen (poleComplement (-v)).isOpen (poleCover v) n
  rw [reducedMayerVietorisConnectingMap_eq_iso] at h
  change _ ≫ (_ ≫ _) = -((_ ≫ _) ≫ _)
  rw [← Category.assoc, h, Preadditive.neg_comp, Category.assoc]
  have hh := poleIntersectionHomologyIso_antipodal R v n
  have hhh := congrArg (fun f ↦
    (reducedMayerVietorisConnectingIso R (TopCat.of (Metric.sphere (0 : E) 1))
      (poleComplement v : Set (Metric.sphere (0 : E) 1))
      (poleComplement (-v) : Set (Metric.sphere (0 : E) 1))
      (poleComplement v).isOpen (poleComplement (-v)).isOpen (poleCover v) n).hom ≫ f) hh
  simpa only [Category.assoc] using! congrArg Neg.neg hhh

theorem equatorialSphereHomeomorph_antipodal {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ)
    [Fact (Module.finrank ℝ E = d + 1)] (v : Metric.sphere (0 : E) 1) :
    TopCat.ofHom (unitSphereAntipodal (ℝ ∙ (v : E))ᗮ) ≫
        TopCat.ofHom (equatorialSphereHomeomorph d v).toHomotopyEquiv.toFun =
      TopCat.ofHom (equatorialSphereHomeomorph d v).toHomotopyEquiv.toFun ≫
        TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin d))) := by
  ext x : 2
  change (OrthonormalBasis.fromOrthogonalSpanSingleton d
    (ne_zero_of_mem_unit_sphere v)).repr (-x.val) =
      -(OrthonormalBasis.fromOrthogonalSpanSingleton d
        (ne_zero_of_mem_unit_sphere v)).repr x.val
  exact map_neg _ _

theorem euclideanSphereReducedHomologySuccIso_antipodal {k : Type} [Ring k] (R : ModuleCat k)
    (d n : ℕ) :
    reducedSingularHomologyMap R
        (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin (d + 1))))) (n + 1) ≫
      (euclideanSphereReducedHomologySuccIso R d n).hom =
    -((euclideanSphereReducedHomologySuccIso R d n).hom ≫
      reducedSingularHomologyMap R
        (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin d)))) n) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
  have hh := congrArg (fun f ↦ reducedSingularHomologyMap R f n)
    (equatorialSphereHomeomorph_antipodal d (euclideanNorth d))
  simp only [reducedSingularHomologyMap_comp] at hh
  change _ ≫ (_ ≫ _) = -((_ ≫ _) ≫ _)
  rw [← Category.assoc, sphereEquatorReducedHomologyIso_antipodal,
    Preadditive.neg_comp, Category.assoc]
  have hhh := congrArg (fun f ↦ (sphereEquatorReducedHomologyIso R (euclideanNorth d) n).hom ≫ f) hh
  simpa only [Category.assoc] using! congrArg Neg.neg hhh


theorem euclideanZeroSphereHomeomorphReal_antipodal :
    TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin 1))) ≫
        TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun =
      TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun ≫
        TopCat.ofHom zeroSphereAntipodal := by
  ext x
  change (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm (-x.val) =
      -(OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm x.val
  exact (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm.toLinearEquiv.map_neg x.val


theorem euclideanSphereDegree_antipodal_zero :
    euclideanSphereDegree (unitSphereAntipodal (EuclideanSpace ℝ (Fin 1))) = -1 := by
  have h := congrArg (fun f ↦ reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) f 0)
    euclideanZeroSphereHomeomorphReal_antipodal
  simp only [reducedSingularHomologyMap_comp] at h
  change euclideanZeroSphereReducedHomologyEquiv _ = -1
  rw [euclideanZeroSphereReducedHomologyEquiv_apply]
  change zeroSphereReducedEquiv (realZeroSphereReducedHomologyEquiv
    ((reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin 1)))) 0 ≫
     reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0)
        (euclideanSphereTopGenerator 0))) = -1
  rw [h]
  change zeroSphereReducedEquiv (realZeroSphereReducedHomologyEquiv
    (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom zeroSphereAntipodal) 0 _)) = -1
  rw [realZeroSphereReducedHomologyEquiv_map]
  have hh := congrArg (fun c ↦ zeroSphereReducedEquiv (zeroSphereReducedMap zeroSphereAntipodal c))
    euclideanSphereTopGenerator_zero_comparison
  exact hh.trans zeroSphereDegree_antipodal


theorem euclideanSphereDegree_antipodal_succ (d : ℕ) :
    euclideanSphereDegree (unitSphereAntipodal (EuclideanSpace ℝ (Fin ((d + 1) + 1)))) =
      -euclideanSphereDegree (unitSphereAntipodal (EuclideanSpace ℝ (Fin (d + 1)))) := by
  change euclideanSphereTopReducedHomologyEquiv (d + 1) _ = _
  rw [euclideanSphereTopReducedHomologyEquiv_succ]
  change euclideanSphereTopReducedHomologyEquiv d
    ((reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin ((d + 1) + 1))))) (d + 1) ≫
      (euclideanSphereReducedHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom)
        (euclideanSphereTopGenerator (d + 1))) = _
  rw [euclideanSphereReducedHomologySuccIso_antipodal]
  change euclideanSphereTopReducedHomologyEquiv d
    (-reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin (d + 1))))) d
        ((euclideanSphereReducedHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom
          (euclideanSphereTopGenerator (d + 1)))) = _
  rw [map_neg, euclideanSphereTopGenerator_connecting]
  rfl


theorem euclideanSphereDegree_antipodal (d : ℕ) :
    euclideanSphereDegree (unitSphereAntipodal (EuclideanSpace ℝ (Fin (d + 1)))) =
      (-1 : ℤ) ^ (d + 1) := by
  induction d with
  | zero => simpa using euclideanSphereDegree_antipodal_zero
  | succ d hd =>
    rw [euclideanSphereDegree_antipodal_succ, hd]
    simpa only [mul_neg_one] using (pow_succ (-1 : ℤ) (d + 1)).symm

theorem euclideanSphereAntipodal_generator (d : ℕ) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (unitSphereAntipodal (EuclideanSpace ℝ (Fin (d + 1))))) d
          (euclideanSphereTopGenerator d) =
      ((-1 : ℤ) ^ (d + 1)) • euclideanSphereTopGenerator d := by
  rw [euclideanSphereDegree_generator, euclideanSphereDegree_antipodal]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereAntipodal.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/ReflectionDegree.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open Metric Submodule
noncomputable section
universe u
namespace DifferentialGeometry.LocalDegree
open DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E]

section Normed
variable [NormedSpace ℝ E]


theorem linearSphereMap_linearIsometryEquiv_apply (A : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) :
    (linearSphereMap A.toContinuousLinearEquiv x : E) = A x := by
  rw [linearSphereMap_apply]
  change ‖A x‖⁻¹ • A x = A x
  rw [A.norm_map, norm_eq_of_mem_sphere x]
  simp

end Normed

variable [InnerProductSpace ℝ E]

def unitSphereReflection (v : E) : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  linearSphereMap ((ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv)


@[simp]
theorem unitSphereReflection_apply (v : E) (x : sphere (0 : E) 1) :
    (unitSphereReflection v x : E) = (ℝ ∙ v)ᗮ.reflection x :=
  linearSphereMap_linearIsometryEquiv_apply _ x


@[simp]
theorem unitSphereReflection_normal (v : sphere (0 : E) 1) :
    unitSphereReflection (v : E) v = -v := by
  apply Subtype.ext
  rw [unitSphereReflection_apply]
  exact reflection_orthogonalComplement_singleton_eq_neg (𝕜 := ℝ) (v : E)


theorem unitSphereReflection_injective (v : E) : Function.Injective (unitSphereReflection v) := by
  intro x y h
  apply Subtype.ext
  apply (ℝ ∙ v)ᗮ.reflection.injective
  simpa only [unitSphereReflection_apply] using congrArg Subtype.val h

private theorem reflection_maps_first (v : sphere (0 : E) 1) :
    Set.MapsTo (unitSphereReflection (v : E))
      (poleComplement v : Set (sphere (0 : E) 1))
      (poleComplement (-v) : Set (sphere (0 : E) 1)) := by
  intro x hx
  change unitSphereReflection (v : E) x ≠ -v
  intro h
  exact hx (unitSphereReflection_injective (v : E) (h.trans (unitSphereReflection_normal v).symm))

private theorem reflection_maps_second (v : sphere (0 : E) 1) :
    Set.MapsTo (unitSphereReflection (v : E))
      (poleComplement (-v) : Set (sphere (0 : E) 1))
      (poleComplement v : Set (sphere (0 : E) 1)) := by
  intro x hx
  have hv : unitSphereReflection (v : E) (-v) = v := by
    apply Subtype.ext
    rw [unitSphereReflection_apply]
    change (ℝ ∙ (v : E))ᗮ.reflection (-(v : E)) = (v : E)
    rw [map_neg, reflection_orthogonalComplement_singleton_eq_neg (𝕜 := ℝ), neg_neg]
  change unitSphereReflection (v : E) x ≠ v
  intro h
  exact hx (unitSphereReflection_injective (v : E) (h.trans hv.symm))


def poleOverlapReflection (v : sphere (0 : E) 1) :
    TopCat.of (poleIntersection v) ⟶ TopCat.of (poleIntersection v) :=
  relativeSubspaceMap (TopCat.ofHom (unitSphereReflection (v : E)))
    (fun _ hx => ⟨reflection_maps_second v hx.2, reflection_maps_first v hx.1⟩)


theorem poleIntersectionHomotopyEquiv_inv_reflection (v : sphere (0 : E) 1) :
    TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun ≫ poleOverlapReflection v =
      TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun := by
  ext x
  change (unitSphereReflection (v : E) ((poleIntersectionHomotopyEquiv v).symm x).val : E) =
    (((poleIntersectionHomotopyEquiv v).symm x).val : E)
  rw [unitSphereReflection_apply, poleIntersectionHomotopyEquiv_symm_apply]
  exact reflection_mem_subspace_eq_self x.val.property

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem poleOverlapReflection_reducedHomologyMap (v : sphere (0 : E) 1) (n : ℕ) :
    reducedSingularHomologyMap R (poleOverlapReflection v) n = 𝟙 _ := by
  let e : reducedSingularHomology R (TopCat.of (poleIntersection v)) n ≅
      reducedSingularHomology R (TopCat.of (EquatorialSphere v)) n :=
    reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n
  apply (cancel_epi e.inv).mp
  have h := congrArg (fun f => reducedSingularHomologyMap R f n)
    (poleIntersectionHomotopyEquiv_inv_reflection v)
  simp only [reducedSingularHomologyMap_comp] at h
  exact h.trans (Category.comp_id e.inv).symm

private theorem reflection_poleCover (v : sphere (0 : E) 1) :
    ∀ x : sphere (0 : E) 1,
      x ∈ (poleComplement v : Set (sphere (0 : E) 1)) ∨
      x ∈ (poleComplement (-v) : Set (sphere (0 : E) 1)) := by
  intro x
  have h : x ∈ (poleComplement v ⊔ poleComplement (-v)) := by
    rw [poleComplement_sup]
    trivial
  exact h


theorem sphereEquatorReducedHomologyIso_reflection (v : sphere (0 : E) 1) (n : ℕ) :
    reducedSingularHomologyMap R (TopCat.ofHom (unitSphereReflection (v : E))) (n + 1) ≫
        (sphereEquatorReducedHomologyIso R v n).hom =
      -(sphereEquatorReducedHomologyIso R v n).hom := by
  have hs := contractibleSpace_poleComplement v
  have ht := contractibleSpace_poleComplement (-v)
  have h := reducedConnectingMap_of_coverExchange R
    (TopCat.ofHom (unitSphereReflection (v : E)))
    (reflection_maps_first v) (reflection_maps_second v)
    (poleComplement v).isOpen (poleComplement (-v)).isOpen (reflection_poleCover v) n
  rw [reducedMayerVietorisConnectingMap_eq_iso] at h
  change _ ≫ (_ ≫ _) = -(_ ≫ _)
  rw [← Category.assoc, h, Preadditive.neg_comp, Category.assoc]
  let e : reducedSingularHomology R (TopCat.of (poleIntersection v)) n ≅
      reducedSingularHomology R (TopCat.of (EquatorialSphere v)) n :=
    reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n
  have hh := congrArg (fun f =>
    (reducedMayerVietorisConnectingIso R (TopCat.of (sphere (0 : E) 1))
      (poleComplement v : Set (sphere (0 : E) 1))
      (poleComplement (-v) : Set (sphere (0 : E) 1))
      (poleComplement v).isOpen (poleComplement (-v)).isOpen (reflection_poleCover v) n).hom ≫
      (f ≫ e.hom))
    (poleOverlapReflection_reducedHomologyMap R v n)
  simpa only [Category.id_comp] using! congrArg Neg.neg hh

theorem unitSphereReflection_reducedHomologyMap_succ (v : sphere (0 : E) 1) (n : ℕ) :
    reducedSingularHomologyMap R (TopCat.ofHom (unitSphereReflection (v : E))) (n + 1) =
      -𝟙 _ := by
  apply (cancel_mono (sphereEquatorReducedHomologyIso R v n).hom).mp
  rw [sphereEquatorReducedHomologyIso_reflection, Preadditive.neg_comp, Category.id_comp]


theorem euclideanSphereDegree_reflection_unit {d : ℕ} (v : EuclideanSphere d) :
    euclideanSphereDegree (unitSphereReflection (v : EuclideanSpace ℝ (Fin (d + 1)))) = -1 := by
  cases d with
  | zero =>
    have hspan : ℝ ∙ (v : EuclideanSpace ℝ (Fin 1)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere v)]
        simp)
    have heq : unitSphereReflection (v : EuclideanSpace ℝ (Fin 1)) =
        unitSphereAntipodal (EuclideanSpace ℝ (Fin 1)) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      simp only [unitSphereReflection_apply, hspan, top_orthogonal_eq_bot, reflection_bot]
      rfl
    rw [heq, euclideanSphereDegree_antipodal_zero]
  | succ d =>
    unfold euclideanSphereDegree
    rw [unitSphereReflection_reducedHomologyMap_succ]
    change euclideanSphereTopReducedHomologyEquiv (d + 1)
      (-euclideanSphereTopGenerator (d + 1)) = -1
    rw [map_neg, euclideanSphereTopReducedHomologyEquiv_generator]


theorem euclideanSphereDegree_reflection {d : ℕ}
    (v : EuclideanSpace ℝ (Fin (d + 1))) (hv : v ≠ 0) :
    euclideanSphereDegree (unitSphereReflection v) = -1 := by
  let p : EuclideanSphere d := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hspan : ℝ ∙ (p : EuclideanSpace ℝ (Fin (d + 1))) = ℝ ∙ v :=
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
  have h := euclideanSphereDegree_reflection_unit p
  simpa only [unitSphereReflection, hspan] using h

theorem euclideanSphereDegree_hyperplaneReflection {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : Module.finrank ℝ Kᗮ = 1) :
    euclideanSphereDegree (linearSphereMap K.reflection.toContinuousLinearEquiv) = -1 := by
  let b := Module.finBasisOfFinrankEq ℝ Kᗮ hK
  have hv : ((b 0 : Kᗮ) : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    intro hz
    exact b.ne_zero 0 (Subtype.ext hz)
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hK (b 0).property hv
  have hplane : K = (ℝ ∙ ((b 0 : Kᗮ) : EuclideanSpace ℝ (Fin (d + 1))))ᗮ := by
    rw [← hspan, K.orthogonal_orthogonal]
  exact (congrArg (fun L : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) =>
    euclideanSphereDegree (linearSphereMap L.reflection.toContinuousLinearEquiv)) hplane).trans
      (euclideanSphereDegree_reflection _ hv)


@[simp]
theorem unitSphereReflection_zero :
    unitSphereReflection (0 : E) = ContinuousMap.id (sphere (0 : E) 1) := by
  ext x
  rw [unitSphereReflection_apply]
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_left]
  simp


theorem euclideanSphereDegree_reflection_zero (d : ℕ) :
    euclideanSphereDegree (unitSphereReflection (0 : EuclideanSpace ℝ (Fin (d + 1)))) = 1 := by
  rw [unitSphereReflection_zero, euclideanSphereDegree_id]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/ReflectionDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/OrthogonalDegree.lean ======
section


set_option autoImplicit false
open Metric Submodule
noncomputable section
namespace DifferentialGeometry.LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem linearSphereMap_linearIsometryEquiv_mul (A B : E ≃ₗᵢ[ℝ] E) :
    linearSphereMap (A * B).toContinuousLinearEquiv =
      (linearSphereMap A.toContinuousLinearEquiv).comp
        (linearSphereMap B.toContinuousLinearEquiv) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, linearSphereMap_linearIsometryEquiv_apply]
  rfl


theorem linearSphereMap_linearIsometryEquiv_one :
    linearSphereMap (1 : E ≃ₗᵢ[ℝ] E).toContinuousLinearEquiv =
      ContinuousMap.id (sphere (0 : E) 1) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rw [linearSphereMap_linearIsometryEquiv_apply]
  rfl

variable {d : ℕ}

private theorem reflection_degree_eq_det_sign
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSphereDegree (unitSphereReflection v) =
      (SignType.sign (LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap) : ℤ) := by
  rw [Submodule.det_reflection, orthogonal_orthogonal]
  by_cases hv : v = 0
  · subst v
    rw [show ℝ ∙ (0 : EuclideanSpace ℝ (Fin (d + 1))) = ⊥ from
      span_singleton_eq_bot.mpr rfl]
    simp
  · rw [finrank_span_singleton hv, pow_one, euclideanSphereDegree_reflection v hv]
    norm_num

private theorem orthogonal_det_mul
    (A B : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    LinearMap.det (A * B).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap := by
  change LinearMap.det (A.toLinearMap * B.toLinearMap) = _
  exact map_mul LinearMap.det _ _

theorem euclideanSphereDegree_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSphereDegree (linearSphereMap A.toContinuousLinearEquiv) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) := by
  obtain ⟨l, hlength, rfl⟩ := A.reflections_generate_dim
  clear hlength
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, linearSphereMap_linearIsometryEquiv_one,
      euclideanSphereDegree_id]
    change (1 : ℤ) = (SignType.sign (LinearMap.det (1 : _ →ₗ[ℝ] _)) : ℤ)
    simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, linearSphereMap_linearIsometryEquiv_mul,
      euclideanSphereDegree_comp, orthogonal_det_mul, sign_mul, SignType.coe_mul]
    change euclideanSphereDegree (unitSphereReflection v) * _ = _
    rw [reflection_degree_eq_det_sign, ih]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/OrthogonalDegree.lean ======
