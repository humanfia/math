-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Local/Translation.lean, DifferentialGeometry/Topology/Homology/Local/NeighborhoodGenerator.lean, DifferentialGeometry/Topology/Homology/Local/OpenGenerator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.Local.Generator

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Translation.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
namespace DifferentialGeometry.Homology
universe u


def localTranslationHomologyIso (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (p : G) {k : Type u} [Ring k] (R : ModuleCat.{u} k) (n : ℕ) :
    relativeHomology (TopCat.of G) ({p}ᶜ : Set G) R n ≅
      relativeHomology (TopCat.of G) ({0}ᶜ : Set G) R n :=
  relativeHomologyIso (X := TopCat.of G) (Y := TopCat.of G) R (Homeomorph.subRight p)
    (s := ({p}ᶜ : Set G)) (t := ({0}ᶜ : Set G))
    (fun y => by change y ≠ p ↔ y - p ≠ 0; exact sub_ne_zero.symm) n


@[simp]
theorem localTranslationHomologyIso_hom (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (p : G) {k : Type u} [Ring k] (R : ModuleCat.{u} k) (n : ℕ) :
    (localTranslationHomologyIso G p R n).hom =
      relativeHomologyMap R (X := TopCat.of G) (Y := TopCat.of G)
        (s := ({p}ᶜ : Set G)) (t := ({0}ᶜ : Set G))
        (TopCat.ofHom (⟨fun y => y-p,continuous_id.sub continuous_const⟩ : C(G,G)))
        (fun _ hy => sub_ne_zero.mpr hy) n := rfl


@[simp]
theorem localTranslationHomologyIso_zero (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {k : Type u} [Ring k] (R : ModuleCat.{u} k) (n : ℕ) :
    localTranslationHomologyIso G 0 R n = Iso.refl _ := by
  apply Iso.ext
  rw [localTranslationHomologyIso_hom]
  have he : TopCat.ofHom (⟨fun y : G => y-0,continuous_id.sub continuous_const⟩ : C(G,G)) =
      𝟙 (TopCat.of G) := by ext y; simp
  have hc := relativeChainMap_congr R (s := ({0}ᶜ : Set G)) (t := ({0}ᶜ : Set G))
    (fun _ hy => sub_ne_zero.mpr hy) (fun _ hy => hy) he
  exact (congrArg (_root_.HomologicalComplex.homologyFunctor (ModuleCat.{u} k)
    (ComplexShape.down ℕ) n).map hc).trans (relativeHomologyMap_id R n)

variable {d : ℕ}

def euclideanLocalGeneratorAt (p : EuclideanSpace ℝ (Fin (d + 1))) :
    relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ModuleCat.of ℤ ℤ) (d + 1) :=
  (localTranslationHomologyIso _ p (ModuleCat.of ℤ ℤ) (d + 1)).inv (euclideanLocalGenerator d)


theorem euclideanLocalGeneratorAt_translate (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (localTranslationHomologyIso _ p (ModuleCat.of ℤ ℤ) (d + 1)).hom (euclideanLocalGeneratorAt p) =
      euclideanLocalGenerator d :=
  congrArg (fun g => g (euclideanLocalGenerator d))
    (localTranslationHomologyIso _ p (ModuleCat.of ℤ ℤ) (d + 1)).inv_hom_id


theorem euclideanLocalGeneratorAt_ne_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanLocalGeneratorAt p ≠ 0 := by
  intro h
  have hh := congrArg (localTranslationHomologyIso _ p (ModuleCat.of ℤ ℤ) (d + 1)).hom h
  rw [euclideanLocalGeneratorAt_translate,map_zero] at hh
  exact euclideanLocalGenerator_ne_zero d hh

@[simp]
theorem euclideanLocalGeneratorAt_zero (d : ℕ) :
    euclideanLocalGeneratorAt (0 : EuclideanSpace ℝ (Fin (d + 1))) = euclideanLocalGenerator d := by
  simp [euclideanLocalGeneratorAt]
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Translation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/NeighborhoodGenerator.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
namespace DifferentialGeometry.Homology
variable {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
  (U : Set (EuclideanSpace ℝ (Fin n))) (hp : p ∈ U) (hU : IsOpen U)
  [ContractibleSpace U] {k : Type} [Ring k] (A : ModuleCat k)

theorem puncturedNeighborhoodHomologyIso_translation_sphere (q : ℕ) :
    (puncturedNeighborhoodHomologyIso (TopCat.of (EuclideanSpace ℝ (Fin n)))
      U p hp A hU (q + 1)).hom ≫
      (localTranslationHomologyIso _ p A (q + 1)).hom ≫
      (localEuclideanSphereHomologyIso A n q).hom =
    (relativeReducedConnectingIso (TopCat.of U) ({(⟨p,hp⟩ : U)}ᶜ : Set U) A q).hom ≫
      (puncturedNeighborhoodSphereHomologyIso _ p U hp hU A q).hom := by
  let j : TopCat.of U ⟶ TopCat.of (EuclideanSpace ℝ (Fin n)) :=
    TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,EuclideanSpace ℝ (Fin n)))
  let t : TopCat.of (EuclideanSpace ℝ (Fin n)) ⟶ TopCat.of (EuclideanSpace ℝ (Fin n)) :=
    TopCat.ofHom (⟨fun y => y-p,continuous_id.sub continuous_const⟩ :
      C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n)))
  have ht : MapsTo t ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun _ hy => sub_ne_zero.mpr hy
  have hj := puncturedNeighborhood_mapsTo (TopCat.of (EuclideanSpace ℝ (Fin n))) U p hp
  have hm : (puncturedNeighborhoodHomologyIso (TopCat.of (EuclideanSpace ℝ (Fin n)))
      U p hp A hU (q + 1)).hom ≫ (localTranslationHomologyIso _ p A (q + 1)).hom =
      relativeHomologyMap A (j ≫ t) (ht.comp hj) (q + 1) :=
    (relativeHomologyMap_comp A j hj t ht (q + 1)).symm
  rw [← Category.assoc,hm]
  have hn := relativeReducedConnectingIso_naturality A (j ≫ t) (ht.comp hj) q
  have hs : TopCat.ofHom (puncturedNeighborhoodRadialMap _ p U hp) =
      relativeSubspaceMap (j ≫ t) (ht.comp hj) ≫
        TopCat.ofHom (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace ℝ (Fin n))).toFun := by
    rfl
  rw [puncturedNeighborhoodSphereHomologyIso_hom,hs,reducedSingularHomologyMap_comp]
  change _ ≫ ((relativeReducedConnectingIso (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) A q).hom ≫
      reducedSingularHomologyMap A
        (TopCat.ofHom (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace ℝ (Fin n))).toFun) q) = _
  rw [← Category.assoc,← hn,Category.assoc]

variable {d : ℕ}

theorem euclideanBallLocalGenerator_inclusion
    (x : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) (hr : 0 < r) :
    (puncturedNeighborhoodHomologyIso (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
      (ball x r) x (mem_ball_self hr) (ModuleCat.of ℤ ℤ) isOpen_ball (d + 1)).hom
      (euclideanBallLocalGenerator x r hr) = euclideanLocalGeneratorAt x := by
  let _ : ContractibleSpace (ball x r) := (convex_ball x r).contractibleSpace ⟨x,mem_ball_self hr⟩
  apply (ModuleCat.mono_iff_injective
    ((localTranslationHomologyIso _ x (ModuleCat.of ℤ ℤ) (d + 1)).hom ≫
      (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom)).mp inferInstance
  have he := congrArg (fun f => f (euclideanBallLocalGenerator x r hr))
    (puncturedNeighborhoodHomologyIso_translation_sphere x (ball x r) (mem_ball_self hr)
      isOpen_ball (ModuleCat.of ℤ ℤ) d)
  have hs := congrArg (fun f => f (DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator d))
    (localBallSphereHomologyIso _ x r hr (ModuleCat.of ℤ ℤ) d).inv_hom_id
  have ht := congrArg (fun f => f (DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator d))
    (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).inv_hom_id
  change _ = (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom
    ((localTranslationHomologyIso _ x (ModuleCat.of ℤ ℤ) (d + 1)).hom (euclideanLocalGeneratorAt x))
  rw [euclideanLocalGeneratorAt_translate]
  exact he.trans (hs.trans ht.symm)

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/NeighborhoodGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/OpenGenerator.lean ======
section


open CategoryTheory CategoryTheory.Limits Set Metric

noncomputable section

namespace DifferentialGeometry.Homology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Z" => ModuleCat.of ℤ ℤ

def euclideanOpenLocalGenerator {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U) :
    relativeHomology (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) Z (d + 1) :=
  (puncturedNeighborhoodHomologyIso (TopCat.of E) U x hx Z hU (d + 1)).inv
    (euclideanLocalGeneratorAt x)

theorem euclideanOpenLocalGenerator_inclusion {U : Set E}
    (hU : IsOpen U) (x : E) (hx : x ∈ U) :
    (puncturedNeighborhoodHomologyIso (TopCat.of E) U x hx Z hU (d + 1)).hom
      (euclideanOpenLocalGenerator hU x hx) = euclideanLocalGeneratorAt x := by
  exact congrArg (fun g => g (euclideanLocalGeneratorAt x))
    (puncturedNeighborhoodHomologyIso (TopCat.of E) U x hx Z hU (d + 1)).inv_hom_id

theorem euclideanOpenLocalGenerator_ball (x : E) (r : ℝ) (hr : 0 < r) :
    euclideanOpenLocalGenerator isOpen_ball x (mem_ball_self hr) =
      euclideanBallLocalGenerator x r hr := by
  apply (ModuleCat.mono_iff_injective
    (puncturedNeighborhoodHomologyIso (TopCat.of E) (ball x r) x
      (mem_ball_self hr) Z isOpen_ball (d + 1)).hom).mp inferInstance
  rw [euclideanOpenLocalGenerator_inclusion, euclideanBallLocalGenerator_inclusion]

theorem euclideanOpenLocalGenerator_smul_injective {U : Set E}
    (hU : IsOpen U) (x : E) (hx : x ∈ U) :
    Function.Injective (fun m : ℤ => m • euclideanOpenLocalGenerator hU x hx) := by
  intro m n hmn
  let q := puncturedNeighborhoodHomologyIso (TopCat.of E) U x hx Z hU (d + 1)
  let t := localTranslationHomologyIso E x Z (d + 1)
  let s := localEuclideanSphereHomologyIso Z (d + 1) d
  let a := q.toLinearEquiv.toAddEquiv.trans
    (t.toLinearEquiv.toAddEquiv.trans
      (s.toLinearEquiv.toAddEquiv.trans
        (DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv d)))
  have ha : a (euclideanOpenLocalGenerator hU x hx) = 1 := by
    change DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv d
      (s.hom (t.hom (q.hom (euclideanOpenLocalGenerator hU x hx)))) = 1
    rw [euclideanOpenLocalGenerator_inclusion, euclideanLocalGeneratorAt_translate]
    simp [s, euclideanLocalGenerator,
      DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv_generator]
  have h := congrArg a hmn
  simpa only [map_zsmul, ha, smul_eq_mul, mul_one] using h

theorem euclideanOpenLocalGenerator_map_inclusion {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (x : E) (hx : x ∈ U)
    (j : TopCat.of U ⟶ TopCat.of V)
    (hj : ∀ z : U, (j z : E) = (z : E))
    (hjpunct : MapsTo j ({(⟨x, hx⟩ : U)}ᶜ : Set U)
      ({(⟨x, hUV hx⟩ : V)}ᶜ : Set V)) :
    relativeHomologyMap Z j hjpunct (d + 1) (euclideanOpenLocalGenerator hU x hx) =
      euclideanOpenLocalGenerator hV x (hUV hx) := by
  let iU := puncturedNeighborhoodHomologyIso (TopCat.of E) U x hx Z hU (d + 1)
  let iV := puncturedNeighborhoodHomologyIso (TopCat.of E) V x (hUV hx) Z hV (d + 1)
  have heq : relativeHomologyMap Z j hjpunct (d + 1) ≫ iV.hom = iU.hom := by
    dsimp only [iU, iV]
    rw [puncturedNeighborhoodHomologyIso_hom, puncturedNeighborhoodHomologyIso_hom,
      ← relativeHomologyMap_comp]
    congr 1
    exact TopCat.ext hj
  apply (ModuleCat.mono_iff_injective iV.hom).mp inferInstance
  change (relativeHomologyMap Z j hjpunct (d + 1) ≫ iV.hom)
    (euclideanOpenLocalGenerator hU x hx) = _
  rw [heq]
  exact (euclideanOpenLocalGenerator_inclusion hU x hx).trans
    (euclideanOpenLocalGenerator_inclusion hV x (hUV hx)).symm

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/OpenGenerator.lean ======
