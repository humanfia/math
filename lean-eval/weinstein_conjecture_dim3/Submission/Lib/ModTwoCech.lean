import Mathlib

-- Adapted from: here:o026
-- The finite cover, ordered two-cochain and refined coboundary follow x0044's
-- Refinement.lean and Pullback.lean on o026.

/-! # Degree-two cochains of finite open covers and mod-two singular homology -/

namespace Submission.Lib.ModTwoCech

open Set CategoryTheory

/-- A finite indexed open cover. -/
structure Cover (X : Type*) [TopologicalSpace X] where
  size : ℕ
  patch : Fin size → Set X
  isOpen_patch : ∀ i, IsOpen (patch i)
  cover : ∀ x, ∃ i, x ∈ patch i

namespace Cover

variable {X : Type*} [TopologicalSpace X] (U : Cover X)

/-- A good cover has contractible nonempty intersections of nonempty subfamilies. -/
def IsGood : Prop :=
  ∀ s : Finset (Fin U.size), s.Nonempty → (⋂ i ∈ s, U.patch i).Nonempty →
    ContractibleSpace (⋂ i ∈ s, U.patch i : Set X)

/-- Values off the nerve are immaterial. Tuples in the ordered nerve can repeat vertices. -/
abbrev TwoCochain := Fin U.size → Fin U.size → Fin U.size → ZMod 2

/-- The mod-two cocycle condition on ordered tetrahedra. -/
def IsTwoCocycle (w : U.TwoCochain) : Prop :=
  ∀ i j k l, (U.patch i ∩ U.patch j ∩ U.patch k ∩ U.patch l).Nonempty →
    w j k l + w i j l = w i j k + w i k l

/-- The cochain is a coboundary on this cover. -/
def IsCoboundary (w : U.TwoCochain) : Prop :=
  ∃ b : Fin U.size → Fin U.size → ZMod 2, ∀ i j k,
    (U.patch i ∩ U.patch j ∩ U.patch k).Nonempty → w i j k = b j k + b i j + b i k

/-- The pullback is a coboundary on a finite refinement. -/
def ExactOver {Y : Type*} [TopologicalSpace Y] (w : U.TwoCochain) (f : Y → X) : Prop :=
  ∃ (V : Cover Y) (r : Fin V.size → Fin U.size),
    (∀ i, MapsTo f (V.patch i) (U.patch (r i))) ∧
    V.IsCoboundary (fun i j k => w (r i) (r j) (r k))

end Cover

universe u

/-- Degree-two singular homology with coefficients in the field of two elements. -/
noncomputable abbrev homologyFunctor : TopCat.{u} ⥤ ModuleCat.{u} (ZMod 2) :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) 2).obj
    (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))

/-- The mod-two second singular homology module of X. -/
noncomputable abbrev H2 (X : Type u) [TopologicalSpace X] : ModuleCat.{u} (ZMod 2) :=
  homologyFunctor.obj (TopCat.of X)

/-- The map on mod-two second homology induced by the inclusion of a subspace. -/
noncomputable abbrev inclusion {X : Type u} [TopologicalSpace X] (s : Set X) :
    H2 s →ₗ[ZMod 2] H2 X :=
  (homologyFunctor.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))).hom

end Submission.Lib.ModTwoCech
