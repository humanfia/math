import Mathlib

/-!
# The identity mapping-path fiber

The literal compact-open mapping-path fiber of the identity contracts by
restricting each path to its terminal segment. Its integral singular homology
is therefore finite in every degree. No separation hypothesis is used.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite

variable {X : Type} [TopologicalSpace X]

abbrev IdentityFiber (x : X) :=
  {z : X × C(↥unitInterval, X) // z.2 0 = z.1 ∧ z.2 1 = x}

/-- The constant path with its recorded initial point. -/
def identityFiberCenter (x : X) : IdentityFiber x :=
  ⟨(x, ContinuousMap.const _ x), rfl, rfl⟩

/-- Restrict a path to its terminal segment, continuously in the path and time. -/
def identityFiberContraction (x : X) :
    (ContinuousMap.id (IdentityFiber x)).Homotopy
      (ContinuousMap.const _ (identityFiberCenter x)) where
  toFun p := ⟨(p.2.1.2 p.1,
    ⟨fun t => p.2.1.2 (Set.Icc.convexComb t 1 p.1),
      p.2.1.2.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))⟩),
    by simp, by simpa using p.2.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_snd.subtype_val.snd).eval continuous_fst
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact (continuous_fst.snd.subtype_val.snd).eval
        (Set.Icc.continuous_convexComb_prod.comp
          (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.fst)))
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact z.2.1
    · ext t
      exact congrArg z.1.2 (Set.Icc.convexComb_zero t 1)
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact z.2.2
    · ext t
      simpa [identityFiberCenter] using z.2.2

local instance identityFiberContractible (x : X) : ContractibleSpace (IdentityFiber x) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨identityFiberCenter x, ⟨identityFiberContraction x⟩⟩

abbrev integralHomology (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)

theorem pointHomologyFinite (n : ℕ) : Module.Finite ℤ (integralHomology Unit n) := by
  by_cases hn : n = 0
  · subst n
    exact Module.Finite.equiv
      (asIso ((TopCat.of Unit).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv.symm
  · let : Subsingleton (integralHomology Unit n) := ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hn)
    infer_instance

/-- Homotopy invariance makes the homology of a contractible space a retract
of the homology of a point. -/
theorem contractibleHomologyFinite (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] (n : ℕ) : Module.Finite ℤ (integralHomology Y n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let f : TopCat.of Y ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
  let g : TopCat.of Unit ⟶ TopCat.of Y := TopCat.ofHom e.invFun
  have h : F.map (f ≫ g) = F.map (𝟙 (TopCat.of Y)) := by
    obtain ⟨H⟩ := e.left_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := f ≫ g) (g := 𝟙 (TopCat.of Y)) H (ModuleCat.of ℤ ℤ) n
  have hcomp : F.map f ≫ F.map g = 𝟙 (F.obj (TopCat.of Y)) := by
    rw [← F.map_comp, h, F.map_id]
  have := pointHomologyFinite n
  exact Module.Finite.of_surjective (F.map g).hom (fun z =>
    ⟨(F.map f) z, by simpa using ConcreteCategory.congr_hom hcomp z⟩)

theorem identityFiberHomologyFinite (x : X) (n : ℕ) :
    Module.Finite ℤ (integralHomology (IdentityFiber x) n) :=
  contractibleHomologyFinite _ n

end Submission.Obl.hs304_simply_connected_delooping_homology_finite
