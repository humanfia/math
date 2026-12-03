-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Relative.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
   The namespace is separated to preserve the existing degree APIs. -/

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-!
# Relative integral singular homology

This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
APIs. The chain quotient is the categorical cokernel of the inclusion of a
subspace. No assumptions about a fiber being finite or discrete are made.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev chains (X : Type) [TopologicalSpace X] := FirstHurewicz.singularComplex X

abbrev chainMap (f : C(X, Y)) := FirstHurewicz.singularChainMap f

/-- Naturality of singular chains under composition. The same functor identity
is used in `LeanPool.HopfProblem.Recognition.Smale11`. -/
theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap f ≫ chainMap g = chainMap (g.comp f) :=
  (((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map_comp (TopCat.ofHom f) (TopCat.ofHom g)).symm

theorem chainMap_id : chainMap (ContinuousMap.id X) = 𝟙 (chains X) :=
  ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map_id (TopCat.of X)

@[expose] def subtypeMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev inclusion (U : Set X) : chains U ⟶ chains X :=
  chainMap (subtypeMap U)

local instance inclusion_mono (U : Set X) : Mono (inclusion U) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr
      (SingularMayerVietoris.subtypeInclusion_chain_injective U n)

/-- The singular chain complex of the pair `(X,U)`. -/
@[expose] def complex (U : Set X) : ChainComplex (ModuleCat ℤ) ℕ := cokernel (inclusion U)

/-- The projection from absolute to relative chains. -/
@[expose] def projection (U : Set X) : chains X ⟶ complex U := cokernel.π (inclusion U)

/-- The defining short exact sequence for a pair. -/
@[expose] def sequence (U : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (inclusion U) (projection U) (cokernel.condition _)

theorem sequence_shortExact (U : Set X) : (sequence U).ShortExact where
  mono_f := by change Mono (inclusion U); infer_instance
  epi_g := by change Epi (cokernel.π (inclusion U)); infer_instance
  exact := ShortComplex.exact_cokernel (inclusion U)

/-- Integral homology of a pair. -/
abbrev homology (U : Set X) (n : ℕ) := (complex U).homology n

/-- The absolute-to-relative homology map. -/
@[expose] def toRelative (U : Set X) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n →ₗ[ℤ] homology U n :=
  (HomologicalComplex.homologyMap (projection U) n).hom

/-- The boundary map in the long exact sequence of a pair. -/
def boundary (U : Set X) (n : ℕ) :
    homology U (n + 1) →ₗ[ℤ] SingularMayerVietoris.SingularHomology U n :=
  SingularMayerVietoris.connectingMap (sequence_shortExact U) n

theorem boundary_range (U : Set X) (n : ℕ) :
    LinearMap.range (boundary U n) =
      LinearMap.ker (SingularMayerVietoris.singularHomologyMap
        (subtypeMap U) n) :=
  SingularMayerVietoris.exact_at_leftHomology (sequence_shortExact U) n

theorem toRelative_range (U : Set X) (n : ℕ) :
    LinearMap.range (toRelative U (n + 1)) = LinearMap.ker (boundary U n) :=
  SingularMayerVietoris.exact_at_rightHomology (sequence_shortExact U) n

theorem toRelative_ker (U : Set X) (n : ℕ) :
    LinearMap.ker (toRelative U n) =
      LinearMap.range (SingularMayerVietoris.singularHomologyMap
        (subtypeMap U) n) :=
  (SingularMayerVietoris.exact_at_middleHomology (sequence_shortExact U) n).symm

/-- Restriction of a map of pairs to the subspaces. -/
@[expose] def restrict (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) : C(U, V) :=
  ⟨fun x => ⟨f x, hf x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem inclusion_naturality (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) :
    inclusion U ≫ chainMap f = chainMap (restrict f U V hf) ≫ inclusion V := by
  rw [chainMap_comp, chainMap_comp]
  rfl

/-- The chain map induced by a map of pairs. -/
@[expose] def map (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    complex U ⟶ complex V :=
  cokernel.map (inclusion U) (inclusion V) (chainMap (restrict f U V hf))
    (chainMap f) (inclusion_naturality f U V hf)

theorem projection_map (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    projection U ≫ map f U V hf = chainMap f ≫ projection V :=
  cokernel.π_desc _ _ _

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (U : Set X) (V : Set Y) (W : Set Z)
    (hf : MapsTo f U V) (hg : MapsTo g V W) :
    map f U V hf ≫ map g V W hg = map (g.comp f) U W (hg.comp hf) := by
  apply (cancel_epi (cokernel.π (inclusion U))).mp
  change projection U ≫ _ = projection U ≫ _
  rw [← Category.assoc, projection_map, Category.assoc, projection_map,
    ← Category.assoc, chainMap_comp, projection_map]

theorem map_id (U : Set X) : map (ContinuousMap.id X) U U (show MapsTo (ContinuousMap.id X) U U from fun _ h => h) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (inclusion U))).mp
  change projection U ≫ _ = projection U ≫ _
  rw [projection_map, chainMap_id, Category.id_comp, Category.comp_id]

/-- The homomorphism induced on relative homology. -/
@[expose] def homologyMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) (n : ℕ) :
    homology U n →ₗ[ℤ] homology V n :=
  (HomologicalComplex.homologyMap (map f U V hf) n).hom

theorem homologyMap_comp (f : C(X, Y)) (g : C(Y, Z))
    (U : Set X) (V : Set Y) (W : Set Z) (hf : MapsTo f U V) (hg : MapsTo g V W) (n : ℕ) :
    (homologyMap g V W hg n).comp (homologyMap f U V hf n) =
      homologyMap (g.comp f) U W (hg.comp hf) n := by
  change (HomologicalComplex.homologyMap (map f U V hf) n ≫
    HomologicalComplex.homologyMap (map g V W hg) n).hom = _
  rw [← HomologicalComplex.homologyMap_comp, map_comp]
  rfl

theorem homologyMap_id (U : Set X) (n : ℕ) :
    homologyMap (ContinuousMap.id X) U U (show MapsTo (ContinuousMap.id X) U U from fun _ h => h) n = LinearMap.id := by
  simp [homologyMap, map_id]

/-- A map of pairs induces a morphism between their exact sequences. -/
@[expose] def sequenceMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    sequence U ⟶ sequence V where
  τ₁ := chainMap (restrict f U V hf)
  τ₂ := chainMap f
  τ₃ := map f U V hf
  comm₁₂ := (inclusion_naturality f U V hf).symm
  comm₂₃ := (projection_map f U V hf).symm

theorem boundary_naturality (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (n : ℕ) :
    (SingularMayerVietoris.singularHomologyMap (restrict f U V hf) n).comp (boundary U n) =
      (boundary V n).comp (homologyMap f U V hf (n + 1)) :=
  SingularMayerVietoris.connectingMap_naturality (sequence_shortExact U)
    (sequenceMap f U V hf) (sequence_shortExact V) n

/-- For a contractible ambient space, the relative boundary is an isomorphism
in positive degrees. -/
theorem boundary_bijective [ContractibleSpace X] (U : Set X) (n : ℕ) (hn : 0 < n) :
    Bijective (boundary U n) := by
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton X n hn.ne'
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton X (n + 1)
    (Nat.succ_ne_zero n)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← toRelative_range]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  · rw [← LinearMap.range_eq_top, boundary_range]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

@[expose] def boundaryEquiv [ContractibleSpace X] (U : Set X) (n : ℕ) (hn : 0 < n) :
    homology U (n + 1) ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology U n :=
  LinearEquiv.ofBijective (boundary U n) (boundary_bijective U n hn)

theorem boundaryEquiv_apply [ContractibleSpace X] (U : Set X) (n : ℕ) (hn : 0 < n)
    (a : homology U (n + 1)) : boundaryEquiv U n hn a = boundary U n a := rfl

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
