-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/ExcisionBasic.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace SupportedHomology
open Set Function Topology CategoryTheory

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.pair_left_homology_subsingleton, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeHomology.lean:17-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, session x0653, commit f413b51,
--     RelativeHomology.lean, as announced in the 2026-10-15T08:08Z API post.
/-- The long exact sequence transfers ambient and relative vanishing to the subspace. -/
theorem pair_left_homology_subsingleton (P : SSetPair.{0}) (A : ModuleCat.{0} ℤ) (n : ℕ)
    [Subsingleton (P.homology A (n + 1) : ModuleCat.{0} ℤ)]
    [Subsingleton (P.right.homology A n : ModuleCat.{0} ℤ)] :
    Subsingleton (P.left.homology A n : ModuleCat.{0} ℤ) := by
  have hz (a : (P.left.homology A n : ModuleCat.{0} ℤ)) : a = 0 := by
    have ha : (SSet.homologyMap P.hom A n).hom a = 0 :=
      @Subsingleton.elim (P.right.homology A n : ModuleCat.{0} ℤ) inferInstance _ _
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (P.homology_exact₁ A (n + 1) n rfl) a ha
    rw [Subsingleton.elim b 0, map_zero] at hb
    exact hb.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end SupportedHomology
end

section
open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function
namespace Newman.Cyclic.Relative
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chains, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:33-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
abbrev chains (X : Type) [TopologicalSpace X] := FirstHurewicz.singularComplex X

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainMap, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:35-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
abbrev chainMap (f : C(X, Y)) := FirstHurewicz.singularChainMap f

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainMap_comp, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:37-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- Naturality of singular chains under composition. The same functor identity
is used in `LeanPool.HopfProblem.Recognition.Smale11`. -/
theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap f ≫ chainMap g = chainMap (g.comp f) :=
  (((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map_comp (TopCat.ofHom f) (TopCat.ofHom g)).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainMap_id, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:44-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem chainMap_id : chainMap (ContinuousMap.id X) = 𝟙 (chains X) :=
  ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map_id (TopCat.of X)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.subtypeMap, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:48-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
def subtypeMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.inclusion, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:50-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
abbrev inclusion (U : Set X) : chains U ⟶ chains X :=
  chainMap (subtypeMap U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.inclusion_mono, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:53-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
local instance inclusion_mono (U : Set X) : Mono (inclusion U) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr
      (SingularMayerVietoris.subtypeInclusion_chain_injective U n)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.complex, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:58-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The singular chain complex of the pair `(X,U)`. -/
def complex (U : Set X) : ChainComplex (ModuleCat ℤ) ℕ := cokernel (inclusion U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:61-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The projection from absolute to relative chains. -/
def projection (U : Set X) : chains X ⟶ complex U := cokernel.π (inclusion U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.sequence, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:64-66, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The defining short exact sequence for a pair. -/
def sequence (U : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (inclusion U) (projection U) (cokernel.condition _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.sequence_shortExact, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:68-71, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem sequence_shortExact (U : Set X) : (sequence U).ShortExact where
  mono_f := by change Mono (inclusion U); infer_instance
  epi_g := by change Epi (cokernel.π (inclusion U)); infer_instance
  exact := ShortComplex.exact_cokernel (inclusion U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.restrict, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:102-104, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- Restriction of a map of pairs to the subspaces. -/
def restrict (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) : C(U, V) :=
  ⟨fun x => ⟨f x, hf x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.inclusion_naturality, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:106-110, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem inclusion_naturality (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) :
    inclusion U ≫ chainMap f = chainMap (restrict f U V hf) ≫ inclusion V := by
  rw [chainMap_comp, chainMap_comp]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.map, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:112-116, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The chain map induced by a map of pairs. -/
def map (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    complex U ⟶ complex V :=
  cokernel.map (inclusion U) (inclusion V) (chainMap (restrict f U V hf))
    (chainMap f) (inclusion_naturality f U V hf)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_map, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:118-120, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem projection_map (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    projection U ≫ map f U V hf = chainMap f ≫ projection V :=
  cokernel.π_desc _ _ _

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits
open Set Function
namespace OpenPair
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.subtype_mono, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:22-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
local instance subtype_mono (U : Set X) :
    Mono (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pair, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:26-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
/-- The singular pair of a space and one of its subsets. -/
abbrev pair (U : Set X) : SSetPair :=
  SSetPair.of (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairMap, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:30-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
/-- The canonical map of singular pairs induced by a continuous map. -/
def pairMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    pair U ⟶ pair V :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      ⟨fun x => ⟨f x, hf x.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (TopCat.toSSet.map (TopCat.ofHom f)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairChain_projective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:91-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
/-- Relative singular chains have projective terms when their coefficients do. -/
theorem pairChain_projective (P : SSetPair.{0}) (A : ModuleCat.{0} ℤ) [Projective A]
    (n : ℕ) : Projective ((P.chainComplex A).X n) := by
  let f := P.hom.app (Opposite.op (SimplexCategory.mk n))
  let c := sigmaConstCokernelCofork A f
  have hc : IsColimit c := isColimitSigmaConstCokernelCofork A f
  let e : (P.chainComplex A).X n ≅ c.pt :=
    (P.isColimitCokernelCoforkChainComplexX A n).coconePointUniqueUpToIso hc
  have hcP : Projective c.pt := by
    change Projective (∐ fun _ : ((range f)ᶜ : Set _) => A)
    infer_instance
  exact Projective.of_iso e.symm hcP

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function
namespace Newman.Cyclic.Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallQuotient, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:33-34, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private abbrev smallQuotient (U V : Set X) :=
  cokernel (SingularMayerVietoris.toSmallLeft U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallSequence, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:36-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private def smallSequence (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (SingularMayerVietoris.toSmallLeft U V)
    (cokernel.π _) (cokernel.condition _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallSequence_shortExact, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:40-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem smallSequence_shortExact (U V : Set X) : (smallSequence U V).ShortExact := by
  let : Mono (chainMap (SingularMayerVietoris.subtypeInclusion U)) := by
    change Mono (inclusion U)
    exact inclusion_mono U
  have : Mono (SingularMayerVietoris.toSmallLeft U V) :=
    mono_of_mono_fac (SingularMayerVietoris.toSmallLeft_inclusion U V)
  exact { mono_f := by change Mono (SingularMayerVietoris.toSmallLeft U V); infer_instance
          epi_g := by change Epi (cokernel.π (SingularMayerVietoris.toSmallLeft U V)); infer_instance
          exact := ShortComplex.exact_cokernel _ }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallComparison, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:50-53, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private def smallComparison (U V : Set X) : smallQuotient U V ⟶ complex U :=
  cokernel.map (SingularMayerVietoris.toSmallLeft U V) (inclusion U)
    (𝟙 _) (SingularMayerVietoris.smallInclusion U V)
    (by rw [Category.id_comp]; exact SingularMayerVietoris.toSmallLeft_inclusion U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallComparison_π, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:55-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem smallComparison_π (U V : Set X) :
    cokernel.π (SingularMayerVietoris.toSmallLeft U V) ≫ smallComparison U V =
      SingularMayerVietoris.smallInclusion U V ≫ projection U :=
  cokernel.π_desc _ _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallComparisonSequence, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:60-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private def smallComparisonSequence (U V : Set X) : smallSequence U V ⟶ sequence U where
  τ₁ := 𝟙 _
  τ₂ := SingularMayerVietoris.smallInclusion U V
  τ₃ := smallComparison U V
  comm₁₂ := by
    change 𝟙 _ ≫ inclusion U = _
    rw [Category.id_comp]
    exact (SingularMayerVietoris.toSmallLeft_inclusion U V).symm
  comm₂₃ := (smallComparison_π U V).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallComparison_quasiIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:70-74, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem smallComparison_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) : QuasiIso (smallComparison U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (smallComparisonSequence U V)
    (smallSequence_shortExact U V) (sequence_shortExact U) (by change QuasiIso (𝟙 (chains U)); infer_instance)
    (SingularMayerVietoris.smallInclusion_quasiIso U V hU hV hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.small_isPushout, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:76-85, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem small_isPushout (U V : Set X) :
    IsPushout (SingularMayerVietoris.intersectionToLeft U V)
      (SingularMayerVietoris.intersectionToRight U V)
      (SingularMayerVietoris.toSmallLeft U V) (SingularMayerVietoris.toSmallRight U V) := by
  let sq : CommSq (SingularMayerVietoris.intersectionToLeft U V)
      (SingularMayerVietoris.intersectionToRight U V)
      (SingularMayerVietoris.toSmallLeft U V) (SingularMayerVietoris.toSmallRight U V) :=
    ⟨SingularMayerVietoris.intersection_toSmall_comm U V⟩
  exact ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm
    (SingularMayerVietoris.chainSequence_shortExact U V).gIsCokernel⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.overlapComparison, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:87-91, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private def overlapComparison (U V : Set X) :
    cokernel (SingularMayerVietoris.intersectionToRight U V) ⟶ smallQuotient U V :=
  cokernel.map _ _ (SingularMayerVietoris.intersectionToLeft U V)
    (SingularMayerVietoris.toSmallRight U V)
    (SingularMayerVietoris.intersection_toSmall_comm U V).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.overlapComparison_isIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:93-94, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem overlapComparison_isIso (U V : Set X) : IsIso (overlapComparison U V) :=
  isIso_cokernel_map_of_isPushout (small_isPushout U V).flip

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.intersectionHomeomorph, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:96-104, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
/-- Reassociating the subtype of an intersection. -/
def intersectionHomeomorph (U V : Set X) :
    ↥((Subtype.val : V → X) ⁻¹' U) ≃ₜ ↥(U ∩ V) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainMap_homeomorph_isIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:106-118, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
/-- A homeomorphism induces an isomorphism of singular chain complexes. -/
theorem chainMap_homeomorph_isIso (e : X ≃ₜ Y) : IsIso (chainMap (e : C(X, Y))) := by
  refine ⟨⟨chainMap (e.symm : C(Y, X)), ?_, ?_⟩⟩
  · rw [chainMap_comp]
    convert chainMap_id (X := X) using 1
    congr 1
    ext x
    exact e.symm_apply_apply x
  · rw [chainMap_comp]
    convert chainMap_id (X := Y) using 1
    congr 1
    ext x
    exact e.apply_symm_apply x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.intersection_inclusion, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:120-127, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem intersection_inclusion (U V : Set X) :
    inclusion ((Subtype.val : V → X) ⁻¹' U) ≫ 𝟙 _ =
      chainMap (intersectionHomeomorph U V : C(_, _)) ≫
        SingularMayerVietoris.intersectionToRight U V := by
  rw [Category.comp_id]
  unfold SingularMayerVietoris.intersectionToRight
  rw [chainMap_comp]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.intersectionComparison, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:129-135, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private def intersectionComparison (U V : Set X) :
    complex ((Subtype.val : V → X) ⁻¹' U) ⟶
      cokernel (SingularMayerVietoris.intersectionToRight U V) :=
  cokernel.map (inclusion ((Subtype.val : V → X) ⁻¹' U))
    (SingularMayerVietoris.intersectionToRight U V)
    (chainMap (intersectionHomeomorph U V : C(_, _))) (𝟙 (chains V))
    (by exact intersection_inclusion U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.cokernel_map_isIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:137-140, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem cokernel_map_isIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {P Q P' Q' : C} (a : P ⟶ Q) (b : P' ⟶ Q') [HasCokernel a] [HasCokernel b]
    (l : P ⟶ P') (r : Q ⟶ Q') [Epi l] [IsIso r] (h : a ≫ r = l ≫ b) :
    IsIso (cokernel.map a b l r h) := inferInstance

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.intersectionComparison_isIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:142-148, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem intersectionComparison_isIso (U V : Set X) :
    IsIso (intersectionComparison U V) := by
  let := chainMap_homeomorph_isIso (intersectionHomeomorph U V)
  exact cokernel_map_isIso (inclusion ((Subtype.val : V → X) ⁻¹' U))
    (SingularMayerVietoris.intersectionToRight U V)
    (chainMap (intersectionHomeomorph U V : C(_, _))) (𝟙 (chains V))
    (by exact intersection_inclusion U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.intersectionComparison_π, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:150-153, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem intersectionComparison_π (U V : Set X) :
    projection ((Subtype.val : V → X) ⁻¹' U) ≫ intersectionComparison U V =
      cokernel.π (SingularMayerVietoris.intersectionToRight U V) := by
  exact (cokernel.π_desc _ _ _).trans (Category.id_comp _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.overlapComparison_π, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:155-159, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem overlapComparison_π (U V : Set X) :
    cokernel.π (SingularMayerVietoris.intersectionToRight U V) ≫ overlapComparison U V =
      SingularMayerVietoris.toSmallRight U V ≫
        cokernel.π (SingularMayerVietoris.toSmallLeft U V) :=
  cokernel.π_desc _ _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.excisionMapsTo, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:161-162, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
theorem excisionMapsTo (U V : Set X) :
    MapsTo (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U := fun _ hx => hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.comparisons_eq, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:164-173, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
private theorem comparisons_eq (U V : Set X) :
    intersectionComparison U V ≫ overlapComparison U V ≫ smallComparison U V =
      map (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U (excisionMapsTo U V) := by
  apply (cancel_epi (cokernel.π (inclusion ((Subtype.val : V → X) ⁻¹' U)))).mp
  change projection _ ≫ _ = projection _ ≫ _
  rw [projection_map]
  rw [← Category.assoc, intersectionComparison_π, ← Category.assoc, overlapComparison_π,
    Category.assoc, smallComparison_π, ← Category.assoc,
    SingularMayerVietoris.toSmallRight_inclusion]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.excision_quasiIso, obligation o001, Submission/Obl/hs_newman/Cyclic/Excision.lean:175-184, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
--     `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
--     pushout identifies its relative quotient with that of one member of the cover;
/-- Excision: for an open cover `X = U ∪ V`, the inclusion of pairs
`(V, U ∩ V) → (X,U)` is a quasi-isomorphism on relative singular chains. -/
theorem excision_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) :
    QuasiIso (map (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U (excisionMapsTo U V)) := by
  rw [← comparisons_eq]
  let := intersectionComparison_isIso U V
  let := overlapComparison_isIso U V
  let := smallComparison_quasiIso U V hU hV hc
  infer_instance

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace OpenPair

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.coefficientFunctor, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:21-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
/-- Tensoring integral chains with the coefficient module. -/
abbrev coefficientFunctor (A : ModuleCat.{0} ℤ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  tensorLeft A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.coefficientChains, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:25-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
abbrev coefficientChains (A : ModuleCat.{0} ℤ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (coefficientFunctor A).mapHomologicalComplex (.down ℕ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.absoluteCoefficientIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:29-34, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
/-- The absolute coefficient-change isomorphism, including the unit identification. -/
def absoluteCoefficientIso (A : ModuleCat.{0} ℤ) :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) ⋙
      coefficientChains A ≅ (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj A :=
  SSet.chainComplexFunctorObjCompMapIso (coefficientFunctor A) (ModuleCat.of ℤ ℤ) ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso (ρ_ A)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relativeCoefficientIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:36-45, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
/-- Coefficient change commutes with the relative quotient. -/
def relativeCoefficientIso (A : ModuleCat.{0} ℤ) (P : SSetPair.{0}) :
    (coefficientChains A).obj (P.chainComplex (ModuleCat.of ℤ ℤ)) ≅ P.chainComplex A :=
  CokernelCofork.mapIsoOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex
      (ModuleCat.of ℤ ℤ)) (coefficientChains A))
    (P.isColimitCokernelCoforkChainComplex A)
    (Arrow.isoMk ((absoluteCoefficientIso A).app P.left)
      ((absoluteCoefficientIso A).app P.right)
      ((absoluteCoefficientIso A).hom.naturality P.hom).symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relativeCoefficientIso_projection, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:47-54, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
theorem relativeCoefficientIso_projection (A : ModuleCat.{0} ℤ) (P : SSetPair.{0}) :
    (coefficientChains A).map (P.chainComplexπ (ModuleCat.of ℤ ℤ)) ≫
      (relativeCoefficientIso A P).hom =
        ((absoluteCoefficientIso A).app P.right).hom ≫ P.chainComplexπ A := by
  dsimp only [relativeCoefficientIso, CokernelCofork.mapIsoOfIsColimit_hom]
  exact CokernelCofork.π_mapOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex
      (ModuleCat.of ℤ ℤ)) (coefficientChains A)) _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relativeCoefficientIso_natural, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:56-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
theorem relativeCoefficientIso_natural (A : ModuleCat.{0} ℤ)
    {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    (coefficientChains A).map (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ)) ≫
      (relativeCoefficientIso A Q).hom =
        (relativeCoefficientIso A P).hom ≫ SSetPair.chainComplexMap f A := by
  have : Epi ((coefficientChains A).map (P.chainComplexπ (ModuleCat.of ℤ ℤ))) :=
    Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _
      (P.isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ)) (coefficientChains A))
  apply (cancel_epi ((coefficientChains A).map
    (P.chainComplexπ (ModuleCat.of ℤ ℤ)))).mp
  rw [← Category.assoc, ← Functor.map_comp]
  let r : P.right ⟶ Q.right := (SSetPair.forget.map f).right
  have hπ (B : ModuleCat.{0} ℤ) :
      P.chainComplexπ B ≫ SSetPair.chainComplexMap f B =
        SSet.chainComplexMap r B ≫ Q.chainComplexπ B :=
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app B).naturality f).symm
  have mapπ := (coefficientChains A).map_comp
    (SSet.chainComplexMap r (ModuleCat.of ℤ ℤ))
    (Q.chainComplexπ (ModuleCat.of ℤ ℤ))
  rw [hπ, mapπ, Category.assoc, relativeCoefficientIso_projection,
    ← Category.assoc]
  erw [(absoluteCoefficientIso A).hom.naturality r]
  rw [Category.assoc, ← hπ, ← Category.assoc]
  exact (congrArg (fun k => k ≫ SSetPair.chainComplexMap f A)
    (relativeCoefficientIso_projection A P).symm).trans (Category.assoc _ _ _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.additive_map_quasiIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:78-86, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
/-- Additive functors preserve quasi-isomorphisms of projective nonnegative complexes. -/
theorem additive_map_quasiIso (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]
    (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map f) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  rw [← he]
  exact (F.mapHomotopyEquiv e).quasiIso_hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relative_quasiIso_change_coefficients, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Coefficients.lean:88-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Coefficients.lean.
/-- An integral relative homology equivalence is an equivalence for every coefficient module. -/
theorem relative_quasiIso_change_coefficients {P Q : SSetPair.{0}} (f : P ⟶ Q)
    [QuasiIso (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ))]
    (A : ModuleCat.{0} ℤ) : QuasiIso (SSetPair.chainComplexMap f A) := by
  have (n : ℕ) : Projective ((P.chainComplex (ModuleCat.of ℤ ℤ)).X n) :=
    pairChain_projective P _ n
  have (n : ℕ) : Projective ((Q.chainComplex (ModuleCat.of ℤ ℤ)).X n) :=
    pairChain_projective Q _ n
  have := additive_map_quasiIso (coefficientFunctor A)
    (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ))
  have h := relativeCoefficientIso_natural A f
  have : QuasiIso ((relativeCoefficientIso A P).hom ≫ SSetPair.chainComplexMap f A) := by
    rw [← h]
    infer_instance
  exact quasiIso_of_comp_left (relativeCoefficientIso A P).hom _

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
namespace OpenPair
namespace Integral
open Newman.Cyclic.Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Integral.comparison, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:26-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
/-- The existing integral relative complex is the singular-pair complex. -/
def comparison (U : Set X) : complex U ≅ (pair U).chainComplex (ModuleCat.of ℤ ℤ) :=
  (cokernelIsCokernel (inclusion U)).coconePointUniqueUpToIso
    ((pair U).isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Integral.comparison_projection, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:31-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
theorem comparison_projection (U : Set X) :
    projection U ≫ (comparison U).hom = (pair U).chainComplexπ (ModuleCat.of ℤ ℤ) := by
  exact (cokernelIsCokernel (inclusion U)).comp_coconePointUniqueUpToIso_hom
    ((pair U).isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ))
    WalkingParallelPair.one

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Integral.comparison_natural, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:37-47, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
theorem comparison_natural (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    map f U V hf ≫ (comparison V).hom =
      (comparison U).hom ≫ SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ) := by
  have : Epi (projection U) := by
    change Epi (cokernel.π (inclusion U))
    infer_instance
  apply (cancel_epi (projection U)).mp
  rw [← Category.assoc, projection_map, Category.assoc, comparison_projection,
    ← Category.assoc, comparison_projection]
  exact (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app
    (ModuleCat.of ℤ ℤ)).naturality (pairMap f U V hf))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Integral.pairMap_quasiIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:49-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
theorem pairMap_quasiIso (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V)
    [QuasiIso (map f U V hf)] :
    QuasiIso (SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ)) := by
  have : QuasiIso ((comparison U).hom ≫
      SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ)) := by
    rw [← comparison_natural]
    infer_instance
  exact quasiIso_of_comp_left (comparison U).hom _

end Integral
end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
namespace OpenPair
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.excision_quasiIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:62-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
/-- Integral excision gives excision for any abelian coefficient group. -/
theorem excision_quasiIso (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) :
    QuasiIso (SSetPair.chainComplexMap
      (pairMap (ContinuousMap.subtypeVal V) (Subtype.val ⁻¹' U) U (fun _ h => h)) A) := by
  have : QuasiIso (Newman.Cyclic.Relative.map (ContinuousMap.subtypeVal V)
      (Subtype.val ⁻¹' U) U (fun _ h => h)) :=
    Newman.Cyclic.Relative.excision_quasiIso U V hU hV hcover
  have := Integral.pairMap_quasiIso (ContinuousMap.subtypeVal V)
    (Subtype.val ⁻¹' U) U (fun _ h => h)
  exact relative_quasiIso_change_coefficients _ A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.excision_bijective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Excision.lean:74-79, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Excision.lean.
theorem excision_bijective (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) (n : ℕ) :
    Bijective (SSetPair.homologyMap
      (pairMap (ContinuousMap.subtypeVal V) (Subtype.val ⁻¹' U) U (fun _ h => h)) A n) := by
  have := excision_quasiIso A U V hU hV hcover
  exact ConcreteCategory.bijective_of_isIso _

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits
open Set Function
namespace OpenPair
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relativeHomology, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:67-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
abbrev relativeHomology (A : ModuleCat.{0} ℤ) (U : Set X) (n : ℕ) : ModuleCat.{0} ℤ :=
  (pair U).homology A n

end OpenPair
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
