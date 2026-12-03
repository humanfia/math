-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Excision.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Excision.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Relative
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Excision for an open cover

The proof uses the small-chain complex and subdivision quasi-isomorphism from
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`. The small-chain
pushout identifies its relative quotient with that of one member of the cover;
the long exact sequences then compare small and unrestricted relative chains.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev smallQuotient (U V : Set X) :=
  cokernel (SingularMayerVietoris.toSmallLeft U V)

private def smallSequence (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (SingularMayerVietoris.toSmallLeft U V)
    (cokernel.π _) (cokernel.condition _)

private theorem smallSequence_shortExact (U V : Set X) : (smallSequence U V).ShortExact := by
  let : Mono (chainMap (SingularMayerVietoris.subtypeInclusion U)) := by
    change Mono (inclusion U)
    exact inclusion_mono U
  have : Mono (SingularMayerVietoris.toSmallLeft U V) :=
    mono_of_mono_fac (SingularMayerVietoris.toSmallLeft_inclusion U V)
  exact { mono_f := by change Mono (SingularMayerVietoris.toSmallLeft U V); infer_instance
          epi_g := by change Epi (cokernel.π (SingularMayerVietoris.toSmallLeft U V)); infer_instance
          exact := ShortComplex.exact_cokernel _ }

private def smallComparison (U V : Set X) : smallQuotient U V ⟶ complex U :=
  cokernel.map (SingularMayerVietoris.toSmallLeft U V) (inclusion U)
    (𝟙 _) (SingularMayerVietoris.smallInclusion U V)
    (by rw [Category.id_comp]; exact SingularMayerVietoris.toSmallLeft_inclusion U V)

private theorem smallComparison_π (U V : Set X) :
    cokernel.π (SingularMayerVietoris.toSmallLeft U V) ≫ smallComparison U V =
      SingularMayerVietoris.smallInclusion U V ≫ projection U :=
  cokernel.π_desc _ _ _

private def smallComparisonSequence (U V : Set X) : smallSequence U V ⟶ sequence U where
  τ₁ := 𝟙 _
  τ₂ := SingularMayerVietoris.smallInclusion U V
  τ₃ := smallComparison U V
  comm₁₂ := by
    change 𝟙 _ ≫ inclusion U = _
    rw [Category.id_comp]
    exact (SingularMayerVietoris.toSmallLeft_inclusion U V).symm
  comm₂₃ := (smallComparison_π U V).symm

private theorem smallComparison_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) : QuasiIso (smallComparison U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (smallComparisonSequence U V)
    (smallSequence_shortExact U V) (sequence_shortExact U) (by change QuasiIso (𝟙 (chains U)); infer_instance)
    (SingularMayerVietoris.smallInclusion_quasiIso U V hU hV hc)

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

private def overlapComparison (U V : Set X) :
    cokernel (SingularMayerVietoris.intersectionToRight U V) ⟶ smallQuotient U V :=
  cokernel.map _ _ (SingularMayerVietoris.intersectionToLeft U V)
    (SingularMayerVietoris.toSmallRight U V)
    (SingularMayerVietoris.intersection_toSmall_comm U V).symm

private theorem overlapComparison_isIso (U V : Set X) : IsIso (overlapComparison U V) :=
  isIso_cokernel_map_of_isPushout (small_isPushout U V).flip

/-- Reassociating the subtype of an intersection. -/
@[expose] def intersectionHomeomorph (U V : Set X) :
    ↥((Subtype.val : V → X) ⁻¹' U) ≃ₜ ↥(U ∩ V) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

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

private theorem intersection_inclusion (U V : Set X) :
    inclusion ((Subtype.val : V → X) ⁻¹' U) ≫ 𝟙 _ =
      chainMap (intersectionHomeomorph U V : C(_, _)) ≫
        SingularMayerVietoris.intersectionToRight U V := by
  rw [Category.comp_id]
  unfold SingularMayerVietoris.intersectionToRight
  rw [chainMap_comp]
  rfl

private def intersectionComparison (U V : Set X) :
    complex ((Subtype.val : V → X) ⁻¹' U) ⟶
      cokernel (SingularMayerVietoris.intersectionToRight U V) :=
  cokernel.map (inclusion ((Subtype.val : V → X) ⁻¹' U))
    (SingularMayerVietoris.intersectionToRight U V)
    (chainMap (intersectionHomeomorph U V : C(_, _))) (𝟙 (chains V))
    (by exact intersection_inclusion U V)

private theorem cokernel_map_isIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {P Q P' Q' : C} (a : P ⟶ Q) (b : P' ⟶ Q') [HasCokernel a] [HasCokernel b]
    (l : P ⟶ P') (r : Q ⟶ Q') [Epi l] [IsIso r] (h : a ≫ r = l ≫ b) :
    IsIso (cokernel.map a b l r h) := inferInstance

private theorem intersectionComparison_isIso (U V : Set X) :
    IsIso (intersectionComparison U V) := by
  let := chainMap_homeomorph_isIso (intersectionHomeomorph U V)
  exact cokernel_map_isIso (inclusion ((Subtype.val : V → X) ⁻¹' U))
    (SingularMayerVietoris.intersectionToRight U V)
    (chainMap (intersectionHomeomorph U V : C(_, _))) (𝟙 (chains V))
    (by exact intersection_inclusion U V)

private theorem intersectionComparison_π (U V : Set X) :
    projection ((Subtype.val : V → X) ⁻¹' U) ≫ intersectionComparison U V =
      cokernel.π (SingularMayerVietoris.intersectionToRight U V) := by
  exact (cokernel.π_desc _ _ _).trans (Category.id_comp _)

private theorem overlapComparison_π (U V : Set X) :
    cokernel.π (SingularMayerVietoris.intersectionToRight U V) ≫ overlapComparison U V =
      SingularMayerVietoris.toSmallRight U V ≫
        cokernel.π (SingularMayerVietoris.toSmallLeft U V) :=
  cokernel.π_desc _ _ _

theorem excisionMapsTo (U V : Set X) :
    MapsTo (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U := fun _ hx => hx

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

/-- Excision is an isomorphism in every homological degree. -/
theorem excision_bijective (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (n : ℕ) :
    Bijective (homologyMap (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U
      (excisionMapsTo U V) n) := by
  let := excision_quasiIso U V hU hV hc
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- The excision equivalence, with its canonical map as the forward function. -/
@[expose] def excisionEquiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (n : ℕ) :
    homology ((Subtype.val : V → X) ⁻¹' U) n ≃ₗ[ℤ] homology U n :=
  LinearEquiv.ofBijective (homologyMap (subtypeMap V) _ U (excisionMapsTo U V) n)
    (excision_bijective U V hU hV hc n)

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
