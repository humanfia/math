import Mathlib
import ChallengeDeps
import Submission.Lib.AbelianHomExtension
import Submission.Lib.AbelianSchemeTorsion
import Submission.Lib.EtaleGroupPower
import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Detection
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.HopfPresentation
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.LiftBasis
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.SpecialFiber
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Surjectivity
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.WittBase
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.HopfFree
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open AlgebraicGeometry CategoryTheory Limits MonObj TensorProduct
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.ModularCuspChart
open scoped CategoryTheory.Obj
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private theorem flat_witt_hopf (B A : CommHopfAlgCat.{0} WittBase)
    [Coalgebra.IsCocomm WittBase B] [Coalgebra.IsCocomm WittBase A]
    [Module.Finite WittBase B] [Module.Flat WittBase B]
    [Module.Finite WittBase A] [Module.Flat WittBase A]
    (φ : BialgHom WittBase B A) (hi : Function.Injective φ) : φ.toAlgHom.toRingHom.Flat := by
  have : CharZero WittBase := witt_charZero
  have : Module.Free WittBase A := Module.free_of_flat_of_isLocalRing
  have : Module.Free WittBase B := Module.free_of_flat_of_isLocalRing
  let k := IsLocalRing.ResidueField WittBase
  let f := Bialgebra.TensorProduct.map (BialgHom.id k k) φ
  have : IsAlgClosed k := witt_residue_algClosed
  have ht : (∀ x, Bialgebra.IsPrimitiveElem k x → f x = 0 → x = 0) ∧
      (∀ g, IsGroupLikeElem k g → f g = 1 → g = 1) := by
    let tests (I : Ideal WittBase) : Prop :=
      let S := WittBase ⧸ I
      let ψ := Bialgebra.TensorProduct.map (BialgHom.id S S) φ
      (∀ x, Bialgebra.IsPrimitiveElem S x → ψ x = 0 → x = 0) ∧
        (∀ g, IsGroupLikeElem S g → ψ g = 1 → g = 1)
    change tests (IsLocalRing.maximalIdeal WittBase)
    rw [witt_uniformizer.maximalIdeal_eq]
    exact special_fiber_character_tests witt_uniformizer.prime witt_unit φ hi
  have hf := injective_of_character_tests f ht.1 ht.2
  exact flat_of_free_closed_fiber φ.toAlgHom
    (finite_hopf_free_over_subalgebra k _ _ f hf)
set_option backward.isDefEq.respectTransparency false in
/-- Schematic dominance survives the Witt vector base change, where the
character tests apply. Flatness descends from this faithfully flat cover. -/
theorem flat_of_schematic_dominance (G H : Grp (Over base)) (u : G ⟶ H)
    [IsCommMonObj G.X] [IsCommMonObj H.X] [IsFinite G.X.hom] [Flat G.X.hom]
    [IsFinite H.X.hom] [Flat H.X.hom] [IsSchemeTheoreticallyDominant u.hom.hom.left] :
    Flat u.hom.hom.left := by
  let i := Spec.map (CommRingCat.ofHom toWitt)
  obtain ⟨hf, hs⟩ : Flat i ∧ Surjective i :=
    (flat_and_surjective_SpecMap_iff _).mpr toWitt_faithfullyFlat
  let F := (Over.pullback i).mapGrp
  have : IsCommMonObj (F.obj G).X := inferInstanceAs (IsCommMonObj ((Over.pullback i).obj G.X))
  have : IsCommMonObj (F.obj H).X := inferInstanceAs (IsCommMonObj ((Over.pullback i).obj H.X))
  have : IsFinite (F.obj G).X.hom := inferInstanceAs (IsFinite (pullback.snd G.X.hom i))
  have : Flat (F.obj G).X.hom := inferInstanceAs (Flat (pullback.snd G.X.hom i))
  have : IsFinite (F.obj H).X.hom := inferInstanceAs (IsFinite (pullback.snd H.X.hom i))
  have : Flat (F.obj H).X.hom := inferInstanceAs (Flat (pullback.snd H.X.hom i))
  have sq := Lib.GroupHomExtension.base_change_square i u.hom.hom
  have : IsFinite (u.hom.hom.left ≫ H.X.hom) := u.hom.hom.w ▸ ‹IsFinite G.X.hom›
  have := IsFinite.of_comp u.hom.hom.left H.X.hom
  have : IsSchemeTheoreticallyDominant (F.map u).hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isPullback sq.flip
  have h := flat_of_hopf_model (.of WittBase) _ _ (F.map u) flat_witt_hopf
  have : MorphismProperty.DescendsAlong (@Flat.{0}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
    apply HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat)
    refine .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ hS hT ↦ ?_
    rw [RingHom.flat_algebraMap_iff] at hT ⊢
    rw [RingHom.faithfullyFlat_algebraMap_iff] at hS
    exact Module.Flat.of_flat_tensorProduct R T S
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Flat) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    sq ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
theorem Submission.Mazur.raynaud_faithfully_flat_at_five : ∀ (G H : CategoryTheory.Grp (CategoryTheory.Over Submission.Lib.ModularCuspChart.base)) (u : Quiver.Hom G H), CategoryTheory.IsCommMonObj G.X → CategoryTheory.IsCommMonObj H.X → Submission.Lib.AbelianSchemeTorsion.KilledBy 5 G → Submission.Lib.AbelianSchemeTorsion.KilledBy 5 H → AlgebraicGeometry.IsFinite G.X.hom → AlgebraicGeometry.Flat G.X.hom → AlgebraicGeometry.IsFinite H.X.hom → AlgebraicGeometry.Flat H.X.hom → AlgebraicGeometry.Surjective ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map u.hom.hom).left → AlgebraicGeometry.Flat u.hom.hom.left ∧ AlgebraicGeometry.Surjective u.hom.hom.left := by
  intro G H u hGcomm hHcomm _ hKilled hGfin hGflat hHfin hHflat hgen
  let i := Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
  have : IsSchemeTheoreticallyDominant i := Lib.GroupHomExtension.generic_point_schematically_dense _ _
  have hs := surjective_of_generic_dominant i u.hom.hom
  have : LocallyOfFinitePresentation H.X.hom := by
    have := Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
    have : IsNoetherianRing (CommRingCat.of BaseRing) := inferInstanceAs (IsNoetherianRing BaseRing)
    have : IsLocallyNoetherian base := inferInstanceAs (IsLocallyNoetherian (Spec (.of BaseRing)))
    infer_instance
  have : Etale ((Over.pullback i).obj H.X).hom :=
    Lib.EtaleGroupPower.etale_field_fiber_of_killed i H.X 5 (by norm_num) hKilled
  have : AlgebraicGeometry.IsReduced (pullback H.X.hom i) :=
    Lib.AbelianHomExtension.reduced_smooth_over_domain ℚ ((Over.pullback i).obj H.X).hom
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.fst H.X.hom i)
  have := IsSchemeTheoreticallyDominant.of_isDominant u.hom.hom.left
  exact ⟨flat_of_schematic_dominance G H u, hs⟩
