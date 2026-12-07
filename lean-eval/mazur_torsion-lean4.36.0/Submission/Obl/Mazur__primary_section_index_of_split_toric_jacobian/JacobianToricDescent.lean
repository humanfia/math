import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.JacobianQuotient
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ProjectorRank
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open Submission.Lib.SplitToricReduction (AtLevel)
open Kummer
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative AtLevel.group AtLevel.free AtLevel.finite
variable {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] {M : Model p}
    (D : FieldFactor M) (P : PrimaryIsogeny D ℓ) (H : PrimeLayerChain P.h ℓ)
/-- View the shared model in the local section and character constructions. -/
def levelModel {A : AbelianScheme baseQ} (B : AtLevel p A) :
    MarkedModel (levelWittRing p) (FractionRing (levelWittRing p)) A := ⟨B.model⟩
/-- The geometric component carried by the library's level-reduction data. -/
def levelComponent {A : AbelianScheme baseQ} (B : AtLevel p A) :
    TorusComponent ((Over.pullback (toResidue (levelWittRing p))).mapGrp.obj (levelModel B).group) B.lattice :=
  ⟨B.component.inclusion,B.component.immersion,B.component.range_eq⟩
include H in
/-- When the specialization of the isogeny projector has the dimension of the field factor,
toric reduction of the Jacobian alone supplies the rational index. -/
private theorem primary_index_from_jacobian_of_rank (hg : GoodAway D.A p) (hd : ℓ ∣ p - 1) (B : AtLevel p M.J)
    (v : D.A.group ⟶ M.J.group) {m : ℕ} (hm : m ≠ 0)
    (ret : v.hom.hom ≫ D.q.hom.hom = (𝟙 D.A.group.X : _ ⟶ _)^m)
    (hrank : SmoothOfRelativeDimension
      (Module.finrank ℤ (RealizedAction.operator (levelModel B) (levelComponent B) (D.q ≫ v)).range) D.A.group.X.hom) :
    (rationalMap P.h.hom.hom).range.FiniteIndex ∧
      (rationalMap P.h.hom.hom).range.index ≤ Nat.card (rationalMap P.h.hom.hom).ker := by
  let R := levelWittRing p
  have hπ : Irreducible (p : R) := WittVector.irreducible p
  have : IsAdicComplete (maximalIdeal R) R := hπ.maximalIdeal_eq ▸ inferInstance
  have : IsAlgClosed (ResidueField R) := witt_residue_algClosed p
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue R)]
    exact (residue_eq_zero_iff _).mpr (hπ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
  have hne : ℓ ≠ p := by
    rintro rfl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) hd
    have := hp.out.one_lt
    omega
  have : NeZero (ℓ : ResidueField R) := ⟨fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp
    ((CharP.cast_eq_zero_iff _ _ _).mp h)).symm⟩
  have hu : IsUnit (ℓ : R) := IsUnit.of_map (residue R) _ (by
    rw [map_natCast,isUnit_iff_ne_zero]
    exact NeZero.ne _)
  obtain ⟨Y,hY,C,hC,hloc⟩ := JacobianQuotient.local_lattice D (levelModel B) (levelComponent B) hℓ.out hu P v hm ret
  exact primary_index_of_toric_chain D P H hg hne R (FractionRing R) hπ _ hY C hC
    (primary_lattice_injective D P C hC hℓ.out.ne_zero) hloc
include H in
/-- A split toric model of the modular Jacobian at the level gives the rational
section-index bound for every Hecke field quotient with the given chain. -/
theorem primary_index_from_jacobian (hg : GoodAway D.A p) (hd : ℓ ∣ p - 1) (B : AtLevel p M.J) :
    (rationalMap P.h.hom.hom).range.FiniteIndex ∧
      (rationalMap P.h.hom.hom).range.index ≤ Nat.card (rationalMap P.h.hom.hom).ker := by
  have := D.onto
  obtain ⟨m,hm,v,hv⟩ := Mazur__abelian_quotient_good_reduction_at_five.positive_power_section M.J D.A D.q
  exact primary_index_from_jacobian_of_rank D P H hg hd B v hm.ne' hv
    (dimension_of_projector (levelModel B) (levelComponent B) D.q v hm.ne' hv)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
