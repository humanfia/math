import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ToricPower
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction Submission.Lib.ToricIdentityModel
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open SemistablePicard DivisorNeighborhood IntegralTranslations
noncomputable section
variable (p : ℕ) [Fact p.Prime] [CharZero (wittRing p)]
variable (M : Submission.Lib.PrimeEisensteinQuotient.Model p)
theorem represented_witt_presentation :
    ∃ I : Presentation (wittRing p) (FractionRing (wittRing p)) M.J,
      Nonempty (yonedaGrp.obj I.group ≅ wittPicard p) := by
  let R := wittRing p
  have : IsAlgClosed (closedField p) :=
    Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  have := closedCharP p
  let := ZMod.algebra (closedField p) p
  have : IsAdicComplete (maximalIdeal R) R :=
    (WittVector.irreducible p (k := AlgebraicClosure (ZMod p))).maximalIdeal_eq ▸ inferInstance
  obtain ⟨D⟩ := exists_torusMark p (closedField p)
  have bc : D.BranchCriterion := fun A _ _ _ ↦ D.balanced_classes (sectionOver p (closedField p)) A
  obtain ⟨H,sm,σ,hσ⟩ := witt_identity_chart p
  have : IsLocallyNoetherian H.space.left := LocallyOfFiniteType.isLocallyNoetherian H.space.hom
  have he : Picard.pull (wittCurve p ◁ σ).left H.value.val = 1 :=
    congrArg (fun x : (fullWittPicard p).obj (op (base _)) ↦ x.val) hσ
  obtain ⟨U,hU,gen⟩ := generic_neighborhood p H.space H.value.val σ he
  obtain ⟨V,hV,cl⟩ := closed_neighborhood p H.space H.value.val σ he
  obtain ⟨Q,smQ,s,hs⟩ := balanced_chart_of_neighborhood p H sm σ hσ (U ⊓ V) ⟨hU,hV⟩ (by
    intro E _ _ t f h
    rcases field_of_trait (FractionRing R) t with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · have : CharZero E := (RingHom.charZero_iff (Spec.preimage u).hom.injective).mp inferInstance
      exact gen E _ f h.1
    · exact cl E v f h.2)
  let F := wittPicard p
  have cov : OpenChart.GeometricAtlas (F ⋙ forget _) := by
    apply atlas_of_closed p M
    apply geometric_cover R F Q (D.parameters bc) smQ
    let j := toBase (residueBase R)
    refine ⟨j ≫ s,?_⟩
    change F.map (j ≫ s).op Q.value = 1
    rw [op_comp,F.map_comp]
    change F.map j.op (F.map s.op Q.value) = 1
    rw [show F.map s.op Q.value = 1 from hs,map_one]
  obtain ⟨G,smG,⟨e⟩⟩ := represented_of_atlas p cov
  let g := genericMark p M G e
  let t := D.closedMark bc (closedMap p) G smG e
  let I : Presentation R (FractionRing R) M.J := {
    group := G
    smooth := smG
    separated := represented_separated p G e
    qc := quasiCompact_of_markings g t
    commutative := represented_commutative p G e
    mark := g
    lattice := D.lattice
    free := D.lattice_free
    finite := D.lattice_finite
    special := t }
  exact ⟨I,⟨e⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
