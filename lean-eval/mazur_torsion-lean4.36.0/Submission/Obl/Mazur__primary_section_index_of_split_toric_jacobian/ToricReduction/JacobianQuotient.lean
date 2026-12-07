import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ModelPrimary
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.QuotientCharacters
import Submission.Lib.AbelianImageQuotient.HeckeAction
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.PowerSection
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.JacobianQuotient
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open Submission.Lib.AbelianImageQuotient Submission.Lib.EisensteinWeakDescent.FieldKernel
open Kummer PrimaryCharacters PrimaryDivisible
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative AbelianScheme.smooth AbelianScheme.proper
variable {p ℓ : ℕ} {M : Model p} (D : FieldFactor M)
private abbrev hecke (t : M.T) := (exists_hecke_endomorphism M t).choose
private theorem hecke_square (t : M.T) :
    (hecke t).hom.hom ≫ D.q.hom.hom = D.q.hom.hom ≫ (rationalEnd D t).hom.hom := by
  apply RealizedAction.hom_ext
  intro x
  rw [← Category.assoc,← Category.assoc]
  have eq := (D.compatible t (Additive.ofMul x)).symm
  rw [(exists_hecke_endomorphism M t).choose_spec,(D.endomorphism t).choose_spec] at eq
  exact eq
private theorem point_power {A B : AbelianScheme baseQ} {F : Type} [Field F] [CharZero F]
    {f : A.group ⟶ B.group} {g : B.group ⟶ A.group} {m : ℕ}
    (h : f.hom.hom ≫ g.hom.hom = (𝟙 A.group.X : _ ⟶ _)^m) (x : test ℚ F ⟶ A.group.X) :
    testGroupMap g.hom.hom F (testGroupMap f.hom.hom F x) = x^m := by
  change (x ≫ f.hom.hom) ≫ g.hom.hom = x^m
  rw [Category.assoc,h,comp_pow,Category.comp_id]
variable {R F : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    (N : MarkedModel R F M.J) {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (T : TorusComponent ((Over.pullback (toResidue R)).mapGrp.obj N.group) X)
    (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : R))
private abbrev Z := primaryCoordinates N T hℓ hu
private abbrev q := (mapPrimary (testGroupMap D.q.hom.hom F) ℓ).comp (Z N T hℓ hu).symm.toMonoidHom
private abbrev s (v : D.A.group ⟶ M.J.group) := (Z N T hℓ hu).toMonoidHom.comp (mapPrimary (testGroupMap v.hom.hom F) ℓ)
private abbrev c := RealizedAction.characters M.action hecke (fun t ↦ (exists_hecke_endomorphism M t).choose_spec) N T
private abbrev d (t : M.T) := mapPrimary (testGroupMap (rationalEnd D t).hom.hom F) ℓ
omit [Module.Finite ℤ X] in
private theorem restrict_coordinates (u : M.J.group ⟶ M.J.group) (χ : Chars (ResidueField R) ℓ X) :
    restrict (ResidueField R) ℓ (RealizedAction.operator N T u).toAddMonoidHom χ =
      Z N T hℓ hu (mapPrimary (testGroupMap u.hom.hom F) ℓ ((Z N T hℓ hu).symm χ)) := by
  apply Subtype.ext
  have he := primaryCoordinates_map N T hℓ hu u ((Z N T hℓ hu).symm χ)
  exact (he.trans (by rw [show primaryCoordinates N T hℓ hu ((Z N T hℓ hu).symm χ) = χ from
    (Z N T hℓ hu).apply_symm_apply χ]; rfl)).symm
omit [Module.Finite ℤ X] in
private theorem equivariant (t : M.T) (χ : Chars (ResidueField R) ℓ X) :
    q D N T hℓ hu (restrict (ResidueField R) ℓ (c N T t).toAddMonoidHom χ) =
      d (F := F) (ℓ := ℓ) D t (q D N T hℓ hu χ) := by
  change mapPrimary _ _ ((Z N T hℓ hu).symm (restrict _ _ (RealizedAction.operator N T (hecke t)).toAddMonoidHom χ)) = _
  rw [restrict_coordinates N T hℓ hu,(Z N T hℓ hu).symm_apply_apply]
  apply Subtype.ext
  apply Subtype.ext
  change ((_ ≫ (hecke t).hom.hom) ≫ D.q.hom.hom) = (_ ≫ D.q.hom.hom) ≫ (rationalEnd D t).hom.hom
  rw [Category.assoc,hecke_square D,← Category.assoc]
  rfl
omit [Module.Finite ℤ X] in
private theorem projector (v : D.A.group ⟶ M.J.group) (χ : Chars (ResidueField R) ℓ X) :
    s D N T hℓ hu v (q D N T hℓ hu χ) =
      restrict (ResidueField R) ℓ (RealizedAction.operator N T (D.q ≫ v)).toAddMonoidHom χ := by
  rw [restrict_coordinates N T hℓ hu]
  apply (Z N T hℓ hu).injective.eq_iff.mpr
  apply Subtype.ext
  apply Subtype.ext
  exact Category.assoc ((Z N T hℓ hu).symm χ).val.val D.q.hom.hom v.hom.hom
private theorem vanishes (t : M.T) (ht : D.character t = 0) : d (F := F) (ℓ := ℓ) D t = 1 := by
  ext x : 1
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val ≫ (rationalEnd D t).hom.hom = 1
  rw [rationalEnd_zero D t ht,comp_one]
include hℓ hu in
set_option maxHeartbeats 1000000 in
/-- For any power section, the quotient local index has a toric lattice formula.
The lattice rank is the rank of the isogeny projector on the Jacobian's special torus. -/
theorem local_lattice [NeZero (ℓ : ResidueField R)] (P : PrimaryIsogeny D ℓ)
    (v : D.A.group ⟶ M.J.group) {m : ℕ} (hm : m ≠ 0)
    (ret : v.hom.hom ≫ D.q.hom.hom = (𝟙 D.A.group.X : _ ⟶ _)^m) :
    ∃ Y : Submodule ℤ X,
      Module.finrank ℤ Y = Module.finrank ℤ (RealizedAction.operator N T (D.q ≫ v)).range ∧
      ∃ C : M.T →+* Module.End ℤ Y, (∀ t, D.character t = 0 → C t = 0) ∧
        (testGroupMap P.h.hom.hom F).range.index * (C P.t).range.cardQuot =
          Nat.card (testGroupMap P.h.hom.hom F).ker := by
  let Q := q D N T hℓ hu
  let S := s D N T hℓ hu v
  let E := RealizedAction.operator N T (D.q ≫ v)
  let Y := QuotientCharacters.lattice Q
  let C := QuotientCharacters.action Q (c N T) (d (F := F) D) (equivariant D N T hℓ hu)
  have hE := projector D N T hℓ hu v
  have hq (x : test ℚ F ⟶ D.A.group.X) := point_power ret x
  have hqs (x : primary (test ℚ F ⟶ D.A.group.X) ℓ) : Q (S x) = x^m := by
    change mapPrimary _ _ ((Z N T hℓ hu).symm (Z N T hℓ hu _)) = _
    rw [(Z N T hℓ hu).symm_apply_apply]
    exact Subtype.ext (Subtype.ext (hq x.val.val))
  obtain ⟨U,hU,hd⟩ := exists_finiteIndex_divisible N T hℓ hu
  obtain ⟨k,hk⟩ := stabilizes_of_return hℓ (testGroupMap D.q.hom.hom F) (testGroupMap v.hom.hom F) hm hq U hd
  have onto : Function.Surjective Q := (primary_quotient_surjective hℓ hk _ _ hm hq).comp (Z N T hℓ hu).symm.surjective
  have bound (r : ℕ) (hr : r ≠ 0) : Finite (powMonoidHom (α := test ℚ F ⟶ D.A.group.X) r).ker :=
    finite_test_power_kernel F (test ℚ F).hom D.A.group.X r (Nat.cast_ne_zero.mpr hr)
  have : Finite S.ker := by
    have := bound m hm
    let a (x : S.ker) : (powMonoidHom (α := test ℚ F ⟶ D.A.group.X) m).ker :=
      ⟨x.val.val.val,congrArg (fun z : primary (test ℚ F ⟶ D.A.group.X) ℓ ↦ z.val.val)
        ((hqs x.val).symm.trans ((congrArg Q x.prop).trans Q.map_one))⟩
    apply Finite.of_injective a
    intro x y he
    have hh : x.val.val.val = y.val.val.val := congrArg (fun z : (powMonoidHom (α := test ℚ F ⟶ D.A.group.X) m).ker ↦ z.val) he
    exact Subtype.ext (Subtype.ext (Subtype.ext hh))
  have hc (t : M.T) (ht : D.character t = 0) : C t = 0 :=
    QuotientCharacters.action_zero Q (c N T) (d (F := F) D) _ hℓ t (vanishes D t ht)
  refine ⟨Y,QuotientCharacters.finrank_lattice Q E S hE hℓ hm hqs,C,hc,?_⟩
  let f := testGroupMap P.h.hom.hom F
  obtain ⟨n,u,h₁,h₂⟩ := primary_power_return D P
  let w := testGroupMap u.hom.hom F
  have retf (x : test ℚ F ⟶ D.A.group.X) : f (w x) = x^(ℓ^n) := point_power h₁ x
  have back (x : test ℚ F ⟶ D.A.group.X) : w (f x) = x^(ℓ^n) := point_power h₂ x
  have := bound (ℓ^k) (pow_ne_zero k hℓ.ne_zero)
  have hi := index_primary hk f w retf back
  let j := QuotientCharacters.comparison Q onto
  have := QuotientCharacters.finite_ker_comparison Q E S hE onto
  have ontoF := primary_quotient_surjective hℓ hk f w (pow_ne_zero n hℓ.ne_zero) retf
  have sq := QuotientCharacters.comparison_equivariant Q (c N T) (d (F := F) D) (equivariant D N T hℓ hu) onto P.t
  have eq : d (F := F) (ℓ := ℓ) D P.t = mapPrimary f ℓ := by
    change mapPrimary (testGroupMap (rationalEnd D P.t).hom.hom F) ℓ = _
    rw [rationalEnd_eq D P.t P.h P.realizes]
  have hj := QuotientCharacters.card_ker_of_isogeny j (QuotientCharacters.comparison_surjective Q hℓ onto)
    (mapPrimary f ℓ) (restrict (ResidueField R) ℓ (C P.t).toAddMonoidHom) ontoF (fun z ↦ eq ▸ sq z)
  obtain ⟨hFin,i,hex⟩ := primary_lattice_quotient D P C hc hℓ.ne_zero
  have hcard := QuotientCharacters.card_ker_restrict (k := ResidueField R) (C P.t).toAddMonoidHom hex
  exact (congrArg (f.range.index * ·) (hj.trans hcard).symm).trans hi
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.JacobianQuotient
