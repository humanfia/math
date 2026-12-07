import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldQuotient
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.FiniteHeckeImage
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualOperators
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodResidualField
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.CuspidalTorsion Submission.Lib.GeometricDivisors
open HeckeFieldSupport HeckeFieldQuotient
noncomputable section
attribute [local instance] FieldSupport.field FieldSupport.algebra FieldSupport.finite
variable {p : ℕ} {M : Model p} {B : AbelianScheme baseQ} {H : FieldSupport M B} (D : Realization H)
abbrev Galois := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
/-- Endomorphisms on the rational quotient factor through the image subring of the field. -/
def orderAction : H.character.range →+* AddMonoid.End (geometricGroup D.Q) :=
  (Ideal.Quotient.lift (RingHom.ker H.character) (action D)
    (fun t ht ↦ (action_eq_zero_iff D t).mpr ht)).comp
    (RingHom.quotientKerEquivRange H.character).symm.toRingHom
theorem orderAction_spec (t : M.T) :
    orderAction D (H.character.rangeRestrict t) = action D t := by
  have he : (RingHom.quotientKerEquivRange H.character).symm (H.character.rangeRestrict t) =
      Ideal.Quotient.mk _ t :=
    (RingEquiv.symm_apply_eq _).mpr rfl
  unfold orderAction
  rw [RingHom.comp_apply]
  change Ideal.Quotient.lift (RingHom.ker H.character) (action D) _ ((RingHom.quotientKerEquivRange H.character).symm _) = _
  rw [he]
  rfl
abbrev orderModule := Module.compHom (geometricGroup D.Q) (orderAction D)
theorem galois_natural {A C : AbelianScheme baseQ} (f : A.group ⟶ C.group) (g : Galois)
    (x : geometricGroup A) :
    galoisOnPoints C g (onPoints f x) = onPoints f (galoisOnPoints A g x) :=
  (Category.assoc _ (show Points A.group.X from x) f.hom.hom).symm
def linearGalois (g : Galois) :
    letI := orderModule D
    geometricGroup D.Q →ₗ[H.character.range] geometricGroup D.Q := by
  letI := orderModule D
  refine { galoisOnPoints D.Q g with map_smul' := ?_ }
  rintro r x
  obtain ⟨t,rfl⟩ := H.character.rangeRestrict_surjective r
  change galoisOnPoints D.Q g (orderAction D _ x) = orderAction D _ (galoisOnPoints D.Q g x)
  simp only [RingHom.id_apply, orderAction_spec]
  exact galois_natural (scalar D t) g x
/-- The good-prime Eichler–Shimura equation passes down at the original
torsion exponent, since the quotient has geometrically connected fibers. -/
theorem frobenius_on_quotient (r n : ℕ) (hn : n ≠ 0) (g : Galois)
    (h : ∀ x : geometricGroup M.J, n • x = 0 →
      galoisOnPoints M.J g (galoisOnPoints M.J g x) + r • x = M.action (M.op r) (galoisOnPoints M.J g x)) :
    ∀ x : geometricGroup D.Q, n • x = 0 →
      galoisOnPoints D.Q g (galoisOnPoints D.Q g x) + r • x = action D (M.op r) (galoisOnPoints D.Q g x) := by
  have := connected D
  intro x hx
  obtain ⟨z,hz,rfl⟩ := lift_torsion_of_connected D.q hn x hx
  rw [galois_natural, galois_natural, ← map_nsmul, ← map_add, h z hz, scalar_spec]
/-- A finite nonzero module with field scalar image has a maximal
annihilator and finite residue field. -/
theorem maximal_annihilator {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Nontrivial W] [Finite W] (hw : HasFieldScalarImage R W) :
    (Module.annihilator R W).IsMaximal ∧ Finite (R ⧸ Module.annihilator R W) := by
  let θ := Module.toAddMonoidEnd R W
  let m := Module.annihilator R W
  have : Finite (AddMonoid.End W) := Finite.of_injective (fun f : AddMonoid.End W ↦ (⇑f : W → W)) DFunLike.coe_injective
  have : Finite (R ⧸ m) := Finite.of_injective θ.kerLift (RingHom.kerLift_injective θ)
  have : m.IsPrime := by
    refine ⟨?_,?_⟩
    · intro e
      obtain ⟨w,hw'⟩ := exists_ne (0 : W)
      have h := Module.mem_annihilator.mp (show (1 : R) ∈ m from e ▸ trivial) w
      exact hw' ((one_smul R w).symm.trans h)
    · intro a b hab
      rcases hw a with ha | ha
      · exact Or.inl (Module.mem_annihilator.mpr ha)
      · right
        apply Module.mem_annihilator.mpr
        intro w
        apply ha
        change a • (b • w) = a • (0 : W)
        rw [← mul_smul, Module.mem_annihilator.mp hab w, smul_zero]
  exact ⟨Ideal.Quotient.maximal_of_isField m (Finite.isField_of_domain _), inferInstance⟩
include D in
/-- A single maximal ideal works for every specified good prime, even
if the family omits the level and the residual characteristic. -/
theorem exists_residual_eigenpoint {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : IsSimple B)
    (ht : HasPointOfOrder B ℓ) (S : Set ℕ)
    (good : ∀ r ∈ S, ∃ g : Galois, ∀ x : geometricGroup M.J, ℓ • x = 0 →
      galoisOnPoints M.J g (galoisOnPoints M.J g x) + r • x = M.action (M.op r) (galoisOnPoints M.J g x)) :
    ∃ m : Ideal H.character.range, m.IsMaximal ∧ Finite (H.character.range ⧸ m) ∧
      (ℓ : H.character.range) ∈ m ∧ (∃ x : geometricGroup D.Q, x ≠ 0 ∧ ∀ a ∈ m, orderAction D a x = 0) ∧
      ∀ r ∈ S, H.character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ m := by
  let := Fact.mk hℓ
  let := orderModule D
  let R := H.character.range
  let V := ↥(geometricGroup D.Q)
  let σ := linearGalois D
  let τ (i : Option Galois) : AddMonoid.End V :=
    i.elim (Module.toAddMonoidEnd R V 1) (fun g ↦ (σ g).toAddMonoidHom)
  obtain ⟨P,hP⟩ := ht
  have hb := (addOrder_geometricAdd P).trans hP
  have hne : D.toTarget.hom.hom ≠ 1 := by
    intro e
    apply H.nonzero
    rw [← D.comp_target]
    change _ ≫ D.toTarget.hom.hom = 1
    rw [e, comp_one]
  have fixed : HasFixedCyclicSubquotient τ ℓ (1 : ZMod ℓ) := by
    apply fixedCyclicSubquotient_change_target (b := geometricAdd P) (hb.trans (ZMod.addOrderOf_one ℓ).symm)
    apply fixedCyclicSubquotient_of_primaryLift (onPoints D.toTarget) _ ℓ hℓ _ hb
      (primaryLift_of_surjective_hom D.toTarget hne (surjective_target D hs) hℓ _ hb)
    rintro (_ | g) x hx
    · change onPoints D.toTarget ((1 : R) • x) = _
      rw [one_smul]
    · exact fixed_on_preimage_of_rational_cyclic D.toTarget P g x hx
  have : Finite (torsionModule R V ℓ) := finite_boundedTorsion D.Q hℓ.ne_zero
  obtain ⟨W,hw,hW,hfin,hscalar,hfix⟩ := exists_scalar_piece σ 1 (1 : ZMod ℓ)
    (by rwa [ZMod.addOrderOf_one]) _ (stable_torsionModule σ ℓ)
    (fixedCyclicSubquotient_on_torsion σ 1 ℓ _ fixed)
  obtain ⟨w,hwne,-⟩ := exists_fixed_of_fixedCyclicSubquotient _ (one_ne_zero : (1 : ZMod ℓ) ≠ 0) hfix none
  have : Nontrivial W := ⟨w,0,hwne⟩
  obtain ⟨hm,hfinite⟩ := maximal_annihilator hscalar
  have point : ∃ x : V, x ≠ 0 ∧ ∀ a ∈ Module.annihilator R W, orderAction D a x = 0 := by
    refine ⟨w.val,fun e ↦ hwne (Subtype.ext e),fun a ha ↦ ?_⟩
    exact congrArg Subtype.val (Module.mem_annihilator.mp ha w)
  refine ⟨Module.annihilator R W, hm, hfinite, Module.mem_annihilator.mpr (fun w ↦ ?_),point,?_⟩
  · rw [Nat.cast_smul_eq_nsmul]
    exact Subtype.ext (hW w.property)
  · intro r hr
    obtain ⟨g,hg⟩ := good r hr
    obtain ⟨v,hv,hgv⟩ := exists_fixed_of_fixedCyclicSubquotient _ (one_ne_zero : (1 : ZMod ℓ) ≠ 0) hfix (some g)
    have hg' : galoisOnPoints D.Q g v.val = v.val := congrArg Subtype.val hgv
    have he := frobenius_on_quotient D r ℓ hℓ.ne_zero g hg v.val (hW v.property)
    rw [hg',hg'] at he
    apply mem_annihilator_of_fixed hscalar _ v hv
    rw [sub_smul, Nat.cast_smul_eq_nsmul, add_smul, one_smul, sub_eq_zero]
    apply Subtype.ext
    change orderAction D (H.character.rangeRestrict (M.op r)) v.val = v.val + r • v.val
    rw [orderAction_spec]
    exact he.symm
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodResidualField
