-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/TraitStalks.lean.
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Valuation
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R k : CommRingCat.{u}} {X Z : Scheme.{u}}
/-- Scalars in the local ring of a point on a scheme over an affine base. -/
def stalkScalar (g : X ⟶ Spec R) (x : X) : R ⟶ X.presheaf.stalk x :=
  Spec.preimage (X.fromSpecStalk x ≫ g)
theorem stalkScalar_comp (i : Z ⟶ X) (g : X ⟶ Spec R) (z : Z) :
    stalkScalar g (i z) ≫ i.stalkMap z = stalkScalar (i ≫ g) z := by
  apply Spec.map_injective
  rw [Spec.map_comp,stalkScalar,Spec.map_preimage,← Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,stalkScalar,Spec.map_preimage]
theorem stalkScalar_base (h : Z ⟶ Spec k) (ρ : R ⟶ k) (z : Z) :
    stalkScalar (h ≫ Spec.map ρ) z = ρ ≫ stalkScalar h z := by
  rw [stalkScalar,← Category.assoc,Spec.preimage_comp,Spec.preimage_map]
  rfl
private theorem local_factor {T : CommRingCat.{u}} [IsLocalRing T] (g : Spec T ⟶ Z) {z : Z}
    (he : g (closedPoint T) = z) : ∃ v : Z.presheaf.stalk z ⟶ T,
    Spec.map v ≫ Z.fromSpecStalk z = g := by
  subst z
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
/-- Stalks on the scheme-theoretic special fiber are exactly the quotients by
the uniformizer, even if the total scheme or its local ring is singular. -/
theorem closed_stalk_kernel {g : X ⟶ Spec R} {i : Z ⟶ X} {h : Z ⟶ Spec k}
    {ρ : R ⟶ k} (square : IsPullback i h g (Spec.map ρ))
    (onto : Function.Surjective ρ.hom) {π : R} (hπ : RingHom.ker ρ.hom = Ideal.span {π})
    (z : Z) : RingHom.ker (i.stalkMap z).hom = Ideal.span {stalkScalar g (i z) π} := by
  let B := X.presheaf.stalk (i z)
  let σ := stalkScalar g (i z)
  let I : Ideal B := Ideal.span {σ π}
  let f := i.stalkMap z
  have base : σ ≫ f = ρ ≫ stalkScalar h z := by rw [stalkScalar_comp,square.w,stalkScalar_base]
  have kill : I ≤ RingHom.ker f.hom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h0 : ρ π = 0 := (RingHom.mem_ker).mp (hπ.symm ▸ Ideal.mem_span_singleton_self π)
    refine (ConcreteCategory.congr_hom base π).trans ?_
    change stalkScalar h z (ρ π) = 0
    rw [h0,map_zero]
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (RingHom.ker_ne_top f.hom) kill)
  let q : B ⟶ CommRingCat.of (B ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' q.hom Ideal.Quotient.mk_surjective
  have : IsLocalHom q.hom := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let φ := σ ≫ q
  have hk : RingHom.ker ρ.hom ≤ RingHom.ker φ.hom := by
    rw [hπ,Ideal.span_singleton_le_iff_mem]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (σ π))
  let ψ := CommRingCat.ofHom (RingHom.liftOfSurjective ρ.hom onto ⟨φ.hom,hk⟩)
  have he : ρ ≫ ψ = φ := CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ _ ⟨φ.hom,hk⟩)
  let b := Spec.map q ≫ X.fromSpecStalk (i z)
  have hb : b ≫ g = Spec.map ψ ≫ Spec.map ρ := by
    rw [← Spec.map_comp,he]
    dsimp only [b,φ]
    rw [Category.assoc,Spec.map_comp,show Spec.map σ = X.fromSpecStalk _ ≫ g from Spec.map_preimage _]
  let a := square.lift b (Spec.map ψ) hb
  have ha : a ≫ i = b := square.lift_fst _ _ _
  have : IsClosedImmersion (Spec.map ρ) := IsClosedImmersion.spec_of_surjective ρ onto
  have : IsClosedImmersion i := MorphismProperty.of_isPullback square.flip inferInstance
  have az : a (closedPoint (B ⧸ I)) = z := by
    apply i.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply,ha]
    change X.fromSpecStalk _ (PrimeSpectrum.comap q.hom (closedPoint _)) = _
    rw [comap_closedPoint,Scheme.fromSpecStalk_closedPoint]
  obtain ⟨v,hv⟩ := local_factor a az
  have eq : f ≫ v = q := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (i z))).mp
    rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc,hv,ha]
  refine le_antisymm (fun t ht ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) kill
  exact (ConcreteCategory.congr_hom eq t).symm.trans ((congrArg v (show f t = 0 from ht)).trans (map_zero _))
/-- Flatness over the base keeps a regular base parameter regular in every stalk. -/
theorem stalkScalar_regular (g : X ⟶ Spec R) [Flat g] {π : R} (hp : IsRegular π) (x : X) :
    IsRegular (stalkScalar g x π) := by
  let σ := stalkScalar g x
  let := σ.hom.toAlgebra
  have := Submission.Obl.Mazur__abelian_five_torsion_finite_flat.flat_fromSpecStalk x
  have hf : σ.hom.Flat := by
    rw [← Flat.SpecMap_iff,show Spec.map σ = X.fromSpecStalk x ≫ g from Spec.map_preimage _]
    infer_instance
  have : Module.Flat R (X.presheaf.stalk x) := hf
  apply (Commute.isRegular_iff (fun _ ↦ Commute.all _ _)).mpr
  exact IsSMulRegular.of_flat (S := X.presheaf.stalk x) (show IsSMulRegular R π from hp.left)
/-- Horizontal primes in every local ring inherit the valuation property of the generic curve. -/
theorem horizontal_valuative {Y : Scheme.{u}} (g : X ⟶ Spec R) (j : Y ⟶ X) [IsOpenImmersion j]
    (π : R) (range : ∀ x : X, π ∉ (g x).asIdeal → x ∈ Set.range j)
    (val : ∀ y : Y, PreValuationRing (Y.presheaf.stalk y)) (x : X)
    (P : Ideal (X.presheaf.stalk x)) [P.IsPrime] (hP : stalkScalar g x π ∉ P) :
    PreValuationRing (Localization.AtPrime P) := by
  let B := X.presheaf.stalk x
  let p : PrimeSpectrum B := ⟨P,inferInstance⟩
  let b := X.fromSpecStalk x
  have e : g (b p) = PrimeSpectrum.comap (stalkScalar g x).hom p :=
    congrArg (fun u : Spec B ⟶ Spec R ↦ u p) (Spec.map_preimage (b ≫ g)).symm
  obtain ⟨y,hy⟩ := range (b p) (e ▸ hP)
  have hv : PreValuationRing (X.presheaf.stalk (b p)) := by
    rw [← hy]
    have := val y
    let u := (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
    exact u.surjective.preValuationRing u.toMulEquiv.toMulHom
  have : PreValuationRing ((Spec B).presheaf.stalk p) :=
    Function.Surjective.preValuationRing (b.stalkMap p).hom.toMonoidHom.toMulHom (b.stalkMap_surjective p)
  let u := (Spec.stalkIso B p).commRingCatIsoToRingEquiv
  exact u.surjective.preValuationRing u.toMulEquiv.toMulHom
/-- A closed point of the special curve over an algebraically closed residue field
has base scalars surjecting on the residue field of its total-space stalk. -/
theorem closed_scalar_lifts {K : Type u} [Field K] [IsAlgClosed K]
    {g : X ⟶ Spec R} {i : Z ⟶ X} {h : Z ⟶ Spec (.of K)} [LocallyOfFiniteType h]
    {ρ : R ⟶ CommRingCat.of K} (square : IsPullback i h g (Spec.map ρ))
    (onto : Function.Surjective ρ.hom) (z : Z) (hz : IsClosed ({z} : Set Z))
    (b : X.presheaf.stalk (i z)) : ∃ r : R, b - stalkScalar g (i z) r ∈ maximalIdeal _ := by
  let e := residueFieldIsoBase h z hz
  let v := i.stalkMap z ≫ Z.residue z ≫ e.hom
  have ise : stalkScalar h z ≫ Z.residue z = e.inv := by
    apply Spec.map_injective
    rw [Spec.map_comp,stalkScalar,Spec.map_preimage,← Category.assoc,SpecMap_residueFieldIsoBase_inv]
    rfl
  have he : stalkScalar g (i z) ≫ v = ρ := by
    dsimp only [v]
    rw [← Category.assoc,stalkScalar_comp,square.w,stalkScalar_base,Category.assoc,
      ← Category.assoc (stalkScalar h z),ise,e.inv_hom_id,Category.comp_id]
  have vs : Function.Surjective v.hom := by
    intro a
    obtain ⟨c,hc⟩ := onto a
    exact ⟨stalkScalar g (i z) c,(ConcreteCategory.congr_hom he c).trans hc⟩
  obtain ⟨r,hr⟩ := onto (v b)
  refine ⟨r,?_⟩
  rw [← IsLocalRing.ker_eq_maximalIdeal v.hom vs,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hr.symm.trans (ConcreteCategory.congr_hom he r).symm
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
