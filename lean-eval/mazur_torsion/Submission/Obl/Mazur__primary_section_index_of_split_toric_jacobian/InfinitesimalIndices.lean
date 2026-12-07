import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Lift
import Submission.Lib.EisensteinWeakDescent.IsogenyIndices
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open AlgebraicGeometry CategoryTheory MonObj GrpObj IsLocalRing
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
open Submission.Lib.EisensteinWeakDescent.IsogenyIndices
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
variable (G : Over (Spec (.of R))) [GrpObj G]
variable (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
/-- Infinitesimal points based at the identity section. -/
def jets : Subgroup (thickening sR M ⟶ G) where
  carrier := {a | zeroSection sR ≫ a = 1}
  one_mem' := comp_one _
  mul_mem' ha hb := (MonObj.comp_mul ..).trans (by rw [ha, hb, _root_.one_mul])
  inv_mem' ha := (GrpObj.comp_inv ..).trans (by rw [ha, inv_one])
variable {M} {N : Type u} [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
/-- Change the module of infinitesimal coefficients. -/
def changeJets (v : M →ₗ[R] N) : jets G M →* jets G N where
  toFun a := ⟨change sR v ≫ a.val, by
    change zeroSection sR ≫ change sR v ≫ a.val = 1
    rw [← Category.assoc, zeroSection_change]
    exact a.prop⟩
  map_one' := Subtype.ext (comp_one _)
  map_mul' _ _ := Subtype.ext (MonObj.comp_mul ..)
variable {G} {H J : Over (Spec (.of R))} [GrpObj H] [GrpObj J]
/-- The tangent map of a group homomorphism, on first-order points. -/
def mapJets (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (f : G ⟶ H) [IsMonHom f] : jets G M →* jets H M where
  toFun a := ⟨a.val ≫ f, by
    change zeroSection sR ≫ a.val ≫ f = 1
    rw [← Category.assoc, show zeroSection sR ≫ a.val = 1 from a.prop, one_comp]⟩
  map_one' := Subtype.ext (one_comp _)
  map_mul' _ _ := Subtype.ext (MonObj.mul_comp ..)
omit [IsLocalRing R] in
theorem mapJets_comp (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g] :
    mapJets M (f ≫ g) = (mapJets M g).comp (mapJets M f) :=
  MonoidHom.ext fun x ↦ Subtype.ext (Category.assoc x.val f g).symm
omit [IsLocalRing R] in
theorem change_mapJets (v : M →ₗ[R] N) (f : G ⟶ H) [IsMonHom f] (a : jets G M) :
    changeJets H v (mapJets M f a) = mapJets N f (changeJets G v a) :=
  Subtype.ext (Category.assoc (change sR v) a.val f).symm
variable (G)
include G in
/-- Infinitesimal points of a smooth group lift when the infinitesimal
coefficient module is replaced by any module surjecting onto it. -/
theorem changeJets_surjective [Smooth G.hom] (v : M →ₗ[R] N) (hv : Function.Surjective v) :
    Function.Surjective (changeJets G v) := by
  intro a
  obtain ⟨b, hb⟩ := lift_smooth (inferInstance : Smooth G.hom) v hv a.val
  have he : zeroSection sR ≫ b = 1 := by
    have eq := congrArg (zeroSection sR ≫ ·) hb
    rw [← Category.assoc, zeroSection_change] at eq
    exact eq.trans a.prop
  exact ⟨⟨b, he⟩, Subtype.ext hb⟩
/-- Integral infinitesimal multiplication is injective for every nonzero scalar. -/
theorem pow_injective [IsDomain R] (n : ℕ) (hn : (n : R) ≠ 0) :
    Function.Injective (fun a : jets G R ↦ a^n) := by
  intro a b h
  have e : a.val ^ n = b.val ^ n := congrArg Subtype.val h
  rw [pow_eq_change sR a.val a.prop, pow_eq_change sR b.val b.prop] at e
  apply Subtype.ext
  exact change_injective _ (fun x y e ↦ mul_left_cancel₀ hn (by simpa [nsmul_eq_mul] using e)) e
variable [IsDomain R] (ℓ : ℕ) (hℓ : (ℓ : R) ≠ 0)
  (hmax : maximalIdeal R = Ideal.span {(ℓ : R)})
local instance : Module Rᵐᵒᵖ (ResidueField R) :=
  Module.compHom (ResidueField R) (RingEquiv.toOpposite R).symm.toRingHom
local instance : IsCentralScalar R (ResidueField R) := ⟨fun _ _ ↦ rfl⟩
private abbrev red : R →ₗ[R] ResidueField R := Algebra.linearMap R (ResidueField R)
omit [IsDomain R] in
private theorem reduce_scalar (hmax : maximalIdeal R = Ideal.span {(ℓ : R)}) :
    (ℓ : ResidueField R) = 0 := by
  rw [← map_natCast (residue R)]
  exact (residue_eq_zero_iff _).mpr (hmax ▸ Ideal.subset_span (Set.mem_singleton _))
include hℓ hmax in
/-- Reduction of integral tangent points modulo ℓ has precisely the ℓ-multiples as kernel. -/
theorem ker_reduce_jets [IsCommMonObj G] :
    (changeJets G (red (R := R))).ker = (powMonoidHom ℓ : jets G R →* jets G R).range := by
  let i := ℓ • (LinearMap.id : R →ₗ[R] R)
  have hi : Function.Injective i := fun x y e ↦ mul_left_cancel₀ hℓ (by simpa [i,nsmul_eq_mul] using e)
  have hz : (red (R := R)).comp i = 0 := by
    apply LinearMap.ext
    intro r
    change residue R (ℓ • r) = 0
    rw [nsmul_eq_mul, map_mul, map_natCast, reduce_scalar ℓ hmax, zero_mul]
  ext x
  constructor
  · intro hx
    have e : change sR (red (R := R)) ≫ x.val = change sR (0 : R →ₗ[R] ResidueField R) ≫ x.val := by
      rw [change_zero, Category.assoc, show zeroSection sR ≫ x.val = 1 from x.prop, comp_one]
      exact congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := factor_change (red (R := R)) i hi (fun r hr ↦ by
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hmax ▸ ((residue_eq_zero_iff r).mp hr))
      exact ⟨s, by simpa [i, nsmul_eq_mul] using hs.symm⟩) x.val e
    have hy₀ : zeroSection sR ≫ y = 1 := by
      have he := congrArg (zeroSection sR ≫ ·) hy
      rw [← Category.assoc, zeroSection_change] at he
      exact he.trans x.prop
    exact ⟨⟨y,hy₀⟩, Subtype.ext ((pow_eq_change sR y hy₀ ℓ).trans hy)⟩
  · rintro ⟨y, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change change sR (red (R := R)) ≫ y.val^ℓ = 1
    rw [pow_eq_change sR y.val y.prop, change_comp_assoc, hz, change_zero, Category.assoc,
      show zeroSection sR ≫ y.val = 1 from y.prop, comp_one]
include hℓ hmax in
/-- Every nonzero special tangent vector killed by an isogeny gives a class
of order ℓ in its integral tangent cokernel. -/
theorem prime_dvd_tangent_index [IsCommMonObj G] [IsCommMonObj H] [Smooth G.hom]
    (hp : ℓ.Prime) (f : G ⟶ H) [IsMonHom f] (hi : Function.Injective (mapJets R f))
    (z : jets G (ResidueField R)) (hz : z ≠ 1) (he : mapJets (ResidueField R) f z = 1) :
    ℓ ∣ (mapJets R f).range.index := by
  obtain ⟨x, hx⟩ := changeJets_surjective G (red (R := R)) (residue_surjective (R := R)) z
  have hred : mapJets R f x ∈ (changeJets H (red (R := R))).ker := by
    rw [MonoidHom.mem_ker, change_mapJets, hx, he]
  rw [ker_reduce_jets H ℓ hℓ hmax] at hred
  obtain ⟨y, hy⟩ := hred
  let q := QuotientGroup.mk' (mapJets R f).range
  have hy' : y^ℓ = mapJets R f x := hy
  have hn : q y ≠ 1 := by
    intro eq
    obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff y).mp eq
    have eq' : x = t^ℓ := hi (hy'.symm.trans (by rw [map_pow, ht]))
    have hm : t^ℓ ∈ (changeJets G (red (R := R))).ker := by
      rw [ker_reduce_jets G ℓ hℓ hmax]
      exact ⟨t,rfl⟩
    exact hz (hx ▸ (eq' ▸ (MonoidHom.mem_ker.mp hm) : changeJets G (red (R := R)) x = 1))
  have ht : (q y)^ℓ = 1 := by
    rw [← map_pow,hy']
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  have : Fact ℓ.Prime := ⟨hp⟩
  exact orderOf_eq_prime ht hn ▸ orderOf_dvd_natCard (q y)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
