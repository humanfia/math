import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UniversalEqualizer
open TensorProduct LinearMap
open scoped TensorProduct
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
/-- Surjectivity onto the kernel modulo the uniformizer makes the image
saturated and hence the cokernel flat. -/
theorem flat_cokernel (d : N →ₗ[R] P) [Module.Flat R P]
    {π : R} (hπ : Irreducible π)
    (lift : ∀ n p, d n = π • p → ∃ z : N, d z = 0 ∧ ∃ v, n = z + π • v) :
    Module.Flat R (P ⧸ d.range) := by
  let Q := P ⧸ d.range
  have hinj : IsSMulRegular Q π := by
    apply (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom Q π)).mpr
    intro x hx
    obtain ⟨p, rfl⟩ := d.range.mkQ_surjective x
    change π • d.range.mkQ p = 0 at hx
    rw [← map_smul] at hx
    obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp hx
    obtain ⟨z, hz, v, rfl⟩ := lift n p hn
    rw [map_add, hz, zero_add, map_smul] at hn
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,
      Module.Flat.isSMulRegular_of_nonZeroDivisors (M := P)
        (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero) hn⟩
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro x ⟨⟨r, hr⟩, h⟩
  obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hr) hπ
  change r • x = 0 at h
  rw [he, mul_smul, IsUnit.smul_eq_zero u.isUnit] at h
  exact (hinj.pow n) (h.trans (smul_zero _).symm)
/-- A complex exact over the DVR stays exact after an arbitrary tensor
product when its middle kernel lifts from the residue field. -/
theorem tensor_exact (b : M →ₗ[R] N) (d : N →ₗ[R] P) [Module.Flat R P]
    (ex : Function.Exact b d) {π : R} (hπ : Irreducible π)
    (lift : ∀ n p, d n = π • p → ∃ z : N, d z = 0 ∧ ∃ v, n = z + π • v)
    (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Exact (b.lTensor T) (d.lTensor T) := by
  have := flat_cokernel d hπ lift
  let q := d.range.mkQ
  have h := LinearMap.lTensor_injective_of_exact_of_flat q d.range.mkQ_surjective
    d.range.subtype Subtype.val_injective (fun x => by simp [q]) T
  have e : Function.Exact b d.rangeRestrict := fun x =>
    (show d.rangeRestrict x = 0 ↔ d x = 0 from Subtype.ext_iff).trans (ex x)
  have hex := (lTensor_exact T e d.surjective_rangeRestrict).comp_injective _ h (map_zero _)
  simpa only [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict] using hex
open scoped Pointwise
/-- Testing the complex over the ring and its residue field suffices for
exactness after all changes of scalars, including nonflat ones. -/
theorem tensor_exact_of_residue (b : M →ₗ[R] N) (d : N →ₗ[R] P) [Module.Flat R P]
    (ex : Function.Exact b d)
    (res : Function.Exact (b.lTensor (IsLocalRing.ResidueField R))
      (d.lTensor (IsLocalRing.ResidueField R)))
    (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Exact (b.lTensor T) (d.lTensor T) := by
  let I := IsLocalRing.maximalIdeal R
  let k := R ⧸ I
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hi : I = Ideal.span {π} := hπ.maximalIdeal_eq
  apply tensor_exact b d ex hπ _ T
  intro n p hp
  have hr : (1 : k) ⊗ₜ[R] d n = 0 := by
    rw [hp, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap R k π = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (hi ▸ Ideal.mem_span_singleton_self _), zero_tmul]
  obtain ⟨y, hy⟩ := (res ((1 : k) ⊗ₜ[R] n)).mp hr
  obtain ⟨m, hm⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective (quotTensorEquivQuotSMul M I y)
  have hm' : (1 : k) ⊗ₜ[R] m = y := (quotTensorEquivQuotSMul M I).injective
    ((quotTensorEquivQuotSMul_mk_one_tmul I m).trans hm)
  rw [← hm'] at hy
  change (1 : k) ⊗ₜ[R] b m = (1 : k) ⊗ₜ[R] n at hy
  have hd : n - b m ∈ I • (⊤ : Submodule R N) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← quotTensorEquivQuotSMul_mk_one_tmul, tmul_sub, hy, sub_self, map_zero]
  rw [hi, Submodule.ideal_span_singleton_smul] at hd
  obtain ⟨v, _, hv⟩ := hd
  change π • v = n - b m at hv
  exact ⟨b m, (ex _).mpr ⟨_, rfl⟩, v, by rw [hv]; abel⟩
section Algebras
variable {A D : Type*} [CommRing A] [CommRing D] [Algebra R A] [Algebra R D]
/-- The two restrictions on an affine cover of a separated scheme. -/
def ScalarEqualizer (f g : A →ₐ[R] D) : Prop :=
  ∀ x, f x = g x → ∃ r : R, algebraMap R A r = x
omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem exact_of_scalar (f g : A →ₐ[R] D) (h : ScalarEqualizer f g) :
    Function.Exact (Algebra.linearMap R A) (f.toLinearMap - g.toLinearMap) := by
  intro x
  change f x - g x = 0 ↔ x ∈ Set.range (algebraMap R A)
  rw [sub_eq_zero]
  exact ⟨h x, by rintro ⟨r, rfl⟩; simp⟩
variable (f g : A →ₐ[R] D)
abbrev baseMap (T : Type*) [CommRing T] [Algebra R T] (f : A →ₐ[R] D) :
    T ⊗[R] A →ₐ[T] T ⊗[R] D := Algebra.TensorProduct.map (AlgHom.id T T) f
omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem tensor_diff (T : Type*) [CommRing T] [Algebra R T] (x : T ⊗[R] A) :
    (f.toLinearMap - g.toLinearMap).lTensor T x = baseMap T f x - baseMap T g x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => exact tmul_sub ..
  | add x y hx hy => simp only [map_add, hx, hy]; abel
omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem tensor_scalar (T : Type*) [CommRing T] [Algebra R T] (y : T ⊗[R] R) :
    (Algebra.linearMap R A).lTensor T y = algebraMap T (T ⊗[R] A) (TensorProduct.rid R T y) := by
  induction y using TensorProduct.inductionOn with
  | tmul t r =>
    change t ⊗ₜ[R] algebraMap R A r = (r • t) ⊗ₜ[R] (1 : A)
    rw [smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]
/-- Equalizers consisting of scalars on a DVR and its closed fiber consist
of scalars over every algebra, provided the overlap ring is flat. -/
theorem scalar_baseChange [Module.Flat R D] (h : ScalarEqualizer f g)
    (hk : ScalarEqualizer (baseMap (IsLocalRing.ResidueField R) f)
      (baseMap (IsLocalRing.ResidueField R) g))
    (T : Type*) [CommRing T] [Algebra R T] : ScalarEqualizer (baseMap T f) (baseMap T g) := by
  let k := IsLocalRing.ResidueField R
  have e := exact_of_scalar f g h
  have he : Function.Exact ((Algebra.linearMap R A).lTensor k)
      ((f.toLinearMap - g.toLinearMap).lTensor k) := by
    intro x
    rw [tensor_diff, sub_eq_zero]
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := hk x hx
      exact ⟨r ⊗ₜ[R] 1, by simp⟩
    · rintro ⟨y, rfl⟩
      rw [tensor_scalar, AlgHom.commutes, AlgHom.commutes]
  intro x hx
  obtain ⟨y, rfl⟩ := (tensor_exact_of_residue _ _ e he T x).mp
    ((tensor_diff f g T x).trans (sub_eq_zero.mpr hx))
  exact ⟨_, (tensor_scalar T y).symm⟩
end Algebras
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UniversalEqualizer
