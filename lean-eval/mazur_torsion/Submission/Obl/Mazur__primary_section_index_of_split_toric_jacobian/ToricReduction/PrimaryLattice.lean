import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LatticeDeterminant
import Submission.Lib.PrimaryHeckeDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open scoped Submission.Lib.PrimaryHeckeDescent
noncomputable section
variable {p ℓ : ℕ} {M : Model p} (D : FieldFactor M) (P : PrimaryIsogeny D ℓ)
/-- Any representation killing the character kernel has a two-sided return
operator for the primary scalar, with composition a power of ℓ. -/
theorem primary_return {E : Type*} [Ring E] (c : M.T →+* E)
    (hk : ∀ t, D.character t = 0 → c t = 0) :
    ∃ (n : ℕ) (u : M.T), c P.t * c u = ((ℓ^n : ℕ) : E) ∧ c u * c P.t = ((ℓ^n : ℕ) : E) := by
  obtain ⟨n, z, hz⟩ := P.divides_power
  obtain ⟨u, hu⟩ := D.character.rangeRestrict_surjective z
  have e : (ℓ : D.F)^n = D.character P.t * D.character u := by
    have eq := congrArg Subtype.val (hz.trans (congrArg (_ * ·) hu.symm))
    exact eq
  have eq : c (P.t*u - ((ℓ^n : ℕ) : M.T)) = 0 := hk _ (by simp only [map_sub, map_mul, map_pow, map_natCast, Nat.cast_pow, e, sub_self])
  rw [map_sub, map_mul, map_natCast, sub_eq_zero] at eq
  exact ⟨n,u,eq,by rw [← map_mul, mul_comm, map_mul, eq]⟩
variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (c : M.T →+* Module.End ℤ L) (hk : ∀ t, D.character t = 0 → c t = 0)
include hk
omit [Module.Finite ℤ L] in
theorem primary_lattice_injective (hℓ : ℓ ≠ 0) : Function.Injective (c P.t) := by
  obtain ⟨n,u,_,hu⟩ := primary_return D P c hk
  intro x y hxy
  have h := congrArg (c u) hxy
  change (c u * c P.t) x = (c u * c P.t) y at h
  rw [hu] at h
  change (ℓ^n) • x = (ℓ^n) • y at h
  have he : ((ℓ^n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero n hℓ)
  exact smul_right_injective L he (by simpa only [Nat.cast_smul_eq_nsmul] using h)
/-- The cokernel of the primary lattice map is finite, with exponent dividing a power of ℓ. -/
theorem primary_lattice_quotient (hℓ : ℓ ≠ 0) :
    let a := (c P.t).toAddMonoidHom.toMultiplicative
    a.range.FiniteIndex ∧ ∃ n : ℕ, Monoid.exponent (Multiplicative L ⧸ a.range) ∣ ℓ^n := by
  let a := (c P.t).toAddMonoidHom.toMultiplicative
  obtain ⟨n,u,hu,_⟩ := primary_return D P c hk
  have hh : (LinearMap.det (c P.t)) ≠ 0 := by
    have he := congrArg LinearMap.det hu
    rw [map_mul] at he
    have hs : (((ℓ^n : ℕ) : Module.End ℤ L)) = ((ℓ^n : ℕ) : ℤ) • (1 : Module.End ℤ L) := by ext x; simp
    rw [hs,LinearMap.det_smul,map_one,mul_one] at he
    exact fun eq ↦ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (pow_ne_zero n hℓ))) ((by rw [eq,zero_mul] at he; exact he.symm))
  have hindex : a.range.index = (LinearMap.det (c P.t)).natAbs := by
    change (c P.t).range.cardQuot = _
    rw [LatticeDeterminant.cardQuot_range _ (primary_lattice_injective D P c hk hℓ),
      Submodule.cardQuot_apply, Nat.card_congr (Int.quotientSpanEquivZMod _).toEquiv, Nat.card_zmod]
  refine ⟨⟨hindex.trans_ne (Int.natAbs_ne_zero.mpr hh)⟩, n, Monoid.exponent_dvd_of_forall_pow_eq_one ?_⟩
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective a.range z
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Multiplicative.ofAdd (c u x.toAdd), ?_⟩
  change (c P.t * c u) x.toAdd = (ℓ ^ n) • x.toAdd
  rw [hu]
  rfl
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
