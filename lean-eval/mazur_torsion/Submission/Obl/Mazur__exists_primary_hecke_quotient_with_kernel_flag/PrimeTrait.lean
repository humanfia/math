import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
noncomputable section
open IsLocalRing
variable (r : ℕ) [Fact r.Prime]
abbrev I := Ideal.span {(r : ℤ)}
scoped instance prime : (I r).IsPrime := by
  rw [I, ← ZMod.ker_intCastRingHom]
  exact RingHom.ker_isPrime _
abbrev O := Localization.AtPrime (I r)
scoped instance rational : Algebra (O r) ℚ :=
  (Localization.mapToFractionRing ℚ (I r).primeCompl (O r) (I r).primeCompl_le_nonZeroDivisors).toRingHom.toAlgebra
scoped instance fractions : IsFractionRing (O r) ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (I r).primeCompl (O r) ℚ
scoped instance dvr : IsDiscreteValuationRing (O r) := by
  have h : I r ≠ ⊥ := by
    rw [I, ne_eq,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : r.Prime).ne_zero
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ h (O r)
scoped instance residuePerfect : PerfectField (ResidueField (O r)) := by
  let k := ResidueField (O r)
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have : PerfectRing k q := PerfectRing.ofSurjective k q fun x ↦ by
    obtain ⟨z, rfl⟩ := residue_surjective x
    exact ⟨residue (O r) z, RingHom.congr_fun
      (IsLocalization.ringHom_ext (I r).primeCompl
        (j := (frobenius k q).comp (residue (O r))) (k := residue (O r)) (RingHom.ext_int _ _)) z⟩
  exact PerfectRing.toPerfectField k q
def red : O r →+* ZMod r :=
  IsLocalization.lift (M := (I r).primeCompl) (g := Int.castRingHom (ZMod r)) fun d ↦
    isUnit_iff_ne_zero.mpr fun h ↦ d.property (by
      exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
theorem unit_away {d : ℤ} (hd : d ≠ 0) (hg : r ∉ d.natAbs.primeFactors) : IsUnit (d : O r) := by
  rw [← map_intCast (algebraMap ℤ (O r)) d, Int.cast_id]
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (O r) (I r) d).mpr
  intro h
  exact hg (Nat.mem_primeFactors.mpr ⟨Fact.out,Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp h),
    Int.natAbs_ne_zero.mpr hd⟩)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
