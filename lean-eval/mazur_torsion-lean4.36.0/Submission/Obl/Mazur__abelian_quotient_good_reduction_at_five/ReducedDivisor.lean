import Mathlib
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Polynomial
/-- Inverting a nonzerodivisor cutting out a reduced subscheme does not add
integral elements. In a monic equation for a fraction, reduction modulo its
denominator forces the numerator to be nilpotent on the divisor. -/
theorem integrallyClosedIn_away_of_reduced {C L : Type*} [CommRing C] [CommRing L]
    [Algebra C L] (r : C) [IsLocalization.Away r L]
    (hi : Function.Injective (algebraMap C L)) [IsReduced (C ⧸ Ideal.span {r})] :
    IsIntegrallyClosedIn C L := by
  refine ⟨hi, fun {z} ↦ ⟨fun ⟨p, hmon, hz⟩ ↦ ?_, ?_⟩⟩
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
    induction n generalizing a with
    | zero => exact ⟨a, by simpa using ha.symm⟩
    | succ n ih =>
      let I : Ideal C := Ideal.span {r}
      let q := Ideal.Quotient.mk I
      have qr : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)
      have ev : (p.scaleRoots (r ^ (n+1))).eval a = 0 := by
        apply hi
        rw [map_zero, ← eval₂_at_apply, ← ha, mul_comm z, ← map_pow]
        exact scaleRoots_eval₂_eq_zero _ hz
      have hd : r ∣ a := by
        apply Ideal.mem_span_singleton.mp
        apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
        rcases subsingleton_or_nontrivial (C ⧸ I) with h | h
        · exact Subsingleton.elim _ _
        apply IsNilpotent.eq_zero
        refine ⟨(p.map q).natDegree, ?_⟩
        have h := congrArg q ev
        rw [map_zero, ← eval₂_at_apply, ← eval_map, map_scaleRoots _ _ _ (by simp [hmon.leadingCoeff]),
          map_pow, qr, zero_pow (Nat.succ_ne_zero _), scaleRoots_zero] at h
        simpa [(hmon.map q).leadingCoeff] using h
      obtain ⟨c, rfl⟩ := hd
      apply ih c
      apply (IsLocalization.Away.algebraMap_isUnit (S := L) r).mul_left_inj.mp
      simpa only [pow_succ, ← mul_assoc, map_mul, mul_comm (algebraMap C L r)] using ha
  · rintro ⟨c, rfl⟩
    exact isIntegral_algebraMap
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
