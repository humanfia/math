import Submission.InvolutionConcreteSpectralBalance

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000
theorem endomorphismOnRangeOfCommute_sq
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (A P : Module.End k V) (hcomm : A * P = P * A)
    (hA : A * A = 1) :
    endomorphismOnRangeOfCommute A P hcomm *
        endomorphismOnRangeOfCommute A P hcomm = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := LinearMap.congr_fun hA x.1
  simpa only [Module.End.mul_apply, Module.End.one_apply,
    endomorphismOnRangeOfCommute_coe] using hx

theorem endomorphismOnRangeOfCommute_add
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (A P : Module.End k V) (hcomm : A * P = P * A) :
    endomorphismOnRangeOfCommute (LinearMap.id + A) P (by
      rw [← Module.End.one_eq_id, add_mul, mul_add, one_mul, mul_one, hcomm]) =
      LinearMap.id + endomorphismOnRangeOfCommute A P hcomm := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem endomorphismOnRangeOfCommute_sub
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (A P : Module.End k V) (hcomm : A * P = P * A) :
    endomorphismOnRangeOfCommute (LinearMap.id - A) P (by
      rw [← Module.End.one_eq_id, sub_mul, mul_sub, one_mul, mul_one, hcomm]) =
      LinearMap.id - endomorphismOnRangeOfCommute A P hcomm := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

set_option maxHeartbeats 800000 in
theorem trace_restricted_involution_eq_zero_of_projected_ranges_balanced
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (A P : Module.End K V) (hA : A * A = 1)
    (hcomm : A * P = P * A)
    (htwo : (2 : K) ≠ 0)
    (hbalance : Module.finrank K
        (LinearMap.range ((LinearMap.id + A) * P)) =
      Module.finrank K
        (LinearMap.range ((LinearMap.id - A) * P))) :
    LinearMap.trace K (LinearMap.range P)
      (endomorphismOnRangeOfCommute A P hcomm) = 0 := by
  let Aon := endomorphismOnRangeOfCommute A P hcomm
  have hAon : Aon * Aon = 1 :=
    endomorphismOnRangeOfCommute_sq A P hcomm hA
  have hplusComm : (LinearMap.id + A) * P = P * (LinearMap.id + A) := by
    rw [← Module.End.one_eq_id, add_mul, mul_add, one_mul, mul_one, hcomm]
  have hminusComm : (LinearMap.id - A) * P = P * (LinearMap.id - A) := by
    rw [← Module.End.one_eq_id, sub_mul, mul_sub, one_mul, mul_one, hcomm]
  have hplusRange := restrictedEndomorphismRange_finrank_eq_productRange
    (LinearMap.id + A) P hplusComm
  have hminusRange := restrictedEndomorphismRange_finrank_eq_productRange
    (LinearMap.id - A) P hminusComm
  have hplusMap : endomorphismOnRangeOfCommute
      (LinearMap.id + A) P hplusComm = LinearMap.id + Aon := by
    exact endomorphismOnRangeOfCommute_add A P hcomm
  have hminusMap : endomorphismOnRangeOfCommute
      (LinearMap.id - A) P hminusComm = LinearMap.id - Aon := by
    exact endomorphismOnRangeOfCommute_sub A P hcomm
  have hranges : Module.finrank K (LinearMap.range (LinearMap.id + Aon)) =
      Module.finrank K (LinearMap.range (LinearMap.id - Aon)) := by
    calc
      Module.finrank K (LinearMap.range (LinearMap.id + Aon)) =
          Module.finrank K
            (LinearMap.range (endomorphismOnRangeOfCommute
              (LinearMap.id + A) P hplusComm)) :=
        congrArg (fun f ↦ Module.finrank K (LinearMap.range f)) hplusMap.symm
      _ = Module.finrank K (LinearMap.range ((LinearMap.id + A) * P)) :=
        hplusRange
      _ = Module.finrank K (LinearMap.range ((LinearMap.id - A) * P)) :=
        hbalance
      _ = Module.finrank K
            (LinearMap.range (endomorphismOnRangeOfCommute
              (LinearMap.id - A) P hminusComm)) := hminusRange.symm
      _ = Module.finrank K (LinearMap.range (LinearMap.id - Aon)) :=
        congrArg (fun f ↦ Module.finrank K (LinearMap.range f)) hminusMap
  have heigen : Module.finrank K (Aon.eigenspace 1) =
      Module.finrank K (Aon.eigenspace (-1)) := by
    rw [← involution_one_add_range_eq_eigenspace_one Aon hAon htwo,
      ← involution_one_sub_range_eq_eigenspace_neg_one Aon hAon htwo]
    exact hranges
  exact trace_eq_zero_of_involution_eigenspaces_balanced Aon hAon htwo heigen

end

end Submission
