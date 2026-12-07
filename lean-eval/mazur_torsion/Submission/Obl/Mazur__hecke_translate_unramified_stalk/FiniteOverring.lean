import Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
open scoped nonZeroDivisors
open Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
noncomputable section
universe u
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
/-- A finite free algebra containing the marked fiber's coordinate algebra. -/
structure FiniteOverring (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] where
  carrier : Type u
  [ring : CommRing carrier]
  [alg : Algebra R carrier]
  [finite : Module.Finite R carrier]
  [free : Module.Free R carrier]
  inclusion : B →ₐ[R] carrier
  injective : Function.Injective inclusion
attribute [local instance] FiniteOverring.ring FiniteOverring.alg FiniteOverring.finite
  FiniteOverring.free
/-- Inverting five turns an element with bounded fifths into an integral
fraction. A finite collection of these fractions therefore fits in a single
finite free overring. -/
theorem exists_finite_overring [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [Module.Finite R B] [Module.Free R B] {ι : Type*} [Finite ι]
    (x : ι → B) (hx : ∀ i, BoundedFifths (x i)) :
    ∃ D : FiniteOverring R B, ∀ i, (5 : D.carrier) ∣ D.inclusion (x i) := by
  have h5 : (5 : B) ∈ B⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro y hy
    apply smul_right_injective B (show (5 : R) ≠ 0 by norm_num)
    simpa only [Algebra.smul_def, map_ofNat, mul_zero, zero_mul, mul_comm] using hy
  let L := Localization.Away (5:B)
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have hi := IsLocalization.injective L (Submonoid.powers_le.mpr h5)
  let p := (IsLocalization.Away.algebraMap_isUnit (S := L) (5:B)).unit
  have hp : (p:L) = (5:L) := map_ofNat (algebraMap B L) 5
  let z (i : ι) : L := algebraMap B L (x i) * ↑(p⁻¹)
  have hz (i : ι) : IsIntegral B (z i) := by
    apply IsAlmostIntegral.isIntegral_of_nonZeroDivisors_le_comap _
      (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (5:B)) L)
    obtain ⟨c, hc⟩ := hx i
    refine ⟨(5:B)^c, pow_mem h5 _, fun n => ?_⟩
    obtain ⟨a, ha⟩ := hc n
    refine ⟨a, ?_⟩
    rw [Algebra.smul_def]
    change algebraMap B L a = algebraMap B L (5^c) * (algebraMap B L (x i) * ↑(p⁻¹))^n
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ha, map_mul, map_pow, map_ofNat,
      ← hp, mul_right_comm, ← mul_pow, p.mul_inv, one_pow, one_mul]
  let D := Algebra.adjoin B (Set.range z)
  have : Module.Finite B D := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range z)
    (by rintro t ⟨i,rfl⟩; exact hz i)
  let : Algebra R L := inferInstanceAs (Algebra R (Localization.Away (5:B)))
  have : IsScalarTower R B L := inferInstanceAs (IsScalarTower R B (Localization.Away (5:B)))
  have : Module.Flat R L := Module.Flat.trans R B L
  let : Algebra R D := (D.restrictScalars R).algebra
  have : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite R D := Module.Finite.trans B D
  have : Module.IsTorsionFree R D := Subalgebra.instIsTorsionFree (D.restrictScalars R)
  let j := IsScalarTower.toAlgHom R B D
  refine ⟨⟨D, j, fun {a b} h => hi (congrArg Subtype.val h)⟩, fun i => ?_⟩
  refine ⟨⟨z i, Algebra.subset_adjoin (Set.mem_range_self _)⟩, Subtype.ext ?_⟩
  change algebraMap B L (x i) = 5 * (algebraMap B L (x i) * ↑(p⁻¹))
  rw [← hp, mul_left_comm, p.mul_inv, mul_one]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
