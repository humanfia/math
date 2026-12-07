import Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.FiniteAlgebra
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
open scoped nonZeroDivisors
noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
private theorem integral_denominator [IsLocalization.Away (5:A) B]
    [Module.Finite A (integralClosure A B)] :
    ∃ l : ℕ, ∀ x : B, IsIntegral A x → ∃ y : A, algebraMap A B y = 5^l*x := by
  classical
  let C := integralClosure A B
  obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance : Module.Finite A C)
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers (5:A))
    t (fun x : C => (x : B))
  refine ⟨l, fun x hx => ?_⟩
  let z : C := ⟨x,hx⟩
  let f : C →ₗ[A] B := (5:A)^l • C.val.toLinearMap
  let N := (Algebra.linearMap A B).range.comap f
  have h : (⊤ : Submodule A C) ≤ N := by
    rw [← ht]
    exact Submodule.span_le.mpr (fun x hx => hl x hx)
  obtain ⟨a, ha⟩ := h (Submodule.mem_top (x := z)) 
  exact ⟨a, by simpa [f, z, Algebra.smul_def, map_ofNat] using ha⟩
/-- A finite chart algebra over a normal Noetherian characteristic-zero
domain has a uniform bound for the denominators of power roots at five. -/
theorem rootBound_of_finite (P A : Type*) [CommRing P] [IsDomain P] [CharZero P]
    [IsNoetherianRing P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A] [Algebra P A]
    [Module.Finite P A] (hi : Function.Injective (algebraMap P A)) : ∃ l, RootBound A l := by
  let B := Localization.Away (5:A)
  have : CharZero A := charZero_of_injective_ringHom hi
  have h5 : (5:A) ≠ 0 := by norm_num
  have hinj := IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h5)
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors h5)
  let : Algebra P B := inferInstanceAs (Algebra P (Localization.Away (5:A)))
  have : IsScalarTower P A B := inferInstanceAs (IsScalarTower P A (Localization.Away (5:A)))
  have hfin := Submission.Obl.Mazur__abelian_hom_connected_finite_factor.finite_integralClosure_over_normal
    P B (hinj.comp hi)
  rw [Submission.Obl.Mazur__abelian_hom_connected_finite_factor.integralClosure_eq_restrictScalars P A B] at hfin
  have : Module.Finite P (integralClosure A B) := hfin
  have : Module.Finite A (integralClosure A B) := Module.Finite.of_restrictScalars_finite P A _
  obtain ⟨l,hl⟩ := integral_denominator (A := A) (B := B)
  refine ⟨l, fun x h t ht ⟨a,ha⟩ => ?_⟩
  let p := (IsLocalization.Away.algebraMap_isUnit (S := B) (5:A)).unit
  have hp : (p:B) = (5:B) := map_ofNat (algebraMap A B) 5
  let z := algebraMap A B x * (↑(p⁻¹) : B)^h
  have hz : z^t = algebraMap A B a := by
    rw [show z^t = _ from mul_pow .., ← map_pow, ha, map_mul, map_pow, map_ofNat,
      ← hp, ← pow_mul, mul_right_comm, ← mul_pow, p.mul_inv, one_pow, one_mul]
  obtain ⟨v, hv⟩ := hl z (IsIntegral.of_pow ht (hz ▸ isIntegral_algebraMap))
  by_cases hle : h ≤ l
  · simp [Nat.sub_eq_zero_of_le hle]
  refine ⟨v, hinj ?_⟩
  rw [map_mul, map_pow, map_ofNat, hv, show z = _ from rfl, ← hp]
  have hs := Nat.sub_add_cancel (le_of_not_ge hle : l ≤ h)
  rw [← mul_assoc, ← pow_add, hs, mul_left_comm, ← mul_pow, p.mul_inv, one_pow, mul_one]
/-- A common root bound works on a product of two chart rings. -/
theorem rootBound_prod {A B : Type*} [CommRing A] [CommRing B] {l m : ℕ}
    (ha : RootBound A l) (hb : RootBound B m) : RootBound (A × B) (max l m) := by
  rintro ⟨a,b⟩ h t ht ⟨⟨u,v⟩, huv⟩
  obtain ⟨x,hx⟩ := (pow_dvd_pow (5:A) (show h-max l m ≤ h-l by omega)).trans
    (ha a h t ht ⟨u, congrArg Prod.fst huv⟩)
  obtain ⟨y,hy⟩ := (pow_dvd_pow (5:B) (show h-max l m ≤ h-m by omega)).trans
    (hb b h t ht ⟨v, congrArg Prod.snd huv⟩)
  exact ⟨(x,y), Prod.ext hx hy⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
