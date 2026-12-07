import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.LinearAlgebra.Matrix.Notation
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FactorialDescent
open IsLocalRing
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
local notation "φ" => algebraMap R S
private theorem map_intersection [Module.Flat R S] (a b : R) :
    (Ideal.span {a} ⊓ Ideal.span {b}).map φ = Ideal.span {φ a} ⊓ Ideal.span {φ b} := by
  refine le_antisymm (by simpa only [Ideal.map_span,Set.image_singleton] using
    (Ideal.map_inf_le φ (I := Ideal.span {a}) (J := Ideal.span {b}))) ?_
  intro x hx
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hx.1
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hx.2
  have hr : ∑ i : Fin 2, ![a,-b] i • ![u,v] i = 0 := by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Algebra.smul_def,map_neg,neg_mul,← hu,← hv,add_neg_cancel]
  obtain ⟨n,c,s,hs,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hr
  change ∀ i, ![u,v] i = ∑ j, c i j • s j at hs
  have hu' : u = ∑ j, c 0 j • s j := hs 0
  rw [hu,hu',Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  have eq : a*c 0 j = b*c 1 j := by
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      neg_mul,← sub_eq_add_neg,sub_eq_zero] using hc j
  have hj : a*c 0 j ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
    ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right ..),Ideal.mem_span_singleton.mpr ⟨_,eq⟩⟩
  rw [Algebra.smul_def,← mul_assoc,← map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hj)
theorem principal_of_map [IsDomain S] [IsLocalRing S] [Module.FaithfullyFlat R S]
    (I : Ideal R) (hI : (I.map φ).IsPrincipal) : I.IsPrincipal := by
  classical
  obtain ⟨d,hd⟩ := hI
  change I.map φ = Ideal.span {d} at hd
  by_cases h : d = 0
  · have hi : I = ⊥ := Ideal.map_injective_of_faithfullyFlat (B := S)
      (by rw [hd,h,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.map_bot])
    rw [hi]
    infer_instance
  let m := maximalIdeal S
  have he : ∃ x ∈ I, ∃ u : Sˣ, φ x = d*u := by
    by_contra! hn
    have hle : I.map φ ≤ Ideal.span {d} * m := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (hd ▸ Ideal.mem_map_of_mem φ hx)
      exact Ideal.mem_span_singleton_mul.mpr ⟨u,fun hunit ↦ hn x hx hunit.unit (by simpa using hu),hu.symm⟩
    have hdmem : d ∈ I.map φ := hd.symm ▸ Ideal.subset_span (Set.mem_singleton d)
    obtain ⟨u,hu,eq⟩ := Ideal.mem_span_singleton_mul.mp (hle hdmem)
    have : u = 1 := mul_left_cancel₀ h (eq.trans (mul_one d).symm)
    exact hu (this ▸ isUnit_one)
  obtain ⟨x,hx,u,hu⟩ := he
  refine ⟨x,Ideal.map_injective_of_faithfullyFlat (B := S) ?_⟩
  rw [hd,Ideal.map_span,Set.image_singleton,hu,Ideal.span_singleton_mul_right_unit u.isUnit]
theorem factorial (R S : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsLocalRing S] [UniqueFactorizationMonoid S] [Algebra R S]
    [Module.FaithfullyFlat R S] : UniqueFactorizationMonoid R := by
  classical
  let := UniqueFactorizationMonoid.toGCDMonoid S
  have : IsGCDMonoid R := isGCDMonoid_iff_exists_lcm.mpr ⟨inferInstance,fun a b ↦ by
    let I : Ideal R := Ideal.span {a} ⊓ Ideal.span {b}
    have hI : (I.map (algebraMap R S)).IsPrincipal := by
      change ((Ideal.span {a} ⊓ Ideal.span {b}).map _).IsPrincipal
      rw [map_intersection]
      refine ⟨lcm (algebraMap R S a) (algebraMap R S b),?_⟩
      ext x
      simp only [Submodule.mem_inf,Ideal.mem_span_singleton,lcm_dvd_iff]
    obtain ⟨d,hd⟩ := principal_of_map I hI
    refine ⟨d,fun x ↦ ?_⟩
    simpa only [I,Submodule.mem_inf,Ideal.mem_span_singleton] using SetLike.ext_iff.mp hd x⟩
  infer_instance
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FactorialDescent
