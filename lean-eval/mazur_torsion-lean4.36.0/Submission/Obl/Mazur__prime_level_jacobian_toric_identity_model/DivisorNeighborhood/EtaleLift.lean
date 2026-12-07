import Submission.Lib.CuspTangent
import Mathlib.RingTheory.Etale.Locus
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open IsLocalRing
noncomputable section
variable {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] [Algebra.FiniteType S A]
/-- Near the point, the scalars generate the closed fiber. Multiplication
by a single element invertible there suffices to witness this condition. -/
theorem unramified_of_branch (P : PrimeSpectrum A) (π : S) (r : A)
    (hπ : algebraMap S A π ∈ P.asIdeal) (hr : r ∉ P.asIdeal)
    (h : ∀ z : A, ∃ (a : S) (b : A), r * (z - algebraMap S A a) = algebraMap S A π * b) :
    Algebra.IsUnramifiedAt S P.asIdeal := by
  let E := Localization.AtPrime P.asIdeal
  let f := algebraMap A E
  let ρ := residue E
  have hπ₀ : ρ (algebraMap S E π) = 0 := by
    rw [IsScalarTower.algebraMap_apply S A E]
    exact (residue_eq_zero_iff _).mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff E P.asIdeal _).mpr hπ)
  have hunit (a : A) (ha : a ∉ P.asIdeal) : ρ (f a) ≠ 0 :=
    ((IsLocalization.map_units E (⟨a,ha⟩ : P.asIdeal.primeCompl)).map ρ).ne_zero
  apply (Lib.CuspTangent.formallyUnramified_iff_tangent S E).mpr
  apply subsingleton_of_forall_eq 0
  intro d
  have hzero (z : A) : d (f z) = 0 := by
    obtain ⟨a,b,he⟩ := h z
    have eq : f r * (f z - algebraMap S E a) = algebraMap S E π * f b := by
      rw [IsScalarTower.algebraMap_apply S A E,IsScalarTower.algebraMap_apply S A E]
      simpa only [map_mul,map_sub] using congrArg f he
    have hm : ρ (f z - algebraMap S E a) = 0 := by
      have H := congrArg ρ eq
      rw [map_mul,map_mul,hπ₀,zero_mul] at H
      exact (mul_eq_zero.mp H).resolve_left (hunit r hr)
    have H := congrArg d eq
    rw [d.leibniz,d.leibniz,map_sub,d.map_algebraMap,sub_zero,d.map_algebraMap,smul_zero,add_zero] at H
    change ρ (f r) * d (f z) + ρ (f z - algebraMap S E a) * d (f r) = ρ (algebraMap S E π) * d (f b) at H
    rw [hm,hπ₀,zero_mul,zero_mul,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (hunit r hr)
  ext x
  obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj P.asIdeal.primeCompl x
  have H := congrArg d hs
  change d (x * f s.val) = d (f b) at H
  rw [d.leibniz,hzero,hzero,smul_zero,zero_add,Algebra.smul_def,ResidueField.algebraMap_eq] at H
  exact (mul_eq_zero.mp H).resolve_left (hunit s.val s.prop)
theorem etale_neighborhood [Algebra.FinitePresentation S A] [Module.Flat S A]
    (P : PrimeSpectrum A) (π : S) (r : A)
    (hπ : algebraMap S A π ∈ P.asIdeal) (hr : r ∉ P.asIdeal)
    (h : ∀ z : A, ∃ (a : S) (b : A), r * (z - algebraMap S A a) = algebraMap S A π * b) :
    ∃ s ∉ P.asIdeal, Algebra.Etale S (Localization.Away s) := by
  have := unramified_of_branch P π r hπ hr h
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := S) P.asIdeal
  exact Algebra.exists_etale_of_isEtaleAt (R := S) P.asIdeal
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
