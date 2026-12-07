import Mathlib
import Submission.Obl.hs304_concrete_sphere_lattice.Algebra

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_sphere_lattice

section IntegralCoordinates

variable {A : Type*} [AddCommGroup A]

/-- Integer coordinates modulo integral torsion give an actual additive
signature, provided the distinguished class is nontorsion. -/
theorem signature_of_integral_coordinates (u : A)
    (hu : Function.Injective (fun z : ℤ => z • u))
    (hcoord : ∀ x : A, ∃ (z : ℤ) (m : ℕ), 0 < m ∧ m • x = m • (z • u)) :
    ∃ s : A →+ ℤ, s u = 1 ∧
      ∀ x : A, ∃ m : ℕ, 0 < m ∧ m • x = m • (s x • u) := by
  classical
  have huniq (x : A) (z w : ℤ)
      (hz : ∃ m : ℕ, 0 < m ∧ m • x = m • (z • u))
      (hw : ∃ n : ℕ, 0 < n ∧ n • x = n • (w • u)) : z = w := by
    obtain ⟨m, hm, hx⟩ := hz
    obtain ⟨n, hn, hy⟩ := hw
    have heq : (((n : ℤ) * m) * z) • u = (((n : ℤ) * m) * w) • u := by
      calc
        _ = n • (m • (z • u)) := by
          simp only [smul_smul, ← Nat.cast_smul_eq_nsmul ℤ, mul_assoc]
        _ = n • (m • x) := by rw [hx]
        _ = m • (n • x) := smul_comm n m x
        _ = m • (n • (w • u)) := by rw [hy]
        _ = _ := by
          simp only [smul_smul, ← Nat.cast_smul_eq_nsmul ℤ, mul_comm, mul_left_comm]
    exact mul_left_cancel₀
      (mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')) (hu heq)
  choose z m hm hz using hcoord
  let s : A →+ ℤ :=
    { toFun := z
      map_zero' := by
        apply huniq 0 (z 0) 0 ⟨m 0, hm 0, hz 0⟩
        exact ⟨1, by norm_num, by simp⟩
      map_add' := by
        intro x y
        apply huniq (x + y) (z (x + y)) (z x + z y)
          ⟨m (x + y), hm (x + y), hz (x + y)⟩
        refine ⟨m x * m y, Nat.mul_pos (hm x) (hm y), ?_⟩
        calc
          _ = m y • (m x • x) + m x • (m y • y) := by
            simp only [nsmul_add, smul_smul, mul_comm (m x)]
          _ = m y • (m x • (z x • u)) + m x • (m y • (z y • u)) := by
            rw [hz x, hz y]
          _ = _ := by
            simp only [add_smul, nsmul_add, smul_smul, mul_comm (m x)] }
  refine ⟨s, ?_, fun x => ⟨m x, hm x, hz x⟩⟩
  apply huniq u (z u) 1 ⟨m u, hm u, hz u⟩
  exact ⟨1, by norm_num, by simp⟩

end IntegralCoordinates

section QuotientTests

variable {G : Type*} [AddCommGroup G]

/-- A separate integral test for each finite equality suffices to construct
a global signature on a rational line. The tests need not agree away from the
equality for which they were chosen. -/
theorem signature_of_relation_tests (R : AddSubgroup G) (u : G)
    (htest : ∀ r : G, r ∈ R → ∃ t : G →+ ℤ, t r = 0 ∧ t u = 1)
    (hline : ∀ x : G ⧸ R, ∃ (m : ℕ) (z : ℤ),
      0 < m ∧ m • x = z • QuotientAddGroup.mk' R u) :
    ∃ s : G ⧸ R →+ ℤ, s (QuotientAddGroup.mk' R u) = 1 ∧
      ∀ x : G ⧸ R, ∃ m : ℕ,
        0 < m ∧ m • x = m • (s x • QuotientAddGroup.mk' R u) := by
  have hu : Function.Injective (fun z : ℤ => z • QuotientAddGroup.mk' R u) := by
    intro z w hzw
    have hr : (z - w) • u ∈ R := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' R ((z - w) • u) = 0
      simpa only [map_sub, map_zsmul, sub_smul, sub_eq_zero] using hzw
    obtain ⟨t, ht, htu⟩ := htest _ hr
    apply sub_eq_zero.mp
    simpa only [map_zsmul, htu, zsmul_eq_mul, Int.cast_id, mul_one] using ht
  apply signature_of_integral_coordinates _ hu
  intro x
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective R x
  obtain ⟨m, z, hm, hx⟩ := hline (QuotientAddGroup.mk' R g)
  have hr : m • g - z • u ∈ R := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' R (m • g - z • u) = 0
    simpa only [map_sub, map_nsmul, map_zsmul, sub_eq_zero] using hx
  obtain ⟨t, ht, htu⟩ := htest _ hr
  have hz : (m : ℤ) * t g = z := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_nsmul, map_zsmul, htu, nsmul_eq_mul,
      zsmul_eq_mul, Int.cast_id, mul_one] using ht
  refine ⟨t g, m, hm, ?_⟩
  rw [hx]
  simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul, hz]

end QuotientTests

section FiniteRelations

variable {G : Type*} [AddCommGroup G]

/-- Membership in the subgroup of relations has a finite witness. -/
theorem finite_relations_of_mem_closure {R : Set G} {r : G}
    (hr : r ∈ AddSubgroup.closure R) :
    ∃ S : Finset G, (S : Set G) ⊆ R ∧ r ∈ AddSubgroup.closure (S : Set G) := by
  classical
  induction hr using AddSubgroup.closure_induction with
  | mem r hr =>
      exact ⟨{r}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hr,
        AddSubgroup.subset_closure (by simp)⟩
  | zero => exact ⟨∅, by simp, by exact zero_mem _⟩
  | add a b ha hb iha ihb =>
      obtain ⟨S, hS, haS⟩ := iha
      obtain ⟨T, hT, hbT⟩ := ihb
      refine ⟨S ∪ T, ?_, ?_⟩
      · simpa only [Finset.coe_union] using Set.union_subset hS hT
      · exact add_mem
          (AddSubgroup.closure_mono (by simp only [Finset.coe_union]; exact Set.subset_union_left) haS)
          (AddSubgroup.closure_mono (by simp only [Finset.coe_union]; exact Set.subset_union_right) hbT)
  | neg a ha ih =>
      obtain ⟨S, hS, haS⟩ := ih
      exact ⟨S, hS, neg_mem haS⟩

/-- Integral signatures on each finite collection of defining relations
determine the integral coordinate on the entire rational quotient line. -/
theorem signature_of_finite_relation_tests (R : Set G) (u : G)
    (htest : ∀ S : Finset G, (S : Set G) ⊆ R →
      ∃ t : G →+ ℤ, t u = 1 ∧ ∀ r ∈ S, t r = 0)
    (hline : ∀ x : G ⧸ AddSubgroup.closure R, ∃ (m : ℕ) (z : ℤ),
      0 < m ∧ m • x = z • QuotientAddGroup.mk' (AddSubgroup.closure R) u) :
    ∃ s : G ⧸ AddSubgroup.closure R →+ ℤ,
      s (QuotientAddGroup.mk' (AddSubgroup.closure R) u) = 1 ∧
      ∀ x : G ⧸ AddSubgroup.closure R, ∃ m : ℕ,
        0 < m ∧ m • x = m • (s x • QuotientAddGroup.mk' (AddSubgroup.closure R) u) := by
  apply signature_of_relation_tests _ u _ hline
  intro r hr
  obtain ⟨S, hS, hrS⟩ := finite_relations_of_mem_closure hr
  obtain ⟨t, htu, ht⟩ := htest S hS
  refine ⟨t, ?_, htu⟩
  have hker : AddSubgroup.closure (S : Set G) ≤ t.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    exact ht a ha
  exact hker hrS

end FiniteRelations

end Submission.Obl.hs304_concrete_sphere_lattice
