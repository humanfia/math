-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/RootCover.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.Factorial
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
universe u
variable {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [Algebra A B]
omit [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain B] in
private theorem residue_onto {s t : B}
    (hg : Algebra.adjoin A {s,t} = ⊤) :
    Function.Surjective (algebraMap A (B ⧸ Ideal.span {s,t})) := by
  let I : Ideal B := Ideal.span {s,t}
  let q := Ideal.Quotient.mk I
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
  have hb : b ∈ Algebra.adjoin A {s,t} := hg ▸ Algebra.mem_top
  apply Algebra.adjoin_induction (p := fun x _ ↦ ∃ a : A, algebraMap A (B ⧸ I) a = q x) _ _ _ _ hb
  · intro x hx
    exact ⟨0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hx)).symm⟩
  · intro a
    exact ⟨a,rfl⟩
  · rintro x y _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [map_add,map_add,ha,hb]⟩
  · rintro x y _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b, by rw [map_mul,map_mul,ha,hb]⟩
omit [IsDomain A] [IsNoetherianRing A] [IsDomain B] in
private theorem max_root [Algebra.IsIntegral A B] {x y π : A}
    (hm : maximalIdeal A = Ideal.span {x,y,π}) {s t : B} {n : ℕ} (hn : 0 < n)
    (hs : s^n = algebraMap A B x) (ht : t^n = algebraMap A B y)
    (hst : s*t = algebraMap A B π) (hg : Algebra.adjoin A {s,t} = ⊤)
    (M : Ideal B) [M.IsMaximal] : M = Ideal.span {s,t} := by
  let I : Ideal B := Ideal.span {s,t}
  let f := algebraMap A B
  have e : M.under A = maximalIdeal A :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have mem (r : A) (hr : r ∈ ({x,y,π} : Set A)) : f r ∈ M := by
    change r ∈ M.under A
    rw [e,hm]
    exact Ideal.subset_span hr
  have sI : s ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have tI : t ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have leM : I ≤ M := by
    apply Ideal.span_le.mpr
    rintro z (rfl | rfl)
    · exact Ideal.IsPrime.mem_of_pow_mem inferInstance n (hs.symm ▸ mem _ (by simp))
    · exact Ideal.IsPrime.mem_of_pow_mem inferInstance n (ht.symm ▸ mem _ (by simp))
  have leI : maximalIdeal A ≤ I.comap f := by
    rw [hm,Ideal.span_le]
    rintro z (rfl | rfl | rfl)
    · change algebraMap A B _ ∈ I
      exact hs ▸ I.pow_mem_of_mem sI n hn
    · change algebraMap A B _ ∈ I
      exact ht ▸ I.pow_mem_of_mem tI n hn
    · change algebraMap A B _ ∈ I
      exact hst ▸ I.mul_mem_left _ tI
  refine le_antisymm (fun b hb ↦ ?_) leM
  obtain ⟨a,ha⟩ := residue_onto hg (Ideal.Quotient.mk I b)
  have d : b - f a ∈ I := Ideal.Quotient.eq.mp ha.symm
  have haM : f a ∈ M := by simpa using M.sub_mem hb (leM d)
  have haI := leI (e.le haM)
  exact (sub_add_cancel b (f a)) ▸ I.add_mem d haI
omit [IsDomain A] [IsDomain B] in
/-- For compatible roots over a local node, regularity of the first root
suffices to prove that the entire finite cover is a factorial domain. -/
theorem domain_factorial_of_roots [FaithfulSMul A B] [Module.Finite A B] {x y π : A}
    (hm : maximalIdeal A = Ideal.span {x,y,π}) {s t : B} (hreg : IsLeftRegular s)
    {n : ℕ} (hn : 0 < n) (hs : s^n = algebraMap A B x) (ht : t^n = algebraMap A B y)
    (hst : s*t = algebraMap A B π) (hg : Algebra.adjoin A {s,t} = ⊤)
    (P : Ideal A) [P.IsPrime] (hxP : x ∈ P) (hyP : y ∉ P) :
    IsDomain B ∧ UniqueFactorizationMonoid B := by
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective A B).nontrivial
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have allM (M : Ideal B) [M.IsMaximal] := max_root hm hn hs ht hst hg M
  obtain ⟨M,hM⟩ := Ideal.exists_maximal B
  have loc : IsLocalRing B := IsLocalRing.of_unique_max_ideal
    ⟨M,hM, fun J _ ↦ (allM J).trans (allM M).symm⟩
  have hmB := allM (maximalIdeal B)
  obtain ⟨Q,hQ⟩ := (inferInstance : Nonempty (P.primesOver B)).some
  have equnder : Q.under A = P := ((Ideal.liesOver_iff _ _).mp hQ.2).symm
  have hq : Q.IsPrime := hQ.1
  have hsQ : s ∈ Q := by
    apply Ideal.IsPrime.mem_of_pow_mem hq n
    rw [hs]
    exact equnder.ge hxP
  have htQ : t ∉ Q := fun h ↦ hyP (equnder.le (show algebraMap A B y ∈ Q from ht ▸ Q.pow_mem_of_mem h n hn))
  have hprime := (parameter_quotient hmB Q hsQ htQ).1
  have : IsDomain B := domain_of_regular_parameter hreg hprime
  exact ⟨this,factorial_of_parameters hreg.ne_zero hmB Q hsQ htQ⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
