import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

/-- A trace sends the radical above the closed point of a local ring into its maximal ideal. -/
theorem trace_mem_maximalIdeal_of_mem_radical
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [Module.Free A B] [Module.Finite A B]
    (b : B) (hb : b ∈ (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)).radical) :
    Algebra.trace A B b ∈ IsLocalRing.maximalIdeal A := by
  let p := IsLocalRing.maximalIdeal A
  let I := Ideal.map (algebraMap A B) p
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
  have hbN : IsNilpotent (Ideal.Quotient.mk I b) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  have htr := (Algebra.isNilpotent_trace_of_isNilpotent
    (R := A ⧸ p) hbN).eq_zero
  rw [Algebra.trace_quotient_mk] at htr
  exact Ideal.Quotient.eq_zero_iff_mem.mp htr

/-- The local pole estimate for trace: dividing an element of the radical upstairs
by a downstairs uniformizer still has integral trace. -/
theorem trace_div_uniformizer_mem
    {A B K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field K] [Field L]
    [Algebra A B] [Module.Free A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] (π : A) (hπ : π ≠ 0)
    (hp : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (b : B) (hb : b ∈ (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)).radical) :
    Algebra.trace K L (algebraMap B L b / algebraMap A L π) ∈
      (algebraMap A K).range := by
  have ht := trace_mem_maximalIdeal_of_mem_radical b hb
  rw [hp, Ideal.mem_span_singleton] at ht
  obtain ⟨c, hc⟩ := ht
  refine ⟨c, ?_⟩
  have htrace : Algebra.trace K L (algebraMap B L b) =
      algebraMap A K (Algebra.trace A B b) := by
    rw [← Algebra.intTrace_eq_trace (A := A) (B := B)]
    exact (Algebra.algebraMap_intTrace (K := K) (L := L) b).symm
  have hπK : algebraMap A K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hπ
  rw [IsScalarTower.algebraMap_apply A K L π, div_eq_mul_inv, mul_comm,
    ← map_inv₀, ← Algebra.smul_def, map_smul, Algebra.smul_def, htrace, hc, map_mul]
  simp [hπK]

/-- On a finite-dimensional vector space a surjective locally nilpotent operator
forces the space to vanish. -/
theorem subsingleton_of_surjective_locally_nilpotent
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : V →ₗ[k] V) (hsurj : Function.Surjective T)
    (hnil : ∀ x : V, ∃ n : ℕ, (T ^ n) x = 0) : Subsingleton V := by
  have hinj := (LinearMap.injective_iff_surjective).mpr hsurj
  have hzero : ∀ n : ℕ, ∀ x : V, (T ^ n) x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      apply ih x
      apply hinj
      simpa only [pow_succ', Module.End.mul_apply, map_zero] using hx
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨n, hn⟩ := hnil x
  exact hzero n x hn

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
