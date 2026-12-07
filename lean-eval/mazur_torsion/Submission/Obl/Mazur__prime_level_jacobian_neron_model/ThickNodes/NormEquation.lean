-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/NormEquation.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.RootCover
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open scoped nonZeroDivisors
noncomputable section
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
/-- Integral elements of the divisorial hull of an ideal. A fraction multiplying
the ideal into the ring must also multiply each element of this hull into the ring. -/
def divHull (I : Ideal A) : Ideal A where
  carrier := {z | ∀ d v : A, (∀ a ∈ I, d ∣ v*a) → d ∣ v*z}
  zero_mem' _ _ _ := by simp
  add_mem' {x y} hx hy d v h := by rw [mul_add]; exact dvd_add (hx d v h) (hy d v h)
  smul_mem' r x hx d v h := by rw [smul_eq_mul,mul_left_comm]; exact dvd_mul_of_dvd_right (hx d v h) _
theorem le_divHull (I : Ideal A) : I ≤ divHull I := fun z hz _ _ h ↦ h z hz
private theorem gcd_characterization [IsDomain B] [UniqueFactorizationMonoid B]
    (f : A →+* B) (I : Ideal A) (fg : I.FG) :
    ∃ b : B, (∀ z ∈ I, b ∣ f z) ∧
      ∀ d v : B, (∀ z ∈ I, d ∣ v * f z) → d ∣ v*b := by
  classical
  let : StrongNormalizationMonoid B := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid B
  obtain ⟨T,hT⟩ := fg
  let b := T.gcd f
  have ht : I.map f ≤ Ideal.span {b} := by
    rw [← hT,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨z,hz,rfl⟩
    exact Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hz)
  refine ⟨b,fun z hz ↦ Ideal.mem_span_singleton.mp (ht (Ideal.mem_map_of_mem f hz)),fun d v h ↦ ?_⟩
  have hd : d ∣ T.gcd (fun z ↦ v*f z) := Finset.dvd_gcd_iff.mpr fun z hz ↦
    h z (hT ▸ Ideal.subset_span hz)
  exact hd.trans (T.gcd_mul_left' f v).dvd
/-- A finitely generated ideal in a factorial domain has principal divisorial hull. -/
theorem divHull_factorial [IsDomain A] [UniqueFactorizationMonoid A] (I : Ideal A) (hI : I.FG) :
    (divHull I).IsPrincipal := by
  obtain ⟨b,hb,hu⟩ := gcd_characterization (RingHom.id A) I hI
  refine ⟨b,le_antisymm (fun z hz ↦ Ideal.mem_span_singleton.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (fun d v h ↦ hu d v h))⟩
  simpa only [one_mul] using hz b 1 (fun w hw ↦ by simpa only [one_mul,RingHom.id_apply] using hb w hw)
private theorem scaled_power {f : A →+* B} {I : Ideal A} {b : B}
    (hu : ∀ d v : B, (∀ z ∈ I, d ∣ v*f z) → d ∣ v*b)
    (n : ℕ) (d v : B) (h : ∀ z ∈ I^n, d ∣ v*f z) : d ∣ v*b^n := by
  induction n generalizing v with
  | zero => simpa using h 1 (by simp)
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_right_comm]
    apply ih
    intro z hz
    rw [mul_right_comm]
    apply hu
    intro w hw
    have mem : z*w ∈ I^(n+1) := by rw [pow_succ]; exact Ideal.mul_mem_mul hz hw
    simpa only [map_mul,mul_assoc] using h _ mem
variable [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [UniqueFactorizationMonoid B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
private theorem norm_scalar (r : A) : Algebra.intNorm A B (algebraMap A B r) =
    r ^ Module.finrank (FractionRing A) (FractionRing B) := by
  let K := FractionRing A
  let L := FractionRing B
  have : FiniteDimensional K L := .of_isLocalization A B A⁰
  apply IsFractionRing.injective A K
  rw [Algebra.algebraMap_intNorm_fractionRing,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A K L,Algebra.norm_algebraMap,map_pow]
/-- A single exponent, the generic degree of the cover, makes every divisorial
ideal power principal. No flatness of the finite cover is needed. -/
theorem norm_equation (A B) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] (I : Ideal A) (fg : I.FG) :
    (divHull (I ^ Module.finrank (FractionRing A) (FractionRing B))).IsPrincipal := by
  let f := algebraMap A B
  let N := Algebra.intNorm A B
  let n := Module.finrank (FractionRing A) (FractionRing B)
  have : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨b,hb,hu⟩ := gcd_characterization f I fg
  have inc : I.map f ≤ Ideal.span {b} := Ideal.map_le_iff_le_comap.mpr fun z hz ↦
    Ideal.mem_span_singleton.mpr (hb z hz)
  have spans : I^n ≤ Ideal.span {N b} := by
    intro z hz
    have hp := Ideal.mem_map_of_mem f hz
    rw [Ideal.map_pow] at hp
    have hbz : f z ∈ Ideal.span {b^n} := Ideal.span_singleton_pow b n ▸ (Ideal.pow_right_mono inc n hp)
    have h := map_dvd N (Ideal.mem_span_singleton.mp hbz)
    rw [map_pow,show N (f z) = z^n from norm_scalar z] at h
    exact Ideal.mem_span_singleton.mpr ((IsIntegrallyClosed.pow_dvd_pow_iff hn).mp h)
  refine ⟨N b,le_antisymm (fun z hz ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  · apply Ideal.mem_span_singleton.mpr
    simpa using hz (N b) 1 (fun z hz ↦ by simpa using Ideal.mem_span_singleton.mp (spans hz))
  · intro d v hd
    have h := scaled_power hu n (f d) (f v) (fun z hz ↦ by simpa only [map_mul] using map_dvd f (hd z hz))
    have he := map_dvd N h
    rw [map_mul,map_pow,show N (f d) = d^n from norm_scalar d,
      show N (f v) = v^n from norm_scalar v,← mul_pow] at he
    exact (IsIntegrallyClosed.pow_dvd_pow_iff hn).mp he
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
