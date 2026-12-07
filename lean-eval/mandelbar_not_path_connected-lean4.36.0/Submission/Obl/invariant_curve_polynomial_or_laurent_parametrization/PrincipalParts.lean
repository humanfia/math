import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.EndomorphismTrace
import Submission.LeanPool.RiemannRochFunctionFields.CoordinateFree.AdeleSpace
import Submission.LeanPool.RiemannRochFunctionFields.WeilDifferential.Basic

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField
open scoped WithZero

section Regular

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- Functions regular at each place in S. -/
def regularAt (S : Set (Place k K)) : Submodule k K where
  carrier := {x | ∀ p ∈ S, p.valuation x ≤ 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := fun p hp =>
    (p.valuation.map_add x y).trans (max_le (hx p hp) (hy p hp))
  smul_mem' c x hx := by
    intro p hp
    rw [Algebra.smul_def, map_mul]
    have hc : p.valuation (algebraMap k K c) ≤ 1 := by
      rw [← Valuation.mem_valuationSubring_iff, Place.valuationSubring_valuation]
      exact p.triv_on_k c
    exact (mul_le_mul' hc (hx p hp)).trans_eq (one_mul 1)

/-- The denominator of the principal-parts obstruction for S. -/
def regularSum (S : Set (Place k K)) : Submodule k K :=
  regularAt k K Sᶜ + regularAt k K S

/-- Trace preserves regularity on a backward-invariant collection of places. -/
theorem trace_mem_regularAt (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    [Algebra.IsSeparable φ.fieldRange K] (S : Set (Place k K))
    (hS : ∀ p, placePullback φ p ∈ S → p ∈ S) (x : K) (hx : x ∈ regularAt k K S) :
    endomorphismTrace φ x ∈ regularAt k K S := by
  intro q hq
  apply endomorphismTrace_integral_of_preimages φ q x
  intro p hp
  exact hx p (hS p (hp ▸ hq))

/-- Total invariance lets trace descend to the principal-parts obstruction. -/
theorem trace_mem_regularSum (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    [Algebra.IsSeparable φ.fieldRange K] (S : Set (Place k K))
    (hS : ∀ p, placePullback φ p ∈ S ↔ p ∈ S) :
    ∀ x ∈ regularSum k K S, endomorphismTrace φ x ∈ regularSum k K S := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (trace_mem_regularAt k K φ Sᶜ
      (fun p hp => mt (hS p).mpr hp) a ha))
    (Submodule.mem_sup_right (trace_mem_regularAt k K φ S (fun p => (hS p).mp) b hb))

end Regular

section Adeles

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K] [IsFullConstantField k K]

/-- The intrinsic adele class space is finite-dimensional. -/
theorem finite_intrinsic_adele_quotient :
    FiniteDimensional k ((AdeleSpace k K) ⧸ (adeleFilt k K 0 + diagonalSubmodule k K)) := by
  let e := Submodule.Quotient.equiv
    (adeleFilt k K 0 + diagonalSubmodule k K)
    (Chart.adeleFilt k K 0 + Chart.diagonalSubmodule k K)
    (adeleEquivChart k K) (by
      simpa using map_adeleFilt_add_diagonal_equivChart k K 0)
  exact Module.Finite.equiv e.symm

/-- A function embedded only at the finitely many places in S. -/
noncomputable def partialDiagonal (S : Set (Place k K)) (hS : S.Finite) :
    K →ₗ[k] AdeleSpace k K := by
  classical
  exact {
    toFun := fun x => ⟨fun p => if p ∈ S then x else 0, by
      have hnot : ∀ᶠ p in Filter.cofinite, p ∉ S :=
        Filter.eventually_cofinite.mpr (by simpa using hS)
      filter_upwards [hnot] with p hp
      simpa only [ite_eq_right hp] using p.toValuationSubring.zero_mem⟩
    map_add' := fun x y => by
      apply Subtype.ext
      funext p
      by_cases hp : p ∈ S <;> simp [hp]
    map_smul' := fun c x => by
      apply Subtype.ext
      funext p
      by_cases hp : p ∈ S <;> simp [hp] }

omit [IsFullConstantField k K] in
/-- Exactly the sums of functions regular outside and inside S have trivial adelic class. -/
theorem partialDiagonal_mem_iff (S : Set (Place k K)) (hS : S.Finite) (x : K) :
    partialDiagonal k K S hS x ∈ adeleFilt k K 0 + diagonalSubmodule k K ↔
      x ∈ regularSum k K S := by
  classical
  constructor
  · rintro hx
    obtain ⟨a, ha, b, ⟨g, rfl⟩, hab⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨g, ?_, x - g, ?_, by abel⟩
    · intro p hp
      have hv := congrArg (fun a : AdeleSpace k K => a.1 p) hab
      change a.1 p + g = if p ∈ S then x else 0 at hv
      rw [ite_eq_right hp] at hv
      have hag : a.1 p = -g := eq_neg_of_add_eq_zero_left hv
      have hpval := ha p
      simpa only [Finsupp.zero_apply, WithZero.exp_zero, hag, Valuation.map_neg] using hpval
    · intro p hp
      have hv := congrArg (fun a : AdeleSpace k K => a.1 p) hab
      change a.1 p + g = if p ∈ S then x else 0 at hv
      rw [ite_eq_left hp] at hv
      have hag : x - g = a.1 p := sub_eq_iff_eq_add.mpr hv.symm
      simpa only [Finsupp.zero_apply, WithZero.exp_zero, hag] using ha p
  · intro hx
    obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr
      ⟨partialDiagonal k K S hS (g + h) - diagonal k K g, ?_,
        diagonal k K g, ⟨g, rfl⟩, sub_add_cancel _ _⟩
    intro p
    change p.valuation ((if p ∈ S then g + h else 0) - g) ≤ WithZero.exp (0 : ℤ)
    by_cases hp : p ∈ S
    · simpa [hp] using hh p hp
    · simpa [hp] using hg p hp

/-- Principal parts modulo globally realizable ones form a finite-dimensional space. -/
theorem finite_principal_parts (S : Set (Place k K)) (hS : S.Finite) :
    FiniteDimensional k (K ⧸ regularSum k K S) := by
  let Q := adeleFilt k K 0 + diagonalSubmodule k K
  let f := Q.mkQ.comp (partialDiagonal k K S hS)
  have hf : f.ker = regularSum k K S := by
    ext x
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Q]
    exact partialDiagonal_mem_iff k K S hS x
  let := finite_intrinsic_adele_quotient k K
  rw [← hf]
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange f).symm

/-- If every place of S is fixed and totally ramified with degree at least two, its
principal-parts obstruction vanishes. -/
theorem regularSum_eq_top_of_ramification [CharZero K]
    (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    [Algebra.IsSeparable φ.fieldRange K] (S : Set (Place k K)) (hS : S.Finite)
    (htot : ∀ p, placePullback φ p ∈ S ↔ p ∈ S)
    (hunique : ∀ p ∈ S, ∀ q, placePullback φ q = p → q = p)
    (d : ℕ) (hd : 2 ≤ d)
    (hval : ∀ p ∈ S, ∀ x, p.valuation (φ x) = p.valuation x ^ d) :
    regularSum k K S = ⊤ := by
  classical
  let T := endomorphismTrace φ
  let W := regularSum k K S
  have hTW : W ≤ W.comap T := trace_mem_regularSum k K φ S htot
  let TQ := W.mapQ W T hTW
  let := finite_principal_parts k K S hS
  have hsurj : Function.Surjective TQ := by
    intro z
    obtain ⟨x, rfl⟩ := W.mkQ_surjective z
    obtain ⟨y, rfl⟩ := endomorphismTrace_surjective φ x
    exact ⟨W.mkQ y, rfl⟩
  have hkill : ∀ n : ℕ, ∀ x : K,
      (∀ p ∈ S, p.valuation x ≤ WithZero.exp (n : ℤ)) →
      (T ^ n) x ∈ regularAt k K S := by
    intro n
    induction n with
    | zero =>
      intro x hx p hp
      simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, WithZero.exp_zero] using hx p hp
    | succ n ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      apply ih (T x)
      intro p hp
      exact endomorphismTrace_pole_bound φ p (hunique p hp) d hd (hval p hp) n x (hx p hp)
  have hnil : ∀ z : K ⧸ W, ∃ n : ℕ, (TQ ^ n) z = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := W.mkQ_surjective z
    let n := hS.toFinset.sup (fun p => (WithZero.log (p.valuation x)).toNat)
    have hx : ∀ p ∈ S, p.valuation x ≤ WithZero.exp (n : ℤ) := by
      intro p hp
      by_cases hv : p.valuation x = 0
      · simp [hv]
      rw [← WithZero.exp_log hv, WithZero.exp_le_exp]
      exact (Int.self_le_toNat _).trans (by
        exact_mod_cast Finset.le_sup (f := fun p : Place k K => (WithZero.log (p.valuation x)).toNat)
          (hS.mem_toFinset.mpr hp))
    refine ⟨n, ?_⟩
    change (W.mapQ W T hTW ^ n) (W.mkQ x) = 0
    rw [← Submodule.mapQ_pow, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (hkill n x hx)
  exact Submodule.Quotient.subsingleton_iff.mp
    (subsingleton_of_surjective_locally_nilpotent TQ hsurj hnil)

end Adeles

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
