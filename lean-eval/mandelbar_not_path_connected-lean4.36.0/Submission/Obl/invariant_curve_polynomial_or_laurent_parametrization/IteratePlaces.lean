import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.PrincipalParts

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField Polynomial
open scoped WithZero

section Iterates

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem selfmap_pow_coordinate (φ : K →ₐ[k] K) (x : K) (F : Polynomial k)
    (hφ : φ x = F.aeval x) (n : ℕ) :
    (φ ^ n) x = (F.comp^[n] X).aeval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgHom.mul_apply, hφ, ← aeval_algHom_apply, ih,
      Function.iterate_succ_apply', aeval_comp]

/-- Every iterate has degree the corresponding power of the polynomial degree. -/
theorem finite_selfmap_pow_of_coordinate (φ : K →ₐ[k] K)
    (x : K) (hx : Transcendental k x) [FiniteDimensional (IntermediateField.adjoin k {x}) K]
    (F : Polynomial k) (hF : 0 < F.natDegree) (hφ : φ x = F.aeval x) (n : ℕ) :
    FiniteDimensional (φ ^ n).fieldRange K := by
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_selfmap_of_coordinate k x hx (φ ^ n) (F.comp^[n] X)
    (selfmap_pow_coordinate φ x F hφ n), natDegree_iterate_comp, natDegree_X, mul_one]
  exact pow_pos hF n

theorem placePullback_comp (φ ψ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] [FiniteDimensional ψ.fieldRange K]
    [FiniteDimensional (φ.comp ψ).fieldRange K] (p : Place k K) :
    placePullback (φ.comp ψ) p = placePullback ψ (placePullback φ p) := by
  apply Place.ext
  change (p.valuation.comap (φ.comp ψ).toRingHom).valuationSubring =
    ((placePullback φ p).valuation.comap ψ.toRingHom).valuationSubring
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mp
  intro a b
  exact (placePullback_valuation_isEquiv φ p) (ψ a) (ψ b)

theorem placePullback_pow (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    [∀ n : ℕ, FiniteDimensional (φ ^ n).fieldRange K] (n : ℕ) (p : Place k K) :
    placePullback (φ ^ n) p = (placePullback φ)^[n] p := by
  induction n generalizing p with
  | zero =>
    apply Place.ext
    exact p.valuationSubring_valuation
  | succ n ih =>
    have hmul : φ.comp (φ ^ n) = φ ^ (n + 1) := (pow_succ' φ n).symm
    let : FiniteDimensional (φ.comp (φ ^ n)).fieldRange K := by
      rw [hmul]
      infer_instance
    have h := placePullback_comp φ (φ ^ n) p
    simp only [hmul, ih] at h
    exact h

end Iterates

/-- A finite totally invariant set of a surjection is fixed pointwise by some positive iterate. -/
theorem exists_iterate_fixed_of_finite_totally_invariant {A : Type*}
    (f : A → A) (hf : Function.Surjective f) (S : Set A) (hS : S.Finite)
    (htot : ∀ x, f x ∈ S ↔ x ∈ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, f^[n] x = x := by
  classical
  let := hS.fintype
  let g : S → S := fun x => ⟨f x, (htot x).mpr x.property⟩
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf x
    refine ⟨⟨y, (htot y).mp (hy ▸ x.property)⟩, ?_⟩
    exact Subtype.ext hy
  let e : Equiv.Perm S := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg, hg⟩
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  intro x hx
  have he : (e ^ orderOf e) ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [pow_orderOf_eq_one]; rfl
  have hpow : ∀ n : ℕ, ∀ z : S, ((e ^ n) z : A) = f^[n] z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change f ((e ^ n) z) = _
      rw [ih]
  exact (hpow (orderOf e) ⟨x, hx⟩).symm.trans (congrArg Subtype.val he)

section PoleSet

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K] [IsFullConstantField k K]
  [CharZero K]

/-- Polynomial dynamics make the principal-parts obstruction at the poles of the
coordinate vanish. -/
theorem regularSum_poles_eq_top (φ : K →ₐ[k] K) (x : K) (hx : Transcendental k x)
    (F : Polynomial k) (hF : 2 ≤ F.natDegree) (hφ : φ x = F.aeval x) :
    regularSum k K (poleSet k K x) = ⊤ := by
  let : FiniteDimensional (IntermediateField.adjoin k {x}) K :=
    Chart.finiteDimensional_rationalSubfield k K hx
  have hFpos : 0 < F.natDegree := by omega
  let (n : ℕ) : FiniteDimensional (φ ^ n).fieldRange K :=
    finite_selfmap_pow_of_coordinate φ x hx F hFpos hφ n
  let : FiniteDimensional φ.fieldRange K := by
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_selfmap_of_coordinate k x hx φ F hφ]
    exact hFpos
  let S := poleSet k K x
  have hS : S.Finite := poleSet_finite k K x
  have htot : ∀ p, placePullback φ p ∈ S ↔ p ∈ S :=
    fun p => placePullback_pole_iff φ p x F hFpos hφ
  obtain ⟨n, hn, hfix⟩ := exists_iterate_fixed_of_finite_totally_invariant
    (placePullback φ) (placePullback_surjective φ) S hS htot
  let ψ := φ ^ n
  let H := F.comp^[n] X
  have hH : H.natDegree = F.natDegree ^ n := by simp [H]
  have hHdeg : 2 ≤ H.natDegree := by
    rw [hH]
    exact (le_self_pow₀ (by omega : 1 ≤ F.natDegree) hn.ne').trans' hF
  have hψx : ψ x = H.aeval x := selfmap_pow_coordinate φ x F hφ n
  have hψtot : ∀ p, placePullback ψ p ∈ S ↔ p ∈ S :=
    fun p => placePullback_pole_iff ψ p x H (by omega) hψx
  have hψfix : ∀ p ∈ S, placePullback ψ p = p := by
    intro p hp
    rw [placePullback_pow]
    exact hfix p hp
  have hψunique : ∀ p ∈ S, ∀ q, placePullback ψ q = p → q = p := by
    intro p hp q hq
    obtain ⟨r, hr, hrunique⟩ := unique_preimage_of_finite_totally_invariant
      (placePullback ψ) (placePullback_surjective ψ) S hS hψtot p hp
    exact (hrunique q hq).trans (hrunique p (hψfix p hp)).symm
  apply regularSum_eq_top_of_ramification k K ψ S hS hψtot hψunique H.natDegree hHdeg
  intro p hp z
  obtain ⟨e, he, hram⟩ := exists_place_ramification_exponent k K ψ p
  have hxval : 1 < p.valuation x := hp
  have hcoord := hram x
  rw [hψfix p hp, hψx,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hxval
      (ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree))] at hcoord
  have heq : H.natDegree = e := (pow_right_strictMono₀ hxval).injective hcoord
  rw [hram z, hψfix p hp, ← heq]

end PoleSet

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
