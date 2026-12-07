import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
namespace Submission.Lib.TwoChartSections
open LaurentPolynomial
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- A Noetherian cokernel bounds the loss of precision in lifting a solution of a linear
congruence to an exact kernel element, even if both modules are infinite over the base. -/
theorem lift_kernel {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    [IsNoetherian R (N ⧸ LinearMap.range f)] (p : R) :
    ∃ k : ℕ, ∀ (n : ℕ) (x : M) (t : N), f x = p ^ (n + k) • t →
      ∃ y z : M, f y = 0 ∧ x = y + p ^ n • z := by
  let Q := N ⧸ LinearMap.range f
  let g : Module.End R Q := p • LinearMap.id
  obtain ⟨k, hk : ∀ m, k ≤ m → LinearMap.ker (g ^ k) = LinearMap.ker (g ^ m)⟩ :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance g.iterateKer
  have apply_pow (m : ℕ) (v : Q) : (g ^ m) v = p ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mul_smul]
      rfl
  refine ⟨k, fun n x t h ↦ ?_⟩
  let q := (LinearMap.range f).mkQ
  have ht : q t ∈ LinearMap.ker (g ^ (n + k)) := by
    rw [LinearMap.mem_ker, apply_pow, ← map_smul, ← h]
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨x, rfl⟩
  rw [← hk (n+k) (by omega), LinearMap.mem_ker, apply_pow, ← map_smul] at ht
  obtain ⟨z, hz⟩ : p ^ k • t ∈ LinearMap.range f :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp ht
  refine ⟨x - p ^ n • z, z, ?_, by abel⟩
  rw [map_sub, map_smul, hz, h, pow_add, mul_smul, sub_self]
/-- If the two chart sections agree to sufficiently high precision, an actual common
section has any prescribed lower precision on both charts. -/
theorem lift_common_section (A B : Submodule R M) [IsNoetherian R (M ⧸ (A ⊔ B))]
    (p : R) :
    ∃ k : ℕ, ∀ (n : ℕ) (a : A) (b : B) (t : M),
      (a : M) - b = p ^ (n + k) • t →
      ∃ (s : M) (u : A) (v : B), s ∈ A ⊓ B ∧
        (a : M) = s + p ^ n • (u : M) ∧ (b : M) = s + p ^ n • (v : M) := by
  let d : A × B →ₗ[R] M := A.subtype.comp (LinearMap.fst R A B) -
    B.subtype.comp (LinearMap.snd R A B)
  have hd (z : A × B) : d z = (z.1 : M) - z.2 := rfl
  have hr : LinearMap.range d = A ⊔ B := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩, rfl⟩
      exact (A ⊔ B).sub_mem (Submodule.mem_sup_left a.prop) (Submodule.mem_sup_right b.prop)
    · rintro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨-b, B.neg_mem hb⟩), by simp [hd]⟩
  have : IsNoetherian R (M ⧸ LinearMap.range d) := hr ▸ inferInstanceAs
    (IsNoetherian R (M ⧸ (A ⊔ B)))
  obtain ⟨k,hk⟩ := lift_kernel d p
  refine ⟨k, fun n a b t h ↦ ?_⟩
  obtain ⟨y,z,hy,hz⟩ := hk n (a,b) t h
  have hsame : (y.1 : M) = y.2 := sub_eq_zero.mp hy
  exact ⟨y.1, z.1, z.2, ⟨y.1.prop, hsame ▸ y.2.prop⟩,
    congrArg (fun w : A × B ↦ (w.1 : M)) hz,
    hsame.symm ▸ congrArg (fun w : A × B ↦ (w.2 : M)) hz⟩
/-- The quotient of the overlap sections by the sections on the two charts is finite
over the base. A finite set of Laurent generators contributes only finitely many
intermediate exponents, since its two tails extend across the respective charts. -/
theorem finite_overlap_quotient [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    [Module.Finite R[T;T⁻¹] M] (A B : Submodule R M)
    (hA : ∀ x : M, ∃ h : ℤ, ∀ i ≥ h, (T i : R[T;T⁻¹]) • x ∈ A)
    (hB : ∀ x : M, ∃ l : ℤ, ∀ i ≤ l, (T i : R[T;T⁻¹]) • x ∈ B) :
    Module.Finite R (M ⧸ (A ⊔ B)) := by
  classical
  obtain ⟨gens, hgens⟩ : (⊤ : Submodule R[T;T⁻¹] M).FG := Module.finite_def.mp inferInstance
  choose hi hhi using hA
  choose lo hlo using hB
  let q := (A ⊔ B).mkQ
  let middle := gens.biUnion fun x ↦
    (Finset.Icc (lo x) (hi x)).image fun i ↦ q ((T i : R[T;T⁻¹]) • x)
  let S := Submodule.span R (middle : Set (M ⧸ (A ⊔ B)))
  have monomial (x : M) (hx : x ∈ gens) (i : ℤ) : q ((T i : R[T;T⁻¹]) • x) ∈ S := by
    by_cases h : hi x ≤ i
    · have hz : q ((T i : R[T;T⁻¹]) • x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (hhi x i h))
      rw [hz]
      exact S.zero_mem
    by_cases l : i ≤ lo x
    · have hz : q ((T i : R[T;T⁻¹]) • x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right (hlo x i l))
      rw [hz]
      exact S.zero_mem
    exact Submodule.subset_span (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
  have all (x : M) : ∀ c : R[T;T⁻¹], q (c • x) ∈ S := by
    have hx : x ∈ Submodule.span R[T;T⁻¹] (gens : Set M) := hgens.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c
      induction c using LaurentPolynomial.induction_on' with
      | add u v hu hv => simpa only [add_smul, map_add] using S.add_mem hu hv
      | C_mul_T i a =>
        simpa only [mul_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul, map_smul]
          using S.smul_mem a (monomial x hx i)
    | zero => simp
    | add u v _ _ hu hv =>
      intro c
      simpa only [smul_add, map_add] using S.add_mem (hu c) (hv c)
    | smul u x _ h =>
      intro c
      simpa only [mul_smul] using h (c*u)
  refine Module.finite_def.mpr ⟨middle, top_unique fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (A ⊔ B).mkQ_surjective y
  simpa only [one_smul] using all x 1
end
end Submission.Lib.TwoChartSections
