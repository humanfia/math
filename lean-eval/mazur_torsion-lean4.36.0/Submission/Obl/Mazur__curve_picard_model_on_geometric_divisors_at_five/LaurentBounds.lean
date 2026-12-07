import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Finiteness.Cardinality
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LaurentBounds
open Polynomial LaurentPolynomial
open scoped Polynomial LaurentPolynomial
noncomputable section
variable {R : Type*} [CommRing R]
/-- Laurent polynomials with no coefficients of exponent greater than n. -/
def bounded (R : Type*) [CommRing R] (n : ℕ) : Submodule R R[T;T⁻¹] where
  carrier := {p | ∀ i : ℤ, (n : ℤ) < i → p.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' a p hp i hi := by simp [hp i hi]
theorem bounded_mono {m n : ℕ} (h : m ≤ n) : bounded R m ≤ bounded R n :=
  fun _ hx i hi => hx i (lt_of_le_of_lt (by exact_mod_cast h) hi)
theorem exists_bound (p : R[T;T⁻¹]) : ∃ n : ℕ, p ∈ bounded R n := by
  classical
  refine ⟨p.coeff.support.sup Int.toNat, fun i hi => Finsupp.notMem_support_iff.mp ?_⟩
  intro hm
  have := Finset.le_sup (s := p.coeff.support) (f := Int.toNat) hm
  omega
theorem opposite_mul_mem (q : R[X]) {n : ℕ} {p : R[T;T⁻¹]} (hp : p ∈ bounded R n) :
    LaurentPolynomial.invert q.toLaurent * p ∈ bounded R n := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simpa only [map_add, add_mul] using (bounded R n).add_mem hq hr
  | monomial m r =>
    rw [toLaurent_C_mul_T, map_mul, invert_C, invert_T, ← single_eq_C_mul_T]
    intro i hi
    rw [AddMonoidAlgebra.coeff_single_mul_apply, hp _ (by omega), mul_zero]
theorem degree_of_bound {p : R[X]} {n : ℕ} (h : p.toLaurent ∈ bounded R n) :
    p ∈ degreeLT R (n+1) := by
  rw [mem_degreeLT]
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  by_contra hn
  have hm : (i : ℤ) ∈ p.toLaurent.coeff.support := by
    rw [support_coeff_toLaurent, Finset.mem_map]
    exact ⟨i, Polynomial.mem_support_iff.mpr hn, rfl⟩
  exact Finsupp.mem_support_iff.mp hm (h _ (by omega))
private theorem bound_finite_image {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (f : M →ₗ[R] R[T;T⁻¹]) : ∃ n, ∀ m, f m ∈ bounded R n := by
  obtain ⟨k,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose n hn using fun i => exists_bound (f (s i))
  let N := Finset.univ.sup n
  refine ⟨N, fun m => ?_⟩
  have hle : Submodule.span R (Set.range s) ≤ (bounded R N).comap f :=
    Submodule.span_le.mpr <| by rintro _ ⟨i,rfl⟩; exact bounded_mono (Finset.le_sup (Finset.mem_univ i)) (hn i)
  exact hle (hs.symm ▸ Submodule.mem_top)
theorem bound_opposite_image {B : Type*} [AddCommGroup B] [Module R B] [Module R[X] B]
    [Module.Finite R[X] B] (f : B →ₗ[R] R[T;T⁻¹])
    (hf : ∀ (q : R[X]) b, f (q • b) = LaurentPolynomial.invert q.toLaurent * f b) :
    ∃ n, ∀ b, f b ∈ bounded R n := by
  obtain ⟨k,s,hs⟩ := Module.Finite.exists_fin (R := R[X]) (M := B)
  choose n hn using fun i => exists_bound (f (s i))
  let N := Finset.univ.sup n
  refine ⟨N, fun b => ?_⟩
  have hb : b ∈ Submodule.span R[X] (Set.range s) := hs.symm ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact bounded_mono (Finset.le_sup (Finset.mem_univ i)) (hn i)
  | zero => simpa only [map_zero] using (bounded R N).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (bounded R N).add_mem hx hy
  | smul q x _ hx => simpa only [hf] using opposite_mul_mem q hx
/-- For an equation i(a)+j(b)+k(t)=0 in the overlap module, every
linear coordinate of a has bounded polynomial degree. The error term k(t)
ranges over a finite base module. -/
theorem bound_coordinate {A B D W : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [AddCommGroup W] [Module R A] [Module R B] [Module R D] [Module R W]
    [Module R[X] A] [Module R[X] B] [Module.Finite R[X] B] [Module.Finite R D]
    (i : A →ₗ[R] W) (j : B →ₗ[R] W) (k : D →ₗ[R] W)
    (l : A →ₗ[R[X]] R[X]) (v : W →ₗ[R] R[T;T⁻¹])
    (hi : ∀ a, v (i a) = (l a).toLaurent)
    (hj : ∀ (q : R[X]) b, v (j (q • b)) = LaurentPolynomial.invert q.toLaurent * v (j b)) :
    ∃ n, ∀ a b t, i a + j b + k t = 0 → l a ∈ degreeLT R n := by
  obtain ⟨n, hn⟩ := bound_opposite_image (v.comp j) hj
  obtain ⟨m, hm⟩ := bound_finite_image (v.comp k)
  refine ⟨max n m + 1, fun a b t h => degree_of_bound ?_⟩
  have eq : (l a).toLaurent = -(v (j b) + v (k t)) := by
    have h' := congrArg v h
    simpa only [map_add, map_zero, hi, add_assoc, eq_neg_iff_add_eq_zero] using h'
  rw [eq]
  exact (bounded R _).neg_mem <| (bounded R _).add_mem
    (bounded_mono (le_max_left n m) (hn b)) (bounded_mono (le_max_right n m) (hm t))
/-- A bounded set in a finite projective polynomial module lies in a
finitely generated module over the coefficient ring. -/
theorem finite_chart_bound {A B D W : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [AddCommGroup W] [Module R A] [Module R B] [Module R D] [Module R W]
    [Module R[X] A] [IsScalarTower R R[X] A] [Module R[X] B]
    [Module.Finite R[X] A] [Module.Projective R[X] A] [Module.Finite R[X] B] [Module.Finite R D]
    (i : A →ₗ[R] W) (j : B →ₗ[R] W) (k : D →ₗ[R] W)
    (extend : ∀ l : A →ₗ[R[X]] R[X], ∃ v : W →ₗ[R] R[T;T⁻¹],
      (∀ a, v (i a) = (l a).toLaurent) ∧
      ∀ (q : R[X]) b, v (j (q • b)) = LaurentPolynomial.invert q.toLaurent * v (j b)) :
    ∃ P : Submodule R A, P.FG ∧ ∀ a b t, i a + j b + k t = 0 → a ∈ P := by
  obtain ⟨d,p,hp⟩ := Module.Finite.exists_fin' R[X] A
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let l (z : Fin d) := (LinearMap.proj z).comp s
  choose v hv hv' using fun z => extend (l z)
  choose n hn using fun z => bound_coordinate i j k (l z) (v z) (hv z) (hv' z)
  let inc : ((z : Fin d) → degreeLT R (n z)) →ₗ[R] (Fin d → R[X]) :=
    LinearMap.pi fun z => (degreeLT R (n z)).subtype.comp (LinearMap.proj z)
  let w := (p.restrictScalars R).comp inc
  have finite (z : Fin d) : Module.Finite R (degreeLT R (n z)) :=
    Module.Finite.equiv (degreeLTEquiv R (n z)).symm
  refine ⟨w.range, Module.Finite.iff_fg.mp (Module.Finite.range w), fun a b t h => ?_⟩
  exact ⟨fun z => ⟨(s a) z, hn z a b t h⟩, DFunLike.congr_fun hs a⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LaurentBounds
