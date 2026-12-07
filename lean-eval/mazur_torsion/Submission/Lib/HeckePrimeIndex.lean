import Submission.Lib.HeckeCuspDisk
namespace Submission.Lib.HeckePrimeIndex
open CategoryTheory MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.HeckeCuspDisk
open Submission.Lib.PrimeModularPolynomial
noncomputable section
/-- The triangular product at a prime is the product of translations together with
the single dilation when the prime differs from the level. -/
theorem prod_prime_index {M : Type*} [CommMonoid M] (p l : ℕ) (hp : p.Prime) [Fact l.Prime]
    (F : (k : ℕ) → k ≠ 0 → ℂ → M) :
    (∏ i : Index p l, F (ramification i) (pow_ne_zero 2 (divisor_pos i.1).ne') (phase i)) =
      (∏ b : ZMod l, F 1 one_ne_zero (zetaM l ^ b.val)) *
        if l = p then 1 else F (l^2) (pow_ne_zero 2 (NeZero.ne l)) 1 := by
  classical
  have hl : l.Prime := Fact.out
  let one : Divisor p l := ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hl.ne_zero,
    Nat.coprime_one_left _⟩⟩
  let row (r : Divisor p l) := ∏ b : Fin (l/r.val), F (r.val^2) (pow_ne_zero 2 (divisor_pos r).ne')
    (zetaM (l/r.val) ^ b.val)
  rw [Fintype.prod_sigma]
  change ∏ r, row r = _
  have hOne : row one = ∏ b : ZMod l, F 1 one_ne_zero (zetaM l ^ b.val) := by
    dsimp only [row, one]
    rw [Nat.div_one]
    change (∏ b : Fin l, F 1 one_ne_zero (zetaM l ^ b.val)) = _
    cases l with
    | zero => exact (Nat.not_prime_zero hl).elim
    | succ k => rfl
  have hc (r : Divisor p l) := (Nat.dvd_prime hl).mp (divisor_dvd r)
  by_cases h : l = p
  · subst p
    have huniv : Finset.univ = {one} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases hc r with h1 | hlr
      · exact Subtype.ext h1
      · have hco := (Finset.mem_filter.mp r.property).2
        simp [hlr, hl.ne_one] at hco
    rw [huniv, Finset.prod_singleton, hOne, ite_eq_left rfl, _root_.mul_one]
  · let top : Divisor p l := ⟨l, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hl.ne_zero⟩,
      (Nat.coprime_primes hl hp).mpr h⟩⟩
    have huniv : Finset.univ = {one, top} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (hc r).imp Subtype.ext Subtype.ext
    have hot : one ≠ top := fun he => hl.ne_one (congrArg Subtype.val he).symm
    have hTop : row top = F (l^2) (pow_ne_zero 2 hl.ne_zero) 1 := by
      dsimp only [row, top]
      rw [Nat.div_self hl.pos, Fin.prod_univ_one]
      simp only [Fin.val_zero, pow_zero]
    rw [huniv, Finset.prod_pair hot, hOne, hTop, ite_eq_right h]
/-- A prime disk trace can be verified on the two explicit rows of representatives. -/
theorem traceIdentity_prime_iff {p l : ℕ} (hp : p.Prime) [hl : Fact l.Prime] {J : AbelianScheme base}
    (a f : chart p ⟶ J.group.X) : TraceIdentity a f l hl.out.pos ↔
      letI := J.commutative
      sourceArc p l hl.out.pos ≫ f =
        (∏ b : ZMod l, branchArc complexEmbedding p 1 one_ne_zero (zetaM l ^ b.val) ≫ a) *
          if l = p then 1 else branchArc complexEmbedding p (l^2) (pow_ne_zero 2 hl.out.ne_zero) 1 ≫ a := by
  let := J.commutative
  exact iff_of_eq (congrArg (sourceArc p l hl.out.pos ≫ f = ·)
    (prod_prime_index p l hp (fun k hk z => branchArc complexEmbedding p k hk z ≫ a)))
end
end Submission.Lib.HeckePrimeIndex
