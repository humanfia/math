import Submission.Lib.HeckeCuspDisk
import Submission.Lib.HeckeChartTrace
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open PowerSeries CategoryTheory
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
private theorem sum_phase_multiple (l m : ℕ) (hl : l ≠ 0) :
    ∑ b : Fin l, (zetaM l ^ b.val) ^ (l*m) = (l : ℂ) := by
  let : NeZero l := ⟨hl⟩
  simp only [pow_mul]
  have h (b : Fin l) : (zetaM l ^ b.val)^l = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, zetaM_pow_m, one_pow]
  simp [h]
private theorem unramified_row (l m : ℕ) (hl : l ≠ 0) (g : PowerSeries BaseRing) :
    ∑ b : Fin l, coeff (l*m)
      (C (1 : ℂ) * branch complexEmbedding 1 one_ne_zero (zetaM l ^ b.val) g) =
      (l : ℂ) * complexEmbedding (coeff (l*m) g) := by
  have hb (b : Fin l) := coeff_branch_mul complexEmbedding 1 one_ne_zero (zetaM l ^ b.val)
    g (l*m)
  simp only [one_mul] at hb
  simp only [map_one, one_mul, hb, ← Finset.sum_mul, sum_phase_multiple _ _ hl]
private theorem ramified_row (l m : ℕ) (hl : l ≠ 0) (g : PowerSeries BaseRing) :
    coeff (l*m) (C ((l^2 : ℕ) : ℂ) *
      branch complexEmbedding (l^2) (pow_ne_zero 2 hl) 1 g) =
      if l ∣ m then (l : ℂ)^2 * complexEmbedding (coeff (m/l) g) else 0 := by
  rw [coeff_C_mul, Nat.cast_pow]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [← Nat.mul_assoc, ← sq, coeff_branch_mul]
    simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl)]
  · rw [coeff_branch_of_not_dvd, mul_zero]
    simpa only [sq, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl)] using h
private theorem prime_rows (p l m : ℕ) (hp : p.Prime) (hl : l.Prime) (g : PowerSeries BaseRing) :
    coeff (l*m) (∑ i : Index p l, C ((ramification i : ℕ) : ℂ) *
      branch complexEmbedding (ramification i) (pow_ne_zero 2 (divisor_pos i.1).ne') (phase i) g) =
      (l : ℂ) * (complexEmbedding (coeff (l*m) g) +
        if l ≠ p ∧ l ∣ m then (l : ℂ) * complexEmbedding (coeff (m/l) g) else 0) := by
  classical
  let one : Divisor p l := ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hl.ne_zero,
    Nat.coprime_one_left _⟩⟩
  let row (r : Divisor p l) := ∑ b : Fin (l/r.val), coeff (l*m)
    (C ((r.val^2 : ℕ) : ℂ) * branch complexEmbedding (r.val^2)
      (pow_ne_zero 2 (divisor_pos r).ne') (zetaM (l/r.val) ^ b.val) g)
  rw [map_sum, Fintype.sum_sigma]
  change ∑ r, row r = _
  have hOne : row one = (l : ℂ) * complexEmbedding (coeff (l*m) g) := by
    dsimp only [row, one]
    rw [Nat.div_one]
    exact unramified_row l m hl.ne_zero g
  have hc (r : Divisor p l) : r.val = 1 ∨ r.val = l := (Nat.dvd_prime hl).mp (divisor_dvd r)
  by_cases h : l = p
  · subst p
    have huniv : Finset.univ = {one} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases hc r with h1 | hlr
      · exact Subtype.ext h1
      · have hco := (Finset.mem_filter.mp r.property).2
        simp [hlr, hl.ne_one] at hco
    rw [huniv, Finset.sum_singleton, hOne]
    simp
  · let top : Divisor p l := ⟨l, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hl.ne_zero⟩,
      (Nat.coprime_primes hl hp).mpr h⟩⟩
    have huniv : Finset.univ = {one, top} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (hc r).imp Subtype.ext Subtype.ext
    have hot : one ≠ top := fun he => hl.ne_one (congrArg Subtype.val he).symm
    have hTop : row top =
        if l ∣ m then (l : ℂ)^2 * complexEmbedding (coeff (m/l) g) else 0 := by
      dsimp only [row, top]
      rw [Nat.div_self hl.pos, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero]
      exact ramified_row l m hl.ne_zero g
    rw [huniv, Finset.sum_pair hot, hOne, hTop]
    by_cases hd : l ∣ m <;> simp [h, hd, mul_add, sq, mul_assoc]
theorem prime_trace_coeff {p l : ℕ} (hp : p.Prime) (hl : l.Prime) {J : AbelianScheme base}
    (a f : chart p ⟶ J.group.X) (h : TraceIdentity a f l hl.pos) (m : ℕ)
    (u : J.group.X.left.presheaf.stalk (origin J)) :
    coeff m (invariantExpansion f u) = coeff (l*m) (invariantExpansion a u) +
      if l ≠ p ∧ l ∣ m then (l : Submission.Lib.CuspTangent.cuspResidueField p) *
        coeff (m/l) (invariantExpansion a u) else 0 := by
  have H := integralExpansion_of_disk_trace complexEmbedding a f l hl.ne_zero (@ramification p l)
    (fun i => pow_ne_zero 2 (divisor_pos i.1).ne') phase h u
  have Hm := congrArg (coeff (l*m)) H
  rw [prime_rows _ _ _ hp hl, coeff_C_mul, coeff_branch_mul, one_pow, one_mul] at Hm
  have he : Function.Injective complexEmbedding := Rat.cast_injective.comp Subtype.val_injective
  have hI : coeff m (integralExpansion f u) = coeff (l*m) (integralExpansion a u) +
      if l ≠ p ∧ l ∣ m then (l : BaseRing) * coeff (m/l) (integralExpansion a u) else 0 := by
    apply he
    simpa only [map_add, apply_ite complexEmbedding, map_mul, map_natCast, map_zero] using
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hl.ne_zero) Hm
  simpa only [← reduce_integralExpansion, coeff_map, map_add, apply_ite _, map_mul, map_natCast,
    map_zero] using congrArg (cuspScalar p) hI
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
