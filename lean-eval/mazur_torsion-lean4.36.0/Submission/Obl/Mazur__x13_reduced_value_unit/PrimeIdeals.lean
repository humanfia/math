import Submission.Obl.Mazur__x13_reduced_value_unit.Residues
import Submission.Lib.CyclicIdealDescent
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
variable {R : Type*} [CommRing R]
theorem charP_quot (P : Ideal R) [P.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ P) :
    CharP (R ⧸ P) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h
theorem mk_eval (P : Ideal R) (t : R) (f : ℤ[X]) :
    Ideal.Quotient.mk P (aeval t f) = aeval (Ideal.Quotient.mk P t) f :=
  (aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ P) t f).symm
theorem mk_eval_sq (P : Ideal R) (t : R) (f : ℤ[X]) :
    Ideal.Quotient.mk P (aeval (t^2) f) = aeval ((Ideal.Quotient.mk P t)^2) f := by
  rw [mk_eval, map_pow]
/-- In a monogenic order a prime-field value of the generator determines the
prime, since it determines the reduction of every polynomial in the generator. -/
theorem eq_of_same_residue [Nontrivial R] (B : PowerBasis ℤ R) {p : ℕ} (hp : p.Prime)
    (P Q : Ideal R) [P.IsMaximal] [Q.IsMaximal] (hP : (p : R) ∈ P) (hQ : (p : R) ∈ Q)
    (b : ℤ) (hbP : Ideal.Quotient.mk P B.gen = (b : R ⧸ P))
    (hbQ : Ideal.Quotient.mk Q B.gen = (b : R ⧸ Q)) : P = Q := by
  ext x
  obtain ⟨f, -, rfl⟩ := B.exists_eq_aeval x
  have test (J : Ideal R) [J.IsMaximal] (hj : (p : R) ∈ J)
      (h : Ideal.Quotient.mk J B.gen = (b : R ⧸ J)) :
      aeval B.gen f ∈ J ↔ (p : ℤ) ∣ f.eval b := by
    let := charP_quot J hp hj
    have hcast : aeval (b : R ⧸ J) f = ((f.eval b : ℤ) : R ⧸ J) :=
      aeval_algebraMap_apply_eq_algebraMap_eval (A := R ⧸ J) b f
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eval, h, hcast, CharP.intCast_eq_zero_iff (R ⧸ J) p]
  exact (test P hP hbP).trans (test Q hQ hbQ).symm
theorem norm_of_residue [IsDedekindDomain R] [Infinite R] (B : PowerBasis ℤ R)
    {p : ℕ} (hp : p.Prime) (P : Ideal R) [P.IsMaximal] (hP : (p : R) ∈ P)
    (b : ℤ) (hb : Ideal.Quotient.mk P B.gen = (b : R ⧸ P)) : P.absNorm = p := by
  let : Fact p.Prime := ⟨hp⟩
  let := charP_quot P hp hP
  let := ZMod.algebra (R ⧸ P) p
  have sur := Submission.Lib.CyclicIdealDescent.intCast_surjective_of_linear_relation
    P (ρ := B.gen) B.adjoin_gen_eq_top (a := -b) (b := 1) isCoprime_one_left (by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp [hb])
  let f := algebraMap (ZMod p) (R ⧸ P)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := sur x
    exact ⟨(z : ZMod p), (map_intCast f z).trans hz⟩
  rw [Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr (RingEquiv.ofBijective f ⟨f.injective, hf⟩).toEquiv).symm.trans
    (Nat.card_zmod p)
/-- In the exceptional characteristics all prime divisors of the evaluation
give the same prime-field residue of the integral power-basis generator. -/
theorem exceptional_residue {R : Type} [CommRing R]
    (t : R) (hf : aeval (t^2) curveZ = 0) (ht : 2*t = aeval (t^2) twiceRoot)
    {D : ℕ} {U V W : ℤ[X]} (hU : U.IsPrimitive) (hUd : U.natDegree ≤ 2)
    (hVd : V.natDegree ≤ 1)
    (hV : ∀ p : ℕ, p.Prime → p ∣ D → V.map (Int.castRingHom (ZMod p)) ≠ 0)
    (he : C (D : ℤ)^2*curveZ - V^2 = U*W) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hbad : p = 13 ∨ p ∣ D) :
    ∃ b : ℤ, ∀ (P : Ideal R), P.IsMaximal → (p : R) ∈ P → aeval (t^2) U ∈ P →
      Ideal.Quotient.mk P t = (b : R ⧸ P) := by
  let : Fact p.Prime := ⟨hp⟩
  have res : ∃ a : ZMod p, ∀ {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]
      (x : K), aeval x curveZ = 0 → aeval x U = 0 → aeval x V = 0 →
      x = algebraMap (ZMod p) K a := by
    rcases hbad with rfl | hd
    · refine ⟨3, fun x hr hxu _ => ?_⟩
      simpa only [map_ofNat] using root_at_thirteen x hr U hU hUd hxu
    · obtain ⟨a,ha⟩ := linear_residue V hVd (hV p hp hd)
      exact ⟨a, fun x _ _ h => ha x h⟩
  obtain ⟨a,ha⟩ := res
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (aeval a twiceRoot / 2)
  refine ⟨b, ?_⟩
  intro P hP hpP hUmem
  let := Ideal.Quotient.field P
  let := charP_quot P hp hpP
  let := ZMod.algebra (R ⧸ P) p
  let y := Ideal.Quotient.mk P t
  have hfy : aeval (y^2) curveZ = 0 := by rw [← mk_eval_sq, hf, map_zero]
  have huy : aeval (y^2) U = 0 := by rw [← mk_eval_sq, Ideal.Quotient.eq_zero_iff_mem]; exact hUmem
  have hy := ha (y^2) hfy huy (ordinate_zero (y^2) he hfy huy)
  have hty : (2 : R ⧸ P)*y = aeval (y^2) twiceRoot := by
    simpa only [map_mul, map_ofNat, mk_eval_sq] using congrArg (Ideal.Quotient.mk P) ht
  rw [hy, aeval_algebraMap_apply] at hty
  have h2 : (2 : R ⧸ P) ≠ 0 := by
    exact (CharP.cast_eq_zero_iff (R ⧸ P) p 2).not.mpr (by
      simpa [Nat.dvd_prime Nat.prime_two, hp.ne_one] using hp2)
  have hb' := congrArg (algebraMap (ZMod p) (R ⧸ P)) hb
  rw [map_intCast, map_div₀, map_ofNat, eq_div_iff h2] at hb'
  apply mul_left_cancel₀ h2
  change 2*y = _
  rw [hty, ← hb']
  ring
end
end Submission.Obl.Mazur__x13_reduced_value_unit
