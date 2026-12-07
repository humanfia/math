import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Jets

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ C]
  (δA : Derivation ℝ A A) (δB : Derivation ℝ B B)
  (εA : A →ₐ[ℝ] C) (εB : B →ₐ[ℝ] C)

/-- Equality of time derivatives up to order `n` at a common boundary. -/
def Jets : ℕ → A → B → Prop
  | 0, a, b => εA a = εB b
  | n + 1, a, b => εA a = εB b ∧ Jets n (δA a) (δB b)

variable {δA δB εA εB}

namespace Jets

lemma value {n : ℕ} {a : A} {b : B} (h : Jets δA δB εA εB n a b) : εA a = εB b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma lower {n : ℕ} {a : A} {b : B} (h : Jets δA δB εA εB (n + 1) a b) :
    Jets δA δB εA εB n a b := by
  induction n generalizing a b with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2⟩

lemma zero (n : ℕ) : Jets δA δB εA εB n 0 0 := by
  induction n with
  | zero => simp [Jets]
  | succ n ih => simpa [Jets] using And.intro (by simp : εA 0 = εB 0) ih

lemma add {n : ℕ} {a a' : A} {b b' : B}
    (h : Jets δA δB εA εB n a b) (h' : Jets δA δB εA εB n a' b') :
    Jets δA δB εA εB n (a + a') (b + b') := by
  induction n generalizing a a' b b' with
  | zero => simp only [Jets] at h h' ⊢; simp [h, h']
  | succ n ih =>
    refine ⟨by simp [h.value, h'.value], ?_⟩
    simpa only [map_add] using ih h.2 h'.2

lemma smul {n : ℕ} (r : ℝ) {a : A} {b : B} (h : Jets δA δB εA εB n a b) :
    Jets δA δB εA εB n (r • a) (r • b) := by
  induction n generalizing a b with
  | zero => simp only [Jets] at h ⊢; simp [h]
  | succ n ih =>
    refine ⟨by simp [h.value], ?_⟩
    simpa only [Derivation.map_smul] using ih h.2

lemma neg {n : ℕ} {a : A} {b : B} (h : Jets δA δB εA εB n a b) :
    Jets δA δB εA εB n (-a) (-b) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub {n : ℕ} {a a' : A} {b b' : B}
    (h : Jets δA δB εA εB n a b) (h' : Jets δA δB εA εB n a' b') :
    Jets δA δB εA εB n (a - a') (b - b') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma mul {n : ℕ} {a a' : A} {b b' : B}
    (h : Jets δA δB εA εB n a b) (h' : Jets δA δB εA εB n a' b') :
    Jets δA δB εA εB n (a * a') (b * b') := by
  induction n generalizing a a' b b' with
  | zero => simp only [Jets] at h h' ⊢; simp [h, h']
  | succ n ih =>
    refine ⟨by simp [h.value, h'.value], ?_⟩
    simpa only [Derivation.leibniz, smul_eq_mul] using
      (ih h.lower h'.2).add (ih h'.lower h.2)

lemma sum {ι : Type*} {n : ℕ} (s : Finset ι) {a : ι → A} {b : ι → B}
    (h : ∀ i ∈ s, Jets δA δB εA εB n (a i) (b i)) :
    Jets δA δB εA εB n (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Spatial differentiation preserves matching time jets. -/
lemma space (dA : A → A) (dB : B → B) (dC : C → C)
    (hA : ∀ a, δA (dA a) = dA (δA a)) (hB : ∀ b, δB (dB b) = dB (δB b))
    (heA : ∀ a, εA (dA a) = dC (εA a)) (heB : ∀ b, εB (dB b) = dC (εB b))
    {n : ℕ} {a : A} {b : B} (h : Jets δA δB εA εB n a b) :
    Jets δA δB εA εB n (dA a) (dB b) := by
  induction n generalizing a b with
  | zero => exact (heA a).trans ((congrArg dC h).trans (heB b).symm)
  | succ n ih =>
    refine ⟨by rw [heA, heB, h.value], ?_⟩
    rw [hA, hB]
    exact ih h.2

end Jets

/-- Differentiating a two-sided matrix inverse in a commutative differential algebra. -/
lemma derivation_inverse {N : ℕ} (δ : Derivation ℝ A A) (G P : Matrix (Fin N) (Fin N) A)
    (hGP : G * P = 1) (hPG : P * G = 1) (i j : Fin N) :
    δ (P i j) = -∑ k, ∑ l, P i k * δ (G k l) * P l j := by
  let Δ : Matrix (Fin N) (Fin N) A → Matrix (Fin N) (Fin N) A :=
    fun Q i j => δ (Q i j)
  have hmul (Q S : Matrix (Fin N) (Fin N) A) : Δ (Q * S) = Q * Δ S + Δ Q * S := by
    ext i j
    change δ (∑ k, Q i k * S k j) =
      (∑ k, Q i k * δ (S k j)) + ∑ k, δ (Q i k) * S k j
    simp [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, mul_comm]
  have h1 : Δ (1 : Matrix (Fin N) (Fin N) A) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [Δ, Matrix.one_apply, h]
  have heq : G * Δ P + Δ G * P = 0 := by rw [← hmul, hGP, h1]
  have hleft := congrArg (fun Q : Matrix (Fin N) (Fin N) A => P * Q) heq
  rw [mul_add, ← mul_assoc P G, hPG, one_mul, ← mul_assoc P (Δ G), mul_zero] at hleft
  have hmatrix : Δ P = -(P * Δ G * P) := eq_neg_of_add_eq_zero_left hleft
  have hentry := congrArg (fun Q : Matrix (Fin N) (Fin N) A => Q i j) hmatrix
  change δ (P i j) = -∑ l, (∑ k, P i k * δ (G k l)) * P l j at hentry
  simp only [Finset.sum_mul] at hentry
  rw [Finset.sum_comm] at hentry
  exact hentry

section Curvature

variable {N : ℕ} {dA : Fin N → A → A} {dB : Fin N → B → B}
  (hD : ∀ n i a b, Jets δA δB εA εB n a b →
    Jets δA δB εA εB n (dA i a) (dB i b))
  {gA pA : Fin N → Fin N → A} {gB pB : Fin N → Fin N → B}

include hD in
lemma ricci_jets {n : ℕ}
    (hg : ∀ i j, Jets δA δB εA εB n (gA i j) (gB i j))
    (hp : ∀ i j, Jets δA δB εA εB n (pA i j) (pB i j)) (i j : Fin N) :
    Jets δA δB εA εB n (ricci dA gA pA i j) (ricci dB gB pB i j) := by
  have hK : ∀ i j k, Jets δA δB εA εB n (chrisK dA gA i j k) (chrisK dB gB i j k) := by
    intro i j k
    exact (((hD n i _ _ (hg j k)).add (hD n j _ _ (hg i k))).sub
      (hD n k _ _ (hg i j))).smul (1 / 2)
  have hR : ∀ i j k l, Jets δA δB εA εB n
      (riemLow dA gA pA i j k l) (riemLow dB gB pB i j k l) := by
    intro i j k l
    apply Jets.add
    · apply Jets.sub
      · exact (hD n i _ _ (hK j k l)).sub (hD n j _ _ (hK i k l))
      · exact Jets.sum _ fun a _ => Jets.sum _ fun b _ =>
          ((hp a b).mul (hK j k a)).mul (hK i l b)
    · exact Jets.sum _ fun a _ => Jets.sum _ fun b _ =>
        ((hp a b).mul (hK i k a)).mul (hK j l b)
  exact Jets.sum _ fun a _ => Jets.sum _ fun b _ => (hp a b).mul (hR a i j b)

include hD in
/-- A polynomial spatial evolution determines all time jets from its initial value.
This instance treats the metric and inverse metric together. -/
lemma ricci_all_jets
    (hg0 : ∀ i j, εA (gA i j) = εB (gB i j))
    (hp0 : ∀ i j, εA (pA i j) = εB (pB i j))
    (hgA : ∀ i j, δA (gA i j) = -(ricci dA gA pA i j + ricci dA gA pA j i))
    (hgB : ∀ i j, δB (gB i j) = -(ricci dB gB pB i j + ricci dB gB pB j i))
    (hpA : ∀ i j, δA (pA i j) = -∑ a, ∑ b, pA i a * δA (gA a b) * pA b j)
    (hpB : ∀ i j, δB (pB i j) = -∑ a, ∑ b, pB i a * δB (gB a b) * pB b j) :
    ∀ n, (∀ i j, Jets δA δB εA εB n (gA i j) (gB i j)) ∧
      (∀ i j, Jets δA δB εA εB n (pA i j) (pB i j)) := by
  intro n
  induction n with
  | zero => exact ⟨hg0, hp0⟩
  | succ n ih =>
    have hgt : ∀ i j, Jets δA δB εA εB n (δA (gA i j)) (δB (gB i j)) := by
      intro i j
      rw [hgA, hgB]
      exact ((ricci_jets hD ih.1 ih.2 i j).add (ricci_jets hD ih.1 ih.2 j i)).neg
    refine ⟨fun i j => ⟨hg0 i j, hgt i j⟩, fun i j => ⟨hp0 i j, ?_⟩⟩
    rw [hpA, hpB]
    exact (Jets.sum _ fun a _ => Jets.sum _ fun b _ =>
      ((ih.2 i a).mul (hgt a b)).mul (ih.2 b j)).neg

end Curvature
end Jets

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
