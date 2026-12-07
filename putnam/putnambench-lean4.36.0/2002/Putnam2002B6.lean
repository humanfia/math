import Mathlib

open Nat Set Topology Filter Matrix MvPolynomial

private abbrev Putnam2002B6Index (p : ℕ) :=
  Unit ⊕ (ZMod p ⊕ (ZMod p × ZMod p))

private noncomputable def putnam2002B6Factor (p : ℕ) :
    Putnam2002B6Index p → MvPolynomial (Fin 3) ℤ
  | Sum.inl _ => -X 2
  | Sum.inr (Sum.inl b) => X 1 + C b.valMinAbs * X 2
  | Sum.inr (Sum.inr ab) => X 0 + C ab.1.valMinAbs * X 1 + C ab.2.valMinAbs * X 2

private def putnam2002B6EvalX : Fin 3 → ℤ := ![1, 0, 0]

private def putnam2002B6EvalY : Fin 3 → ℤ := ![0, 1, 0]

private def putnam2002B6EvalZ : Fin 3 → ℤ := ![0, 0, 1]

private lemma putnam2002B6Factor_injective (p : ℕ) :
    Function.Injective (putnam2002B6Factor p) := by
  classical
  intro i j h
  rcases i with _ | bsum <;> rcases j with _ | csum
  · rfl
  · rcases csum with c | cd
    · have hbad : (0 : ℤ) = 1 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalY] using
          congrArg (eval putnam2002B6EvalY) h
      norm_num at hbad
    · have hbad : (0 : ℤ) = 1 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalX] using
          congrArg (eval putnam2002B6EvalX) h
      norm_num at hbad
  · rcases bsum with b | ab
    · have hbad : (1 : ℤ) = 0 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalY] using
          congrArg (eval putnam2002B6EvalY) h
      norm_num at hbad
    · have hbad : (1 : ℤ) = 0 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalX] using
          congrArg (eval putnam2002B6EvalX) h
      norm_num at hbad
  · rcases bsum with b | ab <;> rcases csum with c | cd
    · have hbc : b.valMinAbs = c.valMinAbs := by
        simpa [putnam2002B6Factor, putnam2002B6EvalZ] using
          congrArg (eval putnam2002B6EvalZ) h
      have : b = c := ZMod.valMinAbs_inj.mp hbc
      cases this
      rfl
    · have hbad : (0 : ℤ) = 1 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalX] using
          congrArg (eval putnam2002B6EvalX) h
      norm_num at hbad
    · have hbad : (1 : ℤ) = 0 := by
        simpa [putnam2002B6Factor, putnam2002B6EvalX] using
          congrArg (eval putnam2002B6EvalX) h
      norm_num at hbad
    · rcases ab with ⟨a, b⟩
      rcases cd with ⟨c, d⟩
      have hac : a.valMinAbs = c.valMinAbs := by
        simpa [putnam2002B6Factor, putnam2002B6EvalY] using
          congrArg (eval putnam2002B6EvalY) h
      have hbd : b.valMinAbs = d.valMinAbs := by
        simpa [putnam2002B6Factor, putnam2002B6EvalZ] using
          congrArg (eval putnam2002B6EvalZ) h
      have ha : a = c := ZMod.valMinAbs_inj.mp hac
      have hb : b = d := ZMod.valMinAbs_inj.mp hbd
      cases ha
      cases hb
      rfl

private noncomputable def putnam2002B6FactorEmbedding (p : ℕ) :
    Putnam2002B6Index p ↪ MvPolynomial (Fin 3) ℤ where
  toFun := putnam2002B6Factor p
  inj' := putnam2002B6Factor_injective p

private lemma putnam2002B6ProdXAddC (p : ℕ) [Fact p.Prime] :
    (∏ a : ZMod p, (Polynomial.X + Polynomial.C a : Polynomial (ZMod p))) =
      (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hroots0 := FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
  have hrootsp :
      (((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots = Finset.univ.val) := by
    simpa [hcard] using hroots0
  have hnat :
      (((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree = p) :=
    Polynomial.natDegree_X_pow_sub_X hp1
  have hcardroots :
      Multiset.card (((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots) =
        (((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree) := by
    rw [hrootsp, hnat]
    simp [hcard]
  have hdeg : Polynomial.degree (Polynomial.X : Polynomial (ZMod p)) < (p : WithBot ℕ) := by
    rw [Polynomial.degree_X]
    exact_mod_cast hp1
  have hmonic : (((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X)).Monic := by
    simpa using (Polynomial.monic_X_pow_sub (p := (Polynomial.X : Polynomial (ZMod p))) hdeg)
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcardroots
  rw [hrootsp] at hprod
  have hminus :
      (∏ a : ZMod p, (Polynomial.X - Polynomial.C a : Polynomial (ZMod p))) =
        (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
    exact
      (Finset.prod_map_val (Finset.univ : Finset (ZMod p))
        (fun a => (Polynomial.X - Polynomial.C a : Polynomial (ZMod p)))).symm.trans hprod
  rw [← hminus]
  let e : ZMod p ≃ ZMod p := Equiv.neg (ZMod p)
  exact
    Fintype.prod_equiv e
      (fun a => (Polynomial.X + Polynomial.C a : Polynomial (ZMod p)))
      (fun a => (Polynomial.X - Polynomial.C a : Polynomial (ZMod p)))
      (by intro a; simp [e, sub_eq_add_neg])

private lemma putnam2002B6ProdLinearTwo (p : ℕ) [Fact p.Prime] :
    (∏ a : ZMod p, ((X 0 + C a * X 1) : MvPolynomial (Fin 2) (ZMod p))) =
      (X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ p - X 0 * X 1 ^ (p - 1) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hsum : (∑ _a : ZMod p, (1 : ℕ)) = p := by
    simp [ZMod.card p]
  have h :=
    congrArg (fun q : Polynomial (ZMod p) => Polynomial.homogenize q p)
      (putnam2002B6ProdXAddC p)
  change
      Polynomial.homogenize
          (∏ a : ZMod p, (Polynomial.X + Polynomial.C a : Polynomial (ZMod p))) p =
        Polynomial.homogenize ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X) p at h
  have hprod_hom :
      Polynomial.homogenize
          (∏ a : ZMod p, (Polynomial.X + Polynomial.C a : Polynomial (ZMod p))) p =
        ∏ a : ZMod p,
          Polynomial.homogenize (Polynomial.X + Polynomial.C a : Polynomial (ZMod p)) 1 := by
    convert
      (Polynomial.homogenize_finsetProd (s := (Finset.univ : Finset (ZMod p)))
        (p := fun a : ZMod p => (Polynomial.X + Polynomial.C a : Polynomial (ZMod p)))
        (n := fun _ : ZMod p => 1) ?_) using 1
    · simp [hsum]
    · simp
  rw [hprod_hom] at h
  simpa [Polynomial.homogenize_sub, Polynomial.homogenize_X_pow, Polynomial.homogenize_X,
      Polynomial.homogenize_add, Polynomial.homogenize_C, hp0] using h

private lemma putnam2002B6ProdAdd (p : ℕ) [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (ZMod p)) :
    (∏ a : ZMod p, (A + C a * B)) = A ^ p - A * B ^ (p - 1) := by
  classical
  have h := congrArg (MvPolynomial.aeval ![A, B]) (putnam2002B6ProdLinearTwo p)
  simpa [MvPolynomial.aeval_prod] using h

private lemma putnam2002B6ProductRewrite {R : Type*} [CommRing R] {p : ℕ}
    (hp0 : p ≠ 0) (A B z : R) :
    (-z) * B * (A ^ p - A * B ^ (p - 1)) = z * (A * B ^ p - B * A ^ p) := by
  have hB : B * B ^ (p - 1) = B ^ p := mul_pow_sub_one hp0 B
  calc
    (-z) * B * (A ^ p - A * B ^ (p - 1))
        = -z * (B * A ^ p - A * (B * B ^ (p - 1))) := by ring
    _ = -z * (B * A ^ p - A * B ^ p) := by rw [hB]
    _ = z * (A * B ^ p - B * A ^ p) := by ring

private lemma putnam2002B6CValMinAbs (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (b.valMinAbs : MvPolynomial (Fin 3) (ZMod p)) = C b := by
  change (C ((b.valMinAbs : ZMod p)) : MvPolynomial (Fin 3) (ZMod p)) = C b
  simp [ZMod.coe_valMinAbs]

private lemma putnam2002B6DetProductZMod (p : ℕ) [Fact p.Prime] :
    Matrix.det
        (Matrix.of fun r c : Fin 3 => ((X c) ^ (p ^ (r : ℕ)) : MvPolynomial (Fin 3) (ZMod p))) =
      (-X 2) *
          (∏ b : ZMod p, ((X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) *
        (∏ a : ZMod p, ∏ b : ZMod p,
          ((X 0 + C a * X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) := by
  classical
  let R := MvPolynomial (Fin 3) (ZMod p)
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let A : R := x ^ p - x * z ^ (p - 1)
  let B : R := y ^ p - y * z ^ (p - 1)
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hY : (∏ b : ZMod p, ((X 1 + C b * X 2) : R)) = B := by
    simpa [R, y, z, B] using putnam2002B6ProdAdd p (X 1 : R) (X 2 : R)
  have hInner (a : ZMod p) :
      (∏ b : ZMod p, ((X 0 + C a * X 1 + C b * X 2) : R)) = A + C a * B := by
    have h := putnam2002B6ProdAdd p ((X 0 + C a * X 1 : R)) (X 2 : R)
    have haC : (C a : R) ^ p = C a := by
      rw [← map_pow]
      simp [ZMod.pow_card]
    rw [h]
    simp [R, x, y, z, A, B, sub_eq_add_neg, add_pow_char, mul_pow, haC]
    ring
  have hXY :
      (∏ a : ZMod p, ∏ b : ZMod p,
          ((X 0 + C a * X 1 + C b * X 2) : R)) = A ^ p - A * B ^ (p - 1) := by
    calc
      (∏ a : ZMod p, ∏ b : ZMod p,
          ((X 0 + C a * X 1 + C b * X 2) : R)) = ∏ a : ZMod p, (A + C a * B) := by
        exact Finset.prod_congr rfl fun a _ => hInner a
      _ = A ^ p - A * B ^ (p - 1) := putnam2002B6ProdAdd p A B
  have hAp : A ^ p = x ^ (p ^ 2) - x ^ p * z ^ (p * (p - 1)) := by
    have hxpow : (x ^ p) ^ p = x ^ (p ^ 2) := by
      simpa [pow_two] using (pow_mul x p p).symm
    have hzpow : (z ^ (p - 1)) ^ p = z ^ (p * (p - 1)) := by
      simpa [mul_comm] using (pow_mul z (p - 1) p).symm
    simp [A, sub_pow_char, mul_pow, hxpow, hzpow]
  have hBp : B ^ p = y ^ (p ^ 2) - y ^ p * z ^ (p * (p - 1)) := by
    have hypow : (y ^ p) ^ p = y ^ (p ^ 2) := by
      simpa [pow_two] using (pow_mul y p p).symm
    have hzpow : (z ^ (p - 1)) ^ p = z ^ (p * (p - 1)) := by
      simpa [mul_comm] using (pow_mul z (p - 1) p).symm
    simp [B, sub_pow_char, mul_pow, hypow, hzpow]
  have hz_p : z * z ^ (p - 1) = z ^ p := mul_pow_sub_one hp0 z
  have hz_p2 : z * z ^ (p * (p - 1)) * z ^ (p - 1) = z ^ (p ^ 2) := by
    calc
      z * z ^ (p * (p - 1)) * z ^ (p - 1)
          = z ^ (1 + p * (p - 1)) * z ^ (p - 1) := by
        nth_rw 1 [← pow_one z]
        rw [← pow_add]
      _ = z ^ (1 + p * (p - 1) + (p - 1)) := by
        rw [← pow_add]
      _ = z ^ (p ^ 2) := by
        congr 1
        have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
        nlinarith [Nat.sub_add_cancel hp_pos]
  have hz_p_mul (u : R) : u * z * z ^ (p - 1) = u * z ^ p := by
    calc
      u * z * z ^ (p - 1) = u * (z * z ^ (p - 1)) := by ring
      _ = u * z ^ p := by rw [hz_p]
  have hz_p2_mul (u : R) :
      u * z * z ^ (p * (p - 1)) * z ^ (p - 1) = u * z ^ (p ^ 2) := by
    calc
      u * z * z ^ (p * (p - 1)) * z ^ (p - 1) =
          u * (z * z ^ (p * (p - 1)) * z ^ (p - 1)) := by ring
      _ = u * z ^ (p ^ 2) := by rw [hz_p2]
  rw [hY, hXY]
  rw [putnam2002B6ProductRewrite hp0 A B z]
  rw [hAp, hBp]
  rw [Matrix.det_fin_three]
  simp [R, x, y, z, A, B]
  ring_nf
  rw [hz_p2_mul (X 0 * X 1 ^ p), hz_p_mul (X 0 * X 1 ^ (p ^ 2)),
    hz_p2_mul (X 0 ^ p * X 1), hz_p_mul (X 0 ^ (p ^ 2) * X 1)]

private lemma putnam2002B6FactorProductMap (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p))
        (∏ s ∈ Finset.univ.map (putnam2002B6FactorEmbedding p), s) =
      (-X 2) *
          (∏ b : ZMod p, ((X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) *
        (∏ a : ZMod p, ∏ b : ZMod p,
          ((X 0 + C a * X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) := by
  calc
    map (Int.castRingHom (ZMod p))
        (∏ s ∈ Finset.univ.map (putnam2002B6FactorEmbedding p), s) =
        ∏ s ∈ Finset.univ.map (putnam2002B6FactorEmbedding p),
          map (Int.castRingHom (ZMod p)) s := by
      simp
    _ = ∏ i : Putnam2002B6Index p,
          map (Int.castRingHom (ZMod p)) (putnam2002B6Factor p i) := by
      simp [putnam2002B6FactorEmbedding]
    _ =
        (-X 2) *
            (∏ b : ZMod p, ((X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) *
          (∏ a : ZMod p, ∏ b : ZMod p,
            ((X 0 + C a * X 1 + C b * X 2) : MvPolynomial (Fin 3) (ZMod p))) := by
      rw [Fintype.prod_sum_type]
      simp [putnam2002B6Factor, putnam2002B6CValMinAbs, Fintype.prod_sum_type,
        Fintype.prod_prod_type]
      ring

private lemma putnam2002B6CoeffCongrOfMapEq (p : ℕ) {f g : MvPolynomial (Fin 3) ℤ}
    (h : map (Int.castRingHom (ZMod p)) f = map (Int.castRingHom (ZMod p)) g) :
    ∀ n : Fin 3 →₀ ℕ, Int.ModEq p (f.coeff n) (g.coeff n) := by
  intro n
  have hc := congrArg (fun q : MvPolynomial (Fin 3) (ZMod p) => q.coeff n) h
  simp [MvPolynomial.coeff_map] at hc
  exact (ZMod.intCast_eq_intCast_iff (f.coeff n) (g.coeff n) p).mp hc

/--
Let $p$ be a prime number. Prove that the determinant of the matrix
\[
\begin{pmatrix}
x & y & z \\
x^p & y^p & z^p \\
x^{p^2} & y^{p^2} & z^{p^2}
\end{pmatrix}
\]
is congruent modulo $p$ to a product of polynomials of the form
$ax+by+cz$, where $a,b,c$ are integers. (We say two integer
polynomials are congruent modulo $p$ if corresponding coefficients
are congruent modulo $p$.)
-/
theorem putnam_2002_b6
(p : ℕ)
(hp : Nat.Prime p)
(M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℤ))
(hM : M = fun (r c : Fin 3) => ((X c)^(p^(r : ℕ)) : MvPolynomial (Fin 3) ℤ))
(cong : ℕ → MvPolynomial (Fin 3) ℤ × MvPolynomial (Fin 3) ℤ → Prop)
(hcong : cong = fun p : ℕ => fun (f, g) => ∀ n : Fin 3 →₀ ℕ, Int.ModEq p (f.coeff n) (g.coeff n))
: ∃ S : Finset (MvPolynomial (Fin 3) ℤ), cong p ((det M), (∏ s ∈ S, s)) ∧ ∀ s ∈ S, (∃ a b c : ℤ, s = (C a)*(X 0) + (C b)*(X 1) + (C c)*(X 2)) :=
by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let S : Finset (MvPolynomial (Fin 3) ℤ) :=
    Finset.univ.map (putnam2002B6FactorEmbedding p)
  refine ⟨S, ?_, ?_⟩
  · rw [hcong]
    apply putnam2002B6CoeffCongrOfMapEq p
    have hdet :
        map (Int.castRingHom (ZMod p)) (det M) =
          Matrix.det
            (Matrix.of fun r c : Fin 3 =>
              ((X c) ^ (p ^ (r : ℕ)) : MvPolynomial (Fin 3) (ZMod p))) := by
      rw [RingHom.map_det, hM]
      congr 1
      refine Matrix.ext fun r c => ?_
      show MvPolynomial.map (Int.castRingHom (ZMod p))
          ((X c : MvPolynomial (Fin 3) ℤ) ^ p ^ (r : ℕ)) = _
      simp
    exact hdet.trans ((putnam2002B6DetProductZMod p).trans (putnam2002B6FactorProductMap p).symm)
  · intro s hs
    rw [Finset.mem_map] at hs
    rcases hs with ⟨i, _hi, rfl⟩
    rcases i with _ | bsum
    · refine ⟨0, 0, -1, ?_⟩
      simp [putnam2002B6FactorEmbedding, putnam2002B6Factor]
    · rcases bsum with b | ab
      · refine ⟨0, 1, b.valMinAbs, ?_⟩
        simp [putnam2002B6FactorEmbedding, putnam2002B6Factor]
      · rcases ab with ⟨a, b⟩
        refine ⟨1, a.valMinAbs, b.valMinAbs, ?_⟩
        simp [putnam2002B6FactorEmbedding, putnam2002B6Factor]
