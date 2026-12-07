import Mathlib

private lemma padicValRat_eq_of_abs_eq_nat (p n : ℕ) (x : ℚ) (h : |x| = (n : ℚ)) :
    padicValRat p x = padicValRat p (n : ℚ) := by
  have hnnonneg : (0 : ℚ) ≤ n := by exact_mod_cast Nat.zero_le n
  rcases (abs_eq hnnonneg).mp h with hx | hx
  · rw [hx]
  · rw [hx, padicValRat.neg]

private lemma padicValRat_prime_delta (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst q
    simp [padicValRat.self hp.one_lt]
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact q.Prime := ⟨hq⟩
    simp [hpq, padicValRat.of_nat, padicValNat_primes hpq]

/--
Let $A$ be an $m \times n$ matrix with rational entries. Suppose that there are at least $m+n$ distinct prime numbers among the absolute values of the entries of $A$. Show that the rank of $A$ is at least 2.
-/
theorem putnam_2014_b3
(m n : ℕ)
(A : Matrix (Fin m) (Fin n) ℚ)
(mnpos : 0 < m ∧ 0 < n)
(Aprime : {p : ℕ | p.Prime ∧ ∃ (i : Fin m) (j : Fin n), |A i j| = p}.encard ≥ m + n)
: A.rank ≥ 2 :=
by
  classical
  by_contra hlt
  have hrank : A.rank ≤ 1 := by omega
  obtain ⟨T, hTsub, hTcard⟩ :=
    Set.exists_subset_encard_eq
      (s := {p : ℕ | p.Prime ∧ ∃ (i : Fin m) (j : Fin n), |A i j| = p})
      (k := (m + n : ℕ∞)) Aprime
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  haveI : Fintype T := hTfin.fintype
  have hTcard_nat : Fintype.card T = m + n := by
    have hcard : (Fintype.card T : ℕ∞) = T.encard := Set.coe_fintypeCard T
    exact ENat.coe_inj.mp (hcard.trans hTcard)
  have hTprime (q : T) : q.1.Prime := (hTsub q.2).1
  have hTex (q : T) : ∃ ij : Fin m × Fin n, |A ij.1 ij.2| = (q.1 : ℚ) := by
    rcases (hTsub q.2).2 with ⟨i, j, hij⟩
    exact ⟨(i, j), hij⟩
  let rep : T → Fin m × Fin n := fun q => Classical.choose (hTex q)
  have hrep (q : T) : |A (rep q).1 (rep q).2| = (q.1 : ℚ) :=
    Classical.choose_spec (hTex q)
  have hmnp : 0 < m + n := by omega
  have hTpos : 0 < Fintype.card T := by simpa [hTcard_nat] using hmnp
  obtain ⟨q0⟩ := Fintype.card_pos_iff.mp hTpos
  let i0 : Fin m := (rep q0).1
  let j0 : Fin n := (rep q0).2
  have hpiv : A i0 j0 ≠ 0 := by
    have hq0ne : (q0.1 : ℚ) ≠ 0 := by exact_mod_cast (hTprime q0).ne_zero
    have habsne : |A i0 j0| ≠ 0 := by
      rw [show |A i0 j0| = (q0.1 : ℚ) by simpa [i0, j0] using hrep q0]
      exact hq0ne
    intro hz
    exact habsne (by simp [hz])
  have hcolmul : ∀ j : Fin n, ∃ c : ℚ, A.col j = c • A.col j0 := by
    let W := Submodule.span ℚ (Set.range A.col)
    have hWdim : Module.finrank ℚ W ≤ 1 := by
      simpa [W, Matrix.rank_eq_finrank_span_cols] using hrank
    obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℚ) (V := W)).mp hWdim
    let w0 : W := ⟨A.col j0, Submodule.subset_span ⟨j0, rfl⟩⟩
    have hw0ne : w0 ≠ 0 := by
      intro hzero
      have hfun : A.col j0 = 0 := congrArg Subtype.val hzero
      exact hpiv (by simpa [Matrix.col] using congrFun hfun i0)
    obtain ⟨c0, hc0⟩ := hv w0
    have hc0ne : c0 ≠ 0 := by
      intro hc0z
      apply hw0ne
      rw [← hc0]
      simp [hc0z]
    intro j
    let wj : W := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    obtain ⟨cj, hcj⟩ := hv wj
    refine ⟨cj / c0, ?_⟩
    have hsub : wj = (cj / c0) • w0 := by
      rw [← hcj, ← hc0]
      ext i
      simp [div_eq_mul_inv, mul_assoc, hc0ne]
    exact congrArg Subtype.val hsub
  have hfactor : ∀ i j, A i j = A i j0 * (A i0 j / A i0 j0) := by
    intro i j
    obtain ⟨c, hc⟩ := hcolmul j
    have hi : A i j = c * A i j0 := by
      have := congrFun hc i
      simpa [Matrix.col] using this
    have hi0 : A i0 j = c * A i0 j0 := by
      have := congrFun hc i0
      simpa [Matrix.col] using this
    have hc_eq : c = A i0 j / A i0 j0 := by
      rw [hi0]
      field_simp [hpiv]
    rw [hi, hc_eq]
    ring
  have hvalsum (q p : T) :
      padicValRat p.1 (A (rep q).1 j0) +
          padicValRat p.1 (A i0 (rep q).2 / A i0 j0) =
        if q = p then 1 else 0 := by
    haveI : Fact p.1.Prime := ⟨hTprime p⟩
    have hxabs : |A (rep q).1 (rep q).2| = (q.1 : ℚ) := hrep q
    have hxne : A (rep q).1 (rep q).2 ≠ 0 := by
      have hqne : (q.1 : ℚ) ≠ 0 := by exact_mod_cast (hTprime q).ne_zero
      have habsne : |A (rep q).1 (rep q).2| ≠ 0 := by
        rw [hxabs]
        exact hqne
      intro hz
      exact habsne (by simp [hz])
    have hxfac :
        A (rep q).1 (rep q).2 =
          A (rep q).1 j0 * (A i0 (rep q).2 / A i0 j0) :=
      hfactor (rep q).1 (rep q).2
    have hleft_ne : A (rep q).1 j0 ≠ 0 := by
      intro hz
      exact hxne (by rw [hxfac, hz]; simp)
    have hright_ne : A i0 (rep q).2 / A i0 j0 ≠ 0 := by
      intro hz
      exact hxne (by rw [hxfac, hz]; simp)
    have hvalx :
        padicValRat p.1 (A (rep q).1 (rep q).2) =
          padicValRat p.1 (q.1 : ℚ) :=
      padicValRat_eq_of_abs_eq_nat p.1 q.1 (A (rep q).1 (rep q).2) hxabs
    rw [hxfac, padicValRat.mul hleft_ne hright_ne] at hvalx
    have hdelta :
        padicValRat p.1 (q.1 : ℚ) = if p.1 = q.1 then 1 else 0 :=
      padicValRat_prime_delta p.1 q.1 (hTprime p) (hTprime q)
    rw [hdelta] at hvalx
    by_cases hqp : q = p
    · subst p
      simpa using hvalx
    · have hpqval : p.1 ≠ q.1 := by
        intro hpq
        exact hqp (Subtype.ext hpq.symm)
      simpa [hqp, hpqval] using hvalx
  let V := Fin m ⊕ Fin n
  let B : Matrix T V ℚ := fun q v =>
    match v with
    | Sum.inl i => if i = (rep q).1 then 1 else 0
    | Sum.inr j => if j = (rep q).2 then 1 else 0
  let C : Matrix V T ℚ := fun v p =>
    match v with
    | Sum.inl i => padicValRat p.1 (A i j0)
    | Sum.inr j => padicValRat p.1 (A i0 j / A i0 j0)
  have hBC : B * C = 1 := by
    ext q p
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [B, C, V, Fintype.sum_sum_type]
    exact_mod_cast hvalsum q p
  let z : V → ℚ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  have hzker : B.mulVecLin z = 0 := by
    ext q
    rw [Matrix.mulVecLin_apply]
    simp [B, z, V, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hz_ne : z ≠ 0 := by
    intro hz
    have hz0 := congrFun hz (Sum.inl ⟨0, mnpos.1⟩)
    norm_num [z] at hz0
  let f := B.mulVecLin
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨C.mulVec y, ?_⟩
    dsimp [f]
    rw [Matrix.mulVec_mulVec]
    rw [hBC]
    simp
  have hzmem : z ∈ f.ker := by
    rw [LinearMap.mem_ker]
    exact hzker
  haveI : Nontrivial f.ker := by
    refine ⟨⟨z, hzmem⟩, 0, ?_⟩
    intro h
    exact hz_ne (congrArg Subtype.val h)
  have hkerpos : 0 < Module.finrank ℚ f.ker :=
    Module.finrank_pos (R := ℚ) (M := f.ker)
  have hrange : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hdim
  have hdim_eq :
      Module.finrank ℚ (T → ℚ) + Module.finrank ℚ f.ker =
        Module.finrank ℚ (V → ℚ) := by
    simpa [V] using hdim
  have hlt_dim : Module.finrank ℚ (T → ℚ) < Module.finrank ℚ (V → ℚ) := by
    rw [← hdim_eq]
    exact Nat.lt_add_of_pos_right hkerpos
  simp [V, hTcard_nat, Fintype.card_sum] at hlt_dim
