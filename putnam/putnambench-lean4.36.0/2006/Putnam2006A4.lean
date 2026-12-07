import Mathlib

private def putnam_2006_a4_precompPerm {α : Type*}
    (σ : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun p := σ.trans p
  invFun p := σ.symm.trans p
  left_inv p := by
    ext x
    simp [Equiv.trans_apply]
  right_inv p := by
    ext x
    simp [Equiv.trans_apply]

private lemma putnam_2006_a4_sum_pair_gt {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (∑ p : Equiv.Perm (Fin n), (if (p a : ℕ) > (p b : ℕ) then (1 : ℝ) else 0)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2 := by
  let Sgt : ℝ :=
    ∑ p : Equiv.Perm (Fin n), (if (p a : ℕ) > (p b : ℕ) then (1 : ℝ) else 0)
  let Slt : ℝ :=
    ∑ p : Equiv.Perm (Fin n), (if (p a : ℕ) < (p b : ℕ) then (1 : ℝ) else 0)
  have hsym : Sgt = Slt := by
    dsimp [Sgt, Slt]
    refine Fintype.sum_equiv (putnam_2006_a4_precompPerm (Equiv.swap a b)) _ _ ?_
    intro p
    simp [putnam_2006_a4_precompPerm, Equiv.trans_apply]
  have htotal : Sgt + Slt = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    dsimp [Sgt, Slt]
    rw [← Finset.sum_add_distrib]
    trans ∑ _p : Equiv.Perm (Fin n), (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro p _
      have hne : (p a : ℕ) ≠ (p b : ℕ) := by
        intro h
        exact hab (p.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hgt, not_lt_of_gt hgt]
    · simp
  have : Sgt = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2 := by
    nlinarith
  simpa [Sgt] using this

private lemma putnam_2006_a4_max_indicator_sum
    (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((if x > y ∧ x > z then (1 : ℝ) else 0) +
      (if y > x ∧ y > z then (1 : ℝ) else 0) +
      (if z > x ∧ z > y then (1 : ℝ) else 0)) = 1 := by
  have hmax : (x > y ∧ x > z) ∨ (y > x ∧ y > z) ∨ (z > x ∧ z > y) := by
    omega
  rcases hmax with hx | hy | hz
  · have hny : ¬ (y > x ∧ y > z) := by omega
    have hnz : ¬ (z > x ∧ z > y) := by omega
    simp [hx, hny, hnz]
  · have hnx : ¬ (x > y ∧ x > z) := by omega
    have hnz : ¬ (z > x ∧ z > y) := by omega
    simp [hy, hnx, hnz]
  · have hnx : ¬ (x > y ∧ x > z) := by omega
    have hny : ¬ (y > x ∧ y > z) := by omega
    simp [hz, hnx, hny]

private lemma putnam_2006_a4_sum_triple_middle_max {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ p : Equiv.Perm (Fin n),
        (if (p b : ℕ) > (p a : ℕ) ∧ (p b : ℕ) > (p c : ℕ) then
          (1 : ℝ)
        else
          0)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3 := by
  let Sa : ℝ :=
    ∑ p : Equiv.Perm (Fin n),
      (if (p a : ℕ) > (p b : ℕ) ∧ (p a : ℕ) > (p c : ℕ) then (1 : ℝ) else 0)
  let Sb : ℝ :=
    ∑ p : Equiv.Perm (Fin n),
      (if (p b : ℕ) > (p a : ℕ) ∧ (p b : ℕ) > (p c : ℕ) then (1 : ℝ) else 0)
  let Sc : ℝ :=
    ∑ p : Equiv.Perm (Fin n),
      (if (p c : ℕ) > (p a : ℕ) ∧ (p c : ℕ) > (p b : ℕ) then (1 : ℝ) else 0)
  have hba : Sb = Sa := by
    dsimp [Sb, Sa]
    refine Fintype.sum_equiv (putnam_2006_a4_precompPerm (Equiv.swap a b)) _ _ ?_
    intro p
    have hswap_c : (Equiv.swap a b) c = c :=
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
    simp [putnam_2006_a4_precompPerm, Equiv.trans_apply, hswap_c]
  have hbc' : Sb = Sc := by
    dsimp [Sb, Sc]
    refine Fintype.sum_equiv (putnam_2006_a4_precompPerm (Equiv.swap b c)) _ _ ?_
    intro p
    have hswap_a : (Equiv.swap b c) a = a :=
      Equiv.swap_apply_of_ne_of_ne hab hac
    simp [putnam_2006_a4_precompPerm, Equiv.trans_apply, hswap_a]
  have htotal : Sa + Sb + Sc = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    dsimp [Sa, Sb, Sc]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    trans ∑ _p : Equiv.Perm (Fin n), (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro p _
      have hxy : (p a : ℕ) ≠ (p b : ℕ) := by
        intro h
        exact hab (p.injective (Fin.ext h))
      have hxz : (p a : ℕ) ≠ (p c : ℕ) := by
        intro h
        exact hac (p.injective (Fin.ext h))
      have hyz : (p b : ℕ) ≠ (p c : ℕ) := by
        intro h
        exact hbc (p.injective (Fin.ext h))
      simpa using putnam_2006_a4_max_indicator_sum
        (p a : ℕ) (p b : ℕ) (p c : ℕ) hxy hxz hyz
    · simp
  have : Sb = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3 := by
    nlinarith
  simpa [Sb] using this

private abbrev putnam_2006_a4_localPred
    (n : ℕ) (pnat : Equiv.Perm (Fin n) → (ℕ → ℕ))
    (p : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  (k.1 = 0 ∨ (pnat p) (k - 1) < (pnat p) k) ∧
    (k = n - 1 ∨ (pnat p) k > (pnat p) (k + 1))

private lemma putnam_2006_a4_pcount_eq_filter_card
    (n : ℕ) (pnat : Equiv.Perm (Fin n) → (ℕ → ℕ))
    (pcount : Equiv.Perm (Fin n) → ℕ)
    (hpcount : ∀ p : Equiv.Perm (Fin n),
      pcount p = {k : Fin n | putnam_2006_a4_localPred n pnat p k}.encard)
    (p : Equiv.Perm (Fin n)) :
    pcount p =
      (Finset.univ.filter (fun k : Fin n => putnam_2006_a4_localPred n pnat p k)).card := by
  classical
  let s : Set (Fin n) := {k : Fin n | putnam_2006_a4_localPred n pnat p k}
  have h := hpcount p
  change (pcount p : ℕ∞) = s.encard at h
  have hsenc : s.encard = (((Set.toFinite s).toFinset.card : ℕ) : ℕ∞) :=
    Set.Finite.encard_eq_coe_toFinset_card (Set.toFinite s)
  rw [hsenc] at h
  have hnat : pcount p = (Set.toFinite s).toFinset.card := by
    exact_mod_cast h
  rw [hnat]
  congr 1
  ext k
  simp [s]

private lemma putnam_2006_a4_local_sum_at
    (n : ℕ) (pnat : Equiv.Perm (Fin n) → (ℕ → ℕ))
    (ngt1 : n > 1)
    (hpnat : ∀ p : Equiv.Perm (Fin n), ∀ k : Fin n, (pnat p) k = p k)
    (k : Fin n) :
    (∑ p : Equiv.Perm (Fin n),
        if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0) =
      if k.1 = 0 ∨ k.1 = n - 1 then
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2
      else
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3 := by
  by_cases h0 : k.1 = 0
  · let r : Fin n := ⟨1, by omega⟩
    have hzero_notlast : 0 ≠ n - 1 := by omega
    have hkr : k ≠ r := by
      intro h
      have hv : k.1 = (r : Fin n).1 := congrArg Fin.val h
      simp [r, h0] at hv
    calc
      (∑ p : Equiv.Perm (Fin n),
          if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0)
          = ∑ p : Equiv.Perm (Fin n),
              if (p k : ℕ) > (p r : ℕ) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro p _
            have hp0 : (pnat p) 0 = (p k : ℕ) := by
              simpa [h0] using hpnat p k
            have hpr : (pnat p) 1 = (p r : ℕ) := by
              simpa [r] using hpnat p r
            have hiff :
                putnam_2006_a4_localPred n pnat p k ↔ (p k : ℕ) > (p r : ℕ) := by
              dsimp [putnam_2006_a4_localPred]
              simp [h0, hzero_notlast, hp0, hpr]
            simp [hiff]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2 :=
        putnam_2006_a4_sum_pair_gt k r hkr
      _ = (if k.1 = 0 ∨ k.1 = n - 1 then
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2
          else
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3) := by
          simp [h0]
  · by_cases hlast : k.1 = n - 1
    · let l : Fin n := ⟨n - 2, by omega⟩
      have hlast_not_zero : n - 1 ≠ 0 := by omega
      have hkl : k ≠ l := by
        intro h
        have hv : k.1 = (l : Fin n).1 := congrArg Fin.val h
        simp [l, hlast] at hv
        omega
      calc
        (∑ p : Equiv.Perm (Fin n),
            if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0)
            = ∑ p : Equiv.Perm (Fin n),
                if (p k : ℕ) > (p l : ℕ) then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              have hpk_last : (pnat p) (n - 1) = (p k : ℕ) := by
                simpa [hlast] using hpnat p k
              have hnprev : n - 1 - 1 = n - 2 := by omega
              have hpl_prev : (pnat p) (n - 1 - 1) = (p l : ℕ) := by
                rw [hnprev]
                simpa [l] using hpnat p l
              have hiff :
                  putnam_2006_a4_localPred n pnat p k ↔ (p k : ℕ) > (p l : ℕ) := by
                dsimp [putnam_2006_a4_localPred]
                simp [hlast, hlast_not_zero, hpk_last, hpl_prev]
              simp [hiff]
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2 :=
          putnam_2006_a4_sum_pair_gt k l hkl
        _ = (if k.1 = 0 ∨ k.1 = n - 1 then
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2
            else
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3) := by
            simp [hlast]
    · let l : Fin n := ⟨k.1 - 1, by omega⟩
      let r : Fin n := ⟨k.1 + 1, by omega⟩
      have hlk : l ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        have hvneq : (l : Fin n).1 ≠ k.1 := by
          dsimp [l]
          omega
        exact hvneq hv
      have hlr : l ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        have hvneq : (l : Fin n).1 ≠ (r : Fin n).1 := by
          dsimp [l, r]
          omega
        exact hvneq hv
      have hkr : k ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        have hvneq : k.1 ≠ (r : Fin n).1 := by
          dsimp [r]
          omega
        exact hvneq hv
      calc
        (∑ p : Equiv.Perm (Fin n),
            if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0)
            = ∑ p : Equiv.Perm (Fin n),
                if (p k : ℕ) > (p l : ℕ) ∧ (p k : ℕ) > (p r : ℕ) then
                  (1 : ℝ)
                else
                  0 := by
              apply Finset.sum_congr rfl
              intro p _
              have hpk : (pnat p) k.1 = (p k : ℕ) := by
                simpa using hpnat p k
              have hpl : (pnat p) (k.1 - 1) = (p l : ℕ) := by
                simpa [l] using hpnat p l
              have hpr : (pnat p) (k.1 + 1) = (p r : ℕ) := by
                simpa [r] using hpnat p r
              have hiff :
                  putnam_2006_a4_localPred n pnat p k ↔
                    (p k : ℕ) > (p l : ℕ) ∧ (p k : ℕ) > (p r : ℕ) := by
                dsimp [putnam_2006_a4_localPred]
                simp [h0, hlast, hpk, hpl, hpr]
              simp [hiff]
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3 :=
          putnam_2006_a4_sum_triple_middle_max l k r hlk hlr hkr
        _ = (if k.1 = 0 ∨ k.1 = n - 1 then
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 2
            else
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / 3) := by
            simp [h0, hlast]

private lemma putnam_2006_a4_endpoint_filter_card (n : ℕ) (hn : 1 < n) :
    ((Finset.range n).filter (fun i : ℕ => i = 0 ∨ i = n - 1)).card = 2 := by
  have hlast_ne_zero : n - 1 ≠ 0 := by omega
  have hfilter :
      (Finset.range n).filter (fun i : ℕ => i = 0 ∨ i = n - 1) =
        ({0, n - 1} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
    · intro h
      rcases h with rfl | rfl
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr rfl⟩
  rw [hfilter]
  rw [Finset.card_insert_of_notMem]
  · simp
  · simp [hlast_ne_zero.symm]

private lemma putnam_2006_a4_endpoint_weight_sum (n : ℕ) (hn : 1 < n) (C : ℝ) :
    (∑ k : Fin n, if (k.1 = 0 ∨ k.1 = n - 1) then C / 2 else C / 3) =
      C * ((n : ℝ) + 1) / 3 := by
  rw [← Finset.sum_range
    (f := fun i : ℕ => if (i = 0 ∨ i = n - 1) then C / 2 else C / 3)]
  let ep : ℕ → Prop := fun i => i = 0 ∨ i = n - 1
  have hcard_ep : ((Finset.range n).filter ep).card = 2 := by
    dsimp [ep]
    exact putnam_2006_a4_endpoint_filter_card n hn
  have hcard_nep : ((Finset.range n).filter (fun i => ¬ ep i)).card = n - 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := ep)
    rw [hcard_ep, Finset.card_range] at h
    omega
  have hcast_sub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    have h : (n - 2 : ℕ) + 2 = n := by omega
    have hreal : (((n - 2 : ℕ) + 2 : ℕ) : ℝ) = (n : ℝ) := by rw [h]
    norm_num at hreal ⊢
    linarith
  change (∑ i ∈ Finset.range n, if ep i then C / 2 else C / 3) =
    C * (↑n + 1) / 3
  rw [Finset.sum_ite]
  simp [Finset.sum_const, hcard_ep, hcard_nep, hcast_sub]
  ring

-- Note: uses (ℕ → ℕ) instead of (Equiv.Perm (Fin n))
noncomputable abbrev putnam_2006_a4_solution : ℕ → ℝ := fun n : ℕ => (n + 1) / 3
-- (fun n : ℕ => (n + 1) / 3)
/--
Let $S=\{1,2,\dots,n\}$ for some integer $n>1$. Say a permutation $\pi$ of $S$ has a \emph{local maximum} at $k \in S$ if
\begin{enumerate}
\item[(i)] $\pi(k)>\pi(k+1)$ for $k=1$;
\item[(ii)] $\pi(k-1)<\pi(k)$ and $\pi(k)>\pi(k+1)$ for $1< k< n$;
\item[(iii)] $\pi(k-1)<\pi(k)$ for $k=n$.
\end{enumerate}
(For example, if $n=5$ and $\pi$ takes values at $1,2,3,4,5$ of $2,1,4,5,3$, then $\pi$ has a local maximum of 2 at $k=1$, and a local maximum of 5 at $k=4$.) What is the average number of local maxima of a permutation of $S$, averaging over all permutations of $S$?
-/
theorem putnam_2006_a4
(n : ℕ)
(pnat : Equiv.Perm (Fin n) → (ℕ → ℕ))
(pcount : Equiv.Perm (Fin n) → ℕ)
(ngt1 : n > 1)
(hpnat : ∀ p : Equiv.Perm (Fin n), ∀ k : Fin n, (pnat p) k = p k)
(hpcount : ∀ p : Equiv.Perm (Fin n), pcount p = {k : Fin n | (k.1 = 0 ∨ (pnat p) (k - 1) < (pnat p) k) ∧ (k = n - 1 ∨ (pnat p) k > (pnat p) (k + 1))}.encard)
: (∑ p : Equiv.Perm (Fin n), pcount p) / {p : Equiv.Perm (Fin n) | true}.ncard = putnam_2006_a4_solution n :=
by
  classical
  rw [putnam_2006_a4_solution]
  let C : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hpcount' : ∀ p : Equiv.Perm (Fin n),
      pcount p = {k : Fin n | putnam_2006_a4_localPred n pnat p k}.encard := by
    intro p
    simpa [putnam_2006_a4_localPred] using hpcount p
  have hcount_sum :
      (∑ p : Equiv.Perm (Fin n), (pcount p : ℝ)) =
        ∑ p : Equiv.Perm (Fin n), ∑ k : Fin n,
          if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    have hnat := putnam_2006_a4_pcount_eq_filter_card n pnat pcount hpcount' p
    calc
      (pcount p : ℝ) =
          ((Finset.univ.filter
            (fun k : Fin n => putnam_2006_a4_localPred n pnat p k)).card : ℝ) := by
        exact_mod_cast hnat
      _ = ∑ k : Fin n,
          if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0 := by
        rw [← Finset.sum_boole]
  have hnum :
      (∑ p : Equiv.Perm (Fin n), (pcount p : ℝ)) = C * ((n : ℝ) + 1) / 3 := by
    calc
      (∑ p : Equiv.Perm (Fin n), (pcount p : ℝ))
          = ∑ k : Fin n, ∑ p : Equiv.Perm (Fin n),
              if putnam_2006_a4_localPred n pnat p k then (1 : ℝ) else 0 := by
            rw [hcount_sum]
            rw [Finset.sum_comm]
      _ = ∑ k : Fin n,
            if k.1 = 0 ∨ k.1 = n - 1 then C / 2 else C / 3 := by
        apply Finset.sum_congr rfl
        intro k _
        simpa [C] using putnam_2006_a4_local_sum_at n pnat ngt1 hpnat k
      _ = C * ((n : ℝ) + 1) / 3 :=
        putnam_2006_a4_endpoint_weight_sum n ngt1 C
  have hnum_cast : ((∑ p : Equiv.Perm (Fin n), pcount p : ℕ) : ℝ) =
      C * ((n : ℝ) + 1) / 3 := by
    calc
      ((∑ p : Equiv.Perm (Fin n), pcount p : ℕ) : ℝ)
          = ∑ p : Equiv.Perm (Fin n), (pcount p : ℝ) := by
            norm_num
      _ = C * ((n : ℝ) + 1) / 3 := hnum
  have hden : (({p : Equiv.Perm (Fin n) | true}.ncard : ℕ) : ℝ) = C := by
    simp [C]
  have hC_ne : C ≠ 0 := by
    dsimp [C]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  rw [hnum_cast, hden]
  field_simp [hC_ne]
