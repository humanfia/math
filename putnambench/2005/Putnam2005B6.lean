import Mathlib

open Nat Set
open scoped BigOperators

private def fixedFinset {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i = i

private def fixingPerms (n : ℕ) (s : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => ∀ i ∈ s, p i = i

private lemma mem_fixingPerms {n : ℕ} {s : Finset (Fin n)} {p : Equiv.Perm (Fin n)} :
    p ∈ fixingPerms n s ↔ ∀ i ∈ s, p i = i := by
  simp [fixingPerms]

private lemma subset_fixedFinset_iff_mem_fixingPerms {n : ℕ} {s : Finset (Fin n)}
    {p : Equiv.Perm (Fin n)} :
    s ⊆ fixedFinset p ↔ p ∈ fixingPerms n s := by
  rw [mem_fixingPerms]
  simp [fixedFinset, Finset.subset_iff]

private lemma swap_mul_mem_fixingPerms {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hxs : x ∉ s) (hys : y ∉ s) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ fixingPerms n s) :
    (Equiv.swap x y * p : Equiv.Perm (Fin n)) ∈ fixingPerms n s := by
  rw [mem_fixingPerms] at hp ⊢
  intro i hi
  have hix : i ≠ x := fun h => hxs (h ▸ hi)
  have hiy : i ≠ y := fun h => hys (h ▸ hi)
  simp [Equiv.Perm.mul_apply, hp i hi, Equiv.swap_apply_of_ne_of_ne hix hiy]

private lemma swap_mul_swap_mul_perm {n : ℕ} (x y : Fin n) (p : Equiv.Perm (Fin n)) :
    (Equiv.swap x y * (Equiv.swap x y * p) : Equiv.Perm (Fin n)) = p := by
  ext z
  by_cases hz1 : p z = x <;> by_cases hz2 : p z = y <;> simp [hz1, hz2]

private lemma signAux_swap_mul_cast {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (p : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.signAux (Equiv.swap x y * p) : ℤ) : ℝ) =
      -((Equiv.Perm.signAux p : ℤ) : ℝ) := by
  rw [Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hxy]
  simp

private lemma sum_signAux_fixing_zero {n : ℕ} (s : Finset (Fin n))
    (hs : s.card + 2 ≤ n) :
    (∑ p ∈ fixingPerms n s, ((Equiv.Perm.signAux p : ℤ) : ℝ)) = 0 := by
  classical
  let c : Finset (Fin n) := Finset.univ \ s
  have hcard : c.card = n - s.card := by
    simp [c, Finset.card_sdiff]
  have hc_card : 1 < c.card := by omega
  obtain ⟨x, hxmem, y, hymem, hxy⟩ := Finset.one_lt_card.mp hc_card
  have hxs : x ∉ s := (Finset.mem_sdiff.mp hxmem).2
  have hys : y ∉ s := (Finset.mem_sdiff.mp hymem).2
  have hsum :
      (∑ p ∈ fixingPerms n s, ((Equiv.Perm.signAux p : ℤ) : ℝ)) =
        ∑ p ∈ fixingPerms n s, -((Equiv.Perm.signAux p : ℤ) : ℝ) := by
    refine Finset.sum_bij'
      (fun p hp => (Equiv.swap x y * p : Equiv.Perm (Fin n)))
      (fun p hp => (Equiv.swap x y * p : Equiv.Perm (Fin n))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact swap_mul_mem_fixingPerms hxs hys hp
    · intro p hp
      exact swap_mul_mem_fixingPerms hxs hys hp
    · intro p hp
      exact swap_mul_swap_mul_perm x y p
    · intro p hp
      exact swap_mul_swap_mul_perm x y p
    · intro p hp
      rw [signAux_swap_mul_cast hxy]
      ring
  rw [Finset.sum_neg_distrib] at hsum
  linarith

private lemma perm_eq_one_of_fixing_large {n : ℕ} {s : Finset (Fin n)}
    (hs : n ≤ s.card + 1) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ fixingPerms n s) : p = 1 := by
  classical
  rw [mem_fixingPerms] at hp
  ext x
  by_cases hxs : x ∈ s
  · simp [hp x hxs]
  · have hcompl_le : (Finset.univ \ s : Finset (Fin n)).card ≤ 1 := by
      have hcard : (Finset.univ \ s : Finset (Fin n)).card = n - s.card := by
        simp [Finset.card_sdiff]
      rw [hcard]
      omega
    have hpxs : p x ∉ s := by
      intro hpx
      have hfixpx : p (p x) = p x := hp (p x) hpx
      have hx_eq : p x = x := p.injective hfixpx
      exact hxs (hx_eq ▸ hpx)
    have hxmem : x ∈ (Finset.univ \ s : Finset (Fin n)) := by simp [hxs]
    have hpxmem : p x ∈ (Finset.univ \ s : Finset (Fin n)) := by simp [hpxs]
    exact congr_arg Fin.val (Finset.card_le_one.mp hcompl_le x hxmem (p x) hpxmem).symm

private lemma fixingPerms_eq_singleton_one_of_large {n : ℕ} {s : Finset (Fin n)}
    (hs : n ≤ s.card + 1) : fixingPerms n s = {1} := by
  classical
  ext p
  constructor
  · intro hp
    exact Finset.mem_singleton.mpr (perm_eq_one_of_fixing_large hs hp)
  · intro hp
    rw [Finset.mem_singleton] at hp
    subst p
    rw [mem_fixingPerms]
    intro i hi
    rfl

private lemma sum_signAux_fixing_one {n : ℕ} (s : Finset (Fin n))
    (hs : n ≤ s.card + 1) :
    (∑ p ∈ fixingPerms n s, ((Equiv.Perm.signAux p : ℤ) : ℝ)) = 1 := by
  classical
  rw [fixingPerms_eq_singleton_one_of_large hs]
  simp

private lemma choose_div_succ_real (c m : ℕ) :
    ((c.choose m : ℝ) / (m + 1 : ℝ)) =
      (((c + 1).choose (m + 1) : ℝ) / (c + 1 : ℝ)) := by
  have hnat := Nat.add_one_mul_choose_eq c m
  have h : ((c + 1 : ℕ) * c.choose m : ℝ) =
      (((c + 1).choose (m + 1) * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (c : ℝ) + 1 ≠ 0 by positivity]
  linarith

private lemma alt_shifted_choose_real (c : ℕ) :
    (∑ m ∈ Finset.range (c + 1),
      (-1 : ℝ) ^ m * (((c + 1).choose (m + 1) : ℕ) : ℝ)) = 1 := by
  have hint := Int.alternating_sum_range_choose_of_ne (n := c + 1) (by omega)
  have hreal :
      (∑ m ∈ Finset.range ((c + 1) + 1),
        (-1 : ℝ) ^ m * (((c + 1).choose m : ℕ) : ℝ)) = 0 := by
    exact_mod_cast hint
  rw [Finset.sum_range_succ'] at hreal
  norm_num at hreal
  have hneg :
      (∑ m ∈ Finset.range (c + 1),
        (-1 : ℝ) ^ (m + 1) * (((c + 1).choose (m + 1) : ℕ) : ℝ)) =
      -∑ m ∈ Finset.range (c + 1),
        (-1 : ℝ) ^ m * (((c + 1).choose (m + 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [pow_succ]
    ring
  linarith

private lemma alt_choose_div_real (c : ℕ) :
    (∑ m ∈ Finset.range (c + 1),
      ((c.choose m : ℝ) * ((-1 : ℝ) ^ m / (m + 1 : ℝ)))) =
      1 / (c + 1 : ℝ) := by
  calc
    (∑ m ∈ Finset.range (c + 1),
      ((c.choose m : ℝ) * ((-1 : ℝ) ^ m / (m + 1 : ℝ))))
        = ∑ m ∈ Finset.range (c + 1),
            ((-1 : ℝ) ^ m * (((c + 1).choose (m + 1) : ℕ) : ℝ) / (c + 1 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            calc
              ((c.choose m : ℝ) * ((-1 : ℝ) ^ m / (m + 1 : ℝ)))
                  = (-1 : ℝ) ^ m * ((c.choose m : ℝ) / (m + 1 : ℝ)) := by ring
              _ = (-1 : ℝ) ^ m * ((((c + 1).choose (m + 1) : ℕ) : ℝ) / (c + 1 : ℝ)) := by
                    rw [choose_div_succ_real]
              _ = (-1 : ℝ) ^ m * (((c + 1).choose (m + 1) : ℕ) : ℝ) / (c + 1 : ℝ) := by ring
    _ = (∑ m ∈ Finset.range (c + 1),
            (-1 : ℝ) ^ m * (((c + 1).choose (m + 1) : ℕ) : ℝ)) / (c + 1 : ℝ) := by
            rw [← Finset.sum_div]
    _ = 1 / (c + 1 : ℝ) := by
            rw [alt_shifted_choose_real]

private lemma sum_powerset_card_inv {α : Type*} (x : Finset α) :
    (∑ s ∈ x.powerset, (-1 : ℝ) ^ s.card / (s.card + 1 : ℝ)) =
      1 / (x.card + 1 : ℝ) := by
  rw [Finset.sum_powerset_apply_card (f := fun m => (-1 : ℝ) ^ m / (m + 1 : ℝ))]
  simp only [nsmul_eq_mul]
  exact alt_choose_div_real x.card

private lemma final_card_sum (n : ℕ) (npos : n ≥ 1) :
    (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (if n ≤ k + 1 then (-1 : ℝ) ^ k / (k + 1 : ℝ) else 0))) =
      (-1 : ℝ) ^ (n + 1) * (n / (n + 1 : ℝ)) := by
  have hnsub : n - 1 + 1 = n := by omega
  have hnsub_real : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnsub
  rw [Finset.sum_range_succ]
  rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [hnsub]]
  rw [Finset.sum_range_succ]
  have hzero :
      (∑ k ∈ Finset.range (n - 1),
        ((n.choose k : ℝ) * (if n ≤ k + 1 then (-1 : ℝ) ^ k / (k + 1 : ℝ) else 0))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hklt : k < n - 1 := Finset.mem_range.mp hk
    have hfalse : ¬ n ≤ k + 1 := by omega
    simp [hfalse]
  rw [hzero]
  have hcond1 : n ≤ (n - 1) + 1 := by omega
  have hcond2 : n ≤ n + 1 := by omega
  have hchoose1 : (n.choose (n - 1) : ℝ) = (n : ℝ) := by
    have hnat : n.choose (n - 1) = n := by
      calc
        n.choose (n - 1) = ((n - 1) + 1).choose (n - 1) := by rw [hnsub]
        _ = (n - 1) + 1 := Nat.choose_succ_self_right (n - 1)
        _ = n := hnsub
    exact_mod_cast hnat
  have hpow : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n + 1) := by
    have hn : n + 1 = (n - 1) + 2 := by omega
    rw [hn, pow_add]
    norm_num
  have hpow_n : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n + 1)) := by
    rw [pow_succ]
    ring
  simp [hcond1, hcond2, hchoose1]
  rw [hpow, hpow_n]
  field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
  nlinarith [hnsub_real]

/--
Let $S_n$ denote the set of all permutations of the numbers $1,2,\dots,n$. For $\pi \in S_n$, let $\sigma(\pi)=1$ if $\pi$ is an even permutation and $\sigma(\pi)=-1$ if $\pi$ is an odd permutation. Also, let $\nu(\pi)$ denote the number of fixed points of $\pi$. Show that $\sum_{\pi \in S_n} \frac{\sigma(\pi)}{\nu(\pi)+1}=(-1)^{n+1}\frac{n}{n+1}$.
-/
theorem putnam_2005_b6
(n : ℕ)
(v : Equiv.Perm (Fin n) → ℕ)
(npos : n ≥ 1)
(hv : ∀ p : Equiv.Perm (Fin n), v p = Set.encard {i : Fin n | p i = i})
: (∑ p : Equiv.Perm (Fin n), (Equiv.Perm.signAux p : ℤ) / (v p + 1 : ℝ)) = (-1) ^ (n + 1) * (n / (n + 1 : ℝ)) :=
by
  classical
  let coeff : Finset (Fin n) → ℝ := fun s => (-1 : ℝ) ^ s.card / (s.card + 1 : ℝ)
  have hvcard : ∀ p : Equiv.Perm (Fin n), v p = (fixedFinset p).card := by
    intro p
    have hto : ({i : Fin n | p i = i} : Set (Fin n)).toFinset = fixedFinset p := by
      ext i
      simp [fixedFinset]
    have henc : Set.encard {i : Fin n | p i = i} = ((fixedFinset p).card : ℕ∞) := by
      rw [Set.encard_eq_coe_toFinset_card]
      rw [hto]
    exact ENat.coe_inj.mp ((hv p).trans henc)
  calc
    (∑ p : Equiv.Perm (Fin n), (Equiv.Perm.signAux p : ℤ) / (v p + 1 : ℝ))
        = ∑ p : Equiv.Perm (Fin n),
            ((Equiv.Perm.signAux p : ℤ) : ℝ) *
              (∑ s ∈ (fixedFinset p).powerset, coeff s) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [sum_powerset_card_inv (fixedFinset p), hvcard p]
            ring
    _ = ∑ p : Equiv.Perm (Fin n),
            ∑ s : Finset (Fin n),
              if s ⊆ fixedFinset p then
                ((Equiv.Perm.signAux p : ℤ) : ℝ) * coeff s
              else 0 := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [Finset.mul_sum]
            have hfilter :
                (Finset.univ.filter fun s : Finset (Fin n) => s ⊆ fixedFinset p) =
                  (fixedFinset p).powerset := by
              ext s
              simp [Finset.mem_powerset]
            rw [← hfilter, Finset.sum_filter]
    _ = ∑ s : Finset (Fin n),
            ∑ p : Equiv.Perm (Fin n),
              if s ⊆ fixedFinset p then
                ((Equiv.Perm.signAux p : ℤ) : ℝ) * coeff s
              else 0 := by
            exact Finset.sum_comm
    _ = ∑ s : Finset (Fin n), if n ≤ s.card + 1 then coeff s else 0 := by
            refine Finset.sum_congr rfl ?_
            intro s hs
            have hfilter :
                (Finset.univ.filter fun p : Equiv.Perm (Fin n) => s ⊆ fixedFinset p) =
                  fixingPerms n s := by
              ext p
              simp [subset_fixedFinset_iff_mem_fixingPerms]
            calc
              (∑ p : Equiv.Perm (Fin n),
                  if s ⊆ fixedFinset p then
                    ((Equiv.Perm.signAux p : ℤ) : ℝ) * coeff s
                  else 0)
                  = ∑ p ∈ fixingPerms n s,
                      ((Equiv.Perm.signAux p : ℤ) : ℝ) * coeff s := by
                    rw [← hfilter, Finset.sum_filter]
              _ = (∑ p ∈ fixingPerms n s,
                      ((Equiv.Perm.signAux p : ℤ) : ℝ)) * coeff s := by
                    rw [Finset.sum_mul]
              _ = if n ≤ s.card + 1 then coeff s else 0 := by
                    by_cases hlarge : n ≤ s.card + 1
                    · rw [if_pos hlarge, sum_signAux_fixing_one s hlarge]
                      simp
                    · have hcard_le : s.card ≤ n := by
                        simpa [Fintype.card_fin] using Finset.card_le_univ s
                      have hsmall : s.card + 2 ≤ n := by omega
                      rw [if_neg hlarge, sum_signAux_fixing_zero s hsmall]
                      simp
    _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
            if n ≤ s.card + 1 then coeff s else 0 := by
            rw [Finset.powerset_univ]
    _ = ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) *
              (if n ≤ k + 1 then (-1 : ℝ) ^ k / (k + 1 : ℝ) else 0)) := by
            rw [Finset.sum_powerset_apply_card
              (f := fun k => if n ≤ k + 1 then (-1 : ℝ) ^ k / (k + 1 : ℝ) else 0)]
            simp [Fintype.card_fin, nsmul_eq_mul]
    _ = (-1 : ℝ) ^ (n + 1) * (n / (n + 1 : ℝ)) := final_card_sum n npos
