import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

private lemma putnam_1972_b6_tail_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (T : Finset ℕ) (hT : ∀ m ∈ T, 2 ≤ m) :
    ∑ m ∈ T, ρ ^ m ≤ ρ ^ 2 / (1 - ρ) := by
  classical
  let U : Finset ℕ := T.image fun m => m - 2
  have hinj : Set.InjOn (fun m : ℕ => m - 2) (T : Set ℕ) := by
    intro a ha b hb h
    have ha2 : 2 ≤ a := hT a ha
    have hb2 : 2 ≤ b := hT b hb
    have h' := congrArg (fun x : ℕ => x + 2) h
    simpa [Nat.sub_add_cancel ha2, Nat.sub_add_cancel hb2] using h'
  have hsum_image : ∑ u ∈ U, ρ ^ (u + 2) = ∑ m ∈ T, ρ ^ ((m - 2) + 2) := by
    simpa [U] using (Finset.sum_image (s := T) (g := fun m : ℕ => m - 2)
      (f := fun u : ℕ => ρ ^ (u + 2)) hinj)
  have hsum_eq : ∑ m ∈ T, ρ ^ m = ∑ u ∈ U, ρ ^ (u + 2) := by
    rw [hsum_image]
    apply Finset.sum_congr rfl
    intro m hm
    have hm2 : 2 ≤ m := hT m hm
    rw [Nat.sub_add_cancel hm2]
  have hshift_summ : Summable fun u : ℕ => ρ ^ (u + 2) := by
    have hgeo : Summable fun u : ℕ => ρ ^ u := summable_geometric_of_lt_one hρ0 hρ1
    refine (hgeo.mul_left (ρ ^ 2)).congr ?_
    intro u
    rw [pow_add]
    ring
  have hsum_le : ∑ u ∈ U, ρ ^ (u + 2) ≤ ∑' u : ℕ, ρ ^ (u + 2) := by
    exact hshift_summ.sum_le_tsum U (fun u hu => pow_nonneg hρ0 _)
  have htail : (∑' u : ℕ, ρ ^ (u + 2)) = ρ ^ 2 / (1 - ρ) := by
    have hgeo : (∑' u : ℕ, ρ ^ u) = (1 - ρ)⁻¹ :=
      tsum_geometric_of_lt_one hρ0 hρ1
    calc
      (∑' u : ℕ, ρ ^ (u + 2)) = ∑' u : ℕ, ρ ^ 2 * ρ ^ u := by
        apply tsum_congr
        intro u
        rw [pow_add, mul_comm]
      _ = ρ ^ 2 * (∑' u : ℕ, ρ ^ u) := by rw [tsum_mul_left]
      _ = ρ ^ 2 / (1 - ρ) := by rw [hgeo, div_eq_mul_inv]
  exact hsum_eq.trans_le (hsum_le.trans_eq htail)

private lemma putnam_1972_b6_tail_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρr : ρ < (Real.sqrt 5 - 1) / 2) :
    ρ ^ 2 / (1 - ρ) < 1 := by
  let r : ℝ := (Real.sqrt 5 - 1) / 2
  have hρr' : ρ < r := by simpa [r] using hρr
  have hr_sq : r ^ 2 + r = 1 := by
    have hsq : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [r]
    ring_nf
    rw [hsq]
    norm_num
  have hρlt1 : ρ < 1 := by
    have hr_pos : 0 < r := by
      dsimp [r]
      have hs : (1 : ℝ) < Real.sqrt 5 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5 : ℝ)]
      linarith
    nlinarith
  have hden : 0 < 1 - ρ := by linarith
  rw [div_lt_iff₀ hden]
  have hρsq : ρ ^ 2 + ρ < 1 := by
    have hsqnon : 0 ≤ (r - ρ) ^ 2 := sq_nonneg (r - ρ)
    nlinarith
  nlinarith

private lemma putnam_1972_b6_cancel_bound (S : Finset ℕ) (hSpos : ∀ m ∈ S, 1 ≤ m)
    (hS1 : 1 ∈ S) (z : ℂ) (hρ1 : ‖z‖ < 1) :
    ‖(-z + ∑ m ∈ S, z ^ m - ∑ m ∈ S, z ^ (m + 1))‖ ≤
      ‖z‖ ^ 2 / (1 - ‖z‖) := by
  classical
  let T : Finset ℕ := insert 1 (S ∪ S.image Nat.succ)
  let term : ℕ → ℂ := fun m =>
    (if m ∈ S then z ^ m else 0) - (if m = 1 then z ^ m else 0) -
      (if m ∈ S.image Nat.succ then z ^ m else 0)
  have hS_sub_T : S ⊆ T := by
    intro m hm
    simp [T, hm]
  have hImg_sub_T : S.image Nat.succ ⊆ T := by
    intro m hm
    simp [T, hm]
  have h1T : 1 ∈ T := by simp [T]
  have hterm1 : term 1 = 0 := by
    have hnot_img : ¬ (1 ∈ S.image Nat.succ) := by
      intro h
      rcases Finset.mem_image.mp h with ⟨a, ha, hs⟩
      have : a = 0 := by omega
      have hapos := hSpos a ha
      omega
    simp only [term, hS1, hnot_img, if_true, if_false]
    ring
  have hsum_term : ∑ m ∈ T, term m =
      -z + ∑ m ∈ S, z ^ m - ∑ m ∈ S, z ^ (m + 1) := by
    have hsumS : ∑ m ∈ T, (if m ∈ S then z ^ m else 0) = ∑ m ∈ S, z ^ m := by
      rw [← Finset.sum_subset hS_sub_T]
      · apply Finset.sum_congr rfl
        intro m hm
        simp [hm]
      · intro x hxT hxS
        simp [hxS]
    have hsum1 : ∑ m ∈ T, (if m = 1 then z ^ m else 0) = z := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b hb hne
        simp [hne]
      · intro hnot
        exact (hnot h1T).elim
    have hsumImg0 : ∑ m ∈ T, (if m ∈ S.image Nat.succ then z ^ m else 0) =
        ∑ m ∈ S.image Nat.succ, z ^ m := by
      rw [← Finset.sum_subset hImg_sub_T]
      · apply Finset.sum_congr rfl
        intro m hm
        simp [hm]
      · intro x hxT hxImg
        simp [hxImg]
    have hsumImg : ∑ m ∈ T, (if m ∈ S.image Nat.succ then z ^ m else 0) =
        ∑ m ∈ S, z ^ (m + 1) := by
      rw [hsumImg0]
      rw [Finset.sum_image (s := S) (g := Nat.succ) (f := fun x : ℕ => z ^ x)
        Nat.succ_injective.injOn]
    simp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumS, hsum1, hsumImg]
    ring
  have hsum_erase : ∑ m ∈ T, term m = ∑ m ∈ T.erase 1, term m := by
    rw [← Finset.sum_erase_add T term h1T]
    simp [hterm1]
  calc
    ‖(-z + ∑ m ∈ S, z ^ m - ∑ m ∈ S, z ^ (m + 1))‖
        = ‖∑ m ∈ T.erase 1, term m‖ := by rw [← hsum_term, hsum_erase]
    _ ≤ ∑ m ∈ T.erase 1, ‖term m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ T.erase 1, ‖z‖ ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      have hm_ne : m ≠ 1 := (Finset.mem_erase.mp hm).1
      by_cases hmS : m ∈ S
      · by_cases hmImg : m ∈ S.image Nat.succ
        · have hterm : term m = 0 := by
            dsimp [term]
            rw [if_pos hmS, if_neg hm_ne, if_pos hmImg]
            abel
          rw [hterm, norm_zero]
          exact pow_nonneg (norm_nonneg z) m
        · have hterm : term m = z ^ m := by
            dsimp [term]
            rw [if_pos hmS, if_neg hm_ne, if_neg hmImg]
            abel
          rw [hterm, norm_pow]
      · by_cases hmImg : m ∈ S.image Nat.succ
        · have hterm : term m = -z ^ m := by
            dsimp [term]
            rw [if_neg hmS, if_neg hm_ne, if_pos hmImg]
            abel
          rw [hterm, norm_neg, norm_pow]
        · have hterm : term m = 0 := by
            dsimp [term]
            rw [if_neg hmS, if_neg hm_ne, if_neg hmImg]
            abel
          rw [hterm, norm_zero]
          exact pow_nonneg (norm_nonneg z) m
    _ ≤ ‖z‖ ^ 2 / (1 - ‖z‖) := by
      apply putnam_1972_b6_tail_bound (norm_nonneg z) hρ1
      intro m hm
      have hm_ne : m ≠ 1 := (Finset.mem_erase.mp hm).1
      have hmT : m ∈ T := (Finset.mem_erase.mp hm).2
      have hmpos : 1 ≤ m := by
        simp [T] at hmT
        rcases hmT with rfl | hmS | hmImg
        · contradiction
        · exact hSpos m hmS
        · rcases hmImg with ⟨a, ha, rfl⟩
          omega
      omega

/--
Let $n_1 < n_2 < \dots < n_k$ be a set of positive integers. Prove that the polynomail $1 + z^{n_1} + z^{n_2} + \dots + z^{n_k}$ has not roots inside the circle $|z| < (\frac{\sqrt{5}-1}{2}$.
-/
theorem putnam_1972_b6
(k : ℕ)
(hk : k ≥ 1)
(n : Fin k → ℤ)
(hn : ∀ i : Fin k, n i > 0)
(hn' : ∀ i j : Fin k, i < j → n i < n j)
(zpoly : ℂ → ℂ)
(hzpoly : zpoly = fun z => 1 + ∑ i : Fin k, z^(n i))
: ∀ z : ℂ, z ∈ ball 0 ((Real.sqrt 5 - 1)/2) → zpoly z ≠ 0 :=
by
  classical
  have _ : k ≥ 1 := hk
  intro z hz hroot
  let e : Fin k → ℕ := fun i => (n i).toNat
  let S : Finset ℕ := Finset.univ.image e
  have hρr : ‖z‖ < (Real.sqrt 5 - 1) / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hρ1 : ‖z‖ < 1 := by
    have hr : ((Real.sqrt 5 - 1) / 2 : ℝ) < 1 := by
      have hs : Real.sqrt 5 < (3 : ℝ) := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5 : ℝ)]
      linarith
    exact lt_trans hρr hr
  have htail_lt : ‖z‖ ^ 2 / (1 - ‖z‖) < 1 :=
    putnam_1972_b6_tail_lt_one (norm_nonneg z) hρr
  have hpzero : 1 + ∑ i : Fin k, z ^ (n i) = 0 := by
    simpa [hzpoly] using hroot
  have hn_inj : Function.Injective n := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (hn' i j hlt)) hij
    · exact (ne_of_gt (hn' j i hgt)) hij
  have he_inj : Function.Injective e := by
    intro i j h
    apply hn_inj
    have hi_nonneg : 0 ≤ n i := le_of_lt (hn i)
    have hj_nonneg : 0 ≤ n j := le_of_lt (hn j)
    have hcast : ((n i).toNat : ℤ) = ((n j).toNat : ℤ) := by exact_mod_cast h
    simpa [e, Int.toNat_of_nonneg hi_nonneg, Int.toNat_of_nonneg hj_nonneg] using hcast
  have hsumS : ∑ m ∈ S, z ^ m = ∑ i : Fin k, z ^ (n i) := by
    have hsum_image : ∑ m ∈ S, z ^ m = ∑ i : Fin k, z ^ e i := by
      simpa [S] using (Finset.sum_image (s := (Finset.univ : Finset (Fin k)))
        (g := e) (f := fun m : ℕ => z ^ m) he_inj.injOn)
    rw [hsum_image]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_nonneg : 0 ≤ n i := le_of_lt (hn i)
    rw [← zpow_natCast, Int.toNat_of_nonneg hi_nonneg]
  have hSpos : ∀ m ∈ S, 1 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    have hni_pos : n i > 0 := hn i
    have hni_nonneg : 0 ≤ n i := le_of_lt hni_pos
    rw [Int.le_toNat hni_nonneg]
    omega
  by_cases hS1 : 1 ∈ S
  · have hbase : 1 + ∑ m ∈ S, z ^ m = 0 := by
      simpa [hsumS] using hpzero
    let A : ℂ := -z + ∑ m ∈ S, z ^ m - ∑ m ∈ S, z ^ (m + 1)
    have hexpand : (1 - z) * (1 + ∑ m ∈ S, z ^ m) = 1 + A := by
      dsimp [A]
      rw [mul_add, mul_one, Finset.mul_sum]
      have hsum_expand : ∑ i ∈ S, (1 - z) * z ^ i =
          ∑ i ∈ S, z ^ i - ∑ i ∈ S, z ^ (i + 1) := by
        calc
          ∑ i ∈ S, (1 - z) * z ^ i = ∑ i ∈ S, (z ^ i - z ^ (i + 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [sub_mul, one_mul, pow_succ']
          _ = ∑ i ∈ S, z ^ i - ∑ i ∈ S, z ^ (i + 1) := by rw [Finset.sum_sub_distrib]
      rw [hsum_expand]
      ring
    have hAzero : 1 + A = 0 := by
      rw [← hexpand, hbase, mul_zero]
    have hAneg : A = -1 := by
      simpa using (eq_neg_of_add_eq_zero_right hAzero)
    have hone_le : (1 : ℝ) ≤ ‖z‖ ^ 2 / (1 - ‖z‖) := by
      calc
        (1 : ℝ) = ‖A‖ := by rw [hAneg]; norm_num
        _ ≤ ‖z‖ ^ 2 / (1 - ‖z‖) := by
          dsimp [A]
          exact putnam_1972_b6_cancel_bound S hSpos hS1 z hρ1
    nlinarith
  · have hsum_neg : ∑ i : Fin k, z ^ (n i) = -1 := by
      simpa using (eq_neg_of_add_eq_zero_right hpzero)
    have hSge2 : ∀ m ∈ S, 2 ≤ m := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      have hni_pos : n i > 0 := hn i
      have hne : n i ≠ 1 := by
        intro hni
        apply hS1
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_univ i, ?_⟩
        dsimp [e]
        rw [hni]
        norm_num
      have hni_nonneg : 0 ≤ n i := le_of_lt hni_pos
      rw [Int.le_toNat hni_nonneg]
      omega
    have hone_le : (1 : ℝ) ≤ ‖z‖ ^ 2 / (1 - ‖z‖) := by
      calc
        (1 : ℝ) = ‖∑ m ∈ S, z ^ m‖ := by
          rw [hsumS, hsum_neg]
          norm_num
        _ ≤ ∑ m ∈ S, ‖z ^ m‖ := norm_sum_le S (fun m => z ^ m)
        _ = ∑ m ∈ S, ‖z‖ ^ m := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [norm_pow]
        _ ≤ ‖z‖ ^ 2 / (1 - ‖z‖) :=
          putnam_1972_b6_tail_bound (norm_nonneg z) hρ1 S hSge2
    nlinarith
