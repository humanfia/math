import Mathlib

open Filter Topology Set

noncomputable section

private abbrev putnam_2020_b4_N : ℕ := 4040

private abbrev putnam_2020_b4_bridgeSet : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ |
    s 0 = 0 ∧ (∀ j ≥ putnam_2020_b4_N, s j = 0) ∧
    (∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |s j - s (j - 1)| = 1)}

private def putnam_2020_b4_rot (k : ZMod putnam_2020_b4_N) (s : ℕ → ℤ) : ℕ → ℤ :=
  fun j =>
    if _ : j < putnam_2020_b4_N then
      s ((k + (j : ZMod putnam_2020_b4_N)).val) - s k.val
    else 0

private def putnam_2020_b4_stepBit (s : ℕ → ℤ) : Fin putnam_2020_b4_N → Bool :=
  fun i => decide (s (i.val + 1) - s i.val = 1)

private def putnam_2020_b4_altBridge : ℕ → ℤ :=
  fun j => if j < putnam_2020_b4_N then ((j % 2 : ℕ) : ℤ) else 0

@[irreducible] private def putnam_2020_b4_weight (s : ℕ → ℤ) : ℝ :=
  ∑ a : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s a.val)

private def putnam_2020_b4_zmodEquivFin : ZMod putnam_2020_b4_N ≃ Fin putnam_2020_b4_N where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i.val : ZMod putnam_2020_b4_N)
  left_inv a := by
    apply ZMod.val_injective putnam_2020_b4_N
    simp
  right_inv i := by
    ext
    simp

private lemma putnam_2020_b4_cast_pred_add_one (j : ℕ) (hj : 1 ≤ j) :
    (j : ZMod putnam_2020_b4_N) =
      ((j - 1 : ℕ) : ZMod putnam_2020_b4_N) + 1 := by
  have hj' : j = (j - 1) + 1 := by omega
  rw [hj']
  norm_num

private lemma putnam_2020_b4_int_step_eq_of_abs_one_decide {a b : ℤ}
    (ha : |a| = 1) (hb : |b| = 1)
    (h : decide (a = 1) = decide (b = 1)) : a = b := by
  have hac : a = 1 ∨ a = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha
  have hbc : b = 1 ∨ b = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hb
  rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl <;> simp at h ⊢

private lemma putnam_2020_b4_finite_bridge_set
    (S : Set (ℕ → ℤ))
    (hS : S = putnam_2020_b4_bridgeSet) :
    Finite S := by
  classical
  refine Finite.of_injective (fun v : S => putnam_2020_b4_stepBit v.1) ?_
  intro v w hbits
  apply Subtype.ext
  funext j
  have hv : v.1 ∈ putnam_2020_b4_bridgeSet := by
    simpa [hS] using v.2
  have hw : w.1 ∈ putnam_2020_b4_bridgeSet := by
    simpa [hS] using w.2
  have hv0 : v.1 0 = 0 := hv.1
  have hw0 : w.1 0 = 0 := hw.1
  have hvtail : ∀ j ≥ putnam_2020_b4_N, v.1 j = 0 := hv.2.1
  have hwtail : ∀ j ≥ putnam_2020_b4_N, w.1 j = 0 := hw.2.1
  have hvstep :
      ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |v.1 j - v.1 (j - 1)| = 1 :=
    hv.2.2
  have hwstep :
      ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |w.1 j - w.1 (j - 1)| = 1 :=
    hw.2.2
  have hprefix : ∀ m ≤ putnam_2020_b4_N, v.1 m = w.1 m := by
    intro m hm
    induction m with
    | zero => simp [hv0, hw0]
    | succ m ih =>
        have hm_lt : m < putnam_2020_b4_N := by omega
        have hprev : v.1 m = w.1 m := ih (by omega)
        have hmem : m + 1 ∈ Finset.Icc 1 putnam_2020_b4_N := by
          simp [putnam_2020_b4_N]
          omega
        have hdec := congrFun hbits ⟨m, hm_lt⟩
        change decide (v.1 (m + 1) - v.1 m = 1) =
          decide (w.1 (m + 1) - w.1 m = 1) at hdec
        have hdiff : v.1 (m + 1) - v.1 m = w.1 (m + 1) - w.1 m :=
          putnam_2020_b4_int_step_eq_of_abs_one_decide
            (hvstep (m + 1) hmem) (hwstep (m + 1) hmem) hdec
        omega
  by_cases hj : j ≤ putnam_2020_b4_N
  · exact hprefix j hj
  · have hjge : putnam_2020_b4_N ≤ j := by omega
    rw [hvtail j hjge, hwtail j hjge]

private lemma putnam_2020_b4_cyclic_step
    (s : ℕ → ℤ)
    (h0 : s 0 = 0)
    (hN : s putnam_2020_b4_N = 0)
    (hstep :
      ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |s j - s (j - 1)| = 1)
    (a : ZMod putnam_2020_b4_N) :
    |s ((a + 1).val) - s a.val| = 1 := by
  have ha_lt : a.val < putnam_2020_b4_N := ZMod.val_lt a
  by_cases hlast : a.val = putnam_2020_b4_N - 1
  · have hnext : (a + 1).val = 0 := by
      rw [ZMod.val_add]
      haveI : Fact (1 < putnam_2020_b4_N) := ⟨by norm_num [putnam_2020_b4_N]⟩
      have hone : (1 : ZMod putnam_2020_b4_N).val = 1 :=
        ZMod.val_one putnam_2020_b4_N
      rw [hone, hlast]
      norm_num [putnam_2020_b4_N]
    have h := hstep putnam_2020_b4_N (by simp [putnam_2020_b4_N])
    simpa [hnext, hlast, h0, hN, putnam_2020_b4_N] using h
  · have hlt : a.val < putnam_2020_b4_N - 1 := by omega
    have hnext : (a + 1).val = a.val + 1 := by
      rw [ZMod.val_add]
      haveI : Fact (1 < putnam_2020_b4_N) := ⟨by norm_num [putnam_2020_b4_N]⟩
      have hone : (1 : ZMod putnam_2020_b4_N).val = 1 :=
        ZMod.val_one putnam_2020_b4_N
      rw [hone]
      exact Nat.mod_eq_of_lt (by omega)
    have hmem : a.val + 1 ∈ Finset.Icc 1 putnam_2020_b4_N := by
      simp [putnam_2020_b4_N]
      omega
    have h := hstep (a.val + 1) hmem
    simpa [hnext, Nat.add_sub_cancel] using h

private lemma putnam_2020_b4_zmod_N_sub_one_add_one :
    (((putnam_2020_b4_N - 1 : ℕ) : ZMod putnam_2020_b4_N) + 1) = 0 := by
  change (((4039 : ℕ) : ZMod 4040) + (1 : ZMod 4040)) = 0
  convert (ZMod.natCast_self 4040 : ((4040 : ℕ) : ZMod 4040) = 0) using 1
  rw [← Nat.cast_add_one]

private lemma putnam_2020_b4_rot_step
    (s : ℕ → ℤ)
    (h0 : s 0 = 0)
    (hN : s putnam_2020_b4_N = 0)
    (hstep :
      ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |s j - s (j - 1)| = 1)
    (k : ZMod putnam_2020_b4_N) :
    ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N,
      |putnam_2020_b4_rot k s j - putnam_2020_b4_rot k s (j - 1)| = 1 := by
  intro j hjmem
  have hj1 : 1 ≤ j := by simpa using (Finset.mem_Icc.mp hjmem).1
  have hjN : j ≤ putnam_2020_b4_N := by simpa using (Finset.mem_Icc.mp hjmem).2
  have hprevlt : j - 1 < putnam_2020_b4_N := by omega
  let a : ZMod putnam_2020_b4_N :=
    k + ((j - 1 : ℕ) : ZMod putnam_2020_b4_N)
  have hprev :
      putnam_2020_b4_rot k s (j - 1) = s a.val - s k.val := by
    simp [putnam_2020_b4_rot, hprevlt, a]
  have hcast :
      (j : ZMod putnam_2020_b4_N) =
        ((j - 1 : ℕ) : ZMod putnam_2020_b4_N) + 1 :=
    putnam_2020_b4_cast_pred_add_one j hj1
  by_cases hjlt : j < putnam_2020_b4_N
  · have hcur :
        putnam_2020_b4_rot k s j = s ((a + 1).val) - s k.val := by
      simp [putnam_2020_b4_rot, hjlt, a, hcast, add_assoc]
    rw [hcur, hprev]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      putnam_2020_b4_cyclic_step s h0 hN hstep a
  · have hcur :
        putnam_2020_b4_rot k s j = s ((a + 1).val) - s k.val := by
      have hrot0 : putnam_2020_b4_rot k s j = 0 := by
        simp [putnam_2020_b4_rot, hjlt]
      have ha1 : a + 1 = k := by
        have hjEq : j = putnam_2020_b4_N := by omega
        subst j
        dsimp [a]
        rw [add_assoc]
        change k +
          ((((putnam_2020_b4_N - 1 : ℕ) : ZMod putnam_2020_b4_N) + 1)) = k
        rw [putnam_2020_b4_zmod_N_sub_one_add_one]
        simp
      rw [hrot0, ha1]
      simp
    rw [hcur, hprev]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      putnam_2020_b4_cyclic_step s h0 hN hstep a

private lemma putnam_2020_b4_rot_mem
    (S : Set (ℕ → ℤ))
    (hS : S = putnam_2020_b4_bridgeSet)
    (k : ZMod putnam_2020_b4_N) (v : S) : putnam_2020_b4_rot k v.1 ∈ S := by
  have hv : v.1 ∈ putnam_2020_b4_bridgeSet := by
    simpa [hS] using v.2
  have h0 : v.1 0 = 0 := hv.1
  have htail : ∀ j ≥ putnam_2020_b4_N, v.1 j = 0 := hv.2.1
  have hstep :
      ∀ j ∈ Finset.Icc 1 putnam_2020_b4_N, |v.1 j - v.1 (j - 1)| = 1 :=
    hv.2.2
  have hrot : putnam_2020_b4_rot k v.1 ∈ putnam_2020_b4_bridgeSet := by
    refine ⟨?_, ?_, ?_⟩
    · simp [putnam_2020_b4_rot]
    · intro j hj
      simp [putnam_2020_b4_rot, not_lt.mpr hj]
    · exact putnam_2020_b4_rot_step v.1 h0 (htail putnam_2020_b4_N le_rfl) hstep k
  simpa [hS] using hrot

private lemma putnam_2020_b4_rot_comp
    (k l : ZMod putnam_2020_b4_N) (s : ℕ → ℤ) :
    putnam_2020_b4_rot l (putnam_2020_b4_rot k s) = putnam_2020_b4_rot (k + l) s := by
  funext j
  by_cases hj : j < putnam_2020_b4_N
  · have hlj : (l + (j : ZMod putnam_2020_b4_N)).val < putnam_2020_b4_N :=
      ZMod.val_lt (l + (j : ZMod putnam_2020_b4_N))
    have hl : l.val < putnam_2020_b4_N := ZMod.val_lt l
    simp [putnam_2020_b4_rot, hj, hlj, hl, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm]
  · simp [putnam_2020_b4_rot, hj]

private lemma putnam_2020_b4_rot_zero_of_mem (s : ℕ → ℤ)
    (h0 : s 0 = 0) (htail : ∀ j ≥ putnam_2020_b4_N, s j = 0) :
    putnam_2020_b4_rot 0 s = s := by
  funext j
  by_cases hj : j < putnam_2020_b4_N
  · have hjval : ((j : ZMod putnam_2020_b4_N).val) = j :=
      ZMod.val_cast_of_lt hj
    simp [putnam_2020_b4_rot, hj, h0, hjval]
  · have hjge : putnam_2020_b4_N ≤ j := by omega
    simp [putnam_2020_b4_rot, hj, htail j hjge]

private def putnam_2020_b4_rotEquiv
    (S : Set (ℕ → ℤ))
    (hS : S = putnam_2020_b4_bridgeSet)
    (k : ZMod putnam_2020_b4_N) : S ≃ S where
  toFun v := ⟨putnam_2020_b4_rot k v.1, putnam_2020_b4_rot_mem S hS k v⟩
  invFun v := ⟨putnam_2020_b4_rot (-k) v.1, putnam_2020_b4_rot_mem S hS (-k) v⟩
  left_inv v := by
    apply Subtype.ext
    have hv : v.1 ∈ putnam_2020_b4_bridgeSet := by
      simpa [hS] using v.2
    have h0 : v.1 0 = 0 := hv.1
    have htail : ∀ j ≥ putnam_2020_b4_N, v.1 j = 0 := hv.2.1
    change putnam_2020_b4_rot (-k) (putnam_2020_b4_rot k v.1) = v.1
    rw [putnam_2020_b4_rot_comp]
    have hk : k + -k = (0 : ZMod putnam_2020_b4_N) := add_neg_cancel k
    rw [hk]
    exact putnam_2020_b4_rot_zero_of_mem v.1 h0 htail
  right_inv v := by
    apply Subtype.ext
    have hv : v.1 ∈ putnam_2020_b4_bridgeSet := by
      simpa [hS] using v.2
    have h0 : v.1 0 = 0 := hv.1
    have htail : ∀ j ≥ putnam_2020_b4_N, v.1 j = 0 := hv.2.1
    change putnam_2020_b4_rot k (putnam_2020_b4_rot (-k) v.1) = v.1
    rw [putnam_2020_b4_rot_comp]
    have hk : -k + k = (0 : ZMod putnam_2020_b4_N) := neg_add_cancel k
    rw [hk]
    exact putnam_2020_b4_rot_zero_of_mem v.1 h0 htail

private lemma putnam_2020_b4_zmod_sum_val_eq_range (f : ℕ → ℝ) :
    (∑ a : ZMod putnam_2020_b4_N, f a.val) =
      ∑ j ∈ Finset.range putnam_2020_b4_N, f j := by
  rw [Finset.sum_range]
  symm
  calc
    (∑ i : Fin putnam_2020_b4_N, f i.val) =
        ∑ a : ZMod putnam_2020_b4_N, f (putnam_2020_b4_zmodEquivFin a).val := by
      simpa using
        (Equiv.sum_comp putnam_2020_b4_zmodEquivFin
          (fun i : Fin putnam_2020_b4_N => f i.val)).symm
    _ = ∑ a : ZMod putnam_2020_b4_N, f a.val := by rfl

private lemma putnam_2020_b4_denom_eq_weight (s : ℕ → ℤ) (h0 : s 0 = 0) :
    1 + ∑ j ∈ Finset.Icc 1 (putnam_2020_b4_N - 1), (3 : ℝ) ^ (s j) =
      putnam_2020_b4_weight s := by
  unfold putnam_2020_b4_weight
  change 1 + ∑ j ∈ Finset.Icc 1 (putnam_2020_b4_N - 1), (3 : ℝ) ^ (s j) =
    ∑ a : ZMod putnam_2020_b4_N, (fun j : ℕ => (3 : ℝ) ^ (s j)) a.val
  rw [putnam_2020_b4_zmod_sum_val_eq_range (fun j : ℕ => (3 : ℝ) ^ (s j))]
  have hrange :
      Finset.range putnam_2020_b4_N = insert 0 (Finset.Icc 1 (putnam_2020_b4_N - 1)) := by
    ext j
    simp [putnam_2020_b4_N]
    omega
  rw [hrange]
  have hnot : 0 ∉ Finset.Icc 1 (putnam_2020_b4_N - 1) := by
    simp [putnam_2020_b4_N]
  rw [Finset.sum_insert hnot]
  simp [h0]

private lemma putnam_2020_b4_rot_apply_val
    (k a : ZMod putnam_2020_b4_N) (s : ℕ → ℤ) :
    putnam_2020_b4_rot k s a.val = s ((k + a).val) - s k.val := by
  have halt : a.val < putnam_2020_b4_N := ZMod.val_lt a
  simp [putnam_2020_b4_rot, halt]

private lemma putnam_2020_b4_sum_shift (k : ZMod putnam_2020_b4_N) (s : ℕ → ℤ) :
    (∑ a : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s ((k + a).val))) =
      ∑ a : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s a.val) := by
  exact Equiv.sum_comp (Equiv.addLeft k)
    (fun a : ZMod putnam_2020_b4_N => (3 : ℝ) ^ (s a.val))

private lemma putnam_2020_b4_weight_rot (k : ZMod putnam_2020_b4_N) (s : ℕ → ℤ) :
    putnam_2020_b4_weight (putnam_2020_b4_rot k s) =
      (3 : ℝ) ^ (-(s k.val)) * putnam_2020_b4_weight s := by
  unfold putnam_2020_b4_weight
  calc
    (∑ a : ZMod putnam_2020_b4_N,
        (3 : ℝ) ^ (putnam_2020_b4_rot k s a.val))
        = ∑ a : ZMod putnam_2020_b4_N,
            (3 : ℝ) ^ (-(s k.val)) * (3 : ℝ) ^ (s ((k + a).val)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [putnam_2020_b4_rot_apply_val]
            have h3 : (3 : ℝ) ≠ 0 := by norm_num
            rw [show s ((k + a).val) - s k.val =
              -(s k.val) + s ((k + a).val) by ring]
            rw [zpow_add₀ h3]
    _ = (3 : ℝ) ^ (-(s k.val)) *
          ∑ a : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s ((k + a).val)) := by
            exact (Finset.mul_sum Finset.univ
              (fun a : ZMod putnam_2020_b4_N => (3 : ℝ) ^ (s ((k + a).val)))
              ((3 : ℝ) ^ (-(s k.val)))).symm
    _ = (3 : ℝ) ^ (-(s k.val)) *
          ∑ a : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s a.val) := by
            rw [putnam_2020_b4_sum_shift]

private lemma putnam_2020_b4_sum_zpow_pos {α : Type*} [Fintype α] [Nonempty α] (g : α → ℤ) :
    0 < ∑ a : α, (3 : ℝ) ^ (g a) :=
  Finset.sum_pos (fun a _ => zpow_pos (by norm_num : (0 : ℝ) < 3) (g a)) Finset.univ_nonempty

private lemma putnam_2020_b4_weight_pos (s : ℕ → ℤ) :
    0 < putnam_2020_b4_weight s := by
  unfold putnam_2020_b4_weight
  haveI : Nonempty (ZMod putnam_2020_b4_N) := ⟨(0 : ZMod putnam_2020_b4_N)⟩
  exact putnam_2020_b4_sum_zpow_pos (fun a : ZMod putnam_2020_b4_N => s a.val)

private lemma putnam_2020_b4_one_div_scaled_weight (m : ℤ) (W : ℝ) (hW : W ≠ 0) :
    1 / ((3 : ℝ) ^ (-m) * W) = (3 : ℝ) ^ m / W := by
  have h3neg : (3 : ℝ) ^ (-m) ≠ 0 :=
    zpow_ne_zero (-m) (by norm_num : (3 : ℝ) ≠ 0)
  have h3pos : (3 : ℝ) ^ m ≠ 0 :=
    zpow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0)
  field_simp [h3neg, h3pos, hW]
  rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  simp

private lemma putnam_2020_b4_orbit_recip_sum (s : ℕ → ℤ) :
    (∑ k : ZMod putnam_2020_b4_N,
      1 / putnam_2020_b4_weight (putnam_2020_b4_rot k s)) = 1 := by
  have hWne : putnam_2020_b4_weight s ≠ 0 := (putnam_2020_b4_weight_pos s).ne'
  calc
    (∑ k : ZMod putnam_2020_b4_N,
      1 / putnam_2020_b4_weight (putnam_2020_b4_rot k s))
        = ∑ k : ZMod putnam_2020_b4_N,
            (3 : ℝ) ^ (s k.val) / putnam_2020_b4_weight s := by
            apply Finset.sum_congr rfl
            intro k _
            rw [putnam_2020_b4_weight_rot]
            exact putnam_2020_b4_one_div_scaled_weight
              (s k.val) (putnam_2020_b4_weight s) hWne
    _ = (∑ k : ZMod putnam_2020_b4_N, (3 : ℝ) ^ (s k.val)) /
          putnam_2020_b4_weight s := by
            exact (Finset.sum_div Finset.univ
              (fun k : ZMod putnam_2020_b4_N => (3 : ℝ) ^ (s k.val))
              (putnam_2020_b4_weight s)).symm
    _ = 1 := by
            unfold putnam_2020_b4_weight
            field_simp [hWne]

private lemma putnam_2020_b4_abs_mod_two_succ (m : ℕ) :
    |(((m + 1) % 2 : ℕ) : ℤ) - ((m % 2 : ℕ) : ℤ)| = 1 := by
  have hsucc : (m + 1) % 2 = (m % 2 + 1) % 2 := by
    rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hsucc, hm]
    norm_num
  · rw [hsucc, hm]
    norm_num

private lemma putnam_2020_b4_altBridge_mem
    (S : Set (ℕ → ℤ))
    (hS : S = putnam_2020_b4_bridgeSet) :
    putnam_2020_b4_altBridge ∈ S := by
  have halt : putnam_2020_b4_altBridge ∈ putnam_2020_b4_bridgeSet := by
    refine ⟨?_, ?_, ?_⟩
    · simp [putnam_2020_b4_altBridge, putnam_2020_b4_N]
    · intro j hj
      simp [putnam_2020_b4_altBridge, not_lt.mpr hj]
    · intro j hjmem
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
      have hjN : j ≤ putnam_2020_b4_N := (Finset.mem_Icc.mp hjmem).2
      by_cases hjlt : j < putnam_2020_b4_N
      · have hprev : j - 1 < putnam_2020_b4_N := by omega
        have hj : j = (j - 1) + 1 := by omega
        have hval : putnam_2020_b4_altBridge j = (((j % 2 : ℕ) : ℤ)) := by
          simp [putnam_2020_b4_altBridge, hjlt]
        have hpval : putnam_2020_b4_altBridge (j - 1) =
            ((((j - 1) % 2 : ℕ) : ℤ)) := by
          simp [putnam_2020_b4_altBridge, hprev]
        rw [hval, hpval, hj]
        exact putnam_2020_b4_abs_mod_two_succ (j - 1)
      · have hjEq : j = putnam_2020_b4_N := by omega
        have hval : putnam_2020_b4_altBridge j = 0 := by
          simp [putnam_2020_b4_altBridge, hjlt]
        have hpval : putnam_2020_b4_altBridge (j - 1) = 1 := by
          rw [hjEq]
          simp [putnam_2020_b4_altBridge, putnam_2020_b4_N]
        rw [hval, hpval]
        norm_num
  simpa [hS] using halt

private lemma putnam_2020_b4_ncard_eq_card
    (S : Set (ℕ → ℤ)) [Fintype S] :
    S.ncard = Fintype.card S := by
  rw [Set.ncard_eq_toFinset_card S]
  simp

private lemma putnam_2020_b4_bridge_average
    (S : Set (ℕ → ℤ))
    (hS : S = putnam_2020_b4_bridgeSet)
    [Fintype S] :
    (∑ v : S, 1 / putnam_2020_b4_weight v.1) / (S.ncard : ℝ) =
      1 / (putnam_2020_b4_N : ℝ) := by
  classical
  let A : ℝ := ∑ v : S, 1 / putnam_2020_b4_weight v.1
  have hcardS : S.ncard = Fintype.card S := putnam_2020_b4_ncard_eq_card S
  have hnonempty : Nonempty S := ⟨⟨putnam_2020_b4_altBridge, putnam_2020_b4_altBridge_mem S hS⟩⟩
  have hcard_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hnonempty
  have hcard_ne : (Fintype.card S : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hcard_pos)
  have hNcard : Fintype.card (ZMod putnam_2020_b4_N) = putnam_2020_b4_N :=
    ZMod.card putnam_2020_b4_N
  have hNne : (putnam_2020_b4_N : ℝ) ≠ 0 := by norm_num [putnam_2020_b4_N]
  have hdouble : (putnam_2020_b4_N : ℝ) * A = (Fintype.card S : ℝ) := by
    calc
      (putnam_2020_b4_N : ℝ) * A =
          (Fintype.card (ZMod putnam_2020_b4_N) : ℝ) * A := by
            rw [hNcard]
      _ = ∑ k : ZMod putnam_2020_b4_N, A := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k : ZMod putnam_2020_b4_N,
            ∑ v : S, 1 / putnam_2020_b4_weight v.1 := by
            rfl
      _ = ∑ k : ZMod putnam_2020_b4_N,
            ∑ v : S,
              1 / putnam_2020_b4_weight ((putnam_2020_b4_rotEquiv S hS k) v).1 := by
            apply Finset.sum_congr rfl
            intro k _
            exact (Equiv.sum_comp (putnam_2020_b4_rotEquiv S hS k)
              (fun v : S => 1 / putnam_2020_b4_weight v.1)).symm
      _ = ∑ k : ZMod putnam_2020_b4_N,
            ∑ v : S, 1 / putnam_2020_b4_weight (putnam_2020_b4_rot k v.1) := by
            rfl
      _ = ∑ v : S,
            ∑ k : ZMod putnam_2020_b4_N,
              1 / putnam_2020_b4_weight (putnam_2020_b4_rot k v.1) := by
            rw [Finset.sum_comm]
      _ = ∑ v : S, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro v _
            exact putnam_2020_b4_orbit_recip_sum v.1
      _ = (Fintype.card S : ℝ) := by
            simp
  have hA : A = (Fintype.card S : ℝ) / (putnam_2020_b4_N : ℝ) := by
    rw [eq_div_iff hNne]
    simpa [mul_comm] using hdouble
  rw [hcardS]
  change A / (Fintype.card S : ℝ) = 1 / (putnam_2020_b4_N : ℝ)
  rw [hA]
  field_simp [hcard_ne, hNne]

noncomputable abbrev putnam_2020_b4_solution : ℝ := 1 / 4040
-- 1 / 4040
/--
Let $n$ be a positive integer, and let $V_n$ be the set of integer $(2n+1)$-tuples $\mathbf{v} = (s_0, s_1, \cdots, s_{2n-1}, s_{2n})$ for which $s_0 = s_{2n} = 0$ and $|s_j - s_{j-1}| = 1$ for $j=1,2,\cdots,2n$. Define \[ q(\mathbf{v}) = 1 + \sum_{j=1}^{2n-1} 3^{s_j}, \] and let $M(n)$ be the average of $\frac{1}{q(\mathbf{v})}$ over all $\mathbf{v} \in V_n$. Evaluate $M(2020)$.
-/
theorem putnam_2020_b4
(V : ℕ → Set (ℕ → ℤ))
(q : ℕ → (ℕ → ℤ) → ℝ)
(M : ℕ → ℝ)
(hV : V = fun n ↦ ({s : ℕ → ℤ | s 0 = 0 ∧ (∀ j ≥ 2 * n, s j = 0) ∧ (∀ j ∈ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}))
(hq : q = fun n s ↦ 1 + ∑ j ∈ Finset.Icc 1 (2 * n - 1), 3 ^ (s j))
(hM : M = fun n ↦ (∑' v : V n, 1 / (q n v)) / (V n).ncard)
: (M 2020 = putnam_2020_b4_solution) :=
by
  classical
  have hV2020 : V 2020 = putnam_2020_b4_bridgeSet := by
    simpa [putnam_2020_b4_bridgeSet, putnam_2020_b4_N] using congrFun hV 2020
  haveI : Finite (V 2020) := putnam_2020_b4_finite_bridge_set (V 2020) hV2020
  haveI : Fintype (V 2020) := Fintype.ofFinite (V 2020)
  have hq_weight : ∀ v : V 2020, q 2020 v = putnam_2020_b4_weight v.1 := by
    intro v
    have hv : v.1 ∈ putnam_2020_b4_bridgeSet := by
      simpa [hV2020] using v.2
    calc
      q 2020 v = 1 + ∑ j ∈ Finset.Icc 1 (putnam_2020_b4_N - 1),
          (3 : ℝ) ^ (v.1 j) := by
          rw [hq]
      _ = putnam_2020_b4_weight v.1 :=
          putnam_2020_b4_denom_eq_weight v.1 hv.1
  calc
    M 2020 = (∑' v : V 2020, 1 / (q 2020 v)) / ((V 2020).ncard : ℝ) := by
      rw [hM]
    _ = (∑ v : V 2020, 1 / (q 2020 v)) / ((V 2020).ncard : ℝ) := by
      rw [tsum_fintype]
    _ = (∑ v : V 2020, 1 / putnam_2020_b4_weight v.1) /
        ((V 2020).ncard : ℝ) := by
      have hsum :
          (∑ v : V 2020, 1 / (q 2020 v)) =
            ∑ v : V 2020, 1 / putnam_2020_b4_weight v.1 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hq_weight v]
      rw [hsum]
    _ = 1 / (putnam_2020_b4_N : ℝ) :=
        putnam_2020_b4_bridge_average (V 2020) hV2020
    _ = putnam_2020_b4_solution := by
      norm_num [putnam_2020_b4_solution, putnam_2020_b4_N]
