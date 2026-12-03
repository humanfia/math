/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Regularization.lean`.
-/

import Submission.Lib.BR3TwoSided.Repair

namespace Submission.Lib.BR3TwoSided

/-- A small-power retained incidence subsystem can be made genuinely
two-sided again at the original exponents, with one exact common fiber size.
The returned lines and points are actual subsets of the retained subsystem. -/
theorem regularize_retained_system {s d ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ ε s d P m T → Lower ρ ε d P →
      (∀ x ∈ P, Lower ρ ε s (T x)) →
      ∀ (Q : Finset Plane) (V : Plane → Finset Plane), Q ⊆ P →
      ρ ^ ε * P.card ≤ (Q.card : ℝ) →
      (∀ x ∈ Q, V x ⊆ T x ∧ ρ ^ ε * m ≤ ((V x).card : ℝ)) →
      ∃ (Q' : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
        Q' ⊆ Q ∧ (∀ x ∈ Q', W x ⊆ V x) ∧
        ρ ^ (2 * ε) * P.card ≤ (Q'.card : ℝ) ∧ ρ ^ (2 * ε) * m ≤ (m' : ℝ) ∧
        Configuration ρ (4 * ε) s d Q' m' W ∧ Lower ρ (4 * ε) d Q' ∧
        (∀ x ∈ Q', Lower ρ (4 * ε) s (W x)) := by
  classical
  obtain ⟨N, hN, D₀, hD₀, hscales⟩ :=
    Submission.Lib.BR3TwoSided.Tree.exists_regularization_scales ε hε
  let K : ℝ := 100 * (4 * (2 : ℝ) ^ N) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := 3 * ε) (C := K) (by positivity) hK
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC hLP hLT Q V hQP hQret hV
  have hpow : 0 < ρ ^ ε := Real.rpow_pos_of_pos hρ ε
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hC.1.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hC.2.2.2.2.1
  have hQne : Q.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hpow hPpos).trans_le hQret))
  have hVT : ∀ x ∈ Q, (V x).Nonempty ∧
      (∀ l ∈ V x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ V x, ∀ l' ∈ V x, l ≠ l' → ρ ≤ dist l l') := by
    intro x hx
    have hc := hC.2.2.2.2.2 x (hQP hx)
    refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hpow hmpos).trans_le (hV x hx).2)), ?_, ?_⟩
    · exact fun l hl => hc.2.1 l ((hV x hx).1 hl)
    · exact fun l hl l' hl' hne => hc.2.2.1 l ((hV x hx).1 hl)
        l' ((hV x hx).1 hl') hne
  obtain ⟨n, hnlo, hnhi, hloss⟩ :=
    hscales ρ hρ (hρD.trans_le (min_le_left D₀ D₁))
  have hQT := Submission.Lib.BR3TwoSided.Tree.blockGrid_tree_conditions
    N n ρ hρ hnlo Q
      (fun x hx => hC.2.1 x (hQP hx))
      (fun x hx y hy hne => hC.2.2.1 x (hQP hx) y (hQP hy) hne)
  have hVTtree := fun x hx => Submission.Lib.BR3TwoSided.Tree.blockGrid_tree_conditions
    N n ρ hρ hnlo (V x) (hVT x hx).2.1 (hVT x hx).2.2
  obtain ⟨Q', W, m', hQ'Q, hQ'ne, hQ'retNat, hm', hWnat, hQ'reg, hWreg⟩ :=
    Submission.Lib.BR3TwoSided.Tree.simultaneous_tree (2 * N) n 9 (grid N)
      Q V hQne hQT (fun x hx => (hVT x hx).1) hVTtree
  have hloss' : ρ ^ ε * ((9 * (2 * (2 * N + 1) ^ 2) ^ n : ℕ) : ℝ) ≤ 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hloss
  have hQ'ret := Submission.Lib.BR3TwoSided.Tree.retention_real hpow.le hloss' hQ'retNat
  have hW (x : Plane) (hx : x ∈ Q') : W x ⊆ V x ∧ (W x).card = m' ∧
      ρ ^ ε * (V x).card ≤ (m' : ℝ) :=
    ⟨(hWnat x hx).1, (hWnat x hx).2.1,
      Submission.Lib.BR3TwoSided.Tree.retention_real hpow.le hloss' (hWnat x hx).2.2⟩
  have hQ'P : Q' ⊆ P := hQ'Q.trans hQP
  have htwopow : ρ ^ (2 * ε) = ρ ^ ε * ρ ^ ε := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hPret : ρ ^ (2 * ε) * P.card ≤ (Q'.card : ℝ) := by
    calc
      _ = ρ ^ ε * (ρ ^ ε * P.card) := by rw [htwopow]; ring
      _ ≤ ρ ^ ε * Q.card := mul_le_mul_of_nonneg_left hQret hpow.le
      _ ≤ _ := hQ'ret
  have hmret (x : Plane) (hx : x ∈ Q') : ρ ^ (2 * ε) * m ≤ (m' : ℝ) := by
    calc
      _ = ρ ^ ε * (ρ ^ ε * m) := by rw [htwopow]; ring
      _ ≤ ρ ^ ε * (V x).card :=
        mul_le_mul_of_nonneg_left (hV x (hQ'Q hx)).2 hpow.le
      _ ≤ _ := (hW x hx).2.2
  have hWsub (x : Plane) (hx : x ∈ Q') : W x ⊆ T x :=
    (hW x hx).1.trans (hV x (hQ'Q hx)).1
  have hWret (x : Plane) (hx : x ∈ Q') :
      ρ ^ (2 * ε) * (T x).card ≤ ((W x).card : ℝ) := by
    rw [(hC.2.2.2.2.2 x (hQ'P hx)).1, (hW x hx).2.1]
    exact hmret x hx
  have hbudget : 100 * (4 * (2 : ℝ) ^ N) ^ 2 * ρ ^ (4 * ε - ε) ≤ 1 := by
    simpa only [K, show 4 * ε - ε = 3 * ε by ring] using
      hsmall ρ hρ (hρD.trans_le (min_le_right D₀ D₁))
  obtain ⟨x₀, hx₀⟩ := hQ'ne
  have hQ'ne : Q'.Nonempty := ⟨x₀, hx₀⟩
  refine ⟨Q', m', W, hQ'Q, fun x hx => (hW x hx).1, hPret, hmret x₀ hx₀,
    ?_, ?_, ?_⟩
  · refine ⟨hQ'ne, fun x hx => hC.2.1 x (hQ'P hx),
      fun x hx y hy hne => hC.2.2.1 x (hQ'P hx) y (hQ'P hy) hne,
      (hC.2.2.2.1.restrict hρ hQ'P hPret).weaken hρ hρ1 (by linarith), hm', ?_⟩
    intro x hx
    have hc := hC.2.2.2.2.2 x (hQ'P hx)
    refine ⟨(hW x hx).2.1, fun l hl => hc.2.1 l (hWsub x hx hl),
      fun l hl l' hl' hne => hc.2.2.1 l (hWsub x hx hl) l' (hWsub x hx hl') hne,
      (hc.2.2.2.1.restrict hρ (hWsub x hx) (hWret x hx)).weaken hρ hρ1 (by linarith),
      fun l hl => hc.2.2.2.2 l (hWsub x hx hl)⟩
  · exact uniform_subset_lower hN hρ hρ1 hd hd2 hC.1 hC.2.2.1 hC.2.2.2.1
      hLP hQ'P hnlo hQ'reg hbudget
  · intro x hx
    have hc := hC.2.2.2.2.2 x (hQ'P hx)
    have hTne : (T x).Nonempty := Finset.card_pos.mp (by simpa [hc.1] using hC.2.2.2.2.1)
    exact uniform_subset_lower hN hρ hρ1 hs hs2 hTne hc.2.2.1 hc.2.2.2.1
      (hLT x (hQ'P hx)) (hWsub x hx) hnlo
      (fun k hk l hl l' hl' => hWreg k hk x hx x hx l hl l' hl') hbudget

end Submission.Lib.BR3TwoSided
