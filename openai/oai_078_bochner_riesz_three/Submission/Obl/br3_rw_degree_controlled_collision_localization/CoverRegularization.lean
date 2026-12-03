import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided

/-- Simultaneous regularization when lower bounds are available as source
covering estimates. The input pencils may have different sizes. -/
theorem regularize_cover_system {s d ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → δ ≤ 1 →
      ∀ (P : Finset Plane) (V : Plane → Finset Plane),
      P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) →
      Upper δ ε d P →
      (P.card : ℝ) ≤ δ ^ (-ε) * δ ^ (-d) →
      (∀ r : ℝ, δ ≤ r → r ≤ 1 →
        ((P.image (cells r)).card : ℝ) * r ^ d ≤ δ ^ (-ε)) →
      (∀ x ∈ P, (V x).Nonempty ∧
        (∀ l ∈ V x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
        (∀ l ∈ V x, ∀ l' ∈ V x, l ≠ l' → δ ≤ dist l l') ∧
        Upper δ ε s (V x) ∧
        ((V x).card : ℝ) ≤ δ ^ (-ε) * δ ^ (-s) ∧
        (∀ r : ℝ, δ ≤ r → r ≤ 1 →
          (((V x).image (cells r)).card : ℝ) * r ^ s ≤ δ ^ (-ε)) ∧
        (∀ l ∈ V x, |x 1 - l 0 * x 0 - l 1| ≤ δ)) →
      ∃ (Q : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Q ⊆ P ∧ (∀ x ∈ Q, T x ⊆ V x) ∧
        δ ^ ε * P.card ≤ (Q.card : ℝ) ∧
        (∀ x ∈ Q, δ ^ ε * (V x).card ≤ (m : ℝ)) ∧
        ExactConfiguration δ (2 * ε) s d Q m T ∧
        LowerPopulation δ (2 * ε) d Q ∧
        (∀ x ∈ Q, LowerPopulation δ (2 * ε) s (T x)) := by
  classical
  obtain ⟨N, hN, D₀, hD₀, hscales⟩ := Tree.exists_regularization_scales ε hε
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε) (C := (4 * (2 : ℝ) ^ N) ^ 2) hε (by positivity)
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro δ hδ hδD hδ1 P V hP hbox hsep hU hcard hcover hV
  obtain ⟨n, hnlo, hnhi, hloss⟩ := hscales δ hδ (hδD.trans_le (min_le_left _ _))
  obtain ⟨Q, T, m, hQP, hQ, hret, hm, hT, hQreg, hTreg⟩ :=
    Tree.simultaneous_tree (2 * N) n 9 (grid N) P V hP
      (Tree.blockGrid_tree_conditions N n δ hδ hnlo P hbox hsep)
      (fun x hx => (hV x hx).1)
      (fun x hx => Tree.blockGrid_tree_conditions N n δ hδ hnlo (V x)
        (hV x hx).2.1 (hV x hx).2.2.1)
  have hloss' : δ ^ ε * ((9 * (2 * (2 * N + 1) ^ 2) ^ n : ℕ) : ℝ) ≤ 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hloss
  have hQret := Tree.retention_real (Real.rpow_nonneg hδ.le ε) hloss' hret
  have hTret (x : Plane) (hx : x ∈ Q) :
      δ ^ ε * (V x).card ≤ (m : ℝ) :=
    Tree.retention_real (Real.rpow_nonneg hδ.le ε) hloss' (hT x hx).2.2
  have hbudget : δ ^ (-ε) * (4 * (2 : ℝ) ^ N) ^ 2 * δ ^ (2 * ε) ≤ 1 := by
    have he : δ ^ (-ε) * δ ^ (2 * ε) = δ ^ ε := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = (4 * (2 : ℝ) ^ N) ^ 2 * (δ ^ (-ε) * δ ^ (2 * ε)) := by ring
      _ = (4 * (2 : ℝ) ^ N) ^ 2 * δ ^ ε := by rw [he]
      _ ≤ 1 := hsmall δ hδ (hδD.trans_le (min_le_right _ _))
  have hcoverQ (r : ℝ) (hδr : δ ≤ r) (hr1 : r ≤ 1) :
      ((Q.image (cells r)).card : ℝ) * r ^ d ≤ δ ^ (-ε) := by
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hQP)))
      (Real.rpow_nonneg (hδ.le.trans hδr) d)).trans (hcover r hδr hr1)
  refine ⟨Q, m, T, hQP, fun x hx => (hT x hx).1, hQret, hTret, ?_, ?_, ?_⟩
  · refine ⟨hQ, fun x hx => hbox x (hQP hx),
      fun x hx y hy hxy => hsep x (hQP hx) y (hQP hy) hxy, ?_, hm, ?_⟩
    · simpa only [show ε + ε = 2 * ε by ring] using hU.restrict hδ hQP hQret
    · intro x hx
      have hv := hV x (hQP hx)
      have ht := hT x hx
      refine ⟨ht.2.1, fun l hl => hv.2.1 l (ht.1 hl),
        fun l hl l' hl' hll' => hv.2.2.1 l (ht.1 hl) l' (ht.1 hl') hll', ?_,
        fun l hl => hv.2.2.2.2.2.2 l (ht.1 hl)⟩
      have hr : δ ^ ε * (V x).card ≤ ((T x).card : ℝ) := by
        rw [ht.2.1]
        exact hTret x hx
      simpa only [show ε + ε = 2 * ε by ring] using hv.2.2.2.1.restrict hδ ht.1 hr
  · exact lower_of_uniform_cover_counts hN hδ hd hd2
      (Real.rpow_nonneg hδ.le (-ε))
      ((Nat.cast_le.mpr (Finset.card_le_card hQP)).trans hcard)
      hnlo hQreg
      (fun k hk hδmesh => hcoverQ _ hδmesh (Finite.scale_le_one N k)) hbudget
  · intro x hx
    have hv := hV x (hQP hx)
    have ht := hT x hx
    apply lower_of_uniform_cover_counts hN hδ hs hs2
      (Real.rpow_nonneg hδ.le (-ε))
      ((Nat.cast_le.mpr (Finset.card_le_card ht.1)).trans hv.2.2.2.2.1)
      hnlo (fun k hk l hl l' hl' => hTreg k hk x hx x hx l hl l' hl') ?_ hbudget
    intro k hk hδmesh
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image ht.1)))
      (Real.rpow_nonneg (Finite.scale_pos N k).le s)).trans
      (hv.2.2.2.2.2.1 _ hδmesh (Finite.scale_le_one N k))

end Submission.Obl.br3_rw_degree_controlled_collision_localization
