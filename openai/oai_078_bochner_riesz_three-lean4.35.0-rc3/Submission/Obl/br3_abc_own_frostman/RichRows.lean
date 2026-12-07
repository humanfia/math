import Submission.Obl.br3_abc_own_frostman.Regularity

namespace Submission.Obl.br3_abc_own_frostman

open Submission.Obl.br3_bourgain_subset_projection
open Submission.Obl.br3_bourgain_subset_projection.SP
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A relation whose first coordinates are localized in an r-ball has few
edges per projection ball. This retains the normalized Frostman exponent of B.
-/
theorem local_relation_cover_bound {δ K b c r z : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (_hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hδr : δ ≤ r)
    (A B : Finset ℝ) (H : Finset (ℝ × ℝ)) (hH : H ⊆ A.product B)
    (hAloc : ∀ x ∈ A, dist x z ≤ r)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBF : RealFiniteFrostman δ K b B)
    {m : ℕ} (centers : Fin m → ℝ)
    (hcover : Covers δ ((fun p : ℝ × ℝ => p.1 + c * p.2) '' (H : Set (ℝ × ℝ))) centers) :
    (H.card : ℝ) ≤ 12 * K * c ^ (-b) * r ^ b * B.card * m := by
  classical
  have hr : 0 < r := hδ.trans_le hδr
  have hδR : δ ≤ 2 * r / c := hδr.trans ((le_div_iff₀ hc).mpr (by nlinarith))
  have htwo : (2 : ℝ) ^ b ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb1
  have hbound (w : ℝ) :
      ((H.filter (fun p => dist (p.1 + c * p.2) w ≤ δ)).card : ℝ) ≤
        12 * K * c ^ (-b) * r ^ b * B.card := by
    let V := B.filter (fun y => dist y ((w - z) / c) ≤ 2 * r / c)
    let U (y : ℝ) := A.filter (fun x => dist (x + c * y) w ≤ δ)
    have hU (y : ℝ) : ((U y).card : ℝ) ≤ 6 := by
      have h := real_separated_affine_window hδ (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|) (U y)
        (fun x hx x' hx' hne =>
          hAsep x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1 hne)
        (a := 1) (b := c * y - w) (fun x hx => by
          have hh := (Finset.mem_filter.mp hx).2
          rw [Real.dist_eq] at hh
          have hid : 1 * x + (c * y - w) = x + c * y - w := by ring
          rw [hid]
          linarith)
      simpa using h
    have hsub : H.filter (fun p => dist (p.1 + c * p.2) w ≤ δ) ⊆
        V.biUnion (fun y => (U y).product ({y} : Finset ℝ)) := by
      intro p hp
      obtain ⟨hpH, hpw⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (hH hpH)
      have hpa := hAloc p.1 hpA
      have hpV : p.2 ∈ V := by
        apply Finset.mem_filter.mpr
        refine ⟨hpB, ?_⟩
        have hid : p.2 - (w - z) / c =
            ((p.1 + c * p.2 - w) - (p.1 - z)) / c := by field_simp; ring
        rw [Real.dist_eq, hid, abs_div, abs_of_pos hc]
        apply (div_le_div_iff_of_pos_right hc).mpr
        calc
          |(p.1 + c * p.2 - w) - (p.1 - z)| ≤
              |p.1 + c * p.2 - w| + |p.1 - z| := abs_sub _ _
          _ ≤ δ + r := by simpa only [Real.dist_eq] using add_le_add hpw hpa
          _ ≤ 2 * r := by linarith
      refine Finset.mem_biUnion.mpr ⟨p.2, hpV, Finset.mem_product.mpr ⟨?_, by simp⟩⟩
      exact Finset.mem_filter.mpr ⟨hpA, hpw⟩
    have hcard :
        ((H.filter (fun p => dist (p.1 + c * p.2) w ≤ δ)).card : ℝ) ≤
          ∑ y ∈ V, ((U y).card : ℝ) := by
      have hh : (H.filter (fun p => dist (p.1 + c * p.2) w ≤ δ)).card ≤
          ∑ y ∈ V, ((U y).product ({y} : Finset ℝ)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton,
        mul_one] at hh
      exact_mod_cast hh
    calc
      _ ≤ ∑ y ∈ V, ((U y).card : ℝ) := hcard
      _ ≤ ∑ _y ∈ V, (6 : ℝ) := Finset.sum_le_sum (fun y _ => hU y)
      _ = 6 * (V.card : ℝ) := by simp; ring
      _ ≤ 6 * (K * (2 * r / c) ^ b * B.card) := by
        exact mul_le_mul_of_nonneg_left (hBF ((w - z) / c) (2 * r / c) hδR) (by norm_num)
      _ = (6 * K * c ^ (-b) * r ^ b * B.card) * (2 : ℝ) ^ b := by
        rw [Real.div_rpow (by positivity) hc.le,
          Real.mul_rpow (by norm_num) hr.le, Real.rpow_neg hc.le]
        ring
      _ ≤ (6 * K * c ^ (-b) * r ^ b * B.card) * 2 :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = _ := by ring
  have h := Dichotomy.card_le_cover_mul_fiber_bound H
    (fun p : ℝ × ℝ => p.1 + c * p.2) hcover (fun j => hbound (centers j))
  convert h using 1 <;> ring

/-- A dense relation with small projection has many rich first-coordinate
rows which inherit b-Frostman control, even when the original A is arbitrary.
-/
theorem rich_rows_frostman {δ K L b c θ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hθ : 0 < θ)
    (A B : Finset ℝ) (H : Finset (ℝ × ℝ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hH : H ⊆ A.product B)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBF : RealFiniteFrostman δ K b B)
    (hdense : θ * A.card * B.card ≤ (H.card : ℝ))
    (hsmall : ((H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ) ≤ L * A.card) :
    ∃ X : Finset ℝ, X ⊆ A ∧ X.Nonempty ∧
      (θ / 2) * A.card ≤ (X.card : ℝ) ∧
      RealFiniteFrostman δ (48 * K * L * c ^ (-b) / θ ^ 2) b X ∧
      ∀ x ∈ X, (θ / 2) * B.card ≤ ((B.filter (fun y => (x, y) ∈ H)).card : ℝ) := by
  classical
  let deg (x : ℝ) : ℝ := (B.filter (fun y => (x, y) ∈ H)).card
  have hsum (T : Finset ℝ) :
      (((T.product B).filter (fun p => p ∈ H)).card : ℝ) = ∑ x ∈ T, deg x := by
    simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.product_eq_sprod, Finset.sum_product, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hprod : (A.product B).filter (fun p => p ∈ H) = H := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hH hp, hp⟩⟩
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  obtain ⟨X, hXA, hXsize, hXrows⟩ := finite_many_large_values A deg hBp hθ.le
    (fun x _ => ⟨Nat.cast_nonneg _, by
      dsimp only [deg]
      exact_mod_cast Finset.card_filter_le B _⟩)
    (by simpa only [← hsum A, hprod, mul_assoc, mul_left_comm, mul_comm] using hdense)
  have hX : X.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < X.card := (mul_pos (by positivity) hAp).trans_le hXsize
    exact_mod_cast hh
  obtain ⟨centers, hcover⟩ := Submission.Lib.BR3ScalarExpansion.exists_bin_cover H
    (fun p : ℝ × ℝ => p.1 + c * p.2) hδ
  refine ⟨X, hXA, hX, hXsize, ?_, hXrows⟩
  intro z r hδr
  have hr : 0 < r := hδ.trans_le hδr
  let T := X.filter (fun x => dist x z ≤ r)
  let G := (T.product B).filter (fun p => p ∈ H)
  have hG : G ⊆ T.product B := Finset.filter_subset _ _
  have hGT : G ⊆ H := by intro p hp; exact (Finset.mem_filter.mp hp).2
  have hGcover : Covers δ
      ((fun p : ℝ × ℝ => p.1 + c * p.2) '' (G : Set (ℝ × ℝ))) centers :=
    hcover.mono_set (Set.image_mono hGT)
  have hlocal := local_relation_cover_bound hδ hK hb hb1 hc hc1 hδr T B G hG
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx y hy hne => hAsep x (hXA (Finset.mem_filter.mp hx).1)
      y (hXA (Finset.mem_filter.mp hy).1) hne) hBF centers hGcover
  have hrows : (θ / 2) * B.card * (T.card : ℝ) ≤ (G.card : ℝ) := by
    rw [hsum T]
    calc
      _ = ∑ _x ∈ T, (θ / 2) * (B.card : ℝ) := by simp; ring
      _ ≤ ∑ x ∈ T, deg x :=
        Finset.sum_le_sum (fun x hx => hXrows x (Finset.mem_filter.mp hx).1)
  have hcancel : (θ / 2) * (T.card : ℝ) ≤
      12 * K * c ^ (-b) * r ^ b *
        (H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card := by
    apply (mul_le_mul_iff_left₀ hBp).mp
    convert hrows.trans hlocal using 1 <;> ring
  have hlocal' : (θ / 2) * (T.card : ℝ) ≤
      (12 * K * L * c ^ (-b) * r ^ b) * A.card := by
    apply hcancel.trans
    have hh := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 12 * K * c ^ (-b) * r ^ b by positivity)
    convert hh using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_right hlocal' (show 0 ≤ θ / 2 by positivity)
  have hsize := mul_le_mul_of_nonneg_left hXsize
    (show 0 ≤ 12 * K * L * c ^ (-b) * r ^ b by positivity)
  have hfinal : (θ ^ 2 / 4) * (T.card : ℝ) ≤
      (12 * K * L * c ^ (-b) * r ^ b) * X.card := by nlinarith only [hmul, hsize]
  have hid : (48 * K * L * c ^ (-b) / θ ^ 2) * r ^ b * (X.card : ℝ) * θ ^ 2 =
      4 * ((12 * K * L * c ^ (-b) * r ^ b) * X.card) := by field_simp; ring
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hθ)).mp
  have hscaled : (T.card : ℝ) * θ ^ 2 ≤
      (48 * K * L * c ^ (-b) / θ ^ 2) * r ^ b * X.card * θ ^ 2 := by
    rw [hid]
    nlinarith only [hfinal]
  exact hscaled

end Submission.Obl.br3_abc_own_frostman
