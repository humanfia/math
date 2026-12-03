import Submission.Obl.br3_abc_own_frostman.RichRows

namespace Submission.Obl.br3_abc_own_frostman

open Submission.Obl.br3_bourgain_subset_projection
open Submission.Obl.br3_bourgain_subset_projection.SP
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- From bad dense relations at a whole family of slopes, select a common
Frostman first-coordinate set and retain a positive proportion of the slopes.
The retained relations are still dense, with explicit polynomial losses.
-/
theorem common_frostman_rows {δ K L b q θ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hq : 0 < q) (hθ : 0 < θ)
    (A B C : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hCbox : ∀ c ∈ C, q ≤ c ∧ c ≤ 1)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBF : RealFiniteFrostman δ K b B)
    (hbad : ∀ c ∈ C, ∃ H : Finset (ℝ × ℝ), H ⊆ A.product B ∧
      θ * A.card * B.card ≤ (H.card : ℝ) ∧
      ((H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ) ≤ L * A.card) :
    ∃ X S : Finset ℝ, X ⊆ A ∧ X.Nonempty ∧
      (θ / 2) * A.card ≤ (X.card : ℝ) ∧
      RealFiniteFrostman δ (48 * K * L * q ^ (-b) / θ ^ 2) b X ∧
      S ⊆ C ∧ S.Nonempty ∧ (θ ^ 2 / 8) * C.card ≤ (S.card : ℝ) ∧
      ∀ c ∈ S, ∃ G : Finset (ℝ × ℝ), G ⊆ X.product B ∧
        (θ ^ 3 / 16) * X.card * B.card ≤ (G.card : ℝ) ∧
        ((G.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ) ≤
          (2 * L / θ) * X.card := by
  classical
  letI : Nonempty C := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  choose H hH hHlarge hHsmall using (fun c : C => hbad c c.2)
  have hrows (c : C) := rich_rows_frostman hδ hK hL hb hb1
    (hq.trans_le (hCbox c c.2).1) (hCbox c c.2).2 hθ A B (H c) hA hB
    (hH c) hAsep hBF (hHlarge c) (hHsmall c)
  choose X hXA hXne hXsize hXF hXrows using hrows
  obtain ⟨a, U, hU, hUsize, hoverlap⟩ :=
    popular_family_intersections X A (by positivity : 0 < θ / 2) hA hXA hXsize
  let S := U.image (fun c : C => (c : ℝ))
  have hSC : S ⊆ C := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    exact u.2
  have hSne : S.Nonempty := hU.image _
  have hSsize : (θ ^ 2 / 8) * (C.card : ℝ) ≤ (S.card : ℝ) := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe] at hUsize
    convert hUsize using 1 <;> ring
  have hpow : (a : ℝ) ^ (-b) ≤ q ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hq (hCbox a a.2).1 (by linarith)
  have hXFa : RealFiniteFrostman δ (48 * K * L * q ^ (-b) / θ ^ 2) b (X a) :=
    (hXF a).weaken hδ (by gcongr)
  refine ⟨X a, S, hXA a, hXne a, hXsize a, hXFa, hSC, hSne, hSsize, ?_⟩
  intro c hc
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
  let W := X a ∩ X u
  let G := (W.product B).filter (fun p => p ∈ H u)
  have hGW : G ⊆ W.product B := Finset.filter_subset _ _
  have hGH : G ⊆ H u := by intro p hp; exact (Finset.mem_filter.mp hp).2
  have hGX : G ⊆ (X a).product B := by
    intro p hp
    have hh := Finset.mem_product.mp (hGW hp)
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hh.1).1, hh.2⟩
  have hWsize : (θ ^ 2 / 8) * ((X a).card : ℝ) ≤ (W.card : ℝ) := by
    have hXa : ((X a).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card (hXA a)
    calc
      _ ≤ (θ ^ 2 / 8) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hXa (by positivity)
      _ = ((θ / 2) ^ 2 / 2) * (A.card : ℝ) := by ring
      _ ≤ _ := hoverlap u hu
  have hGsize : (θ / 2) * B.card * (W.card : ℝ) ≤ (G.card : ℝ) := by
    have heq : (G.card : ℝ) =
        ∑ x ∈ W, ((B.filter (fun y => (x, y) ∈ H u)).card : ℝ) := by
      simp only [G, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.product_eq_sprod, Finset.sum_product, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    calc
      _ = ∑ _x ∈ W, (θ / 2) * (B.card : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hXrows u x (Finset.mem_inter.mp hx).2)
  have hGlarge : (θ ^ 3 / 16) * (X a).card * B.card ≤ (G.card : ℝ) := by
    calc
      _ = ((θ / 2) * (B.card : ℝ)) * ((θ ^ 2 / 8) * (X a).card) := by ring
      _ ≤ ((θ / 2) * (B.card : ℝ)) * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_left hWsize (by positivity)
      _ ≤ _ := hGsize
  have hAc : (A.card : ℝ) ≤ (2 * (X a).card) / θ :=
    (le_div_iff₀ hθ).mpr (by nlinarith [hXsize a])
  refine ⟨G, hGX, hGlarge, ?_⟩
  calc
    _ ≤ (((H u).image (fun p => ⌊(p.1 + (u : ℝ) * p.2) / δ⌋)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hGH)
    _ ≤ L * A.card := hHsmall u
    _ ≤ L * ((2 * (X a).card) / θ) := mul_le_mul_of_nonneg_left hAc hL
    _ = _ := by ring

end Submission.Obl.br3_abc_own_frostman
