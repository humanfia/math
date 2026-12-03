import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Geometry
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Finite

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset
attribute [local instance] Classical.propDecidable

lemma Points.card_pos {d ε r σ : ℝ} {P Q : Finset Plane}
    (h : Points d ε r σ P Q) (hP : P.Nonempty) : (0 : ℝ) < Q.card := by
  have hp : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (99 / 100 : ℝ) * P.card) h.2.1

lemma Points.transport {d ε r σ : ℝ} {P Q : Finset Plane}
    (h : Points d ε r σ P Q) (hP : P.Nonempty) (hσ : σ = 1 ∨ σ = -1)
    (hbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    let X := Q.image (vertex σ)
    let μ := fun _ : Plane => (1 : ℝ) / Q.card
    (∀ x ∈ X, 0 ≤ μ x ∧ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1) ∧
    (∑ x ∈ X, μ x) = 1 ∧
    (∀ z R, r ≤ R → R ≤ 1 →
      ∑ x ∈ X.filter (fun x => dist x z ≤ R), μ x ≤ (r * r) ^ (-ε) * R ^ d) ∧
    (∀ (i : Fin 2 → ℤ) z R, r * r ≤ R → R ≤ r →
      ∑ x ∈ X.filter (fun x => (fun j => ⌊x j / r⌋) = i ∧ dist x z ≤ R), μ x ≤
      (r * r) ^ (-ε) * (R / r) ^ d *
        (∑ x ∈ X.filter (fun x => (fun j => ⌊x j / r⌋) = i), μ x)) := by
  classical
  intro X μ
  have hQ := h.card_pos hP
  have hinj := vertex_injective hσ
  have hcard : X.card = Q.card := card_image_of_injective _ hinj
  have hf (p : Plane → Prop) [DecidablePred p] :
      ((X.filter p).card : ℝ) = (Q.filter (fun x => p (vertex σ x))).card := by
    dsimp only [X]
    rw [filter_image, card_image_of_injective _ hinj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨by positivity, vertex_unit hσ (hbox y (h.1 hy))⟩
  · simp only [μ, sum_const, nsmul_eq_mul, mul_one_div, hcard]
    exact div_self hQ.ne'
  · intro z R hr hR
    simp only [μ, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hf]
    exact (div_le_iff₀ hQ).mpr (h.2.2.1 z R hr hR)
  · intro i z R hr hR
    simp only [μ, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hf, hf]
    have hh := h.2.2.2 i z R hr hR
    exact (div_le_div_of_nonneg_right hh hQ.le).trans_eq (by ring)

lemma angular_law {s ε r : ℝ} (P : Finset Plane)
    (T V : Plane → Finset Plane) (B : Finset ℕ)
    (hB : ∀ x ∈ P, ∀ l ∈ V x, tag (r * r) l ∈ B)
    (hV : ∀ x ∈ P, Angles s ε r (T x) (V x))
    {N : ℝ} (hN : 0 < N) (hNdef : N = ∑ x ∈ P, ((V x).card : ℝ)) :
    let ω := fun k => raw P V (tag (r * r)) k / N
    (∀ k, 0 ≤ ω k) ∧ (∑ k ∈ B, ω k) = 1 ∧
    (∀ z R, r ≤ R → R ≤ 1 →
      ∑ k ∈ B.filter (fun k => |slope (r * r) k - z| ≤ R), ω k ≤
        (r * r) ^ (-ε) * R ^ s) ∧
    (∀ (i : ℤ) z R, r * r ≤ R → R ≤ r →
      ∑ k ∈ B.filter (fun k => ⌊slope (r * r) k / r⌋ = i ∧
        |slope (r * r) k - z| ≤ R), ω k ≤
      (r * r) ^ (-ε) * (R / r) ^ s *
        (∑ k ∈ B.filter (fun k => ⌊slope (r * r) k / r⌋ = i), ω k)) := by
  classical
  intro ω
  refine ⟨fun k => div_nonneg (raw_nonneg _ _ _ _) hN.le, ?_, ?_, ?_⟩
  · dsimp only [ω]
    rw [← sum_div, sum_raw P V _ B hB, ← hNdef, div_self hN.ne']
  · intro z R hr hR
    dsimp only [ω]
    rw [← sum_div, sum_raw_filter P V _ B hB]
    apply (div_le_iff₀ hN).mpr
    rw [hNdef, mul_sum]
    exact sum_le_sum fun x hx => (hV x hx).2.2.1 z R hr hR
  · intro i z R hr hR
    dsimp only [ω]
    rw [← sum_div, ← sum_div, sum_raw_filter P V _ B hB,
      sum_raw_filter P V _ B hB]
    have hh := sum_le_sum (fun x hx => (hV x hx).2.2.2 i z R hr hR)
    rw [← mul_sum] at hh
    exact (div_le_div_of_nonneg_right hh hN.le).trans_eq (by ring)

lemma longitudinal_line {b ε r σ : ℝ} {P : Finset Plane} {m : ℕ}
    {T W : Plane → Finset Plane} (hL : Lines b ε r P m T W)
    (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) (l : Plane) (S : Finset Plane)
    (hS : S ⊆ pins P W l)
    (hretain : ((pins P W l).card : ℝ) ≤ 900 * S.card)
    (z R : ℝ) (hrR : r ≤ R) (hR1 : R ≤ 1) :
    ((S.filter (fun x => |vertex σ x 0 - z| ≤ R)).card : ℝ) ≤
      1800 * (r * r) ^ (-ε) * R ^ b * S.card := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  have hδ : 0 < r * r := mul_pos hr hr
  have hδ1 : r * r ≤ 1 := by nlinarith
  have hloss : 1 ≤ (r * r) ^ (-ε) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -ε ≤ 0 by linarith)
  have ht : ∀ x, |x 0 - σ * (2 * z - 1)| = 2 * |vertex σ x 0 - z| := by
    intro x
    have he : x 0 - σ * (2 * z - 1) = 2 * σ * (vertex σ x 0 - z) := by
      rw [vertex_zero]
      rcases hσ with rfl | rfl <;> ring
    rw [he, abs_mul, abs_mul]
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hs]
    norm_num
  have hsub : S.filter (fun x => |vertex σ x 0 - z| ≤ R) ⊆
      P.filter (fun x => l ∈ W x ∧ |x 0 - σ * (2 * z - 1)| ≤ 2 * R) := by
    intro x hx
    obtain ⟨hxS, hi⟩ := mem_filter.mp hx
    have hxW := mem_filter.mp (hS hxS)
    exact mem_filter.mpr ⟨hxW.1, hxW.2, by rw [ht]; linarith⟩
  have hcount : ((P.filter (fun x => l ∈ W x ∧
      |x 0 - σ * (2 * z - 1)| ≤ 2 * R)).card : ℝ) ≤
      (r * r) ^ (-ε) * (2 * R) ^ b * (pins P W l).card := by
    by_cases hu : l ∈ P.biUnion W
    · by_cases hsmall : 2 * R ≤ 1
      · convert! hL.2.2 l hu (σ * (2 * z - 1)) (2 * R) (by linarith) hsmall using 1
        <;> dsimp only [pins] <;> congr! 4
      · have hs : P.filter (fun x => l ∈ W x ∧
            |x 0 - σ * (2 * z - 1)| ≤ 2 * R) ⊆ pins P W l := by
          intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
        have hc : ((P.filter (fun x => l ∈ W x ∧
            |x 0 - σ * (2 * z - 1)| ≤ 2 * R)).card : ℝ) ≤ (pins P W l).card :=
          Nat.cast_le.mpr (card_le_card hs)
        have hp : 1 ≤ (2 * R) ^ b := Real.one_le_rpow (by linarith) hb
        have hf : 1 ≤ (r * r) ^ (-ε) * (2 * R) ^ b := by nlinarith
        exact hc.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (pins P W l).card])
    · have he : P.filter (fun x => l ∈ W x ∧
          |x 0 - σ * (2 * z - 1)| ≤ 2 * R) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hu (mem_biUnion.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
      rw [he, card_empty, Nat.cast_zero]
      positivity
  have hp : (2 * R) ^ b ≤ 2 * R ^ b := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
    have h2 : (2 : ℝ) ^ b ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb1
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR.le _)
  calc
    _ ≤ ((P.filter (fun x => l ∈ W x ∧
        |x 0 - σ * (2 * z - 1)| ≤ 2 * R)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (r * r) ^ (-ε) * (2 * R) ^ b * (pins P W l).card := hcount
    _ ≤ (r * r) ^ (-ε) * (2 * R ^ b) * (900 * S.card) := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
