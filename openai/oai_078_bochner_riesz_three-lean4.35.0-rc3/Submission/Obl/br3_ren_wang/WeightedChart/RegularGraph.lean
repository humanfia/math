-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/RegularGraph.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteGraph
import Submission.Obl.br3_rw_regularize
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows
import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- The actual simultaneous regularizer applied after the three weighted
layers. Its block length is chosen before the chart scale or source atoms.
Every final pair has at least K original preimages, and the product of K,
its common degree, and its point count retains a prescribed small power. -/
theorem exists_regular_chart_graph {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        mesh J n ≤ δ / 4 ∧ δ / 4 < mesh J (n - 1) ∧
      ∀ {X : Type} [DecidableEq X] (H : Finset X) (pt ln : X → Plane),
        H.Nonempty → (H.card : ℝ) ≤ δ ^ (-C) →
        (∀ y ∈ H.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ y' ∈ H.image pt, y ≠ y' → δ ≤ dist y y') →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (H.image (fun x => (pt x, ln x))) y,
          l ≠ l' → δ ≤ dist l l') →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane),
        Q.Nonempty ∧ Q ⊆ H.image pt ∧ 0 < m ∧ 0 < K ∧
        (∀ y ∈ Q, (W y).card = m ∧
          ∀ l ∈ W y, (y, l) ∈ H.image (fun x => (pt x, ln x)) ∧
            K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        δ ^ (5 * ε) * H.card ≤ 4 * K * m * (Q.card : ℝ) ∧
        (∀ y ∈ Q, Q.card * ((H.filter (fun x => pt x = y)).card : ℝ) ≤
          (4 / 3 : ℝ) * H.card) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
          (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  obtain ⟨D₁, hD₁, hD₁1, hlayer⟩ := exists_balanced_chart_graph hC hε
  obtain ⟨J, hJ, D₂, hD₂, hchoice⟩ := Submission.br3_rw_regularize ε hε
  refine ⟨J, hJ, min D₁ D₂, lt_min hD₁ hD₂,
    (min_le_left _ _).trans hD₁1, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hscale, hprev, hreg⟩ := hchoice δ hδ (hδD.trans_le (min_le_right _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro X _ H pt ln hH hcap hbox hsep hlbox hlsep
  obtain ⟨E, K, m₀, hE, hEH, hK, hm₀, hpair, hdegree, htotal, hret, hspread⟩ :=
    hlayer δ hδ (hδD.le.trans (min_le_left _ _)) H pt ln hH hcap
  let P := E.image Prod.fst
  have hP : P.Nonempty := hE.image Prod.fst
  have hPH : P ⊆ H.image pt := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨x, hx, hxe⟩ := mem_image.mp (hEH he)
    exact mem_image.mpr ⟨x, hx, congrArg Prod.fst hxe⟩
  have hrow (y : Plane) : row E y ⊆ row (H.image (fun x => (pt x, ln x))) y := by
    intro l hl
    exact (mem_row _ _ _).mpr (hEH ((mem_row E y l).mp hl))
  have hT : ∀ y ∈ P, (row E y).Nonempty ∧
      (∀ y' ∈ P, (row E y).card ≤ 2 * (row E y').card) ∧
      (∀ l ∈ row E y, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ row E y, ∀ l' ∈ row E y, l ≠ l' → δ ≤ dist l l') := by
    intro y hy
    refine ⟨row_nonempty E hy, ?_,
      (fun l hl => hlbox y (hPH hy) l (hrow y hl)),
      (fun l hl l' hl' hne => hlsep y (hPH hy) l (hrow y hl) l' (hrow y hl') hne)⟩
    intro y' hy'
    have hh := (hdegree y hy).2
    have hh' := (hdegree y' hy').1
    exact_mod_cast (hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh') (by norm_num) :
      (2 : ℝ) * m₀ ≤ 2 * (row E y').card))
  obtain ⟨Q, W, m, hQP, hQ, hQret, hm, hW, hregQ, hregW⟩ :=
    hreg (blockGrid J) (fun _ _ _ => rfl) P (row E) hP
      (fun y hy => hbox y (hPH hy))
      (fun y hy y' hy' hne => hsep y (hPH hy) y' (hPH hy') hne) hT
  obtain ⟨y₀, hy₀⟩ := hQ
  have hmret : δ ^ ε * m₀ ≤ (m : ℝ) := by
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdegree y₀ (hQP hy₀)).1)
      (Real.rpow_nonneg hδ.le ε)).trans (hW y₀ hy₀).2.2
  refine ⟨Q, m, K, W, ⟨y₀, hy₀⟩, hQP.trans hPH, hm, hK, ?_, ?_, ?_, hregQ, hregW⟩
  · intro y hy
    refine ⟨(hW y hy).2.1, ?_⟩
    intro l hl
    have he : (y, l) ∈ E := (mem_row E y l).mp ((hW y hy).1 hl)
    exact ⟨hEH he, hpair (y, l) he⟩
  · have hp : δ ^ (5 * ε) = δ ^ (2 * ε) * δ ^ (3 * ε) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    have hp₂ : δ ^ (2 * ε) = δ ^ ε * δ ^ ε := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = δ ^ (2 * ε) * (δ ^ (3 * ε) * (H.card : ℝ)) := by rw [hp]; ring
      _ ≤ δ ^ (2 * ε) * (2 * K * (E.card : ℝ)) := by gcongr
      _ ≤ δ ^ (2 * ε) * (2 * K * (2 * m₀ * (P.card : ℝ))) := by gcongr
      _ = 4 * K * (δ ^ ε * m₀) * (δ ^ ε * (P.card : ℝ)) := by rw [hp₂]; ring
      _ ≤ 4 * K * m * (Q.card : ℝ) := by gcongr
  · intro y hy
    calc
      _ ≤ P.card * ((H.filter (fun x => pt x = y)).card : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hQP)) (Nat.cast_nonneg _)
      _ ≤ (4 / 3 : ℝ) * H.card := hspread y (hQP hy)

end Submission.Obl.br3_ren_wang.WeightedChart
