import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.CoarseBush
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush.Select

/-!
# The zoom input of the spread-bush count

Own code (x0698). In a coarse cell `c` of side `Δ`, let `B` be a set of line cells whose
retained incidence mass is a fixed fraction of the original incidences of the cell:

  `#(P ∩ c) m ≤ M * ∑_{y ∈ Q ∩ c} #{l ∈ V y : cell l ∈ B}`.

Then the points `X0` of `Q ∩ c` with at least `m / (2M)` retained lines in `B` number at
least `#(P ∩ c) / (2M)`, and each of them meets at least `ρ^η (2Δ)^(-s) / (2M)` line cells
of `B` (one line cell holds at most `ρ^(-η) (2Δ)^s m` lines of a pencil). These are exactly
the inputs `X0`, `n0`, `ω0` of `zoom_half_bound`.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell dist_lt_of_cell_eq)

/-- The lines of one pencil in a single line cell of side `Δ`. -/
theorem pencil_cell_count_le {ρ η s Δ : ℝ} {S : Finset Plane} {m : ℕ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hρΔ : ρ ≤ 2 * Δ) (hΔ1 : 2 * Δ ≤ 1)
    (hcard : S.card = m)
    (hU : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((S.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * S.card)
    (τ : ℤ × ℤ) :
    ((S.filter (fun l => cell Δ l = τ)).card : ℝ) ≤ ρ ^ (-η) * (2 * Δ) ^ s * m := by
  classical
  by_cases hne : (S.filter (fun l => cell Δ l = τ)).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    have hl₀τ := (mem_filter.mp hl₀).2
    have hsub : S.filter (fun l => cell Δ l = τ) ⊆ S.filter (fun l => dist l l₀ ≤ 2 * Δ) := by
      intro l hl
      obtain ⟨hlS, hlτ⟩ := mem_filter.mp hl
      refine mem_filter.mpr ⟨hlS, ?_⟩
      exact (dist_lt_of_cell_eq hΔ (hlτ.trans hl₀τ.symm)).le
    calc ((S.filter (fun l => cell Δ l = τ)).card : ℝ)
        ≤ ((S.filter (fun l => dist l l₀ ≤ 2 * Δ)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ρ ^ (-η) * (2 * Δ) ^ s * S.card := hU l₀ (2 * Δ) hρΔ hΔ1
      _ = ρ ^ (-η) * (2 * Δ) ^ s * m := by rw [hcard]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity

/-- A pencil with many lines in `B` meets many line cells of `B`. -/
theorem many_cells_of_many_lines {ρ η s Δ : ℝ} {S V : Finset Plane} {m : ℕ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hρΔ : ρ ≤ 2 * Δ) (hΔ1 : 2 * Δ ≤ 1)
    (hm : 0 < m) (hcard : S.card = m) (hVS : V ⊆ S)
    (hU : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((S.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * S.card)
    (B : Finset (ℤ × ℤ)) {w : ℝ}
    (hw : w ≤ ((V.filter (fun l => cell Δ l ∈ B)).card : ℝ)) :
    w / (ρ ^ (-η) * (2 * Δ) ^ s * m) ≤
      (((S.image (cell Δ)).filter (fun τ => τ ∈ B)).card : ℝ) := by
  classical
  have hK : 0 < ρ ^ (-η) * (2 * Δ) ^ s * m := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  rw [div_le_iff₀ hK]
  set I := (S.image (cell Δ)).filter (fun τ => τ ∈ B) with hI
  have hfib : (V.filter (fun l => cell Δ l ∈ B)).card ≤
      ∑ τ ∈ I, (S.filter (fun l => cell Δ l = τ)).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro l hl
      obtain ⟨hlV, hlB⟩ := mem_filter.mp hl
      refine mem_biUnion.mpr ⟨cell Δ l, ?_, mem_filter.mpr ⟨hVS hlV, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_image.mpr ⟨l, hVS hlV, rfl⟩, hlB⟩
    · intro τ _ τ' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro l hl hl'
      exact hne ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hl').2)
  calc w ≤ ((V.filter (fun l => cell Δ l ∈ B)).card : ℝ) := hw
    _ ≤ ∑ τ ∈ I, ((S.filter (fun l => cell Δ l = τ)).card : ℝ) := by exact_mod_cast hfib
    _ ≤ ∑ τ ∈ I, ρ ^ (-η) * (2 * Δ) ^ s * m :=
        sum_le_sum (fun τ _ => pencil_cell_count_le hρ hΔ hρΔ hΔ1 hcard hU τ)
    _ = (I.card : ℝ) * (ρ ^ (-η) * (2 * Δ) ^ s * m) := by
        rw [sum_const, nsmul_eq_mul]

/-- **The rich users of a heavy part of a cell.** If the retained lines of `Q ∩ c` in `B`
carry at least `#(P ∩ c) m / M` incidences, then at least `#(P ∩ c) / (2M)` points of
`Q ∩ c` have at least `m / (2M)` retained lines in `B`. -/
theorem rich_users {Q Pc : Finset Plane} {V : Plane → Finset Plane} {m : ℕ} {M : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hQPc : Q ⊆ Pc)
    (hVm : ∀ y ∈ Q, (V y).card ≤ m) (B : Finset (ℤ × ℤ)) {Δ : ℝ}
    (hmass : (Pc.card : ℝ) * m ≤
      M * ∑ y ∈ Q, (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ)) :
    (Pc.card : ℝ) / (2 * M) ≤
      ((Q.filter (fun y => (m : ℝ) / (2 * M) ≤
        (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ))).card : ℝ) := by
  classical
  set f : Plane → ℝ := fun y => (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ) with hf
  set X0 := Q.filter (fun y => (m : ℝ) / (2 * M) ≤ f y) with hX0
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfm : ∀ y ∈ Q, f y ≤ m := by
    intro y hy
    simp only [hf]
    exact_mod_cast (card_filter_le _ _).trans (hVm y hy)
  have hsplit := sum_filter_add_sum_filter_not Q (fun y => (m : ℝ) / (2 * M) ≤ f y) f
  have h1 : ∑ y ∈ X0, f y ≤ (X0.card : ℝ) * m := by
    calc ∑ y ∈ X0, f y ≤ ∑ y ∈ X0, (m : ℝ) :=
          sum_le_sum (fun y hy => hfm y (mem_filter.mp hy).1)
      _ = (X0.card : ℝ) * m := by rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ y ∈ Q.filter (fun y => ¬ (m : ℝ) / (2 * M) ≤ f y), f y ≤
      (Q.card : ℝ) * ((m : ℝ) / (2 * M)) := by
    calc ∑ y ∈ Q.filter (fun y => ¬ (m : ℝ) / (2 * M) ≤ f y), f y
        ≤ ∑ y ∈ Q.filter (fun y => ¬ (m : ℝ) / (2 * M) ≤ f y), (m : ℝ) / (2 * M) :=
          sum_le_sum (fun y hy => (not_le.mp (mem_filter.mp hy).2).le)
      _ = ((Q.filter (fun y => ¬ (m : ℝ) / (2 * M) ≤ f y)).card : ℝ) * ((m : ℝ) / (2 * M)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q.card : ℝ) * ((m : ℝ) / (2 * M)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_le_card (filter_subset _ _)
  have hQc : (Q.card : ℝ) ≤ Pc.card := by exact_mod_cast card_le_card hQPc
  have hmass' : (Pc.card : ℝ) * m / M ≤ ∑ y ∈ Q, f y := by
    rw [div_le_iff₀ hM]; linarith
  have key : (Pc.card : ℝ) * m / (2 * M) ≤ (X0.card : ℝ) * m := by
    have e1 : (Pc.card : ℝ) * m / M = 2 * ((Pc.card : ℝ) * m / (2 * M)) := by
      field_simp
    have e2 : (Q.card : ℝ) * ((m : ℝ) / (2 * M)) ≤ (Pc.card : ℝ) * m / (2 * M) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQc hmpos.le)
        (by positivity)
    linarith
  have : (Pc.card : ℝ) / (2 * M) * m ≤ (X0.card : ℝ) * m := by
    calc (Pc.card : ℝ) / (2 * M) * m = (Pc.card : ℝ) * m / (2 * M) := by ring
      _ ≤ _ := key
  exact le_of_mul_le_mul_right this hmpos

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
