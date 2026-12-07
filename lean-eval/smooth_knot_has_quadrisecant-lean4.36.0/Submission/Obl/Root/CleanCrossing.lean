import Submission.Obl.Root.DirtyLabel
import Submission.Obl.Root.RectCrossing

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.Root

private lemma dist_shear_le (c : ℝ) (p q : ℝ × ℝ) :
    dist (p.1, p.1 + p.2 + c) (q.1, q.1 + q.2 + c) ≤ 2 * dist p q := by
  have hx : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hy : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨by simpa only using hx.trans (by linarith [(dist_nonneg : 0 ≤ dist p q)]), ?_⟩
  change dist (p.1 + p.2 + c) (q.1 + q.2 + c) ≤ _
  rw [dist_add_right]
  exact (dist_add_add_le _ _ _ _).trans (by linarith)

/-- A curve with no quadrisecant has a path of clean chords across every nonempty band. -/
theorem clean_crossing (r : ℝ → Space) (hr : IsSmoothKnot r)
    (hq : ¬ HasQuadrisecant r) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < Real.pi / 2) :
    ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ b 0 - a 0 = 2 * δ ∧
      b 1 - a 1 = 2 * Real.pi - 2 * δ ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        2 * δ ≤ b τ - a τ ∧ b τ - a τ ≤ 2 * Real.pi - 2 * δ ∧
        ∀ m ∈ Set.Icc (a τ + δ) (b τ - δ), r m ∉ openSegment ℝ (r (a τ)) (r (b τ)) := by
  obtain ⟨t₀, hmax⟩ := exists_farthest (Knot.continuous hr) hr.periodic
  let W : ℝ := 3 * period
  let H : ℝ := period - 4 * δ
  have hW : 0 < W := mul_pos (by norm_num) period_pos
  have hH : 0 < H := by dsimp [H, period]; linarith
  let f : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (p.1, p.1 + p.2 + 2 * δ)
  have hf : Continuous f := continuous_fst.prodMk ((continuous_fst.add continuous_snd).add
    continuous_const)
  let K : Set (ℝ × ℝ) := Set.Icc (0, 0) (W, H) ∩ f ⁻¹' dirtySet r δ
  have hK : IsCompact K := isCompact_Icc.inter_right ((isClosed_dirtySet hr hδ).preimage hf)
  obtain ⟨η₀, hη₀, hηspec⟩ := dirtyLabel_eq_of_close_on_compact hr hq hδ hmax
    (hK.image hf) (by rintro _ ⟨p, hp, rfl⟩; exact hp.2)
  let η : ℝ := η₀ / 2
  let h : ℝ := min (η / 10) (period / 8)
  have hηpos : 0 < η := half_pos hη₀
  have hh : 0 < h := lt_min (by positivity) (by exact div_pos period_pos (by norm_num))
  have hη : 5 * h < η := by have := min_le_left (η / 10) (period / 8); dsimp [h]; linarith
  have hL : 2 * period + 4 * h < W := by
    have := min_le_right (η / 10) (period / 8)
    dsimp [h, W]
    linarith [period_pos]
  obtain ⟨N, hN⟩ := exists_nat_gt (max W H / h)
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos N
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnlarge : max W H / h < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith
  have hWh : W / n ≤ h := by
    apply (div_le_iff₀ hn').mpr
    have ht := (div_lt_iff₀ hh).mp hnlarge
    nlinarith [le_max_left W H]
  have hHh : H / n ≤ h := by
    apply (div_le_iff₀ hn').mpr
    have ht := (div_lt_iff₀ hh).mp hnlarge
    nlinarith [le_max_right W H]
  obtain ⟨γ, hγ, hγ0, hγ1, hγK⟩ := rectangle_crossing_of_label W H (2 * period) η h
    hW hH hh hη hL n hn hWh hHh K (fun p => dirtyLabel r δ t₀ (f p)) (by
      intro p hp q hq hpq
      apply hηspec _ (Set.mem_image_of_mem f hp) _ (Set.mem_image_of_mem f hq)
      have hdist := dist_shear_le (2 * δ) p q
      change dist (f p) (f q) ≤ 2 * dist p q at hdist
      dsimp [η] at hpq
      linarith) (by
      intro p hp q hq heq
      exact first_coord_sub_lt_of_dirtyLabel_eq (p := f p) (q := f q) hδ hp.2 hq.2 heq)
  let P : ℝ → unitInterval := Set.projIcc 0 1 (by norm_num)
  have hP : Continuous P := continuous_projIcc
  let a : ℝ → ℝ := fun τ => (γ (P τ)).1
  let b : ℝ → ℝ := fun τ => (γ (P τ)).1 + (γ (P τ)).2 + 2 * δ
  have hP0 : P 0 = 0 := by apply Subtype.ext; simp [P]
  have hP1 : P 1 = 1 := by apply Subtype.ext; simp [P]
  refine ⟨a, b, (hγ.comp hP).fst, ((hγ.comp hP).fst.add (hγ.comp hP).snd).add
    continuous_const, ?_, ?_, ?_⟩
  · dsimp [a, b]
    rw [hP0, hγ0]
    ring
  · dsimp [a, b]
    rw [hP1, hγ1]
    dsimp [H, period]
    ring
  · intro τ hτ
    have hrange := (hγK (P τ)).1
    have hclean := (hγK (P τ)).2
    have hband : 2 * δ ≤ b τ - a τ ∧ b τ - a τ ≤ 2 * Real.pi - 2 * δ := by
      dsimp [a, b]
      dsimp [H, period] at hrange
      constructor <;> linarith [hrange.1.2, hrange.2.2]
    refine ⟨hband.1, hband.2, ?_⟩
    intro m hm hmem
    apply hclean
    refine ⟨hrange, ?_⟩
    change f (γ (P τ)) ∈ dirtySet r δ
    refine ⟨?_, m, hm, hmem⟩
    change 2 * δ ≤ b τ - a τ ∧ b τ - a τ ≤ period - 2 * δ
    exact hband

end Submission.Obl.Root
