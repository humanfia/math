import Submission.Lib.BR3AffineGain.Moments.TwoEnds

-- Adapted from same-workspace o005, x0114 a69f754, Submission/Obl/br3_ren_wang/CoarseTwoEnds.lean.

namespace Submission.Lib.BR3AffineGain.Moments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale

/-- A union of whole fibers inherits the spatial nonconcentration of each
fiber. Centered bounds lose only a factor two in radius. -/
theorem coarsened_centered_ball_bound {α L T E : Type*}
    [DecidableEq α] [DecidableEq L] [DecidableEq T] [PseudoMetricSpace E]
    (S : Finset α) (fine : α → L) (coarse : L → T) (point : α → E)
    {δ C β : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hcount : ∀ a ∈ S, ∀ r : ℝ, δ ≤ r →
      (((S.filter (fun b => fine b = fine a)).filter
        (fun b => dist (point b) (point a) ≤ r)).card : ℝ) ≤
          C * r ^ β * (S.filter (fun b => fine b = fine a)).card)
    (t : T) (z : E) {r : ℝ} (hr : δ ≤ r) :
    (((S.filter (fun a => coarse (fine a) = t)).filter
      (fun a => dist (point a) z ≤ r)).card : ℝ) ≤
        C * (2 * r) ^ β * (S.filter (fun a => coarse (fine a) = t)).card := by
  classical
  have hr0 : 0 < r := hδ.trans_le hr
  let U := S.filter (fun a => coarse (fine a) = t)
  have hfiber (l : L) (hl : l ∈ U.image fine) :
      U.filter (fun a => fine a = l) = S.filter (fun a => fine a = l) := by
    obtain ⟨a, ha, hal⟩ := mem_image.mp hl
    have hcoarse : coarse l = t := by rw [← hal]; exact (mem_filter.mp ha).2
    ext b
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨(mem_filter.mp h.1).1, h.2⟩
    · intro h
      exact ⟨mem_filter.mpr ⟨h.1, h.2 ▸ hcoarse⟩, h.2⟩
  have hper (l : L) (hl : l ∈ U.image fine) :
      (((U.filter (fun a => fine a = l)).filter
        (fun a => dist (point a) z ≤ r)).card : ℝ) ≤
        C * (2 * r) ^ β * (U.filter (fun a => fine a = l)).card := by
    let F := U.filter (fun a => fine a = l)
    let V := F.filter (fun a => dist (point a) z ≤ r)
    by_cases hV : V.Nonempty
    · obtain ⟨a, ha⟩ := hV
      have haF : a ∈ F := (mem_filter.mp ha).1
      have haU : a ∈ U := (mem_filter.mp haF).1
      have hal : fine a = l := (mem_filter.mp haF).2
      have hsame : S.filter (fun b => fine b = fine a) = F := by
        rw [hal]
        exact (hfiber l hl).symm
      have hsub : V ⊆ F.filter (fun b => dist (point b) (point a) ≤ 2 * r) := by
        intro b hb
        refine mem_filter.mpr ⟨(mem_filter.mp hb).1, ?_⟩
        have hba := dist_triangle (point b) z (point a)
        have hbz := (mem_filter.mp hb).2
        have hza : dist z (point a) ≤ r := by simpa only [dist_comm] using (mem_filter.mp ha).2
        linarith
      have h := hcount a (mem_filter.mp haU).1 (2 * r) (by linarith)
      rw [hsame] at h
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans h
    · have he : V = ∅ := not_nonempty_iff_eq_empty.mp hV
      change (V.card : ℝ) ≤ C * (2 * r) ^ β * F.card
      rw [he, card_empty, Nat.cast_zero]
      positivity
  have hleft : ((U.filter (fun a => dist (point a) z ≤ r)).card : ℝ) =
      ∑ l ∈ U.image fine, (((U.filter (fun a => fine a = l)).filter
        (fun a => dist (point a) z ≤ r)).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise
      (s := U.filter (fun a => dist (point a) z ≤ r)) (f := fine) (t := U.image fine)
      (fun a ha => mem_image_of_mem fine (mem_filter.mp ha).1)
    have heq (l : L) : (U.filter (fun a => dist (point a) z ≤ r)).filter
        (fun a => fine a = l) = (U.filter (fun a => fine a = l)).filter
          (fun a => dist (point a) z ≤ r) := by
      ext a
      simp only [mem_filter]
      tauto
    simp_rw [heq] at h
    exact_mod_cast h
  change ((U.filter (fun a => dist (point a) z ≤ r)).card : ℝ) ≤
    C * (2 * r) ^ β * U.card
  rw [hleft]
  calc
    _ ≤ ∑ l ∈ U.image fine, C * (2 * r) ^ β * (U.filter (fun a => fine a = l)).card :=
      sum_le_sum hper
    _ = (C * (2 * r) ^ β) * ∑ l ∈ U.image fine,
        ((U.filter (fun a => fine a = l)).card : ℝ) := by rw [mul_sum]
    _ = _ := by
      congr 1
      exact_mod_cast (card_eq_sum_card_image fine U).symm

/-- Joint balancing remains valid inside an individual coarse fiber. -/
theorem balanced_fiber_of_joint {α B T : Type*}
    [DecidableEq α] [DecidableEq B] [DecidableEq T]
    (S : Finset α) (q : α → B) (t : α → T) {K : ℝ}
    (hbal : Balanced S (fun a => (q a, t a)) K) (u : T) :
    Balanced (S.filter (fun a => t a = u)) q K := by
  classical
  intro a ha b hb
  have hfiber (x : α) (hx : x ∈ S.filter (fun a => t a = u)) :
      leafFiber (S.filter (fun a => t a = u)) q x =
        leafFiber S (fun a => (q a, t a)) x := by
    ext y
    simp only [leafFiber, mem_filter, Prod.mk.injEq, (mem_filter.mp hx).2]
    tauto
  have h := hbal a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  rwa [← hfiber a ha, ← hfiber b hb] at h

/-- Fine-fiber spatial bounds and joint cell/coarse balancing give a
two-ends bound on the actual occupied coarse-cell labels. -/
theorem coarsened_cells_twoends {α L T B E : Type*}
    [DecidableEq α] [DecidableEq L] [DecidableEq T] [DecidableEq B]
    [PseudoMetricSpace E]
    (S : Finset α) (fine : α → L) (coarse : L → T) (point : α → E)
    (cell : α → B) (rep : B → E) {δ C β K e r : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (he : 0 ≤ e) (hr : δ ≤ r)
    (hcount : ∀ a ∈ S, ∀ ρ : ℝ, δ ≤ ρ →
      (((S.filter (fun b => fine b = fine a)).filter
        (fun b => dist (point b) (point a) ≤ ρ)).card : ℝ) ≤
          C * ρ ^ β * (S.filter (fun b => fine b = fine a)).card)
    (hbal : Balanced S (fun a => (cell a, coarse (fine a))) K)
    (hclose : ∀ a ∈ S, dist (point a) (rep (cell a)) ≤ e)
    (hsmall : K * C * (2 * (r + e)) ^ β ≤ 1 / 2)
    (u : T) (hU : (S.filter (fun a => coarse (fine a) = u)).Nonempty) :
    ∀ z : E,
      ((((S.filter (fun a => coarse (fine a) = u)).image cell).filter
        (fun b => dist (rep b) z ≤ r)).card : ℝ) ≤
          ((S.filter (fun a => coarse (fine a) = u)).image cell).card / 2 := by
  classical
  let U := S.filter (fun a => coarse (fine a) = u)
  have hr0 : 0 < r := hδ.trans_le hr
  have hmix (z : E) (ρ : ℝ) (hρ : δ ≤ ρ) :
      ((U.filter (fun a => dist (point a) z ≤ ρ)).card : ℝ) ≤
        (C * (2 : ℝ) ^ β) * ρ ^ β * U.card := by
    have h := coarsened_centered_ball_bound S fine coarse point hδ hC hcount u z hρ
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hδ.le.trans hρ),
      mul_assoc] using h
  have hb : Balanced U cell K := balanced_fiber_of_joint S cell
    (fun a => coarse (fine a)) hbal u
  have hcoeff : K * ((C * (2 : ℝ) ^ β) * (r + e) ^ β) ≤ 1 / 2 := by
    have heq : K * ((C * (2 : ℝ) ^ β) * (r + e) ^ β) =
        K * C * (2 * (r + e)) ^ β := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      ring
    rwa [heq]
  intro z
  have h := balanced_quantized_count U hU cell point rep hK hb he
    (fun a ha => hclose a (mem_filter.mp ha).1) hmix z r hr
  calc
    _ ≤ K * ((C * (2 : ℝ) ^ β) * (r + e) ^ β) * (U.image cell).card := h
    _ ≤ (1 / 2 : ℝ) * (U.image cell).card :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Moments
