import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# `Submission.reflect_config`

Horizontal reflection of a valid configuration.

Reflect the board by `phi (r, c) = (r, rev c)`, the black set by
`all_black' = {p | phi p ∈ all_black}`, and every tile `[x_min, x_max] × [y_min, y_max]`
by `[x_min, x_max] × [rev y_max, rev y_min]`.  Reflection is an involution, it turns
rectangles into rectangles covering exactly the reflections of the covered cells, and
it keeps rows while reversing columns.  Hence it carries a valid configuration to a
valid configuration, keeps the one-cell-tall tiles row by row (`x_min, x_max` are
untouched) and turns the one-cell-wide tiles of column `c` into those of column
`rev c`.

Helper declarations live in `namespace Submission.Obl.reflect_config`.
-/

namespace Submission.Obl.reflect_config

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ### The reflection of the board -/

/-- Horizontal reflection of a board point: `(r, c) ↦ (r, rev c)`. -/
def reflectPoint (p : Point n) : Point n := (p.1, Fin.rev p.2)

theorem reflectPoint_fst (p : Point n) : (reflectPoint p).1 = p.1 := rfl

theorem reflectPoint_snd (p : Point n) : (reflectPoint p).2 = Fin.rev p.2 := rfl

theorem reflectPoint_involutive : Function.Involutive (reflectPoint (n := n)) := by
  intro p
  obtain ⟨r, c⟩ := p
  simp [reflectPoint]

theorem reflectPoint_injective : Function.Injective (reflectPoint (n := n)) :=
  reflectPoint_involutive.injective

theorem px_reflectPoint (p : Point n) : px (reflectPoint p) = px p := rfl

theorem py_reflectPoint (p : Point n) : py (reflectPoint p) = n - (py p + 1) := by
  obtain ⟨r, c⟩ := p
  simp [reflectPoint, py, Fin.val_rev]

/-- Membership in the reflected black set, in terms of the original one. -/
theorem mem_image_reflectPoint {B : Finset (Point n)} {p : Point n} :
    p ∈ B.image reflectPoint ↔ reflectPoint p ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rwa [← hqp, reflectPoint_involutive]
  · intro h
    exact ⟨reflectPoint p, h, reflectPoint_involutive p⟩

/-- Reflection of columns: for `y, c < n`, `n - (y + 1) = c ↔ y = n - (c + 1)`. -/
theorem rev_val_eq_iff {y c : ℕ} (hy : y < n) (hc : c < n) :
    n - (y + 1) = c ↔ y = n - (c + 1) := by
  omega

/-! ### The reflection of a tile -/

/-- The reflected box `[x_min, x_max] × [rev y_max, rev y_min]` covers `p` exactly when
the original box `[x_min, x_max] × [y_min, y_max]` covers the reflection of `p`. -/
theorem mem_box_iff (x_min x_max y_min y_max : ℕ) (hy1 : y_min ≤ y_max) (hy2 : y_max < n)
    (p : Point n) :
    (x_min ≤ px p ∧ px p ≤ x_max ∧ (Fin.rev ⟨y_max, hy2⟩).val ≤ py p ∧
        py p ≤ (Fin.rev ⟨y_min, lt_of_le_of_lt hy1 hy2⟩).val) ↔
      (x_min ≤ px p ∧ px p ≤ x_max ∧ y_min ≤ py (reflectPoint p) ∧
        py (reflectPoint p) ≤ y_max) := by
  obtain ⟨r, c⟩ := p
  simp only [px, py, reflectPoint, Fin.val_rev]
  have hc : c.val < n := c.isLt
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by omega, by omega⟩

/-- The reflected tile: `[x_min, x_max] × [y_min, y_max]` becomes
`[x_min, x_max] × [rev y_max, rev y_min]`. -/
def reflectTile {B : Finset (Point n)} (m : Matilda n B) :
    Matilda n (B.image reflectPoint) where
  x_min := m.x_min
  x_max := m.x_max
  y_min := (Fin.rev ⟨m.y_max, m.h_y_bound⟩).val
  y_max := (Fin.rev ⟨m.y_min, lt_of_le_of_lt m.h_y_le m.h_y_bound⟩).val
  h_x_le := m.h_x_le
  h_y_le := by
    simp only [Fin.val_rev]
    have hy1 := m.h_y_le
    have hy2 := m.h_y_bound
    omega
  h_x_bound := m.h_x_bound
  h_y_bound := by
    simp only [Fin.val_rev]
    have hn : 0 < n := Nat.pos_of_neZero n
    omega
  h_disjoint := by
    intro p hp hmem
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq' : m.mem q := by
      have h := (mem_box_iff m.x_min m.x_max m.y_min m.y_max m.h_y_le m.h_y_bound
        (reflectPoint q)).mp hmem
      rwa [reflectPoint_involutive] at h
    exact m.h_disjoint q hq hq'

theorem reflectTile_x_min {B : Finset (Point n)} (m : Matilda n B) :
    (reflectTile m).x_min = m.x_min := rfl

theorem reflectTile_x_max {B : Finset (Point n)} (m : Matilda n B) :
    (reflectTile m).x_max = m.x_max := rfl

theorem reflectTile_y_min {B : Finset (Point n)} (m : Matilda n B) :
    (reflectTile m).y_min = n - (m.y_max + 1) := rfl

theorem reflectTile_y_max {B : Finset (Point n)} (m : Matilda n B) :
    (reflectTile m).y_max = n - (m.y_min + 1) := rfl

/-- The reflected tile covers `p` exactly when the original tile covers the
reflection of `p`. -/
theorem mem_reflectTile {B : Finset (Point n)} (m : Matilda n B) (p : Point n) :
    (reflectTile m).mem p ↔ m.mem (reflectPoint p) := by
  obtain ⟨r, c⟩ := p
  simp only [Matilda.mem, reflectTile_x_min, reflectTile_x_max, reflectTile_y_min,
    reflectTile_y_max, reflectPoint, px, py, Fin.val_rev]
  have hc : c.val < n := c.isLt
  have hy1 := m.h_y_le
  have hy2 := m.h_y_bound
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by omega, by omega⟩

/-- The tile reflection is injective. -/
theorem reflectTile_injective {B : Finset (Point n)} :
    Function.Injective (reflectTile (B := B) (n := n)) := by
  intro m1 m2 h
  have hx1 : m1.x_min = m2.x_min := by
    have := congrArg (fun M : Matilda n (B.image reflectPoint) => M.x_min) h
    simpa only [reflectTile_x_min] using this
  have hx2 : m1.x_max = m2.x_max := by
    have := congrArg (fun M : Matilda n (B.image reflectPoint) => M.x_max) h
    simpa only [reflectTile_x_max] using this
  have hy1 : m1.y_max = m2.y_max := by
    have hb1 := m1.h_y_bound
    have hb2 := m2.h_y_bound
    have hl1 := m1.h_y_le
    have hl2 := m2.h_y_le
    have := congrArg (fun M : Matilda n (B.image reflectPoint) => M.y_min) h
    simp only [reflectTile_y_min, Fin.val_rev] at this
    omega
  have hy2 : m1.y_min = m2.y_min := by
    have hb1 := m1.h_y_bound
    have hb2 := m2.h_y_bound
    have hl1 := m1.h_y_le
    have hl2 := m2.h_y_le
    have := congrArg (fun M : Matilda n (B.image reflectPoint) => M.y_max) h
    simp only [reflectTile_y_max, Fin.val_rev] at this
    omega
  cases m1
  cases m2
  simp_all

end Submission.Obl.reflect_config

theorem Submission.reflect_config : ∀ (n : ℕ) [NeZero n], ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∃ (all_black' : Finset (Imo2025P6.Point n)) (partition' : Finset (Imo2025P6.Matilda n all_black')), Imo2025P6.IsValidConfiguration n all_black' partition' ∧ (∀ (r c : Fin n), ((r, c) ∈ all_black' ↔ (r, Fin.rev c) ∈ all_black)) ∧ (∀ (r : Fin n), (@Finset.filter (Imo2025P6.Matilda n all_black') (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition').card = (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card) ∧ (∀ (c : Fin n), (@Finset.filter (Imo2025P6.Matilda n all_black') (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition').card = (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = (Fin.rev c).val ∧ M.y_max = (Fin.rev c).val) (Classical.decPred _) partition).card) := by
  intro n inst all_black partition hvalid
  classical
  let AB : Finset (Imo2025P6.Point n) := all_black.image Submission.Obl.reflect_config.reflectPoint
  let f : Imo2025P6.Matilda n all_black → Imo2025P6.Matilda n AB :=
    fun m => Submission.Obl.reflect_config.reflectTile m
  have finj : Function.Injective f :=
    fun a b h => Submission.Obl.reflect_config.reflectTile_injective h
  obtain ⟨hcard, hrow, hcol, hcover⟩ := hvalid
  refine ⟨AB, partition.image f, ?_, ?_, ?_, ?_⟩
  · -- validity of the reflected configuration
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the reflected board has `n` black cells
      show (all_black.image Submission.Obl.reflect_config.reflectPoint).card = n
      rw [Finset.card_image_of_injective _ Submission.Obl.reflect_config.reflectPoint_injective]
      exact hcard
    · -- one black cell per row
      intro p hp q hq hpq
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hpq' : Imo2025P6.px p0 = Imo2025P6.px q0 := hpq
      rw [hrow p0 hp0 q0 hq0 hpq']
    · -- one black cell per column
      intro p hp q hq hpq
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hpy : (Fin.rev p0.2).val = (Fin.rev q0.2).val := hpq
      have h2 : p0.2 = q0.2 := Fin.rev_injective (Fin.ext hpy)
      have hpp : p0 = q0 := by
        apply hcol p0 hp0 q0 hq0
        show p0.2.val = q0.2.val
        rw [h2]
      rw [hpp]
    · -- every white cell is covered by exactly one reflected tile
      intro p hp
      have hp' : Submission.Obl.reflect_config.reflectPoint p ∉ all_black := by
        intro h
        exact hp (Submission.Obl.reflect_config.mem_image_reflectPoint.mpr h)
      obtain ⟨m0, ⟨hm0part, hm0mem⟩, huniq⟩ := hcover _ hp'
      refine ⟨f m0, ⟨Finset.mem_image.mpr ⟨m0, hm0part, rfl⟩, ?_⟩, ?_⟩
      · show (Submission.Obl.reflect_config.reflectTile m0).mem p
        rw [Submission.Obl.reflect_config.mem_reflectTile]
        exact hm0mem
      · intro m hm
        obtain ⟨hm1, hm2⟩ := hm
        obtain ⟨m1, hm1part, rfl⟩ := Finset.mem_image.mp hm1
        rw [huniq m1 ⟨hm1part, (Submission.Obl.reflect_config.mem_reflectTile m1 p).mp hm2⟩]
  · -- the black-set relation
    intro r c
    exact Submission.Obl.reflect_config.mem_image_reflectPoint
  · -- one-cell-tall tiles, row by row
    intro r
    rw [Finset.filter_congr_decidable (partition.image f)
        (fun M : Imo2025P6.Matilda n AB => M.x_min = r.val ∧ M.x_max = r.val),
      Finset.filter_congr_decidable partition
        (fun M : Imo2025P6.Matilda n all_black => M.x_min = r.val ∧ M.x_max = r.val),
      Finset.filter_image, Finset.card_image_of_injective _ finj]
    congr 1
  · -- one-cell-wide tiles, column by column
    intro c
    rw [Finset.filter_congr_decidable (partition.image f)
        (fun M : Imo2025P6.Matilda n AB => M.y_min = c.val ∧ M.y_max = c.val),
      Finset.filter_congr_decidable partition
        (fun M : Imo2025P6.Matilda n all_black =>
          M.y_min = (Fin.rev c).val ∧ M.y_max = (Fin.rev c).val),
      Finset.filter_image, Finset.card_image_of_injective _ finj]
    congr 1
    apply Finset.filter_congr
    intro m _
    have hc : c.val < n := c.isLt
    have hy1 := m.h_y_le
    have hy2 := m.h_y_bound
    simp only [f, Submission.Obl.reflect_config.reflectTile_y_min,
      Submission.Obl.reflect_config.reflectTile_y_max, Fin.val_rev]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
