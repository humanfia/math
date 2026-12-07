-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/LabelPivot.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.ParentWitnesses
import Submission.Obl.k4_contact_time_rate_rigidity.Geometry

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model

open Set MeasureTheory Filter
open Submission.Lib.K4ContactNormalization

variable {α : Type*} [MeasurableSpace α] (p : Model α)

/-- Close original incidences put the witness line close to the same
horizontal point at the common target time. -/
theorem witness_major_at_target {k : ℕ} {u w : α × ℝ} {δ : ℝ}
    (hw : p.GoodPoint k w) (hclose : ‖p.base k w - p.base k u‖ ≤ δ) :
    |p.x k w.1 u.2 1 - p.x k u.1 u.2 1| ≤ (1 + p.K k) * δ := by
  have ht : |w.2 - u.2| ≤ δ := by
    have h := (norm_le_pi_norm (p.base k w - p.base k u) (0 : Fin 3)).trans hclose
    simpa [base] using h
  have hZ : |p.x k w.1 w.2 1 - p.x k u.1 u.2 1| ≤ δ := by
    have h := (norm_le_pi_norm (p.base k w - p.base k u) (1 : Fin 3)).trans hclose
    simpa [base] using h
  calc
    _ = |(p.x k w.1 w.2 1 - p.x k u.1 u.2 1) + (u.2 - w.2) * p.b k w.1 3| := by
      congr 1
      simp [x, point]
      ring
    _ ≤ |p.x k w.1 w.2 1 - p.x k u.1 u.2 1| +
        |u.2 - w.2| * |p.b k w.1 3| := by
      simpa only [abs_mul] using abs_add_le
        (p.x k w.1 w.2 1 - p.x k u.1 u.2 1) ((u.2 - w.2) * p.b k w.1 3)
    _ ≤ δ + δ * p.K k := by
      exact add_le_add hZ (mul_le_mul (by simpa only [abs_sub_comm] using ht)
        hw.velocity (abs_nonneg _) (le_trans (abs_nonneg _) ht))
    _ = (1 + p.K k) * δ := by ring

/-- The true shallow pivot is close to the target incidence time. -/
theorem pivot_at_parent_incidence (hp : p.Valid) {k : ℕ} {s t v : ℝ}
    (hlabels : ∀ i, p.Label k s i)
    (hBA : ∀ i, p.B k s i ⊆ p.A k s i)
    (hnear : p.ParentNearbyVelocities k s t v) :
    ∀ᵐ u ∂p.μ k, ∀ i : Fin (p.n k s), u.1 ∈ p.B k s i → u.2 ∈ p.I k s i →
      |u.2 - p.c k s i 4| ≤
        (12 * (1 + p.K k) * p.K k ^ 2 * p.q k t +
          2 * (1 + p.K k) * p.g k s + 2 * p.N k ^ (-p.e₀)) / p.N k ^ (-v) := by
  filter_upwards [hnear] with u hu
  intro i hui huti
  obtain ⟨_, w, hw, hsep⟩ := hu i hui huti
  have hpos : 0 < p.N k ^ (-v) := Real.rpow_pos_of_pos (Valid.N_pos p hp k) _
  have hg : 0 ≤ p.g k s := (Valid.g_pos p hp k s).le
  have hrows (e : Fin 3) :
      |p.b k (w e).1 4 - p.c k s i 3 - p.c k s i 4 * p.b k (w e).1 3| ≤
        (1 + p.K k) * p.g k s := by
    have h := ((hlabels i).2.2.2.2.2.1 (w e).1 (hBA i (hw e).1) (w e).2 (hw e).2.1).2.2
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : p.K k ≤ 1 + p.K k) hg)
  have hz (e : Fin 3) :
      |p.b k (w e).1 0 + u.2 * p.b k (w e).1 3 - p.x k u.1 u.2 1| ≤
        (1 + p.K k) * (6 * p.K k ^ 2 * p.q k t) := by
    simpa [x, point] using
      witness_major_at_target p (hw e).2.2.1 (hw e).2.2.2.2
  have h := Submission.Obl.k4_contact_time_rate_rigidity.pivot_bound
    hpos (hsep 0 1 (by decide)).le (hw 0).2.2.1.contact (hw 1).2.2.1.contact
    (hrows 0) (hrows 1) (hz 0) (hz 1)
  convert h using 1; ring

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model

open Set MeasureTheory Filter

variable {α : Type*} [MeasurableSpace α] (p : Model α)

/-- Positive original assignment mass propagates one almost-everywhere
pivot estimate to the whole time block of every true label. -/
theorem pivot_on_parent_block (hp : p.Valid) {k : ℕ} {s t v : ℝ}
    (hlabels : ∀ i, p.Label k s i)
    (hBA : ∀ i, p.B k s i ⊆ p.A k s i)
    (hnear : p.ParentNearbyVelocities k s t v) :
    ∀ (i : Fin (p.n k s)) (τ : ℝ), τ ∈ p.I k s i →
      |τ - p.c k s i 4| ≤ p.q k s +
        (12 * (1 + p.K k) * p.K k ^ 2 * p.q k t +
          2 * (1 + p.K k) * p.g k s + 2 * p.N k ^ (-p.e₀)) / p.N k ^ (-v) := by
  let G : Set (α × ℝ) := {u | ∀ i : Fin (p.n k s),
    u.1 ∈ p.B k s i → u.2 ∈ p.I k s i →
      |u.2 - p.c k s i 4| ≤
        (12 * (1 + p.K k) * p.K k ^ 2 * p.q k t +
          2 * (1 + p.K k) * p.g k s + 2 * p.N k ^ (-p.e₀)) / p.N k ^ (-v)}
  have hG : ∀ᵐ u ∂p.μ k, u ∈ G := pivot_at_parent_incidence p hp hlabels hBA hnear
  intro i τ hτ
  have hmass : 0 < p.μ k ((p.B k s i ×ˢ p.I k s i) ∩ G) := by
    rw [measure_inter_conull (ae_iff.mp hG)]
    exact label_incidence_pos p hp (hlabels i)
  obtain ⟨u, hui, huG⟩ := nonempty_of_measure_ne_zero hmass.ne'
  exact (abs_sub_le τ u.2 (p.c k s i 4)).trans
    (add_le_add (I_time_distance p hτ hui.2) (huG i hui.1 hui.2))

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model
