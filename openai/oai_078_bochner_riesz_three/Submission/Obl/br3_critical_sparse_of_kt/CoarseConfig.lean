import Submission.Obl.br3_critical_sparse_of_kt.Regular

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset

theorem residual_round_bound (N k : ℕ) (x l : Plane)
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1) :
    |roundPoint N k x 1 - roundPoint N k l 0 * roundPoint N k x 0 - roundPoint N k l 1| ≤
      |x 1 - l 0 * x 0 - l 1| + 4 * scale N k := by
  let y := roundPoint N k x
  let v := roundPoint N k l
  have hc (z : Plane) (i : Fin 2) : |z i - roundPoint N k z i| ≤ scale N k := by
    have hh := roundPoint_coordinate N k z i
    rw [abs_of_nonneg hh.1]
    exact hh.2.le
  have hy : |y 0| ≤ 1 := (roundPoint_inBox hx).1
  have heq : y 1 - v 0 * y 0 - v 1 =
      (x 1 - l 0 * x 0 - l 1) + (y 1 - x 1) + l 0 * (x 0 - y 0) +
        (l 0 - v 0) * y 0 + (l 1 - v 1) := by ring
  have h1 : |y 1 - x 1| ≤ scale N k := by simpa only [abs_sub_comm] using hc x 1
  have h2 : |l 0 * (x 0 - y 0)| ≤ scale N k := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hl.1 (abs_nonneg _)).trans (by simpa only [one_mul] using hc x 0)
  have h3 : |(l 0 - v 0) * y 0| ≤ scale N k := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (by simpa only [mul_one] using hc l 0)
  have h4 : |l 1 - v 1| ≤ scale N k := hc l 1
  change |y 1 - v 0 * y 0 - v 1| ≤ _
  rw [heq]
  have ha := abs_add_le ((x 1 - l 0 * x 0 - l 1) + (y 1 - x 1) + l 0 * (x 0 - y 0) +
    (l 0 - v 0) * y 0) (l 1 - v 1)
  have hb := abs_add_le ((x 1 - l 0 * x 0 - l 1) + (y 1 - x 1) + l 0 * (x 0 - y 0))
    ((l 0 - v 0) * y 0)
  have hd := abs_add_le ((x 1 - l 0 * x 0 - l 1) + (y 1 - x 1)) (l 0 * (x 0 - y 0))
  have he := abs_add_le (x 1 - l 0 * x 0 - l 1) (y 1 - x 1)
  linarith

theorem RegularConfig.coarsen {N n k m : ℕ} {s H B : ℝ}
    {P L : Finset Plane} {T : Plane → Finset Plane}
    (h : RegularConfig N n s H B P L T m)
    (hN : 0 < N) (hk : k < n) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hH : 0 ≤ H) (hB : 8 ≤ B) :
    ∃ (m' : ℕ) (T' : Plane → Finset Plane),
      RegularConfig N k s (9 * H) B
        (P.image (roundPoint N k)) (L.image (roundPoint N k)) T' m' := by
  classical
  let φ := roundPoint N k
  let Q := P.image φ
  have hrep : ∀ y : Plane, ∃ x : Plane, y ∈ Q → x ∈ P ∧ φ x = y := by
    intro y
    by_cases hy : y ∈ Q
    · obtain ⟨x, hx, he⟩ := mem_image.mp hy
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
    · exact ⟨0, fun hh => (hy hh).elim⟩
  choose f hf using hrep
  let T' : Plane → Finset Plane := fun y => (T (f y)).image φ
  obtain ⟨m', hm', hcard⟩ := h.family_uniform.round_card h.nonempty h.mass_pos h.card_eq hk.le
  have hfam := h.family_uniform.round h.nonempty (fun x hx => h.fiber_nonempty hx) hk.le
  refine ⟨m', T', ?_⟩
  refine {
    nonempty := h.nonempty.image φ
    mass_pos := hm'
    point_box := ?_
    line_box := ?_
    point_fine := fine_round_image N k P
    line_fine := fine_round_image N k L
    point_uniform := uniform_round_image h.point_uniform hk.le
    line_uniform := uniform_round_image h.line_uniform hk.le
    family_uniform := ?_
    card_eq := ?_
    subset := ?_
    point_counts := counts_round_image h.nonempty h.point_uniform hk.le
      (by linarith) (by linarith) hH h.point_counts
    fiber_counts := ?_
    incident := ?_ }
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact roundPoint_inBox (h.point_box x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact roundPoint_inBox (h.line_box x hx)
  · intro j hj x hx y hy l hl l' hl'
    exact hfam j hj (f x) (hf x hx).1 (f y) (hf y hy).1 l hl l' hl'
  · intro y hy
    exact hcard (f y) (hf y hy).1
  · intro y hy
    exact image_subset_image (h.subset (f y) (hf y hy).1)
  · intro y hy
    exact counts_round_image (h.fiber_nonempty (hf y hy).1)
      (h.family_uniform.uniform (hf y hy).1) hk.le hs (by linarith) hH
      (h.fiber_counts (f y) (hf y hy).1)
  · intro y hy v hv
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    have hx := (hf y hy).1
    have hxl := h.incident (f y) hx l hl
    have hline := h.line_box l (h.subset (f y) hx hl)
    have hround := residual_round_bound N k (f y) l (h.point_box (f y) hx) hline
    have he : roundPoint N k (f y) = y := (hf y hy).2
    rw [he] at hround
    have hgap := scale_gap hN hk
    have hδ := scale_pos N n
    have hR := scale_pos N k
    change |y 1 - roundPoint N k l 0 * y 0 - roundPoint N k l 1| ≤ _
    nlinarith

end Submission.Obl.br3_critical_sparse_of_kt
