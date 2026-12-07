import Submission.Obl.br3_critical_sparse_of_kt.Coarsening

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset

def FamilyUniform (N n : ℕ) (P : Finset Plane) (T : Plane → Finset Plane) : Prop := by
  classical
  exact ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
    ((T x).filter (fun z => cell N k z = cell N k l)).card =
      ((T y).filter (fun z => cell N k z = cell N k l')).card

theorem FamilyUniform.uniform {N n : ℕ} {P : Finset Plane} {T : Plane → Finset Plane}
    (h : FamilyUniform N n P T) {x : Plane} (hx : x ∈ P) : Uniform N n (T x) :=
  fun k hk l hl l' hl' => h k hk x hx x hx l hl l' hl'

theorem FamilyUniform.mass {N n k : ℕ} {P : Finset Plane} {T : Plane → Finset Plane}
    (h : FamilyUniform N n P T) (hP : P.Nonempty)
    (hT : ∀ x ∈ P, (T x).Nonempty) (hk : k ≤ n) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ P, ∀ y ∈ (T x).image (roundPoint N k),
      ((T x).filter (fun z => roundPoint N k z = y)).card = M := by
  classical
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hT a ha
  let M := ((T a).filter (fun z => cell N k z = cell N k b)).card
  have hM : 0 < M := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
  refine ⟨M, hM, ?_⟩
  intro x hx y hy
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
  simpa only [roundPoint_eq_iff] using h k hk x hx a ha l hl b hb

theorem FamilyUniform.round {N n k : ℕ} {P : Finset Plane} {T : Plane → Finset Plane}
    (h : FamilyUniform N n P T) (hP : P.Nonempty)
    (hT : ∀ x ∈ P, (T x).Nonempty) (hk : k ≤ n) :
    FamilyUniform N k P (fun x => (T x).image (roundPoint N k)) := by
  classical
  obtain ⟨M, hM, hm⟩ := h.mass hP hT hk
  intro j hj x hx y hy a' ha' b' hb'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
  have hcount (x : Plane) (hx : x ∈ P) (z : Plane) :
      ((T x).filter (fun t => cell N j t = cell N j z)).card =
        (((T x).image (roundPoint N k)).filter
          (fun t => cell N j t = cell N j z)).card * M := by
    simpa only [cell_roundPoint N j k hj] using
      filter_image_card_mul (T x) (roundPoint N k)
        (fun t => cell N j t = cell N j z) M (hm x hx)
  rw [cell_roundPoint N j k hj, cell_roundPoint N j k hj]
  apply Nat.eq_of_mul_eq_mul_right hM
  rw [← hcount x hx a, ← hcount y hy b]
  exact h j (hj.trans hk) x hx y hy a ha b hb

theorem FamilyUniform.round_card {N n k m : ℕ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : FamilyUniform N n P T)
    (hP : P.Nonempty) (hm : 0 < m) (hc : ∀ x ∈ P, (T x).card = m) (hk : k ≤ n) :
    ∃ m' : ℕ, 0 < m' ∧ ∀ x ∈ P, ((T x).image (roundPoint N k)).card = m' := by
  classical
  have hT : ∀ x ∈ P, (T x).Nonempty := fun x hx => card_pos.mp (by rw [hc x hx]; exact hm)
  obtain ⟨M, hM, hmass⟩ := h.mass hP hT hk
  obtain ⟨a, ha⟩ := hP
  let m' := ((T a).image (roundPoint N k)).card
  refine ⟨m', card_pos.mpr ((hT a ha).image _), ?_⟩
  intro x hx
  apply Nat.eq_of_mul_eq_mul_right hM
  rw [← image_card_mul (T x) (roundPoint N k) M (hmass x hx),
    ← image_card_mul (T a) (roundPoint N k) M (hmass a ha), hc x hx, hc a ha]

structure RegularConfig (N n : ℕ) (s H B : ℝ)
    (P L : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) : Prop where
  nonempty : P.Nonempty
  mass_pos : 0 < m
  point_box : InBox P
  line_box : InBox L
  point_fine : Fine N n P
  line_fine : Fine N n L
  point_uniform : Uniform N n P
  line_uniform : Uniform N n L
  family_uniform : FamilyUniform N n P T
  card_eq : ∀ x ∈ P, (T x).card = m
  subset : ∀ x ∈ P, T x ⊆ L
  point_counts : Counts (scale N n) (2 - s) H P
  fiber_counts : ∀ x ∈ P, Counts (scale N n) s H (T x)
  incident : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ B * scale N n

theorem RegularConfig.fiber_nonempty {N n m : ℕ} {s H B : ℝ}
    {P L : Finset Plane} {T : Plane → Finset Plane}
    (h : RegularConfig N n s H B P L T m) {x : Plane} (hx : x ∈ P) : (T x).Nonempty := by
  apply card_pos.mp
  rw [h.card_eq x hx]
  exact h.mass_pos

theorem RegularConfig.line_nonempty {N n m : ℕ} {s H B : ℝ}
    {P L : Finset Plane} {T : Plane → Finset Plane}
    (h : RegularConfig N n s H B P L T m) : L.Nonempty := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact (h.fiber_nonempty hx).mono (h.subset x hx)

end Submission.Obl.br3_critical_sparse_of_kt
