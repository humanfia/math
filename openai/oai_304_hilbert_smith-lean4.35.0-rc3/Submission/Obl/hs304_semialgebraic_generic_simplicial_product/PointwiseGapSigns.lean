import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootBandSigns
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.DuplicatedStackSupports

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

namespace RootBandSigns

private theorem ne_zero_between_bounded_roots {k : ℕ}
    (r : Fin (k + 2) → ℝ) (hr : Monotone r) (g : ℝ → ℝ)
    (hcover : ∀ t, r 0 ≤ t → t ≤ r (Fin.last (k + 1)) → g t = 0 → ∃ i, t = r i)
    (j : Fin (k + 1)) (t : ℝ) (hlt : r j.castSucc < t) (htu : t < r j.succ) :
    g t ≠ 0 := by
  intro ht
  have hlo : r 0 ≤ t := (hr (Fin.zero_le _)).trans hlt.le
  have hhi : t ≤ r (Fin.last (k + 1)) := htu.le.trans (hr (Fin.le_last _))
  obtain ⟨i, hti⟩ := hcover t hlo hhi ht
  by_cases hij : i ≤ j.castSucc
  · have hh : r i ≤ r j.castSucc := hr hij
    rw [← hti] at hh
    exact (not_lt_of_ge hh) hlt
  · have hji : j.succ ≤ i := by
      change j.val + 1 ≤ i.val
      have hh : ¬i.val ≤ j.val := hij
      omega
    have hh : r j.succ ≤ r i := hr hji
    rw [← hti] at hh
    exact (not_lt_of_ge hh) htu

/-- Pointwise BOUNDED root coverage suffices for gap constancy. A test
may vanish identically on some fibres, and no incidence data is fixed across
different base points. -/
theorem pointwise_gap_membership_iff_of_bounded_zeros
    {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ))
    (hzero : ∀ x i, (∀ t, g i (x, t) = 0) ∨
      (∀ t, r 0 x ≤ t → t ≤ r (Fin.last (k + 1)) x →
        g i (x, t) = 0 → ∃ l, t = r l x))
    (S : Set (X × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (x : X) (j : Fin (k + 1)) (a b : ℝ)
    (hla : r j.castSucc x < a) (hau : a < r j.succ x)
    (hlb : r j.castSucc x < b) (hbu : b < r j.succ x) :
    (x, a) ∈ S ↔ (x, b) ∈ S := by
  apply hS
  intro i
  let G := Ioo (r j.castSucc x) (r j.succ x)
  let : PreconnectedSpace G := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hz (s t : G) : g i (x, s.val) = 0 ↔ g i (x, t.val) = 0 := by
    rcases hzero x i with hi | hi
    · simp only [hi]
    · exact iff_of_false
        (ne_zero_between_bounded_roots (fun l => r l x) (hr x) (fun t => g i (x, t)) hi
          j s.val s.property.1 s.property.2)
        (ne_zero_between_bounded_roots (fun l => r l x) (hr x) (fun t => g i (x, t)) hi
          j t.val t.property.1 t.property.2)
  exact positive_iff_of_constant_zero_set (fun t : G => g i (x, t.val))
    ((g i).continuous.comp (continuous_const.prodMk continuous_subtype_val)) hz
    ⟨a, hla, hau⟩ ⟨b, hlb, hbu⟩

/-- The earlier unbounded-coverage interface follows by restricting its
coverage premise to the sentinel interval. -/
theorem pointwise_gap_membership_iff {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ))
    (hzero : ∀ x i, (∀ t, g i (x, t) = 0) ∨
      (∀ t, g i (x, t) = 0 → ∃ l, t = r l x))
    (S : Set (X × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (x : X) (j : Fin (k + 1)) (a b : ℝ)
    (hla : r j.castSucc x < a) (hau : a < r j.succ x)
    (hlb : r j.castSucc x < b) (hbu : b < r j.succ x) :
    (x, a) ∈ S ↔ (x, b) ∈ S := by
  apply pointwise_gap_membership_iff_of_bounded_zeros r hr g _ S hS x j a b hla hau hlb hbu
  intro x i
  rcases hzero x i with hi | hi
  · exact Or.inl hi
  · exact Or.inr (fun t _ _ ht => hi t ht)

/-- The exact closed-band representation needs zero coverage only on the
interval between the two sentinel sections. -/
theorem closed_set_eq_duplicated_bands_of_bounded_zeros
    {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ))
    (hzero : ∀ x i, (∀ t, g i (x, t) = 0) ∨
      (∀ t, r 0 x ≤ t → t ≤ r (Fin.last (k + 1)) x →
        g i (x, t) = 0 → ∃ l, t = r l x))
    (S : Set (X × ℝ)) (hclosed : IsClosed S)
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (hbound : ∀ x t, (x, t) ∈ S → r 0 x ≤ t ∧ t ≤ r (Fin.last (k + 1)) x) :
    S = {z | ∃ j : Fin ((2 * k + 2) + 1),
      z.1 ∈ BandSupports.entire S (BandSupports.duplicate r j.castSucc)
        (BandSupports.duplicate r j.succ) ∧
      z ∈ closedBand (BandSupports.duplicate r j.castSucc) (BandSupports.duplicate r j.succ)} := by
  ext z
  exact BandSupports.mem_iff_duplicated_entire_bands S hclosed r hbound
    (pointwise_gap_membership_iff_of_bounded_zeros r hr g hzero S hS) z.1 z.2

/-- A closed bounded sign-determined family is exactly its selected whole
bands in the duplicated weak stack. Only POINTWISE zero coverage is needed;
tests that become identically zero on individual fibres are included. -/
theorem closed_set_eq_duplicated_bands {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ))
    (hzero : ∀ x i, (∀ t, g i (x, t) = 0) ∨
      (∀ t, g i (x, t) = 0 → ∃ l, t = r l x))
    (S : Set (X × ℝ)) (hclosed : IsClosed S)
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (hbound : ∀ x t, (x, t) ∈ S → r 0 x ≤ t ∧ t ≤ r (Fin.last (k + 1)) x) :
    S = {z | ∃ j : Fin ((2 * k + 2) + 1),
      z.1 ∈ BandSupports.entire S (BandSupports.duplicate r j.castSucc)
        (BandSupports.duplicate r j.succ) ∧
      z ∈ closedBand (BandSupports.duplicate r j.castSucc) (BandSupports.duplicate r j.succ)} := by
  ext z
  exact BandSupports.mem_iff_duplicated_entire_bands S hclosed r hbound
    (pointwise_gap_membership_iff r hr g hzero S hS) z.1 z.2

end RootBandSigns

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
