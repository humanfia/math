import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.EntireBandSupports
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.OrderedRootProducts

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

namespace RootBandSigns

def point {X : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (j : Fin (k + 1)) (a : unitInterval) : C(X, ℝ) :=
  ⟨fun x => r j.castSucc x + a.val * (r j.succ x - r j.castSucc x),
    (r j.castSucc).continuous.add
      (continuous_const.mul ((r j.succ).continuous.sub (r j.castSucc).continuous))⟩

/-- Constant endpoint collisions preserve every coincidence of a normalized
band point with a level of a weakly ordered stack. -/
theorem point_eq_level_iff {X : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (j : Fin (k + 1)) (a : unitInterval) (l : Fin (k + 2)) (x y : X) :
    point r j a x = r l x ↔ point r j a y = r l y := by
  refine Fin.lastCases ?_ (fun i => ?_) l
  · have h := orderedIntervalInterpolation_eq_iff (fun i => r i x) (fun i => r i y)
      (hr x) (hr y) (heq x y) j (Fin.last k) a 1
    simpa [point] using h
  · have h := orderedIntervalInterpolation_eq_iff (fun i => r i x) (fun i => r i y)
      (hr x) (hr y) (heq x y) j i a 0
    simpa [point] using h

/-- Fixed incidence of exhaustive real zeros makes the zero status at a
normalized band point independent of its base point. -/
theorem zero_at_point_iff {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
    (i : I) (j : Fin (k + 1)) (a : unitInterval) (x y : X) :
    g i (x, point r j a x) = 0 ↔ g i (y, point r j a y) = 0 := by
  rcases hzero i with hi | hi
  · simp only [hi]
  · rw [hi, hi]
    exact exists_congr fun l => and_congr Iff.rfl (point_eq_level_iff r hr heq j a l x y)

/-- On a preconnected face, zero incidence and endpoint collisions alone
determine the strict signs of all tests on every normalized band. -/
theorem positive_at_point_iff {X I : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
    (i : I) (j : Fin (k + 1)) (a : unitInterval) (x y : X) :
    0 < g i (x, point r j a x) ↔ 0 < g i (y, point r j a y) :=
  positive_iff_of_constant_zero_set (fun x : X => g i (x, point r j a x))
    ((g i).continuous.comp (continuous_id.prodMk (point r j a).continuous))
    (zero_at_point_iff r hr heq g J hzero i j a) x y

theorem positive_at_section_iff {X I : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
    (i : I) (l : Fin (k + 2)) (x y : X) :
    0 < g i (x, r l x) ↔ 0 < g i (y, r l y) := by
  apply positive_iff_of_constant_zero_set (fun x : X => g i (x, r l x))
    ((g i).continuous.comp (continuous_id.prodMk (r l).continuous)) _ x y
  intro x y
  rcases hzero i with hi | hi
  · simp only [hi]
  · rw [hi, hi]
    exact exists_congr fun m => and_congr Iff.rfl (heq x y l m)

/-- Every Boolean combination of strict tests has constant whole-band
support on a face with fixed root incidences and collisions. -/
theorem entire_support_iff {X I : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
    (S : Set (X × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (j : Fin (k + 1)) (x y : X) :
    x ∈ BandSupports.entire S (r j.castSucc) (r j.succ) ↔
      y ∈ BandSupports.entire S (r j.castSucc) (r j.succ) := by
  apply BandSupports.entire_invariant S (r j.castSucc) (r j.succ)
    (fun x => hr x (by change j.val ≤ j.val + 1; omega)) x y
  intro a
  exact hS _ _ (fun i => positive_at_point_iff r hr heq g J hzero i j a x y)

theorem section_support_iff {X I : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ))
    (heq : ∀ x y i j, r i x = r j x ↔ r i y = r j y)
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
    (S : Set (X × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (l : Fin (k + 2)) (x y : X) :
    x ∈ BandSupports.sectionSupport S (r l) ↔ y ∈ BandSupports.sectionSupport S (r l) :=
  hS _ _ (fun i => positive_at_section_iff r heq g J hzero i l x y)

/-- Exhaustiveness of the zero sections rules out zeros in an open gap
between consecutive weakly ordered levels. -/
theorem ne_zero_in_gap {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (i : I) (hz : ∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x)
    (x : X) (j : Fin (k + 1)) (t : ℝ)
    (hlt : r j.castSucc x < t) (htu : t < r j.succ x) : g i (x, t) ≠ 0 := by
  intro ht
  obtain ⟨l, _, htl⟩ := (hz x t).mp ht
  by_cases hl : l ≤ j.castSucc
  · have hh : r l x ≤ r j.castSucc x := hr x hl
    rw [← htl] at hh
    exact (not_lt_of_ge hh) hlt
  · have hjl : j.succ ≤ l := by
      change j.val + 1 ≤ l.val
      have hh : ¬l.val ≤ j.val := hl
      omega
    have hh : r j.succ x ≤ r l x := hr x hjl
    rw [← htl] at hh
    exact (not_lt_of_ge hh) htu

/-- Every Boolean combination of the sign tests is constant inside each
open gap. This does not require the ambient base to be connected. -/
theorem gap_membership_iff {X I : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x))
    (g : I → C(X × ℝ, ℝ)) (J : I → Set (Fin (k + 2)))
    (hzero : ∀ i, (∀ x t, g i (x, t) = 0) ∨
      (∀ x t, g i (x, t) = 0 ↔ ∃ l ∈ J i, t = r l x))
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
    rcases hzero i with hi | hi
    · simp only [hi]
    · exact iff_of_false
        (ne_zero_in_gap r hr g J i hi x j s.val s.property.1 s.property.2)
        (ne_zero_in_gap r hr g J i hi x j t.val t.property.1 t.property.2)
  exact positive_iff_of_constant_zero_set (fun t : G => g i (x, t.val))
    ((g i).continuous.comp (continuous_const.prodMk continuous_subtype_val)) hz
    ⟨a, hla, hau⟩ ⟨b, hlb, hbu⟩

end RootBandSigns

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
