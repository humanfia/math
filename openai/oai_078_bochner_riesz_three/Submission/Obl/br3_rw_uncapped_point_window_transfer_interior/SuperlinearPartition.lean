/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/SuperlinearPartition.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ForwardMinimum

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open scoped BigOperators

noncomputable def tiltedMinimizer (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (t : ℝ) : ℕ :=
  Classical.choose (forwardMin_attained (fun j => f j - t * j) b a hab)

theorem tiltedMinimizer_bounds (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (t : ℝ) :
    a ≤ tiltedMinimizer f a b hab t ∧ tiltedMinimizer f a b hab t ≤ b := by
  have hh := Classical.choose_spec (forwardMin_attained (fun j => f j - t * j) b a hab)
  exact ⟨hh.1, hh.2.1⟩

theorem tiltedMinimizer_min (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (t : ℝ)
    {j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    f (tiltedMinimizer f a b hab t) - t * tiltedMinimizer f a b hab t ≤ f j - t * j := by
  have hh := Classical.choose_spec (forwardMin_attained (fun j => f j - t * j) b a hab)
  have hval : forwardMin (fun j => f j - t * j) b a =
      f (tiltedMinimizer f a b hab t) - t * tiltedMinimizer f a b hab t := hh.2.2
  rw [← hval]
  exact forwardMin_le _ b a j haj hjb

theorem tilted_minima_order {f : ℕ → ℝ} {x y : ℕ} {s t : ℝ} (hst : s < t)
    (hxy : f x - s * x ≤ f y - s * y)
    (hyx : f y - t * y ≤ f x - t * x) : x ≤ y := by
  have hprod : (t - s) * ((x : ℝ) - y) ≤ 0 := by linarith only [hxy, hyx]
  have hcast : (x : ℝ) ≤ y := by
    by_contra hh
    have hpos := mul_pos (sub_pos.mpr hst) (sub_pos.mpr (lt_of_not_ge hh))
    linarith only [hpos, hprod]
  exact_mod_cast hcast

/-- A bounded number of consecutive windows. The lower profile has a slope
from a fixed epsilon grid, while its endpoint chord loses at most epsilon. -/
structure SuperlinearPartition (f : ℕ → ℝ) (a b K : ℕ) (c ε : ℝ) where
  cut : ℕ → ℕ
  first : cut 0 = a
  last : cut K = b
  bounds : ∀ i : ℕ, i ≤ K → a ≤ cut i ∧ cut i ≤ b
  mono : ∀ i j : ℕ, i ≤ j → j ≤ K → cut i ≤ cut j
  lower : ∀ i : ℕ, i < K → ∀ j : ℕ, cut i ≤ j → j ≤ cut (i + 1) →
    (c + ε * i) * ((j : ℝ) - cut i) ≤ f j - f (cut i)
  upper : ∀ i : ℕ, i < K →
    f (cut (i + 1)) - f (cut i) ≤
      (c + ε * (i + 1 : ℕ)) * ((cut (i + 1) : ℝ) - cut i)

/-- Tilting by a finite arithmetic progression gives a superlinear partition.
The number of windows is fixed before the profile and its endpoints. -/
theorem exists_superlinear_partition (c M ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ (f : ℕ → ℝ) (a b : ℕ), a ≤ b →
      (∀ j : ℕ, a ≤ j → j ≤ b → c * ((j : ℝ) - a) ≤ f j - f a) →
      (∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b → f j - f i ≤ M * ((j : ℝ) - i)) →
      Nonempty (SuperlinearPartition f a b K c ε) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((M - c) / ε) 0)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := (le_max_right _ _).trans_lt hK
    exact_mod_cast this
  have hM : M < c + ε * K := by
    have hh := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hK)
    linarith only [hh]
  refine ⟨K, hKpos, ?_⟩
  intro f a b hab hstart hf
  let cut : ℕ → ℕ := fun i =>
    if i = 0 then a else if i = K then b else tiltedMinimizer f a b hab (c + ε * i)
  have hfirst : cut 0 = a := by simp [cut]
  have hlast : cut K = b := by simp [cut, ne_of_gt hKpos]
  have hbounds (i : ℕ) : a ≤ cut i ∧ cut i ≤ b := by
    by_cases hi : i = 0
    · simp [cut, hi, hab]
    by_cases hiK : i = K
    · subst i
      rw [hlast]
      exact ⟨hab, le_rfl⟩
    · simpa only [cut, ite_eq_right hi, ite_eq_right hiK] using
        tiltedMinimizer_bounds f a b hab (c + ε * i)
  have hmin (i : ℕ) (hi : i ≤ K) (j : ℕ) (haj : a ≤ j) (hjb : j ≤ b) :
      f (cut i) - (c + ε * i) * cut i ≤ f j - (c + ε * i) * j := by
    by_cases hi0 : i = 0
    · subst i
      rw [hfirst]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith only [hstart j haj hjb]
    by_cases hiK : i = K
    · subst i
      rw [hlast]
      have hbound := hf j b haj hjb le_rfl
      have hlength : 0 ≤ (b : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjb)
      have hh := mul_le_mul_of_nonneg_right hM.le hlength
      linarith only [hbound, hh]
    · simpa only [cut, ite_eq_right hi0, ite_eq_right hiK] using
        tiltedMinimizer_min f a b hab (c + ε * i) haj hjb
  have hmono (i j : ℕ) (hij : i ≤ j) (hjK : j ≤ K) : cut i ≤ cut j := by
    by_cases heq : i = j
    · subst j
      rfl
    have hlt : (i : ℝ) < j := Nat.cast_lt.mpr (by omega)
    apply tilted_minima_order (f := f) (s := c + ε * i) (t := c + ε * j)
    · simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hlt hε) c
    · exact hmin i (hij.trans hjK) (cut j) (hbounds j).1 (hbounds j).2
    · exact hmin j hjK (cut i) (hbounds i).1 (hbounds i).2
  refine ⟨⟨cut, hfirst, hlast, fun i _ => hbounds i, hmono, ?_, ?_⟩⟩
  · intro i hi j hij hjnext
    have hh := hmin i hi.le j ((hbounds i).1.trans hij)
      (hjnext.trans (hbounds (i + 1)).2)
    linarith only [hh]
  · intro i hi
    have hh := hmin (i + 1) (by omega) (cut i) (hbounds i).1 (hbounds i).2
    linarith only [hh]

theorem SuperlinearPartition.increment_sum {f : ℕ → ℝ} {a b K : ℕ} {c ε : ℝ}
    (h : SuperlinearPartition f a b K c ε) :
    (∑ i ∈ range K, (f (h.cut (i + 1)) - f (h.cut i))) = f b - f a := by
  simpa only [h.first, h.last] using sum_range_sub (fun i => f (h.cut i)) K

theorem SuperlinearPartition.length_sum {f : ℕ → ℝ} {a b K : ℕ} {c ε : ℝ}
    (h : SuperlinearPartition f a b K c ε) :
    (∑ i ∈ range K, ((h.cut (i + 1) : ℝ) - h.cut i)) = (b : ℝ) - a := by
  simpa only [h.first, h.last] using sum_range_sub (fun i => (h.cut i : ℝ)) K

/-- Summing the lower grid slopes loses at most epsilon times the total
length. There is no loss proportional to the number of windows. -/
theorem SuperlinearPartition.slope_sum_lower {f : ℕ → ℝ} {a b K : ℕ} {c ε : ℝ}
    (h : SuperlinearPartition f a b K c ε) :
    f b - f a - ε * ((b : ℝ) - a) ≤
      ∑ i ∈ range K, (c + ε * i) * ((h.cut (i + 1) : ℝ) - h.cut i) := by
  have hsum := sum_le_sum (s := range K) (fun i hi => h.upper i (mem_range.mp hi))
  have heq : (∑ i ∈ range K, (c + ε * (i + 1 : ℕ)) *
      ((h.cut (i + 1) : ℝ) - h.cut i)) =
      (∑ i ∈ range K, (c + ε * i) * ((h.cut (i + 1) : ℝ) - h.cut i)) +
        ε * ((b : ℝ) - a) := by
    calc
      _ = ∑ i ∈ range K, ((c + ε * i) * ((h.cut (i + 1) : ℝ) - h.cut i) +
          ε * ((h.cut (i + 1) : ℝ) - h.cut i)) := by
        apply sum_congr rfl
        intro i _
        push_cast
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, h.length_sum]
  rw [h.increment_sum, heq] at hsum
  linarith only [hsum]

/-- Scalar incidence exponents on the lower slopes recover the full profile
increment, with one epsilon loss over the total length. -/
theorem SuperlinearPartition.incidence_sum_lower {f : ℕ → ℝ} {a b K : ℕ} {c ε : ℝ}
    (h : SuperlinearPartition f a b K c ε) (s γ : ℝ) :
    (f b - f a + s * ((b : ℝ) - a)) / 2 - γ * ((b : ℝ) - a) -
        ε / 2 * ((b : ℝ) - a) ≤
      ∑ i ∈ range K, (((c + ε * i) + s) / 2 - γ) *
        ((h.cut (i + 1) : ℝ) - h.cut i) := by
  have heq : (∑ i ∈ range K, (((c + ε * i) + s) / 2 - γ) *
      ((h.cut (i + 1) : ℝ) - h.cut i)) =
      (∑ i ∈ range K, (c + ε * i) * ((h.cut (i + 1) : ℝ) - h.cut i)) / 2 +
        (s / 2 - γ) * ((b : ℝ) - a) := by
    calc
      _ = ∑ i ∈ range K, (((c + ε * i) * ((h.cut (i + 1) : ℝ) - h.cut i)) / 2 +
          (s / 2 - γ) * ((h.cut (i + 1) : ℝ) - h.cut i)) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_div, ← mul_sum, h.length_sum]
  rw [heq]
  linarith only [h.slope_sum_lower]

/-- A positive-length piece uses a lower slope no larger than any uniform
upper bound on the actual profile increments. -/
theorem SuperlinearPartition.slope_le {f : ℕ → ℝ} {a b K : ℕ} {c ε M : ℝ}
    (h : SuperlinearPartition f a b K c ε) {i : ℕ} (hi : i < K)
    (hpos : h.cut i < h.cut (i + 1))
    (hf : f (h.cut (i + 1)) - f (h.cut i) ≤
      M * ((h.cut (i + 1) : ℝ) - h.cut i)) : c + ε * i ≤ M := by
  have hlow := h.lower i hi (h.cut (i + 1)) (h.mono i (i + 1) (by omega) (by omega)) le_rfl
  exact (mul_le_mul_iff_left₀ (sub_pos.mpr (Nat.cast_lt.mpr hpos))).mp (hlow.trans hf)

/-- Complementary superlinear partitions and one improved window have an
exact additive budget. This lemma only adds supplied window exponents. -/
theorem two_partitions_one_gain {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε s γ e : ℝ}
    (hleft : SuperlinearPartition f o a K₁ c ε)
    (hright : SuperlinearPartition f b n K₂ c ε) :
    (f n - f o + s * ((n : ℝ) - o)) / 2 - γ * ((n : ℝ) - o) +
        e * ((b : ℝ) - a) - ε / 2 * (((a : ℝ) - o) + ((n : ℝ) - b)) ≤
      (∑ i ∈ range K₁, (((c + ε * i) + s) / 2 - γ) *
        ((hleft.cut (i + 1) : ℝ) - hleft.cut i)) +
      ((f b - f a + s * ((b : ℝ) - a)) / 2 - γ * ((b : ℝ) - a) + e * ((b : ℝ) - a)) +
      (∑ i ∈ range K₂, (((c + ε * i) + s) / 2 - γ) *
        ((hright.cut (i + 1) : ℝ) - hright.cut i)) := by
  linarith only [hleft.incidence_sum_lower s γ, hright.incidence_sum_lower s γ]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
