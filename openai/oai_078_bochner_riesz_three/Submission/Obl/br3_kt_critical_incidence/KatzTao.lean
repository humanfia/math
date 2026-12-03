import Submission.Obl.br3_kt_critical_incidence.MetricColoring
import Submission.Lib.BR3HighLow
import Submission.Obl.br3_discrete_high_low

namespace Submission.Obl.br3_kt_critical_incidence

open scoped BigOperators
open Submission.Lib.BR3HighLow

/-- Absolute ball counts, with the cardinality at the smallest scale normalized to one. -/
def KatzTao (δ t C : ℝ) (S : Finset Plane) : Prop := by
  classical
  exact ∀ z r, δ ≤ r →
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * (r / δ) ^ t

-- Adapted from this LOT tree, o012, session x0234, cb736b3a848d,
-- Submission/Obl/br3_rw_regular_middle/WiderHighLow.lean.
-- The two color spaces may have different cardinalities.
private theorem sum_card_color {E : Type*} (S : Finset E) {D : ℕ} (f : E → Fin D) :
    (∑ i : Fin D, ((S.filter (fun x => f x = i)).card : ℝ)) = (S.card : ℝ) := by
  classical
  calc
    _ = ∑ i : Fin D, ∑ _x ∈ S.filter (fun x => f x = i), (1 : ℝ) := by simp
    _ = ∑ _x ∈ S, (1 : ℝ) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = _ := by simp

private theorem layered_count_color (r : ℝ) (P L : Finset Plane)
    {D E : ℕ} (f : Plane → Fin D) (g : Plane → Fin E) :
    layeredCount Finset.univ Finset.univ (fun _ : Fin D => (1 : ℝ))
      (fun _ : Fin E => (1 : ℝ))
      (fun i => P.filter (fun x => f x = i))
      (fun j => L.filter (fun l => g l = j)) r = incidenceCount r P L := by
  classical
  have h := weightedCount_partition r P L (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (Finset.univ : Finset (Fin D)) (Finset.univ : Finset (Fin E)) f g
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  simp only [weightedCount_const, mul_one, one_mul] at h
  simpa only [layeredCount, one_mul] using h.symm

/-- Separate colorings cost the geometric mean of their numbers of colors. -/
theorem high_low_of_two_colorings {A R K : ℝ} (h : HighLow A)
    (hA : 0 ≤ A) (hR : 0 < R) (hK : 2 ≤ K) (hKR : K * R ≤ 1)
    (P L : Finset Plane) {D E : ℕ} (f : Plane → Fin D) (g : Plane → Fin E)
    (hbox : ∀ S ∈ ({P, L} : Finset (Finset Plane)),
      ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → f x = f y → R ≤ dist x y)
    (hL : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → g x = g y → R ≤ dist x y) :
    incidenceCount R P L ≤
      A * K ^ 2 * Real.sqrt (((D : ℝ) * E) * (P.card : ℝ) * L.card / R) +
        A / K * incidenceCount (K * R) P L := by
  classical
  have hh := h.layered hA hR hK hKR
    (Finset.univ : Finset (Fin D)) (Finset.univ : Finset (Fin E))
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun i => P.filter (fun x => f x = i))
    (fun j => L.filter (fun l => g l = j))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (by
      intro i _ j _ S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · refine ⟨fun x hx => hbox P (by simp) x (Finset.mem_filter.mp hx).1, ?_⟩
        intro x hx y hy hne
        exact hP x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      · refine ⟨fun x hx => hbox L (by simp) x (Finset.mem_filter.mp hx).1, ?_⟩
        intro x hx y hy hne
        exact hL x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  simpa only [one_pow, one_mul, Finset.card_univ, Fintype.card_fin,
    sum_card_color, layered_count_color] using hh

lemma KatzTao.color_bound {δ R t C : ℝ} {S : Finset Plane}
    (h : KatzTao δ t C S) (hδ : 0 < δ) (hδR : δ ≤ R) (ht : 0 ≤ t) (hC : 1 ≤ C) :
    ∃ f : Plane → Fin ⌈C * (R / δ) ^ t⌉₊,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → R < dist x y) ∧
      (⌈C * (R / δ) ^ t⌉₊ : ℝ) ≤ 2 * C * (R / δ) ^ t := by
  have hr : 1 ≤ R / δ := (one_le_div hδ).mpr hδR
  have hb : 1 ≤ C * (R / δ) ^ t :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hr ht)
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ C * (R / δ) ^ t)
  obtain ⟨f, hf⟩ := metric_coloring_of_local_card S (hδ.trans_le hδR).le
    (Nat.ceil_pos.mpr (by linarith : 0 < C * (R / δ) ^ t)) (by
      intro x hx
      exact_mod_cast (h x R hδR).trans (Nat.le_ceil _))
  exact ⟨f, hf, by linarith⟩

/-- When the two absolute ball-count exponents add to three, the high error
is linear in the width. The low coefficient is independent of the width. -/
theorem katzTao_high_low {A δ R K C d e : ℝ}
    (h : HighLow A) (hA : 0 ≤ A) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hK : 2 ≤ K) (hKR : K * R ≤ 1) (hC : 1 ≤ C)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = 3)
    (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hP : KatzTao δ d C P) (hL : KatzTao δ e C L) :
    incidenceCount R P L ≤
      2 * A * C * K ^ 2 * (R / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ) +
        A / K * incidenceCount (K * R) P L := by
  classical
  obtain ⟨f, hf, hD⟩ := hP.color_bound hδ hδR hd hC
  obtain ⟨g, hg, hE⟩ := hL.color_bound hδ hδR he hC
  have hRp : 0 < R := hδ.trans_le hδR
  have hq : 0 ≤ R / δ := by positivity
  have hprod : (⌈C * (R / δ) ^ d⌉₊ : ℝ) * (⌈C * (R / δ) ^ e⌉₊ : ℝ) ≤
      4 * C ^ 2 * (R / δ) ^ (3 : ℕ) := by
    calc
      _ ≤ (2 * C * (R / δ) ^ d) * (2 * C * (R / δ) ^ e) :=
        mul_le_mul hD hE (Nat.cast_nonneg _) (by positivity)
      _ = 4 * C ^ 2 * (R / δ) ^ (d + e) := by
        rw [Real.rpow_add (by positivity : 0 < R / δ)]
        ring
      _ = _ := by rw [hde, Real.rpow_ofNat]
  have hsqrt : Real.sqrt (((⌈C * (R / δ) ^ d⌉₊ : ℝ) * ⌈C * (R / δ) ^ e⌉₊) *
      (P.card : ℝ) * L.card / R) ≤
      2 * C * (R / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (4 * C ^ 2 * (R / δ) ^ (3 : ℕ)) * (P.card : ℝ) * L.card / R := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hRp.le
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (P.card : ℝ) * L.card / δ)]
        field_simp
        ring
  have hwide := high_low_of_two_colorings h hA hRp hK hKR P L f g
    (by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hPbox
      · exact hLbox)
    (fun x hx y hy hne hfg => (hf x hx y hy hne hfg).le)
    (fun x hx y hy hne hfg => (hg x hx y hy hne hfg).le)
  calc
    _ ≤ _ := hwide
    _ ≤ A * K ^ 2 * (2 * C * (R / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ)) +
        A / K * incidenceCount (K * R) P L :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hA (sq_nonneg K))) le_rfl
    _ = _ := by ring

end Submission.Obl.br3_kt_critical_incidence
