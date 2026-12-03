/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LongitudinalPruning.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CenteredLongitudinal
import Submission.Obl.br3_rw_critical_endpoint.BootstrapParameters

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- A finite dyadic list whose last radius is below `a` has a radius
between `u` and `2*u` for every `a ≤ u ≤ 1`. -/
theorem finite_dyadic_radius {a u : ℝ} {J : ℕ}
    (ha : 0 < a) (hau : a ≤ u) (hu1 : u ≤ 1)
    (hcut : (1 / 2 : ℝ) ^ J < a) :
    ∃ k ∈ Finset.range J, u ≤ (1 / 2 : ℝ) ^ k ∧
      (1 / 2 : ℝ) ^ k < 2 * u := by
  obtain ⟨k, hlow, hhigh⟩ := exists_nat_pow_near_of_lt_one
    (ha.trans_le hau) hu1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hkJ : k < J := by
    by_contra hnot
    have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_of_not_gt hnot)
    linarith
  refine ⟨k, Finset.mem_range.mpr hkJ, hhigh, ?_⟩
  rw [pow_succ] at hlow
  linarith

/-- A prescribed positive loss allows one simultaneous deletion to
give longitudinal nonconcentration at every radius from `sqrt δ` to one.
The only added point hypothesis is the lower centered-ball population.
The conclusion is conditional on the actual retained population of a
line, so it can be used after a separate richness selection. -/
theorem IncidenceBound.prune_longitudinal_ball_counts_robust
    {s d b h : ℝ} (hG : IncidenceBound s d b) (hh : 0 < h)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hb : 0 ≤ b) (hbd : b ≤ d) :
    ∃ η τ D : ℝ, 0 < η ∧ 0 < τ ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T →
        (∀ x ∈ P, ∀ u : ℝ, δ ≤ u → u ≤ 1 →
          δ ^ η * u ^ d * P.card ≤
            ((P.filter (fun y => dist y x ≤ u)).card : ℝ)) →
      ∃ W : Plane → Finset Plane,
        (∀ x ∈ P, W x ⊆ T x) ∧
        (3 / 4 : ℝ) * (P.card : ℝ) * m ≤
          ∑ x ∈ P, ((W x).card : ℝ) ∧
        ∀ V : Plane → Finset Plane, (∀ x ∈ P, V x ⊆ W x) →
        ∀ l : Plane, |l 0| ≤ 1 →
          δ ^ (b + τ) * P.card ≤ ((P.filter (fun x => l ∈ V x)).card : ℝ) →
          ∀ z u : ℝ, Real.sqrt δ ≤ u → u ≤ 1 →
            ((P.filter (fun x => l ∈ V x ∧ |x 0 - z| ≤ u)).card : ℝ) ≤
              δ ^ (-h) * u ^ (d - b) *
                (P.filter (fun x => l ∈ V x)).card := by
  classical
  let τ := h / 8
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨η₀, D₀, A, hη₀, hD₀, hA, hprune⟩ :=
    hG.prune_centered_cell_degrees (J := ℕ) (by norm_num : (0 : ℝ) < 1 / 2)
      hτ hs hs1 hd hd2
  let η := min (η₀ / 2) τ
  have hη : 0 < η := lt_min (half_pos hη₀) hτ
  have hη₀' : η ≤ η₀ := (min_le_left _ _).trans (by linarith)
  have hητ : η ≤ τ := min_le_right _ _
  obtain ⟨C, hC, hlayers⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_packing_layers (half_pos hη₀)
  obtain ⟨D₁, hD₁, hmasssmall⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      (half_pos hη₀) (show 0 < (4 * C)⁻¹ by positivity)
  obtain ⟨D₂, hD₂, hconstant⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg
      (K := 10000 * A) (half_pos hh)
  refine ⟨η, τ, min (min D₀ D₁) (min D₂ (1 / 36)), hη, hτ, by positivity, ?_⟩
  intro δ hδ hδD P T m hm hcfg hlower
  have hδD₀ : δ < D₀ := hδD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδD₁ : δ < D₁ := hδD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδD₂ : δ < D₂ := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδsmall : δ < 1 / 36 :=
    hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrt2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
  have hδsqrt : δ ≤ Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
  have hthreesqrt : 3 * δ ≤ Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
  obtain ⟨J, hJ, hcut, hcost⟩ := hlayers δ hδ hδsmall
  let r : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  let K := (Finset.range J).filter (fun k => Real.sqrt δ ≤ r k)
  have hr : ∀ k, 0 < r k := fun k => pow_pos (by norm_num) k
  have hr1 : ∀ k, r k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hscale : ∀ k ∈ K, 3 * δ ≤ r k ∧ r k ≤ 1 ∧ δ / r k ≤ δ ^ (1 / 2 : ℝ) := by
    intro k hk
    have hsk := (Finset.mem_filter.mp hk).2
    refine ⟨hthreesqrt.trans hsk, hr1 k, ?_⟩
    rw [← Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (hr k)).mpr
    nlinarith
  have hlower₀ : ∀ x ∈ P, ∀ u : ℝ, δ ≤ u → u ≤ 1 →
      δ ^ η₀ * u ^ d * P.card ≤
        ((P.filter (fun y => dist y x ≤ u)).card : ℝ) := by
    intro x hx u hδu hu1
    have hu : 0 < u := hδ.trans_le hδu
    apply le_trans _ (hlower x hx u hδu hu1)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hη₀') (by positivity)
  obtain ⟨S, cell, W, hpartition, hWT, hmass, hdegree⟩ :=
    hprune δ hδ hδD₀ P T m hm
      (hcfg.weaken hδ hδ1 hη₀' le_rfl le_rfl) hlower₀ K r hr hscale
  have hKJ : ((K.card : ℕ) : ℝ) ≤ J := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hKcost : (K.card : ℝ) * δ ^ η₀ ≤ 1 / 4 := by
    have hcost' : (J : ℝ) ≤ C * δ ^ (-(η₀ / 2)) := by nlinarith
    calc
      _ ≤ (C * δ ^ (-(η₀ / 2))) * δ ^ η₀ :=
        mul_le_mul_of_nonneg_right (hKJ.trans hcost') (by positivity)
      _ = C * δ ^ (η₀ / 2) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 2
        ring
      _ ≤ 1 / 4 := by
        have hh' := mul_le_mul_of_nonneg_left
          (hmasssmall δ hδ hδD₁) hC.le
        have heq : C * (4 * C)⁻¹ = (1 / 4 : ℝ) := by field_simp
        rwa [heq] at hh'
  have hdyadiccut : (1 / 2 : ℝ) ^ J < Real.sqrt δ := by
    have hrecip : δ⁻¹ < (2 : ℝ) ^ J := by
      apply lt_of_le_of_lt _ hcut
      rw [inv_eq_one_div, div_le_div_iff₀ hδ (by positivity)]
      nlinarith
    have hinv : ((2 : ℝ) ^ J)⁻¹ < δ :=
      (inv_lt_comm₀ (pow_pos (by norm_num) J) hδ).mpr hrecip
    have hid : (1 / 2 : ℝ) ^ J = ((2 : ℝ) ^ J)⁻¹ := by simp
    rw [hid]
    exact hinv.trans_le hδsqrt
  refine ⟨W, hWT, ?_, ?_⟩
  · apply le_trans _ hmass
    gcongr
    linarith
  · intro V hVW l hl hline z u hsu hu1
    have hu : 0 < u := hsqrt.trans_le hsu
    obtain ⟨k, hkJ, huk, hku⟩ := finite_dyadic_radius hsqrt hsu hu1 hdyadiccut
    have hk : k ∈ K := Finset.mem_filter.mpr ⟨hkJ, hsu.trans huk⟩
    have hδr : δ ≤ r k := hδsqrt.trans (hsu.trans huk)
    have hcount := longitudinal_relative_count_of_centered_cell_degrees
      hδ (hr k) hδr (hr1 k) hd hτ.le hδ1 hη.le hA.le
      P (S k) (cell k) T V hcfg.point_nc (hpartition k).2.2.1
      (fun x _ => (hpartition k).2.2.2.1 x) (hpartition k).2.2.2.2.1
      (fun x hx => (hVW x hx).trans (hWT x hx)) hcfg.incident l hl (by
        intro q hq
        have hsub : (P.filter (fun x => cell k x = q)).filter (fun x => l ∈ V x) ⊆
            (P.filter (fun x => cell k x = q)).filter (fun x => l ∈ W x) := by
          intro x hx
          obtain ⟨hxq, hlV⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxq, hVW x (Finset.mem_filter.mp hxq).1 hlV⟩
        calc
          _ ≤ (((P.filter (fun x => cell k x = q)).filter
              (fun x => l ∈ W x)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          _ ≤ _ := by convert hdegree k hk q hq l using 1; ring) hline z
    have hdb : 0 ≤ d - b := sub_nonneg.mpr hbd
    have htwo : (2 : ℝ) ^ (d - b) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hrad : (r k) ^ (d - b) ≤ 4 * u ^ (d - b) := by
      calc
        _ ≤ (2 * u) ^ (d - b) := Real.rpow_le_rpow (hr k).le hku.le hdb
        _ = (2 : ℝ) ^ (d - b) * u ^ (d - b) :=
          Real.mul_rpow (by norm_num) (hsqrt.trans_le hsu).le
        _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
    have hconst : (10000 * A) * δ ^ (-(η + τ + τ)) ≤ δ ^ (-h) := by
      calc
        _ ≤ δ ^ (-(h / 2)) * δ ^ (-(η + τ + τ)) :=
          mul_le_mul_of_nonneg_right (hconstant δ hδ hδD₂) (by positivity)
        _ = δ ^ (-(h / 2 + η + τ + τ)) := by
          rw [← Real.rpow_add hδ]
          congr 1
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [τ] at *; linarith)
    have hsub : P.filter (fun x => l ∈ V x ∧ |x 0 - z| ≤ u) ⊆
        P.filter (fun x => l ∈ V x ∧ |x 0 - z| ≤ r k) := by
      intro x hx
      obtain ⟨hxP, hlW, hxu⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxP, hlW, hxu.trans huk⟩
    calc
      _ ≤ ((P.filter (fun x => l ∈ V x ∧ |x 0 - z| ≤ r k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2500 * A) * δ ^ (-(η + τ + τ)) * (r k) ^ (d - b) *
          (P.filter (fun x => l ∈ V x)).card := hcount
      _ ≤ (2500 * A) * δ ^ (-(η + τ + τ)) * (4 * u ^ (d - b)) *
          (P.filter (fun x => l ∈ V x)).card := by gcongr
      _ = ((10000 * A) * δ ^ (-(η + τ + τ))) * u ^ (d - b) *
          (P.filter (fun x => l ∈ V x)).card := by ring
      _ ≤ _ := by gcongr

/-- The longitudinal bound for the retained relation itself. -/
theorem IncidenceBound.prune_longitudinal_ball_counts
    {s d b h : ℝ} (hG : IncidenceBound s d b) (hh : 0 < h)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hb : 0 ≤ b) (hbd : b ≤ d) :
    ∃ η τ D : ℝ, 0 < η ∧ 0 < τ ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T →
        (∀ x ∈ P, ∀ u : ℝ, δ ≤ u → u ≤ 1 →
          δ ^ η * u ^ d * P.card ≤
            ((P.filter (fun y => dist y x ≤ u)).card : ℝ)) →
      ∃ W : Plane → Finset Plane,
        (∀ x ∈ P, W x ⊆ T x) ∧
        (3 / 4 : ℝ) * (P.card : ℝ) * m ≤
          ∑ x ∈ P, ((W x).card : ℝ) ∧
        ∀ l : Plane, |l 0| ≤ 1 →
          δ ^ (b + τ) * P.card ≤ ((P.filter (fun x => l ∈ W x)).card : ℝ) →
          ∀ z u : ℝ, Real.sqrt δ ≤ u → u ≤ 1 →
            ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ u)).card : ℝ) ≤
              δ ^ (-h) * u ^ (d - b) *
                (P.filter (fun x => l ∈ W x)).card := by
  obtain ⟨η, τ, D, hη, hτ, hD, hprune⟩ :=
    hG.prune_longitudinal_ball_counts_robust hh hs hs1 hd hd2 hb hbd
  refine ⟨η, τ, D, hη, hτ, hD, ?_⟩
  intro δ hδ hδD P T m hm hcfg hlower
  obtain ⟨W, hWT, hmass, hcounts⟩ := hprune δ hδ hδD P T m hm hcfg hlower
  exact ⟨W, hWT, hmass, hcounts W (fun _ _ => Finset.Subset.refl _)⟩

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
