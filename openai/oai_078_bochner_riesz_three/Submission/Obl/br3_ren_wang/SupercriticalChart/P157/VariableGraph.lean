-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/VariableGraph.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.GraphPruning
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GraphPruning

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/VariableGraph.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset

/-- A graph counted against a fixed row reference, with no separation or
equal-row assumption. In particular all NC bounds refer to that reference. -/
structure ReferenceGraph (δ η s d C : ℝ) (P : Finset Plane) (F : ℕ)
    (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  reference_pos : 0 < F
  point_box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  point_nc : ∀ z r, δ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * δ ^ (-η) * r ^ d * P.card
  row_cap : ∀ x ∈ P, ((T x).card : ℝ) ≤ C * F
  line_box : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1
  line_nc : ∀ x ∈ P, ∀ z r, δ ≤ r → r ≤ 1 →
    (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ C * δ ^ (-η) * r ^ s * F
  incident : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ

/-- A dense graph with variable row sizes satisfies R with respect to its
original reference population. Fixed overlap constants are chosen after
the power allowances; neither a point nor a pencil is normalized after
restriction without paying its actual mass. -/
theorem RwEstimate.on_variable_graph {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ a η c : ℝ, 0 < a ∧ 0 < η ∧ 0 < c ∧
      ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 0 < D ∧
        ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
        ∀ (P : Finset Plane) (F : ℕ) (T : Plane → Finset Plane),
          ReferenceGraph δ η s d C P F T →
          (P.card : ℝ) ≤ δ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ δ ^ (-B) →
          δ ^ a * (P.card : ℝ) * F ≤ ∑ x ∈ P, ((T x).card : ℝ) →
          c * δ ^ (-b + α) * F ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηR, DR, cR, hηR, hDR, hcR, hbound⟩ :=
    hR.on_fully_raw hs hs2 hd hd2 A B (half_pos hα)
  let a := min ηR α / 8
  let η := a / 2
  have ha : 0 < a := div_pos (lt_min hηR hα) (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have haR : a ≤ ηR / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have haα : a ≤ α / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hg : 0 < ηR - η - a := by dsimp [η]; linarith
  refine ⟨a, η, cR / 2, ha, hη, by positivity, ?_⟩
  intro C hC
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hg
      (show 0 < 2 * C ^ 2 by positivity)
  refine ⟨min DR D₀, lt_min hDR hD₀, ?_⟩
  intro δ hδ hδD hδ1 P F T cfg hPcap hUcap hmass
  rcases cfg with ⟨hP, hF, hbox, hpoint, hrow, hTbox, hline, hinc⟩
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hfactor : 2 * C ^ 2 * δ ^ (-η - a) ≤ δ ^ (-ηR) := by
    calc
      _ = ((2 * C ^ 2) * δ ^ (ηR - η - a)) * δ ^ (-ηR) := by
        rw [mul_assoc (2 * C ^ 2), ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * δ ^ (-ηR) := mul_le_mul_of_nonneg_right
        (hsmall δ hδ (hδD.trans_le (min_le_right _ _))) (by positivity)
      _ = _ := one_mul _
  have hsum : (δ ^ a / C) * (P.card : ℝ) * (C * F) ≤
      ∑ x ∈ P, ((T x).card : ℝ) := by
    convert hmass using 1
    field_simp
  obtain ⟨Q, hQP, hQ, hQmass, hdegree⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.exists_many_large_rows P
      (fun x => ((T x).card : ℝ)) hP (by positivity : 0 < δ ^ a / C)
      (by positivity : 0 < C * (F : ℝ))
      (fun x hx => hrow x hx) hsum
  let n : ℕ := ⌈δ ^ a / 2 * (F : ℝ)⌉₊
  have hnreal : δ ^ a / 2 * (F : ℝ) ≤ n := Nat.le_ceil _
  have hn : 0 < n := by
    have hh : (0 : ℝ) < n := (by positivity : 0 < δ ^ a / 2 * (F : ℝ)).trans_le hnreal
    exact_mod_cast hh
  have hnT : ∀ x ∈ Q, n ≤ (T x).card := by
    intro x hx
    apply Nat.ceil_le.mpr
    convert hdegree x hx using 1
    field_simp
  have hV : ∀ x ∈ Q, ∃ V : Finset Plane, V ⊆ T x ∧ V.card = n :=
    fun x hx => exists_subset_card_eq (hnT x hx)
  choose! V hVT hVcard using hV
  have hmassQ : (P.card : ℝ) ≤ (2 * C * δ ^ (-a)) * Q.card := by
    have hcancel : (2 * C * δ ^ (-a)) * ((δ ^ a / C / 2) * P.card) =
        (P.card : ℝ) := by
      have he : δ ^ (-a) * δ ^ a = 1 := by
        rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
      calc _ = (δ ^ (-a) * δ ^ a) * P.card := by field_simp
        _ = _ := by rw [he, one_mul]
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_left hQmass (by positivity)
  have hmassF : (F : ℝ) ≤ (2 * δ ^ (-a)) * n := by
    have he : (2 * δ ^ (-a)) * (δ ^ a / 2 * (F : ℝ)) = F := by
      calc _ = (δ ^ (-a) * δ ^ a) * F := by ring
        _ = _ := by rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [← he]
    exact mul_le_mul_of_nonneg_left hnreal (by positivity)
  have hcfg : FullyRawConfiguration δ ηR s d Q n V := by
    refine ⟨hQ, fun x hx => hbox x (hQP hx), ?_, hn, ?_⟩
    · intro z r hr hr1
      have hr0 : 0 < r := hδ.trans_le hr
      have hsub : ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          (P.filter (fun x => dist x z ≤ r)).card :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hQP))
      calc _ ≤ C * δ ^ (-η) * r ^ d * P.card := hsub.trans (hpoint z r hr hr1)
        _ ≤ C * δ ^ (-η) * r ^ d * ((2 * C * δ ^ (-a)) * Q.card) :=
          mul_le_mul_of_nonneg_left hmassQ (by positivity)
        _ = (2 * C ^ 2 * δ ^ (-η - a)) * r ^ d * Q.card := by
          rw [show -η - a = -η + (-a) by ring, Real.rpow_add hδ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfactor (by positivity)) (Nat.cast_nonneg _)
    · intro x hx
      refine ⟨hVcard x hx, fun l hl => hTbox x (hQP hx) l (hVT x hx hl), ?_,
        fun l hl => hinc x (hQP hx) l (hVT x hx hl)⟩
      intro z r hr hr1
      have hr0 : 0 < r := hδ.trans_le hr
      have hsub : (((V x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ((T x).filter (fun l => dist l z ≤ r)).card :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hVT x hx)))
      rw [hVcard x hx]
      calc _ ≤ C * δ ^ (-η) * r ^ s * F := hsub.trans (hline x (hQP hx) z r hr hr1)
        _ ≤ C * δ ^ (-η) * r ^ s * ((2 * δ ^ (-a)) * n) :=
          mul_le_mul_of_nonneg_left hmassF (by positivity)
        _ = (2 * C * δ ^ (-η - a)) * r ^ s * n := by
          rw [show -η - a = -η + (-a) by ring, Real.rpow_add hδ]
          ring
        _ ≤ (2 * C ^ 2 * δ ^ (-η - a)) * r ^ s * n := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfactor (by positivity)) (Nat.cast_nonneg _)
  have hVU : Q.biUnion V ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hQP hx, hVT x hx hl⟩
  have hest := hbound δ hδ (hδD.trans_le (min_le_left _ _)) hδ1 Q n V hcfg
    ((Nat.cast_le.mpr (card_le_card hQP)).trans hPcap)
    ((Nat.cast_le.mpr (card_le_card hVU)).trans hUcap)
  calc
    (cR / 2) * δ ^ (-b + α) * F ≤ (cR / 2) * δ ^ (-b + α / 2 + a) * F := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity))
        (Nat.cast_nonneg _)
    _ = (cR * δ ^ (-b + α / 2)) * (δ ^ a / 2 * F) := by
      rw [Real.rpow_add hδ]
      ring
    _ ≤ cR * δ ^ (-b + α / 2) * n := mul_le_mul_of_nonneg_left hnreal (by positivity)
    _ ≤ ((Q.biUnion V).card : ℝ) := hest
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hVU)

/-- Restricting rows preserves absolute reference bounds, including empty
rows. There is no inverse-density factor in this operation. -/
theorem ReferenceGraph.restrict_lines {δ η s d C : ℝ} {P : Finset Plane} {F : ℕ}
    {T W : Plane → Finset Plane} (cfg : ReferenceGraph δ η s d C P F T)
    (hW : ∀ x ∈ P, W x ⊆ T x) : ReferenceGraph δ η s d C P F W := by
  refine ⟨cfg.nonempty, cfg.reference_pos, cfg.point_box, cfg.point_nc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (Nat.cast_le.mpr (card_le_card (hW x hx))).trans (cfg.row_cap x hx)
  · intro x hx l hl
    exact cfg.line_box x hx l (hW x hx hl)
  · intro x hx z r hr hr1
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hW x hx)))).trans
      (cfg.line_nc x hx z r hr hr1)
  · intro x hx l hl
    exact cfg.incident x hx l (hW x hx hl)

/-- The high-degree parameters of a variable-row graph carry a power-small
amount of reference mass. The overlap constant may depend on the block
length; all power tolerances precede that constant. -/
theorem RwEstimate.few_high_degrees_reference {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ ∀ C : ℝ, 1 ≤ C →
      ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
        ∀ (P : Finset Plane) (F : ℕ) (T : Plane → Finset Plane),
          ReferenceGraph δ η s d C P F T →
          (P.card : ℝ) ≤ δ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ δ ^ (-B) →
          ∃ Bad : Finset Plane, Bad ⊆ P.biUnion T ∧
            (∑ x ∈ P, ((T x ∩ Bad).card : ℝ)) < δ ^ a * (P.card : ℝ) * F ∧
            ∀ l ∈ P.biUnion T, l ∉ Bad →
              ((P.filter (fun x => l ∈ T x)).card : ℝ) ≤
                δ ^ (b - ε) * P.card := by
  classical
  obtain ⟨a, η, c, ha, hη, hc, hgraph⟩ :=
    hR.on_variable_graph hs hs2 hd hd2 A B (half_pos hε)
  refine ⟨a, η, ha, hη, ?_⟩
  intro C hC
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨D₁, hD₁, hbound⟩ := hgraph C hC
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power (half_pos hε)
      (show 0 < 2 * C / c by positivity)
  refine ⟨min D₁ D₂, lt_min hD₁ hD₂, ?_⟩
  intro δ hδ hδD hδ1 P F T cfg hPcap hUcap
  let U := P.biUnion T
  let H : ℝ := δ ^ (b - ε) * P.card
  let Bad := U.filter (fun l => H < Submission.Lib.BR3SparseDegrees.attachedDegree P T l)
  have hP : (0 : ℝ) < P.card := Nat.cast_pos.mpr cfg.nonempty.card_pos
  have hF : (0 : ℝ) < F := Nat.cast_pos.mpr cfg.reference_pos
  have hH : 0 < H := by dsimp [H]; positivity
  have hBadcap : (Bad.card : ℝ) ≤ C * δ ^ (-b + ε) * F := by
    have hcount : H * Bad.card ≤ C * (P.card : ℝ) * F := by
      calc
        _ = ∑ _l ∈ Bad, H := by simp [mul_comm]
        _ ≤ ∑ l ∈ Bad, Submission.Lib.BR3SparseDegrees.attachedDegree P T l :=
          sum_le_sum (fun l hl => (mem_filter.mp hl).2.le)
        _ = ∑ x ∈ P, ((T x ∩ Bad).card : ℝ) :=
          Submission.Lib.BR3SparseDegrees.attachedDegree_mass P T Bad
        _ ≤ ∑ _x ∈ P, C * (F : ℝ) := by
          apply sum_le_sum
          intro x hx
          exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (cfg.row_cap x hx)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    apply le_of_mul_le_mul_left (a := H) _ hH
    calc H * Bad.card ≤ C * (P.card : ℝ) * F := hcount
      _ = H * (C * δ ^ (-b + ε) * F) := by
        have he : δ ^ (b - ε) * δ ^ (-b + ε) = 1 := by
          rw [← Real.rpow_add hδ, show b - ε + (-b + ε) = 0 by ring, Real.rpow_zero]
        dsimp [H]
        calc _ = (δ ^ (b - ε) * δ ^ (-b + ε)) * (C * P.card * F) := by rw [he, one_mul]
          _ = _ := by ring
  refine ⟨Bad, filter_subset _ _, ?_, ?_⟩
  · by_contra hn
    have hmass : δ ^ a * (P.card : ℝ) * F ≤ ∑ x ∈ P, ((T x ∩ Bad).card : ℝ) :=
      le_of_not_gt hn
    have hcfg := cfg.restrict_lines (fun _ _ => (inter_subset_left : T _ ∩ Bad ⊆ T _))
    have hsub : P.biUnion (fun x => T x ∩ Bad) ⊆ Bad := by
      intro l hl
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      exact (mem_inter.mp hl).2
    have hcap : ((P.biUnion (fun x => T x ∩ Bad)).card : ℝ) ≤ δ ^ (-B) :=
      (Nat.cast_le.mpr (card_le_card (hsub.trans (filter_subset _ _)))).trans hUcap
    have hest := hbound δ hδ (hδD.trans_le (min_le_left _ _)) hδ1
      P F (fun x => T x ∩ Bad) hcfg hPcap hcap hmass
    have hh := hest.trans ((Nat.cast_le.mpr (card_le_card hsub)).trans hBadcap)
    have he : δ ^ (-b + ε) = δ ^ (-b + ε / 2) * δ ^ (ε / 2) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [he] at hh
    have hcLe : c ≤ C * δ ^ (ε / 2) := by
      apply (mul_le_mul_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos hδ _) hF)).mp
      convert hh using 1 <;> ring
    have hsm := hsmall δ hδ (hδD.trans_le (min_le_right _ _))
    have hcGe : C * δ ^ (ε / 2) ≤ c / 2 := by
      have hh : 2 * (C * δ ^ (ε / 2)) / c ≤ 1 := by convert hsm using 1; ring
      have hh' := (div_le_one hc).mp hh
      linarith
    linarith
  · intro l hl hlB
    exact le_of_not_gt (fun hh => hlB (mem_filter.mpr ⟨hl, hh⟩))

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
