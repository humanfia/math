-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowScalars.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowBudget

/-! Actual window degree and code counts for arbitrary point dimension. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcAvg_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:30-118, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The arc averages of the reference pin.** -/
theorem arcAvg_bounds {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) (hr1 : r < 1) (hn : 0 < n)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {d : ℝ}
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) {j : ℕ} (hj : j ≤ n) :
    (palScale r n j / r) ^ s * r ^ (ε + d) ≤ arcAvg (palScale r n j) S p₀ ∧
      arcAvg (palScale r n j) S p₀ ≤ 2 ^ s * (palScale r n j / r) ^ s * r ^ (-(ε + d)) := by
  have hr : 0 < r := hC.fail.r_pos
  have hne := bushOf_nonempty hC.failS hp₀
  have hB := palBase_gt_one hr hr1 hn
  have hBpos : 0 < palBase r n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the number of arcs is `B ^ F j`
  have hcount : (((bushOf S p₀).image (arcOf (palScale r n j))).card : ℝ) =
      palBase r n ^ (bushProfile r n S p₀ j) := by
    rw [image_arcOf_eq_cellOf]
    unfold bushProfile cellProfile
    rw [Real.rpow_logb hBpos (by linarith : palBase r n ≠ 1)
      (by exact_mod_cast cellCount_pos hne _)]
    rfl
  have hF := abs_le.mp (hunif j hj)
  set ρj := palScale r n j with hρj
  have hρj0 : 0 < ρj := by rw [hρj, palScale_eq_rpow hr]; positivity
  have hρjr : ρj = r ^ ((j : ℝ) / n) := palScale_eq_rpow hr n j
  -- `B ^ (s j ± d n) = ρj ^ (-s) r ^ (∓ d)`
  have hpow : ∀ u : ℝ, palBase r n ^ (s * j + u * n) = ρj ^ (-s) * r ^ (-u) := by
    intro u
    rw [palBase_rpow_eq hr, hρjr, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    field_simp
    ring
  have hup : palBase r n ^ (bushProfile r n S p₀ j) ≤ ρj ^ (-s) * r ^ (-d) := by
    rw [← hpow d]
    exact Real.rpow_le_rpow_of_exponent_le hB.le (by linarith [hF.2])
  have hlo : ρj ^ (-s) * r ^ (-(-d)) ≤ palBase r n ^ (bushProfile r n S p₀ j) := by
    rw [← hpow (-d)]
    exact Real.rpow_le_rpow_of_exponent_le hB.le (by nlinarith [hF.1])
  rw [neg_neg] at hlo
  -- the size of the bush
  have hbush_lo : r ^ (ε - s) ≤ ((bushOf S p₀).card : ℝ) := hC.failS.D_card p₀ hp₀
  obtain ⟨e₀, he₀⟩ := hne
  have he₀1 : ‖e₀‖ = 1 := by
    have := (hC.failS.D_mem (p₀, e₀) (mem_bushOf.mp he₀)).2
    exact this
  have hbush_hi : ((bushOf S p₀).card : ℝ) ≤ r ^ (-ε) * (2 / r) ^ s := by
    have h := hC.failS.D_kt p₀ hp₀ e₀ he₀1 2 (by linarith)
    have hall : (bushOf S p₀).filter (fun e => dist e e₀ ≤ 2) = bushOf S p₀ := by
      apply Finset.filter_true_of_mem
      intro e he
      have he1 : ‖e‖ = 1 := (hC.failS.D_mem (p₀, e) (mem_bushOf.mp he)).2
      calc dist e e₀ ≤ ‖e‖ + ‖e₀‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ = 2 := by rw [he1, he₀1]; norm_num
    rw [hall] at h
    exact h
  have hcount0 : 0 < palBase r n ^ (bushProfile r n S p₀ j) := Real.rpow_pos_of_pos hBpos _
  have hρs : (ρj / r) ^ s = ρj ^ s * r ^ (-s) := by
    rw [Real.div_rpow hρj0.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hρneg : ρj ^ (-s) = (ρj ^ s)⁻¹ := Real.rpow_neg hρj0.le s
  unfold arcAvg
  rw [hcount]
  constructor
  · -- lower bound
    rw [le_div_iff₀ hcount0]
    calc (ρj / r) ^ s * r ^ (ε + d) * palBase r n ^ (bushProfile r n S p₀ j)
        ≤ (ρj / r) ^ s * r ^ (ε + d) * (ρj ^ (-s) * r ^ (-d)) := by
          apply mul_le_mul_of_nonneg_left hup; positivity
      _ = r ^ (ε - s) := by
          rw [hρs, hρneg]
          have h1 : ρj ^ s ≠ 0 := (Real.rpow_pos_of_pos hρj0 s).ne'
          field_simp
          repeat rw [← Real.rpow_add hr]
          congr 1; ring
      _ ≤ _ := hbush_lo
  · -- upper bound
    rw [div_le_iff₀ hcount0]
    calc ((bushOf S p₀).card : ℝ) ≤ r ^ (-ε) * (2 / r) ^ s := hbush_hi
      _ = 2 ^ s * (ρj / r) ^ s * r ^ (-(ε + d)) * (ρj ^ (-s) * r ^ d) := by
          rw [hρs, hρneg, Real.div_rpow (by norm_num) hr.le]
          have h1 : ρj ^ s ≠ 0 := (Real.rpow_pos_of_pos hρj0 s).ne'
          have h2 : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
          field_simp
          rw [Real.rpow_neg hr.le s]
          field_simp
          repeat rw [← Real.rpow_add hr]
          congr 1; ring
      _ ≤ 2 ^ s * (ρj / r) ^ s * r ^ (-(ε + d)) * palBase r n ^ (bushProfile r n S p₀ j) := by
          apply mul_le_mul_of_nonneg_left hlo; positivity

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_window_contradiction, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAContradiction.lean:48-231, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped Classical

/-- The actual minimum degree in a window satisfies both quadratic and
code-count bounds, using an assigned-pin moment at its outer scale. -/
theorem Config.window_scalar_bounds_of_moment {r s θ ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hn : 0 < n) (hr1 : r < 1) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : 10 * r ≤ palScale r n a) (hδρ30 : 30 * palScale r n a ≤ palScale r n h)
    (hρ142 : 142 * palScale r n h ≤ 1 / 2)
    {d : ℝ} (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n)
    {c₂ : ℝ} (hrc : r ≤ c₂) (hcfar : r ^ (-κ) * c₂ ^ (θ - s) ≤ 1 / 2)
    (Cp : ℝ) (hCp : 0 ≤ Cp)
    (hsecond : (∑ t ∈ S.image (fun q => tb h (cls q)),
      (((S.filter (fun q => tb h (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
        Cp * ((S.image Prod.fst).card : ℝ) ^ 2)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q)))) :
    let Z := windowCountConstant r s ε c₂ Cp (S.image cls).card
    ∃ M : ℝ, 0 < M ∧
      (∀ x ∈ windowPins S cls tb a h T,
        M ≤ (((windowLines S cls tb a h T).filter
          (fun j => windowPin S cls tb a h T j x)).card : ℝ)) ∧
      64 * ((windowLines S cls tb a h T).card : ℝ) ≤ winK0J r s ε d Z * M ^ 2 ∧
      8 * ((windowLines S cls tb a h T).card : ℝ) / M ≤
        winC2 r s ε d Z * (palScale r n h / palScale r n a) ^ s := by
  dsimp only
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  set K := r ^ (-ε) with hK
  have hr0 : 0 < r := hC.fail.r_pos
  have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
  have hδ0 : 0 < δ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hδρ2 : 2 * δ ≤ ρ := by linarith
  have hrδ1 : r ≤ δ := by linarith
  -- arc averages
  set avgH := arcAvg ρ S p₀ with havgH
  set avgA := arcAvg δ S p₀ with havgA
  obtain ⟨havgH_lo, havgH_hi⟩ := arcAvg_bounds hC hr1 hn hp₀ hunif hh
  obtain ⟨havgA_lo, -⟩ := arcAvg_bounds hC hr1 hn hp₀ hunif ha
  have havgH0 : 0 < avgH := lt_of_lt_of_le (by positivity) havgH_lo
  -- pin degree
  have harc : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      avgH ≤ K * ((arcNormals ρ S p e).card : ℝ) := by
    intro p _ e he
    exact (hC.arc_avg_bounds hh hp₀ (p, e) (mem_bushOf.mp he)).2
  set Kc := K ^ 2 * arcTubeConst with hKc
  have hCa : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  have hKc0 : 0 < Kc := by positivity
  set q := 2 * K * 3 ^ s with hq
  set u := (δ / r) ^ s with hu
  have hq0 : 0 < q := by positivity
  have hu0 : 0 < u := by positivity
  set M := avgH / (Kc * (q * u)) with hM
  have hM0 : 0 < M := by positivity
  have h3δ : (3 * δ / r) ^ s = 3 ^ s * u := by
    rw [hu, show 3 * δ / r = 3 * (δ / r) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  have hdeg : ∀ x ∈ windowPins S cls tb a h T,
      M ≤ (((windowLines S cls tb a h T).filter
        (fun j => windowPin S cls tb a h T j x)).card : ℝ) := by
    intro x hx
    have hpd := window_pin_degree hC ha hh hrδ1 (by linarith) hρ142 hK0
      (hC.bal_pin_tube2 h hh a ha) harc T hx
    have e : M = avgH / (K ^ 2 * arcTubeConst) / (2 * (K * (3 * δ / r) ^ s)) := by
      rw [hM, hKc, hq, h3δ]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  -- the window count
  set Z := windowCountConstant r s ε c₂ Cp (S.image cls).card with hZ
  have hcount := window_lines_card_le_avg_of_moment hC hs0 hs1 ha hh hrδ hδρ2 hρ142 hT hp₀ hrc hcfar
    Cp hCp hsecond
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; unfold windowCountConstant
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg
      (quadConst_nonneg hr0 hK0.le (by linarith)) (Nat.cast_nonneg _)))
      (mul_nonneg nearTubeConst_pos.le hCp)
  set v := r ^ (ε + d) with hv
  set Rm := r ^ (ε - s) with hRm
  have hv0 : 0 < v := Real.rpow_pos_of_pos hr0 _
  have hRm0 : 0 < Rm := Real.rpow_pos_of_pos hr0 _
  -- `64 #J ≤ K0J M²`
  have hq64 := quad_algebra (Jc := ((windowLines S cls tb a h T).card : ℝ)) (Z := Z) (a := avgA)
    (H := avgH) (Kc := Kc) (K := K) (Rm := Rm) (u := u) (v := v) (q := q) hZ0 hKc0 hK0 havgH0
    hRm0 hu0 hv0 hq0 hcount havgA_lo
  have hK0J : 64 * Z * Kc ^ 4 * (2 * (49 * K)) ^ 2 * q ^ 2 / (v ^ 2 * Rm ^ 2) =
      winK0J r s ε d Z := by
    unfold winK0J; rw [hKc, hq, hv, hRm]
  rw [hK0J] at hq64
  -- `8 #J / M ≤ winC2 (ρ / δ)^s`
  have hHu : avgH / u ≤ 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s := by
    rw [div_le_iff₀ hu0]
    have e1 : (ρ / δ) ^ s * (δ / r) ^ s = (ρ / r) ^ s := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have e : 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s * u = 2 ^ s * (ρ / r) ^ s * r ^ (-(ε + d)) := by
      calc 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s * u
          = 2 ^ s * r ^ (-(ε + d)) * ((ρ / δ) ^ s * (δ / r) ^ s) := by rw [hu]; ring
        _ = 2 ^ s * (ρ / r) ^ s * r ^ (-(ε + d)) := by rw [e1]; ring
    rw [e]; exact havgH_hi
  have hcode0 := code_algebra (Jc := ((windowLines S cls tb a h T).card : ℝ)) (Z := Z)
    (a := avgA) (H := avgH) (Kc := Kc) (K := K) (Rm := Rm) (u := u) (v := v) (q := q)
    (Hu := 2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s) hZ0 hKc0 hK0 havgH0 hRm0 hu0 hv0 hq0 hcount
    havgA_lo hHu
  have hC2 : 8 * Z * Kc ^ 3 * (2 * (49 * K)) ^ 2 * q * (2 ^ s * r ^ (-(ε + d)) * (ρ / δ) ^ s) /
      (v ^ 2 * Rm ^ 2) = winC2 r s ε d Z * (ρ / δ) ^ s := by
    unfold winC2; rw [hKc, hq, hv, hRm]; ring
  rw [hC2] at hcode0
  exact ⟨M, hM0, hdeg, hq64, hcode0⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
