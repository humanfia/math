/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/ArbitraryLocalEstimate.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.HeavyLocalModel
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalEstimate
import Submission.Obl.br3_eps_global_normalization.Sampling.Packing

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Logarithmically many population levels fit any fixed small power,
uniformly over every bounded separated planar population. -/
theorem exists_population_level_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      ∃ N : ℕ, 64 / δ ^ 2 < (2 : ℝ) ^ N ∧ (N : ℝ) + 1 ≤ δ ^ (-ε) := by
  obtain ⟨C, hC, hlevels⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_packing_layers (half_pos hε)
  obtain ⟨Da, hDa, hconstant⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg
      (K := 3 * C) (half_pos hε)
  refine ⟨min Da (1 / 36), lt_min hDa (by norm_num), ?_⟩
  intro δ hδ hδD
  obtain ⟨J, hJ, hJpower, hJsize⟩ := hlevels δ hδ (hδD.trans_le (min_le_right _ _))
  have hsmall := hconstant δ hδ (hδD.trans_le (min_le_left _ _))
  refine ⟨J + 1, ?_, ?_⟩
  · rw [pow_succ (2 : ℝ) J]
    have hden : 0 < δ ^ 2 := sq_pos_of_pos hδ
    apply (div_lt_iff₀ hden).mpr
    have hh : (36 : ℝ) < 2 ^ J * δ ^ 2 := (div_lt_iff₀ hden).mp hJpower
    nlinarith only [hh]
  · have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hproduct := mul_le_mul_of_nonneg_right hsmall
      (Real.rpow_nonneg hδ.le (-(ε / 2)))
    have hpow : δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) = δ ^ (-ε) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    push_cast
    calc
      (J : ℝ) + 1 + 1 ≤ 3 * (J : ℝ) ^ 2 := by
        nlinarith only [hJr, sq_nonneg ((J : ℝ) - 1)]
      _ ≤ 3 * C * δ ^ (-(ε / 2)) := by nlinarith [hJsize]
      _ ≤ δ ^ (-ε) := by rw [hpow] at hproduct; exact hproduct

/-- An available exponent localizes to arbitrary fibers, with only a
prefix population comparison and a positive suffix-length reserve. No
regularity of the point or line grid populations is required. -/
theorem IncidenceBound.arbitrary_local_estimate {s d b κ α : ℝ}
    (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η ε D c : ℝ, 0 < η ∧ 0 < ε ∧ 0 < D ∧ 0 < c ∧
      ∀ δ R r : ℝ, 0 < δ → δ < D → 0 < R → R ≤ 1 →
        0 < r → r ≤ 1 → R * r = δ → R ≤ δ ^ κ →
      ∀ (P Q : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T → Q ⊆ P → Q.Nonempty →
        ∀ q : Plane, |q 0| ≤ 1 →
        (∀ x ∈ Q, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
        (P.card : ℝ) ≤ δ ^ (-ε) * r ^ (-d) * Q.card →
        c * R ^ (-b + α) * m ≤ ((Q.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηlocal, Dlocal, clocal, hηlocal, hDlocal, hclocal, hest⟩ :=
    hG (α / 2) (half_pos hα)
  obtain ⟨τ, Da, hτ, hDa, hbudget⟩ :=
    exists_relative_input_loss hκ hηlocal (by norm_num : (0 : ℝ) < 129600)
  let ε := min (τ / 4) (κ * α / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hετ : ε ≤ τ / 4 := min_le_left _ _
  have hεα : ε ≤ κ * α / 4 := min_le_right _ _
  obtain ⟨Db, hDb, hthreshold⟩ := exists_relative_scale_threshold hκ hDlocal
  obtain ⟨Dc, hDc, hlevels⟩ := exists_population_level_budget hε
  let c := clocal * (3 / 4 : ℝ) ^ (-b + α / 2) / 32
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ε, ε, min Da (min Db (min Dc 1)), c, hε, hε,
    by positivity, hc, ?_⟩
  intro δ R r hδ hδD hR hR1 hr hr1 hscale hRδ P Q T m hm hcfg hQP hQ q hq hbox hpopulation
  have hδDa : δ < Da := hδD.trans_le (min_le_left _ _)
  have hδDb : δ < Db := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδDc : δ < Dc := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ1 : δ ≤ 1 := (hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨N, hNpower, hNsize⟩ := hlevels δ hδ hδDc
  have hmN : m ≤ 2 ^ N := by
    obtain ⟨x, hx⟩ := hQ
    have hpacking := Submission.Obl.br3_eps_global_normalization.Sampling.plane_card_le
      hδ hδ1 (T x) (hcfg.line_bound x (hQP hx)) (hcfg.line_sep x (hQP hx))
    rw [hcfg.card_eq x (hQP hx)] at hpacking
    have hmr : (m : ℝ) ≤ (2 : ℝ) ^ N := hpacking.trans hNpower.le
    exact_mod_cast hmr
  let CP := δ ^ (-(2 * ε)) * r ^ (-d)
  let CT := δ ^ (-ε)
  have hδpow : 1 ≤ δ ^ (-(2 * ε)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (by linarith : -(2 * ε) ≤ 0)
  have hrd : 1 ≤ r ^ (-d) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : -d ≤ 0)
  have hCP : 1 ≤ CP := by dsimp [CP]; nlinarith
  have hCT : 1 ≤ CT := by
    dsimp [CT]
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -ε ≤ 0)
  have hCT2 : CT ≤ δ ^ (-(2 * ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hlevelBudget : ((N : ℝ) + 1) * δ ^ (-(2 * ε)) ≤ δ ^ (-τ) := by
    calc
      _ ≤ δ ^ (-ε) * δ ^ (-(2 * ε)) :=
        mul_le_mul_of_nonneg_right hNsize (by positivity)
      _ = δ ^ (-(3 * ε)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (-τ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hbudget' := hbudget δ R hδ hδDa hR hRδ
  have hpointLoss : (3600 * ((N : ℝ) + 1) * CP) * (6 * r) ^ d ≤
      (3 * R / 4) ^ (-ηlocal) := by
    have hcancel : (3600 * ((N : ℝ) + 1) * CP) * (6 * r) ^ d =
        3600 * (6 : ℝ) ^ d * (((N : ℝ) + 1) * δ ^ (-(2 * ε))) := by
      dsimp [CP]
      calc
        _ = ((N : ℝ) + 1) *
            ((3600 * (δ ^ (-(2 * ε)) * r ^ (-d))) * (6 * r) ^ d) := by ring
        _ = _ := by rw [prefix_point_chart_constant hδ hr]; ring
    rw [hcancel]
    have h6 : (6 : ℝ) ^ d ≤ 36 := by
      calc
        _ ≤ (6 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
        _ = 36 := by norm_num
    calc
      _ ≤ 3600 * (6 : ℝ) ^ d * δ ^ (-τ) :=
        mul_le_mul_of_nonneg_left hlevelBudget (by positivity)
      _ ≤ 129600 * δ ^ (-τ) := by
        have hh := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hδ.le (-τ))
        nlinarith only [hh]
      _ ≤ _ := hbudget'
  have hlineLoss : (32 * ((N : ℝ) + 1) * CT) * (12 : ℝ) ^ s ≤
      (3 * R / 4) ^ (-ηlocal) := by
    have h12 : (12 : ℝ) ^ s ≤ 12 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12) hs1
    have hN0 : 0 ≤ (N : ℝ) + 1 := by positivity
    have hl := (mul_le_mul_of_nonneg_left hCT2 hN0).trans hlevelBudget
    calc
      _ ≤ (32 * ((N : ℝ) + 1) * CT) * 12 :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
      _ ≤ 384 * δ ^ (-τ) := by nlinarith only [hl]
      _ ≤ 129600 * δ ^ (-τ) := by nlinarith only [Real.rpow_nonneg hδ.le (-τ)]
      _ ≤ _ := hbudget'
  have hQnc : Nonconcentrated δ d CP Q := by
    have h := nonconcentrated_of_prefix_population hδ hr hcfg.point_nc hQP hpopulation
    simpa only [show ε + ε = 2 * ε by ring, CP] using h
  obtain ⟨Q', n, μ, V, hQ'Q, hQ', hQcard, hn, hμ, hpop, hmodel, hlift⟩ :=
    arbitrary_local_configuration hδ hR hR1 hr hr1 hscale q hq hs hd hCP hCT
      Q T m N hQ hm hmN hpointLoss hlineLoss hbox
      (fun x hx y hy hxy => hcfg.point_sep x (hQP hx) y (hQP hy) hxy) hQnc
      (fun x hx l hl => (hcfg.line_bound x (hQP hx) l hl).1)
      (fun x hx => hcfg.incident x (hQP hx))
      (fun x hx => hcfg.line_nc x (hQP hx))
      (fun x hx => hcfg.card_eq x (hQP hx))
  have hsmall : 3 * R / 4 < Dlocal := hthreshold δ R hδ hδDb hR hRδ
  have hbound := hest _ (by positivity) hsmall _ n V hn hmodel
  have hbound' := (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg μ)).trans hlift
  have hRa : R ^ (α / 2) ≤ δ ^ ε := by
    calc
      _ ≤ (δ ^ κ) ^ (α / 2) := Real.rpow_le_rpow hR.le hRδ (by positivity)
      _ = δ ^ (κ * (α / 2)) := (Real.rpow_mul hδ.le _ _).symm
      _ ≤ δ ^ ε := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hfactor : R ^ (α / 2) * ((N : ℝ) + 1) ≤ 1 := by
    have hh := mul_le_mul hRa hNsize (by positivity : 0 ≤ (N : ℝ) + 1)
      (Real.rpow_nonneg hδ.le ε)
    simpa only [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero] using hh
  have hscalar : (c * R ^ (-b + α)) * (32 * ((N : ℝ) + 1)) ≤
      clocal * (3 * R / 4) ^ (-b + α / 2) := by
    have hsplit : R ^ (-b + α) = R ^ (-b + α / 2) * R ^ (α / 2) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    have hscalePower : (3 * R / 4) ^ (-b + α / 2) =
        (3 / 4 : ℝ) ^ (-b + α / 2) * R ^ (-b + α / 2) := by
      rw [show 3 * R / 4 = (3 / 4 : ℝ) * R by ring]
      exact Real.mul_rpow (by norm_num) hR.le
    dsimp [c]
    rw [hsplit, hscalePower]
    have hh := mul_le_mul_of_nonneg_left hfactor
      (by positivity : 0 ≤ clocal * (3 / 4 : ℝ) ^ (-b + α / 2) * R ^ (-b + α / 2))
    nlinarith only [hh]
  have hpop' := mul_le_mul_of_nonneg_left hpop
    (by positivity : 0 ≤ c * R ^ (-b + α))
  have hscalar' := mul_le_mul_of_nonneg_right hscalar
    (by positivity : 0 ≤ (n : ℝ) * μ)
  nlinarith only [hpop', hscalar', hbound']

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
