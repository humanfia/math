/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LocalEstimate.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Localization
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.RelativeLoss
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection

/-!
# Local incidence estimates with a prefix population budget

The population comparison in this file is explicit. In particular, no
nonconcentration bound at the dimension of a suffix chord is inferred from
the original normalized ball bound. A small prefix excess and a fixed
positive suffix length suffice to apply an available incidence exponent at
the original pair of dimensions.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)

/-- Restriction to a cell with controlled prefix population has exactly
the normalized point constant needed by the local chart. -/
theorem nonconcentrated_of_prefix_population
    {δ η ε r d : ℝ} {P Q : Finset Plane}
    (hδ : 0 < δ) (_hr : 0 < r)
    (hP : Nonconcentrated δ d (δ ^ (-η)) P) (hQP : Q ⊆ P)
    (hpopulation : (P.card : ℝ) ≤ δ ^ (-ε) * r ^ (-d) * Q.card) :
    Nonconcentrated δ d (δ ^ (-(η + ε)) * r ^ (-d)) Q := by
  apply nonconcentrated_subset_card hP hδ hQP
  have h := mul_le_mul_of_nonneg_left hpopulation
    (Real.rpow_nonneg hδ.le (-η))
  convert h using 1
  simp only [← mul_assoc, ← Real.rpow_add hδ, neg_add]

/-- The inverse point scale cancels against the rescaling factor. Only
the fixed chart constant and the prefix/input losses remain. -/
theorem prefix_point_chart_constant {δ r d τ : ℝ}
    (_hδ : 0 < δ) (hr : 0 < r) :
    (3600 * (δ ^ (-τ) * r ^ (-d))) * (6 * r) ^ d =
      3600 * (6 : ℝ) ^ d * δ ^ (-τ) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hr.le]
  have hcancel : r ^ (-d) * r ^ d = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc
    _ = (3600 * (6 : ℝ) ^ d * δ ^ (-τ)) * (r ^ (-d) * r ^ d) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- An incidence exponent at `(s,d)` applies inside every regular cell
whose prefix excess fits a fixed reserve. The lower bound retains the
original fiber cardinality, despite separation thinning and canonical
cell selection. All tolerances are chosen before the scale and the cell. -/
theorem IncidenceBound.local_estimate {s d b κ α : ℝ}
    (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η ε D c : ℝ, 0 < η ∧ 0 < ε ∧ 0 < D ∧ 0 < c ∧
      ∀ δ R r : ℝ, 0 < δ → δ < D → 0 < R → R ≤ 1 →
        0 < r → r ≤ 1 → R * r = δ → R ≤ δ ^ κ →
      ∀ (P Q : Finset Plane) (T : Plane → Finset Plane) (m n μ : ℕ),
        Configuration δ η s d m P T → Q ⊆ P → Q.Nonempty →
        ∀ q : Plane, |q 0| ≤ 1 →
        (∀ x ∈ Q, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
        (P.card : ℝ) ≤ δ ^ (-ε) * r ^ (-d) * Q.card →
        0 < n → 0 < μ → m = n * μ →
        (∀ x ∈ Q,
          ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = n) →
        (∀ x ∈ Q, ∀ a ∈ (T x).image
            (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
          ((T x).filter (fun l =>
            Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = a)).card = μ) →
        c * R ^ (-b + α) * m ≤ ((Q.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηlocal, Dlocal, clocal, hηlocal, hDlocal, hclocal, hest⟩ := hG α hα
  obtain ⟨τ, Da, hτ, hDa, hbudget⟩ :=
    exists_relative_input_loss hκ hηlocal (by norm_num : (0 : ℝ) < 129600)
  obtain ⟨Db, hDb, hthreshold⟩ := exists_relative_scale_threshold hκ hDlocal
  let c := clocal * (3 / 4 : ℝ) ^ (-b + α) / 3136
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨τ / 2, τ / 2, min Da (min Db 1), c, half_pos hτ, half_pos hτ,
    lt_min hDa (lt_min hDb zero_lt_one), hc, ?_⟩
  intro δ R r hδ hδD hR hR1 hr hr1 hscale hRδ P Q T m n μ hcfg hQP hQ
    q hq hbox hpopulation hn hμ hm hdegree huniform
  have hδDa : δ < Da := hδD.trans_le (min_le_left _ _)
  have hδDb : δ < Db := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 :=
    (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  let CP := δ ^ (-τ) * r ^ (-d)
  let CT := δ ^ (-(τ / 2))
  have hδτ : 1 ≤ δ ^ (-τ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -τ ≤ 0)
  have hrd : 1 ≤ r ^ (-d) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : -d ≤ 0)
  have hCP : 1 ≤ CP := by dsimp [CP]; nlinarith
  have hCT : 1 ≤ CT := by
    dsimp [CT]
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -(τ / 2) ≤ 0)
  have hCTτ : CT ≤ δ ^ (-τ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hbudget' := hbudget δ R hδ hδDa hR hRδ
  have hpointLoss : (3600 * CP) * (6 * r) ^ d ≤ (3 * R / 4) ^ (-ηlocal) := by
    dsimp [CP]
    rw [prefix_point_chart_constant hδ hr]
    have h6 : (6 : ℝ) ^ d ≤ 36 := by
      calc
        _ ≤ (6 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
        _ = 36 := by norm_num
    have h := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hδ.le (-τ))
    nlinarith
  have hlineLoss : 3136 * CT * (12 : ℝ) ^ s ≤ (3 * R / 4) ^ (-ηlocal) := by
    have h12 : (12 : ℝ) ^ s ≤ 12 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12) hs1
    have h1 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 3136 * CT)
    have h2 := mul_le_mul_of_nonneg_left hCTτ (by norm_num : (0 : ℝ) ≤ 37632)
    have hδτ0 := Real.rpow_nonneg hδ.le (-τ)
    nlinarith
  have hQnc : Nonconcentrated δ d CP Q := by
    have h := nonconcentrated_of_prefix_population hδ hr hcfg.point_nc hQP hpopulation
    simpa only [show τ / 2 + τ / 2 = τ by ring, CP] using h
  obtain ⟨Q', n', μ', V, hQ'Q, hQ', hQcard, hn', hμ', hpop, hmodel, hlift⟩ :=
    canonical_local_configuration hδ hR hR1 hr hr1 hscale q hq hs hd hCP hCT
      hpointLoss hlineLoss Q T n μ hQ hn hμ hbox
      (fun x hx y hy hxy => hcfg.point_sep x (hQP hx) y (hQP hy) hxy) hQnc
      (fun x hx l hl => (hcfg.line_bound x (hQP hx) l hl).1)
      (fun x hx => hcfg.incident x (hQP hx))
      (fun x hx => hcfg.line_nc x (hQP hx)) hdegree huniform
  have hsmall : 3 * R / 4 < Dlocal := hthreshold δ R hδ hδDb hR hRδ
  have hscaleEst : ScaleEstimate (3 * R / 4) ηlocal s d
      (fun k => (clocal * (3 * R / 4) ^ (-b + α)) * k) := by
    intro S hS hSb hSs hSn k W hk hW
    exact hest _ (by positivity) hsmall S k W hk
      (Configuration.of_frozen hS hSb hSs hSn hW)
  have hmain := local_union_bound_of_configuration hscaleEst
    (by positivity : 0 ≤ clocal * (3 * R / 4) ^ (-b + α))
    Q (Q'.image (localPoint r q)) T V n μ n' μ' hn' hμ' hmodel hpop hlift
  have hpower : (3 * R / 4) ^ (-b + α) = (3 / 4 : ℝ) ^ (-b + α) * R ^ (-b + α) := by
    rw [show 3 * R / 4 = (3 / 4 : ℝ) * R by ring]
    exact Real.mul_rpow (by norm_num) hR.le
  rw [hpower] at hmain
  rw [hm, Nat.cast_mul]
  dsimp [c]
  nlinarith [hmain]

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
