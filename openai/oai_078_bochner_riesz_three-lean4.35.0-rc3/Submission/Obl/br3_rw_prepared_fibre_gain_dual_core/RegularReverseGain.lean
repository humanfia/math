/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/RegularReverseGain.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularLocalBound
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SourcePower
import Submission.Obl.br3_rw_multiscale_of_expansion.WindowBudget
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.RelativeLoss
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated residual)
open Submission.Obl.br3_rw_multiscale_of_expansion
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
  (IncidenceBound Configuration ScaleEstimate)

/-- A regular reverse graph cannot have both a cardinality surplus and the
sharp original source populations if an incidence exponent above `t` is
available at the extracted point dimension. All source losses precede `N`.
The data here are concrete point sets and their assigned original fibres. -/
theorem regular_reverse_data_impossible {σ β u t b : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hβu : β < u) (hu2 : u ≤ 2)
    (ht : 0 ≤ t) (htb : t < b) (hG : IncidenceBound σ β b) :
    ∃ v : ℝ, 0 < v ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (S : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (P₀ : ℝ),
      0 < P₀ → S.Nonempty → 0 < m →
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) →
      ∀ h : ExactProfile n (2 ^ (2 * N)) 9 S (blockGrid N),
      ρ ^ (-u) ≤ (S.card : ℝ) →
      (∀ x ∈ S, (T x).card = m) →
      (∀ x ∈ S, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
      (∀ x ∈ S, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') →
      (∀ x ∈ S, Nonconcentrated ρ σ (ρ ^ (-v)) (T x)) →
      (∀ x ∈ S, ∀ l ∈ T x, |residual x l| ≤ ρ) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ S, ∀ y ∈ S, ∀ l ∈ T x, ∀ l' ∈ T y,
        ((T x).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N k) z =
          Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N k) l)).card =
        ((T y).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N k) z =
          Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh N k) l')).card) →
      ρ ^ (t + v) * P₀ ≤ (m : ℝ) →
      (∀ a : ℕ, a ≤ n → ρ ≤ mesh N a → ∀ x ∈ S,
        (((cell S (blockGrid N a) x).biUnion T).card : ℝ) ≤
          ρ ^ (-v) * (mesh N a) ^ t * P₀) → False := by
  classical
  let α := (b - t) / 4
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨η₀, D₀, c₀, hη₀, hD₀, hc₀, hestimate⟩ := hG α hα
  obtain ⟨θ, hθ, n₀, hwindow⟩ :=
    CardinalityWindow.exists_long_cardinality_window u β hβ hβu hu2
  let κ := min θ 1
  have hκ : 0 < κ := lt_min hθ zero_lt_one
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκθ : κ ≤ θ := min_le_left _ _
  let v := min (η₀ / 2) (min (κ * η₀ / 4) (κ * (b - t) / 16))
  have hv : 0 < v := by dsimp [v]; positivity
  have hvη : v ≤ η₀ / 2 := min_le_left _ _
  have hvκη : v ≤ κ * η₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hvgap : v ≤ κ * (b - t) / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hvη₀ : v ≤ η₀ := by linarith
  have hreserve : v < κ * η₀ := by nlinarith [mul_pos hκ hη₀]
  have heffective : 0 ≤ b - t - α := by dsimp [α]; linarith
  let cL := c₀ * (3 / 4 : ℝ) ^ (-b + α) / 3136
  have hcL : 0 < cL := by dsimp [cL]; positivity
  let cS := min c₀ cL
  have hcS : 0 < cS := lt_min hc₀ hcL
  let margin := κ * (b - t) / 2
  have hmargin : 0 < margin := by dsimp [margin]; positivity
  have hexponent : margin ≤ κ * (b - t - α) - 2 * v := by
    dsimp [margin, α]
    nlinarith only [hvgap, hv]
  obtain ⟨Dfinal, hDfinal, hfinal⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      hmargin (show 0 < 2 / cS by positivity)
  obtain ⟨Dscale, hDscale, hscalebudget⟩ :=
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.exists_relative_scale_threshold
      hκ hD₀
  let Kline := 3136 * (12 : ℝ) ^ σ
  have hKline : 0 < Kline := by dsimp [Kline]; positivity
  obtain ⟨Dline, hDline, hlinebudget⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_coarse_loss_budget
      hKline hκ hη₀ hreserve
  refine ⟨v, hv, ?_⟩
  intro N hN
  let KG := (9 * ((2 : ℝ) ^ N) ^ β) * (mesh N 2) ^ (-β)
  let KL := (3600 * 9 * ((2 : ℝ) ^ N) ^ β) * (24 * (2 : ℝ) ^ N) ^ β
  have hKG : 0 < KG := by dsimp [KG]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (mesh_pos N 2) _)
  have hKL : 0 < KL := by dsimp [KL]; positivity
  obtain ⟨DG, hDG, hglobalbudget⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_coarse_loss_budget
      (q := 0) hKG zero_lt_one hη₀ (by simpa using hη₀)
  obtain ⟨DL, hDL, hpointbudget⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_coarse_loss_budget
      (q := 0) hKL hκ hη₀ (mul_pos hκ hη₀)
  obtain ⟨Dprec, hDprec, hprecision⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      hκ (show 0 < 4 * (2 : ℝ) ^ N by positivity)
  let D := min D₀ (min Dfinal (min Dscale (min Dline
    (min DG (min DL (min Dprec (4 * mesh N n₀)))))))
  have hdepthpos : 0 < 4 * mesh N n₀ := mul_pos (by norm_num) (mesh_pos N n₀)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev S T m P₀ hP₀ hS hm hSbox hSsep h hcard
    hTcard hTbox hTsep hTnc hTinc hTreg hM hsource
  obtain ⟨hρD₀, hρfinal, hρscale, hρline, hρG, hρL, hρprec, hρdepth⟩ :
      ρ < D₀ ∧ ρ < Dfinal ∧ ρ < Dscale ∧ ρ < Dline ∧
        ρ < DG ∧ ρ < DL ∧ ρ < Dprec ∧ ρ < 4 * mesh N n₀ := by
    simpa only [D, lt_min_iff] using hρD
  have hn₀n := depth_gt_of_small_separation N n₀ n hρdepth hscale
  have hn : 0 < n := (Nat.zero_le n₀).trans_lt hn₀n
  have hscalerho : mesh N n ≤ ρ := hscale.trans (by linarith)
  obtain ⟨a, han, hlength, _, hcellnc, _⟩ :=
    hwindow N n hN hn₀n.le ρ hρ hscalerho hprev S h hS hcard
  have hκlength : κ * n ≤ (n - a : ℕ) :=
    (mul_le_mul_of_nonneg_right hκθ (Nat.cast_nonneg n)).trans hlength
  let R := mesh N (n - a)
  have hR : 0 < R := mesh_pos N (n - a)
  have hRbound : R ≤ ρ ^ κ := relative_mesh_le_rpow hρ hκ.le hscalerho hκlength
  have hRK : (4 * (2 : ℝ) ^ N) * R ≤ 1 :=
    (mul_le_mul_of_nonneg_left hRbound (by positivity)).trans
      (hprecision ρ hρ hρprec)
  have hparent : ρ ≤ mesh N a := by
    have hrad := (relative_radius_bounds hn han hscale hprev).2
    have hrad' := (div_lt_iff₀ hR).mp hrad
    have hK := mul_le_mul_of_nonneg_right hRK (mesh_pos N a).le
    nlinarith only [hrad', hK]
  have hmesh1 (k : ℕ) : mesh N k ≤ 1 := by
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using mesh_mono N (Nat.zero_le k)
  obtain ⟨x₀, hx₀⟩ := hS
  let Q := cell S (blockGrid N a) x₀
  have hQS : Q ⊆ S := filter_subset _ _
  have hQ : Q.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  let CP := (9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β)
  have hQnc : Nonconcentrated ρ β CP Q := hcellnc x₀ hx₀
  have hsrc : ((Q.biUnion T).card : ℝ) ≤ ρ ^ (-v) * (mesh N a) ^ t * P₀ :=
    hsource a han hparent x₀ hx₀
  have hsmall : ρ ^ margin < cS := by
    have hh := hfinal ρ hρ hρfinal
    have hh' := mul_le_mul_of_nonneg_left hh hcS.le
    have heq : cS * ((2 / cS) * ρ ^ margin) = 2 * ρ ^ margin := by field_simp [hcS.ne']
    rw [heq, mul_one] at hh'
    linarith
  have finish (c : ℝ) (hcc : cS ≤ c)
      (hpow : c ≤ ρ ^ (κ * (b - t - α) - 2 * v)) : False := by
    have hh := (hcc.trans hpow).trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hexponent)
    exact (not_le_of_gt hsmall) hh
  by_cases ha : a < 3
  · have hCPKG : CP ≤ KG := initial_point_constant_le (by omega) hβ
    have hKGρ : KG ≤ ρ ^ (-η₀) := by
      have hh := hglobalbudget ρ hρ hρG ρ hρ (by simp)
      simp only [neg_zero, Real.rpow_zero, mul_one] at hh
      exact hh.trans (Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith))
    have hpoint : Nonconcentrated ρ β (ρ ^ (-η₀)) Q :=
      hQnc.mono_constant hρ (hCPKG.trans hKGρ)
    have hline : ∀ x ∈ Q, Nonconcentrated ρ σ (ρ ^ (-η₀)) (T x) := by
      intro x hx
      exact (hTnc x (hQS hx)).mono_constant hρ
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
    have hcfg : Configuration ρ η₀ σ β m Q T :=
      Configuration.of_frozen hQ (fun x hx => hSbox x (hQS hx))
        (fun x hx y hy hne => hSsep x (hQS hx) y (hQS hy) hne) hpoint
        (fun x hx => ⟨hTcard x (hQS hx), hTbox x (hQS hx), hTsep x (hQS hx),
          hline x hx, hTinc x (hQS hx)⟩)
    have hlower := hestimate ρ hρ hρD₀ Q m T hm hcfg
    have hupper : ((Q.biUnion T).card : ℝ) ≤ ρ ^ (-v) * (1 : ℝ) ^ t * P₀ := by
      have hh := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (mesh_pos N a).le (hmesh1 a) ht) (Real.rpow_nonneg hρ.le (-v))
      have hu : ((Q.biUnion T).card : ℝ) ≤ ρ ^ (-v) * P₀ :=
        hsrc.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hh) hP₀.le)
      simpa only [Real.one_rpow, mul_one] using hu
    apply finish c₀ (min_le_left _ _)
    exact source_power_le hρ hρ (by norm_num) hc₀ hP₀ ht heffective
      (by simp) (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hκ1) hM hlower hupper
  · let r := ρ / R
    have hr : 0 < r := div_pos hρ hR
    have hr1 : r ≤ 1 := relative_radius_le_one hN han (by omega) hscale hprev
    have hR1 : R ≤ 1 := hmesh1 (n - a)
    have hfactor : R * r = ρ := by dsimp [r]; field_simp [hR.ne']
    have hCP : 1 ≤ CP := by
      have hb : 1 ≤ ((2 : ℝ) ^ N) ^ β :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) hβ
      have hmA : 1 ≤ (mesh N a) ^ (-β) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (mesh_pos N a) (hmesh1 a)
          (show -β ≤ 0 by linarith)
      dsimp [CP]
      calc
        (1 : ℝ) ≤ 9 * ((2 : ℝ) ^ N) ^ β := by linarith only [hb]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hmA
    have hCT : 1 ≤ ρ ^ (-v) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (show -v ≤ 0 by linarith)
    have hquarter : (3 * R) ^ (-η₀) ≤ (3 * R / 4) ^ (-η₀) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hpointLoss : (3600 * CP) * (6 * r) ^ β ≤ (3 * R / 4) ^ (-η₀) := by
      have hh := hpointbudget ρ hρ hρL R hR hRbound
      simp only [neg_zero, Real.rpow_zero, mul_one] at hh
      exact (conditional_point_loss_le hn han hβ hscale hprev).trans (hh.trans hquarter)
    have hlineLoss : 3136 * ρ ^ (-v) * (12 : ℝ) ^ σ ≤ (3 * R / 4) ^ (-η₀) := by
      have hh := (hlinebudget ρ hρ hρline R hR hRbound).trans hquarter
      convert hh using 1 <;> dsimp [Kline] <;> ring
    have hbox : ∀ x ∈ Q, |x 0 - x₀ 0| ≤ r ∧ |x 1 - x₀ 1| ≤ r := by
      intro x hx
      have hq := (mem_filter.mp hx).2
      have hrad : mesh N a ≤ r := by
        have hh := (relative_radius_bounds hn han hscale hprev).1
        change 4 * mesh N a ≤ r at hh
        linarith [mesh_pos N a]
      constructor
      · exact (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N a x x₀ hq 0).le.trans
          (by simpa only [mesh] using hrad)
      · exact (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N a x x₀ hq 1).le.trans
          (by simpa only [mesh] using hrad)
    have hlocalScale : 3 * R / 4 < D₀ := hscalebudget ρ R hρ hρscale hR hRbound
    have hlocalEstimate : ScaleEstimate (3 * R / 4) η₀ σ β
        (fun k => (c₀ * (3 * R / 4) ^ (-b + α)) * k) := by
      intro P hP hPb hPs hPn k U hk hU
      exact hestimate _ (by positivity) hlocalScale P k U hk
        (Configuration.of_frozen hP hPb hPs hPn hU)
    have hlocal := local_bound_of_regular_fibres hρ hR hR1 hr hr1 hfactor x₀
      (hSbox x₀ hx₀).1 hσ hβ hCP hCT hpointLoss hlineLoss Q T m hQ hm hbox
      (fun x hx y hy hne => hSsep x (hQS hx) y (hQS hy) hne) hQnc
      (fun x hx l hl => (hTbox x (hQS hx) l hl).1)
      (fun x hx => hTinc x (hQS hx)) (fun x hx => hTnc x (hQS hx))
      (fun x hx => hTcard x (hQS hx))
      (fun x hx y hy => hTreg (n - a) (Nat.sub_le _ _) x (hQS hx) y (hQS hy))
      hlocalEstimate (by positivity)
    have hpower : (3 * R / 4) ^ (-b + α) =
        (3 / 4 : ℝ) ^ (-b + α) * R ^ (-b + α) := by
      rw [show 3 * R / 4 = (3 / 4 : ℝ) * R by ring]
      exact Real.mul_rpow (by norm_num) hR.le
    have hlower : cL * R ^ (-b + α) * m ≤ ((Q.biUnion T).card : ℝ) := by
      calc
        _ = ((c₀ * (3 * R / 4) ^ (-b + α)) / 3136) * m := by
          rw [hpower]
          dsimp [cL]
          ring
        _ ≤ _ := hlocal
    have hnumericScale : R * mesh N a ≤ ρ := by
      calc
        _ = mesh N n := by rw [mesh_window_factor N a n han]; ring
        _ ≤ _ := hscalerho
    apply finish cL (min_le_right _ _)
    exact source_power_le hρ hR (mesh_pos N a) hcL hP₀ ht heffective
      hnumericScale hRbound hM hlower hsrc

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
