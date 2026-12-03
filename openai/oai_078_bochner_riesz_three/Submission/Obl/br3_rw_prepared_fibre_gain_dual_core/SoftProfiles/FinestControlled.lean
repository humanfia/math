/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/FinestControlled.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.ConfigurationRegularization
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreeJoint
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.FinestReverseGain
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.FinestDualParameters

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (Cfg grid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning
  (grid_mesh_eq_iff_q grid_mesh_image_card mesh_rpow_eq)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The actual finest reverse engine applies after actual regularization
and uncapped sharp joint pruning. The input configuration need not be
regular and its pencil degree has no upper cardinality cap. -/
theorem finest_controlled_gain {s d t θ β u b : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (hθ : 0 < θ)
    (hR : Rate s d t) (hβ : 0 ≤ β) (hβu : β < u) (hu2 : u ≤ 2)
    (htb : t < b) (hqu : u < (s + θ / 2) + t)
    (hDual : IncidenceBound (d - t) β b) :
    ∃ e η ψ D : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (∀ j : ℕ, ((P.image (blockGrid 1 j)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d) →
        ρ ^ (-(s + θ)) ≤ (m : ℝ) →
      ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨a, ha, hfinest⟩ := RegularDualGain.finest_gain_of_incidence_bound
    hσ hβ hβu hu2 ht htb hqu hDual
  obtain ⟨ψ, ηJ, hψ, hηJ, hjoint⟩ := CardFree.joint_pruning hs hs1 hd hd2 ht hσ ha hR
  let χ := min (θ / 4) (min (a / 4) (ηJ / 4))
  have hχ : 0 < χ := by dsimp [χ]; positivity
  have hχθ : χ ≤ θ / 4 := min_le_left _ _
  have hχa : χ ≤ a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hχη : χ ≤ ηJ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨J, hJ, Dr, hDr, hreg⟩ := regularize_natural_configuration hχ
  obtain ⟨Dj, hDj, hJjoint⟩ := hjoint J hJ
  obtain ⟨Df, hDf, hJfine⟩ := hfinest J hJ
  refine ⟨a / 2, ηJ / 4, ψ, min Dr (min Dj Df), by positivity, by positivity,
    hψ, by positivity, ?_⟩
  intro ρ hρ hρD hρ1 P m T hm hcfg hprefix hmexcess
  obtain ⟨hρDr, hrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρDj, hρDf⟩ := lt_min_iff.mp hrest
  obtain ⟨n, hscale, hprev, hregularize⟩ := hreg ρ hρ hρDr hρ1.le
  obtain ⟨Q, m', W, hQP, hWT, hQ, _hQret, hmret, hm', hcfgR, hregQ, hregW⟩ :=
    hregularize (ηJ / 4) s d P m T hm hcfg
  have hcfgJ := hcfgR.weaken hρ hρ1.le (show ηJ / 4 + χ ≤ ηJ by linarith) le_rfl le_rfl
  have hCJ : Cfg ρ ηJ s d Q m' W :=
    ⟨hcfgJ.nonempty, hcfgJ.point_bound, hcfgJ.point_sep, hcfgJ.point_nc, hm', hcfgJ.frozen_fibers⟩
  have hq : ∀ k x i, blockGrid J k x i = ⌊(2 : ℝ) ^ (J * k) * x i⌋ := fun _ _ _ => rfl
  have hiff := grid_mesh_eq_iff_q J (blockGrid J) hq
  have hregQ' : ∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
      (Q.filter (fun z => grid (mesh J k) z = grid (mesh J k) x)).card =
        (Q.filter (fun z => grid (mesh J k) z = grid (mesh J k) y)).card := by
    simpa only [hiff] using hregQ
  have hregW' := hregW
  simp only [← hiff] at hregW'
  have hpop k (_hk : k ≤ n) : ((Q.image (grid (mesh J k))).card : ℝ) ≤
      ρ ^ (-ψ) * (mesh J k) ^ (-d) := by
    have hb : blockGrid 1 (J * k) = blockGrid J k := by
      funext x i
      simp only [blockGrid, Nat.one_mul]
    have hh := (Nat.cast_le.mpr (card_le_card (image_subset_image (f := blockGrid 1 (J * k)) hQP))).trans
      (hprefix (J * k))
    simpa only [grid_mesh_image_card J (blockGrid J) hq, mesh_rpow_eq, neg_neg, hb] using hh
  obtain ⟨G, hGW, hmass, _hball, _hcell, hreverse, hsource⟩ :=
    hJjoint ρ hρ hρDj hρ1 n hscale hprev Q m' W hCJ hregQ' hregW' hpop
  have hmexcess' : ρ ^ (-(s + θ / 2)) ≤ (m' : ℝ) := by
    calc
      _ ≤ ρ ^ (χ - (s + θ)) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
      _ = ρ ^ χ * ρ ^ (-(s + θ)) := by
        simp only [sub_eq_add_neg, Real.rpow_add hρ]
      _ ≤ ρ ^ χ * m := mul_le_mul_of_nonneg_left hmexcess (by positivity)
      _ ≤ _ := hmret
  have hbound : ρ ^ (-(t + a)) * m' ≤ ((Q.biUnion W).card : ℝ) :=
    hJfine ρ hρ hρDf hρ1 n hscale hprev Q m' W G hQ hm'
      hcfgJ.point_bound hcfgJ.point_sep hcfgJ.card_eq hcfgJ.line_bound hcfgJ.line_sep
      hcfgJ.incident hmexcess' hGW hmass hsource hreverse
  have hU : Q.biUnion W ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hQP hx, hWT x hx hl⟩
  have hscalar : ρ ^ (-(t + a / 2)) ≤ ρ ^ (-(t + a)) * ρ ^ χ := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  calc
    _ ≤ (ρ ^ (-(t + a)) * ρ ^ χ) * m := mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg _)
    _ = ρ ^ (-(t + a)) * (ρ ^ χ * m) := by ring
    _ ≤ ρ ^ (-(t + a)) * m' := mul_le_mul_of_nonneg_left hmret (by positivity)
    _ ≤ ((Q.biUnion W).card : ℝ) := hbound
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hU)

/-- The strict compact soft baseline supplies the upgraded dual rate;
the finest controlled gain consequently has no separate analytic input. -/
theorem finest_controlled_gain_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hsgap : κ ≤ s - 2 * γ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ e η ψ D : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (∀ j : ℕ, ((P.image (blockGrid 1 j)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d) →
        ρ ^ (-(s + θ)) ≤ (m : ℝ) →
      ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let t := (d + s) / 2 - γ
  have hspos : 0 < s := hκ.trans_le hs
  obtain ⟨β, u, b, hβ, hβu, hu2, hqu, htb, hDual⟩ :=
    RegularDualGain.exists_finest_dual_rate hκ hγ hs hd hgap (show t = (d + s) / 2 - γ from rfl)
      hσgap hsgap (show 0 < θ / 2 by positivity) hbase
  exact finest_controlled_gain hspos.le (by linarith) (by linarith) (by linarith)
    (show 0 ≤ t by dsimp [t]; linarith) (show 0 ≤ d - t by dsimp [t]; linarith)
    hθ (hbase s d hs hs1 hsd hd.le) hβ hβu hu2 htb hqu hDual

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
