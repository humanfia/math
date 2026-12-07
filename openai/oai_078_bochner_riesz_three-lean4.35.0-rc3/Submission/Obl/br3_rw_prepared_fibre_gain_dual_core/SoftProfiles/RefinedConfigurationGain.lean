/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/RefinedConfigurationGain.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CoarseControlled
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.WitnessTransfer
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalSource

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A genuine retained regular primal configuration with small reverse
prefixes gives the original coarse-excess gain. All counts, the witness,
the source point prefixes, and the pencil mass transfer are derived from
the original data. The remaining hypotheses describe the actual retained
configuration, without assuming any gain for it. -/
theorem gain_of_retained_configuration_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hsgap : κ ≤ s - 2 * γ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ e ψ v c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < v ∧ 0 < c ∧
      ∀ J N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ η : ℝ, ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (m : ℝ) ≤ ρ ^ (-s - θ / 16) →
        (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          (cell (T x) (blockGrid N j) l).card = (cell (T y) (blockGrid N j) l').card) →
        (∀ j : ℕ, j ≤ n → ((P.image (blockGrid N j)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * j)) ^ d) →
        (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧
          ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
            (((T x).image (blockGrid N k)).card : ℝ)) →
      ∀ n' : ℕ, mesh J n' ≤ (2 * ρ) / 4 → (2 * ρ) / 4 < mesh J (n' - 1) →
      ∀ (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
        Q ⊆ P → 0 < m' → Configuration (2 * ρ) v s d m' Q W →
        (∀ x ∈ Q, W x ⊆ terminalPencil (mesh N n) P T x) →
        ρ ^ v * m ≤ (m' : ℝ) →
        (∀ j : ℕ, j ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q,
          (cell Q (blockGrid J j) x).card = (cell Q (blockGrid J j) y).card) →
        (∀ j : ℕ, j ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          (cell (W x) (blockGrid J j) l).card = (cell (W y) (blockGrid J j) l').card) →
        (∀ l ∈ Q.biUnion W, ∀ j : ℕ,
          (((Q.filter (fun x => l ∈ W x)).image (blockGrid 1 j)).card : ℝ) ≤
            (2 * ρ) ^ (-v) * ((2 : ℝ) ^ j) ^ (d - ((d + s) / 2 - γ))) →
        c * ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let t := (d + s) / 2 - γ
  have hspos : 0 < s := hκ.trans_le hs
  have hdpos : 0 < d := by linarith
  obtain ⟨eC, ηC, ψC, vC, heC, hηC, hψC, hvC, hgain⟩ :=
    coarse_controlled_gain_on_core hκ hγ hs hs1 hsd hd hgap hσgap hsgap
      (show 0 < θ / 4 by positivity) hbase
  let v := min ηC (min vC (min (θ / 4) (eC / 4)))
  have hv : 0 < v := lt_min hηC (lt_min hvC (lt_min (by positivity) (by positivity)))
  have hvη : v ≤ ηC := min_le_left _ _
  have hvK : v ≤ vC := (min_le_right _ _).trans (min_le_left _ _)
  have hvθ : v ≤ θ / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hve : v ≤ eC / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let ψ := ψC / 2
  let e := eC / 2
  let c := (2 : ℝ) ^ (-(t + eC))
  obtain ⟨Dm, hDm, hcap⟩ := exists_doubled_degree_cap_cutoff s θ hθ
  obtain ⟨Dl, hDl, hlogcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 2 by positivity) (by norm_num : (0 : ℝ) < 32)
  refine ⟨e, ψ, v, c, by dsimp [e]; positivity, by dsimp [ψ]; positivity,
    hv, by dsimp [c]; positivity, ?_⟩
  intro J N
  obtain ⟨Dg, hDg, hglobal⟩ := hgain J
  obtain ⟨Dw, hDw, hwitness⟩ := retained_excess_on_new_grid hspos.le hθ J
  obtain ⟨Dp, hDp, hpoint⟩ := original_prefix_allowance hdpos.le hψC N
  refine ⟨min (Dg / 2) (min Dw (min Dp (min Dm (min Dl (1 / 2))))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 η n hscale P m T hm hcfg hmcap hregT hprefix hexcess n' hscale' hprev'
    Q m' W hQP hm' hcfg' hWT hdegree hregP' hregT' hK1
  obtain ⟨hρDg, hρDw, hρDp, hρDm, hρDl, hρhalf⟩ :
      ρ < Dg / 2 ∧ ρ < Dw ∧ ρ < Dp ∧ ρ < Dm ∧ ρ < Dl ∧ ρ < 1 / 2 := by
    simpa only [lt_min_iff] using hρD
  have hδ : 0 < 2 * ρ := by positivity
  have hδ1 : 2 * ρ < 1 := by linarith
  obtain ⟨x, hx⟩ := hcfg'.nonempty
  have hxm : x ∈ P := hQP hx
  have hmle : m' ≤ m := by
    rw [← hcfg'.card_eq x hx, ← hcfg.card_eq x hxm]
    have hh := card_le_card (hWT x hx)
    rw [terminalPencil_card (mesh_pos N n) (show 2 * mesh N n ≤ ρ by linarith)
      P T hxm (hcfg.line_sep x hxm)] at hh
    exact hh
  have hmcap0 := hcap ρ hρ hρDm m m' hmcap hmle
  have hmcap' : (m' : ℝ) ≤ (2 * ρ) ^ (-s - (θ / 4) / 2) := by
    convert hmcap0 using 1 <;> ring
  obtain ⟨x₀, hx₀, k, hkn, hexcess₀⟩ := hexcess
  have hlog : Real.log 16 < θ / 2 * Real.log (1 / ρ) := by
    have hh := hlogcost ρ hρ hρDl
    have h16 : 16 * ρ ^ (θ / 2) < 1 := by nlinarith
    have hh' := Real.log_lt_log (show 0 < 16 * ρ ^ (θ / 2) by positivity) h16
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ,
      Real.log_one] at hh'
    rw [one_div, Real.log_inv]
    linarith
  have hmcapHalf : (m : ℝ) ≤ ρ ^ (-s - θ / 2) := hmcap.trans
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  have hscales := CanonicalDegree.scales_of_fibre_excess N k hρ hρ1 hspos (by linarith) hθ
    (le_refl (θ / 2)) hlog (T x₀) (hcfg.line_bound x₀ hx₀)
    (by simpa only [hcfg.card_eq x₀ hx₀] using hmcapHalf) hexcess₀
  have hρR : ρ ≤ mesh N k := by
    have hh := hscales.2.le.trans (Real.rpow_le_one hρ.le hρ1.le (by positivity))
    exact (div_le_one (mesh_pos N k)).mp hh
  have hfine : mesh J n' ≤ mesh N k := hscale'.trans (by linarith)
  obtain ⟨j, hj, hexcess'⟩ := hwitness ρ hρ hρDw hρ1 η v d hvθ N n k n'
    hscale hkn hfine P m T hm hcfg (hregT k hkn) ⟨x₀, hx₀, hexcess₀⟩
    x hxm (W x) (hWT x hx) (by simpa only [hcfg'.card_eq x hx] using hdegree)
  have hprefix' j (_hj : j ≤ n') : ((Q.image (blockGrid J j)).card : ℝ) ≤
      (2 * ρ) ^ (-ψC) * (mesh J j) ^ (-d) := by
    have hh := hpoint ρ hρ hρDp hρ1 ψ le_rfl n hscale P hcfg.point_sep hprefix J j
    apply (Nat.cast_le.mpr (card_le_card (image_subset_image hQP))).trans
    simpa only [mesh, one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg] using hh
  have hK1' l (hl : l ∈ Q.biUnion W) (j : ℕ) :
      (((Q.filter (fun x => l ∈ W x)).image (blockGrid 1 j)).card : ℝ) ≤
        (2 * ρ) ^ (-vC) * ((2 : ℝ) ^ j) ^ (d - t) :=
    (hK1 l hl j).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity))
  have hbound := hglobal (2 * ρ) hδ (by linarith) hδ1 n' hscale' hprev' Q m' W hm'
    (hcfg'.weaken hδ hδ1.le hvη le_rfl le_rfl) hmcap' hregP' hregT' hprefix'
    hK1' ⟨x, hx, j, hj, hexcess'⟩
  have hlift : Q.biUnion W ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨y, hy, hl⟩ := mem_biUnion.mp hl
    exact terminalPencil_subset_original_union P T (hQP hy) (hWT y hy hl)
  have hpower : ρ ^ (-(t + e)) ≤ ρ ^ (-(t + eC) + v) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
  calc
    _ ≤ c * ρ ^ (-(t + eC) + v) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by dsimp [c]; positivity))
        (Nat.cast_nonneg _)
    _ = (2 * ρ) ^ (-(t + eC)) * (ρ ^ v * m) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le, Real.rpow_add hρ]
      dsimp [c]
      ring
    _ ≤ (2 * ρ) ^ (-(t + eC)) * m' := mul_le_mul_of_nonneg_left hdegree (by positivity)
    _ ≤ ((Q.biUnion W).card : ℝ) := hbound
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hlift)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
