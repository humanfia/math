-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PrefixWindows.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PrefixWindows.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PrefixNonconcentration
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

/-!
Ordinary point windows may use the increased pencil dimension certified
by the ORIGINAL pencil prefixes. The coarse pencil cutoff is kept
separate from the original fine incidence width. All chart transport is
provided by accepted o207's weighted pencil-mixture theorem.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono cell cell_subset)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI

/-- The original pencil needs ball bounds only above the output cutoff.
The actual incidence width may be much finer than that cutoff. -/
theorem window_line_nc_of_coarse_nc {N a b : ℕ} {δ σ C : ℝ}
    (hδ : 0 < δ) (hδcut : δ ≤ 4 * wmesh N a b)
    (hσ : 0 ≤ σ) (hC : 1 ≤ C)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (hm : 0 < m)
    (hbox : ∀ x ∈ P, |x 0| ≤ 1) (hcard : ∀ x ∈ P, (T x).card = m)
    (hnc : ∀ x ∈ P, Nonconcentrated δ σ C (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)
    (x₀ y : Plane) (hy : y ∈ wY N a b P x₀)
    (z : Plane) {r : ℝ} (hr : wmesh N a b ≤ r) :
    ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L => dist L z ≤ r),
      wν N a b P T m x₀ y L ≤ C * (48 : ℝ) ^ σ * r ^ σ := by
  classical
  let F := wfib N a b P x₀ y
  let V := wSp N a b P T x₀ y
  let den : ℝ := F.card * m
  have hF : F.Nonempty := wfib_nonempty hy
  have hFP : F ⊆ P := (filter_subset _ _).trans (cell_subset _ _ _)
  have hden : 0 < den := mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr hm)
  have hν : ∀ L ∈ V, wν N a b P T m x₀ y L =
      ∑ x ∈ F, (1 / den) * (∑ l ∈ (T x).filter (fun l => wline N a b x₀ l = L), (1 : ℝ)) := by
    intro L _
    simp only [sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    unfold wν
    change (∑ x ∈ F, (((T x).filter (fun l => wline N a b x₀ l = L)).card : ℝ)) / den = _
    ring
  have hmass : (∑ _x ∈ F, (1 / den) * (m : ℝ)) = 1 := by
    rw [sum_const, nsmul_eq_mul]
    dsimp only [den]
    field_simp [(Nat.cast_pos.mpr hF.card_pos : (0 : ℝ) < F.card).ne',
      (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']
  have hcut : 0 < wmesh N a b := wmesh_pos N a b
  have hr0 : 0 < r := hcut.trans_le hr
  have ht := PointWindow.Weighted.pencil_chart_mixture hδ hδcut hσ hC
    F V T (fun _ => 1 / den) (fun _ => (m : ℝ)) (fun _ _ => 1)
    (wν N a b P T m x₀ y) (fun _ => mesh N a) (fun _ => PointWindow.pointOrigin N a x₀)
    (fun _ => wline N a b x₀)
    (fun _ _ => (one_div_pos.mpr hden).le)
    (fun x hx => hbox x (hFP hx)) (by intro x hx l hl; norm_num)
    (by intro x hx; simp [hcard x (hFP hx)])
    (fun x hx => hinc x (hFP hx))
    (by
      intro x hx v R hδR hR1
      simpa only [sum_const, nsmul_eq_mul, mul_one, hcard x (hFP hx)] using
        hnc x (hFP hx) v R hδR hR1)
    (fun _ _ _ _ => (roundGrid_close hcut _).trans (by linarith))
    (fun x hx l hl => mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ hl⟩)
    hν z (by linarith : 4 * wmesh N a b ≤ 4 * r)
  rw [hmass] at ht
  have hsub : V.filter (fun L => dist L z ≤ r) ⊆ V.filter (fun L => dist L z ≤ 4 * r) := by
    intro L hL
    exact mem_filter.mpr ⟨(mem_filter.mp hL).1, by linarith [(mem_filter.mp hL).2]⟩
  calc
    _ ≤ ∑ L ∈ V.filter (fun L => dist L z ≤ 4 * r), wν N a b P T m x₀ y L :=
      sum_le_sum_of_subset_of_nonneg hsub (fun L _ _ => wν_nonneg N a b P T m x₀ y L)
    _ ≤ (C * (12 : ℝ) ^ σ) * (4 * r) ^ σ * 1 := ht
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hr0.le,
        show (48 : ℝ) = 12 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
      ring

/-- Upgrade the pencil dimension of the actual ordinary window using
only its original prefix counts. Every other field comes from the
accepted point-window geometry. -/
theorem Source.window_wcfg_change_pencil_dimension {ρ η s d A v σ K : ℝ}
    {N n a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (h : Source ρ η s d N n P m T) (hab : a ≤ b) (hb : b ≤ n)
    (hρmesh : ρ ≤ mesh N b) (hσ : 0 ≤ σ) (hK : 1 ≤ K)
    (hprefix : ∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        K * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card)
    (hlineA : (9 * K * ((2 : ℝ) ^ N) ^ σ) * (48 : ℝ) ^ σ ≤ A)
    {x₀ : Plane}
    (hw : WCfg (wmesh N a b) A 8 s v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀)) :
    WCfg (wmesh N a b) A 8 σ v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  have hm := h.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hC : 1 ≤ 9 * K * ((2 : ℝ) ^ N) ^ σ := by
    have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ N) ^ σ :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hσ
    nlinarith
  refine ⟨hw.A_nonneg, hw.ne, hw.box, hw.sep, hw.nc, hw.nonneg,
    hw.total, hw.lbox, hw.lsep, hw.inc, ?_⟩
  intro y hy z r hr _
  have hNC : ∀ x ∈ P,
      Nonconcentrated (mesh N (b - a)) σ (9 * K * ((2 : ℝ) ^ N) ^ σ) (T x) := by
    intro x hx
    have hTx : (T x).Nonempty := card_pos.mp (by rw [hcard x hx]; exact hm)
    exact nonconcentrated_of_prefix_counts hTx hσ hK
      (fun j hj l hl l' hl' => h.pencil_regular j (hj.trans (by omega)) x hx x hx l hl l' hl')
      (hprefix x hx)
  have hρcut : ρ ≤ mesh N (b - a) := hρmesh.trans (mesh_mono N (Nat.sub_le b a))
  have hh := window_line_nc_of_coarse_nc (mesh_pos N (b - a))
    (by dsimp only [wmesh]; linarith [mesh_pos N (b - a)]) hσ hC P T m hm
    (fun x hx => (h.cfg.2.1 x hx).1) hcard hNC
    (fun x hx l hl => ((h.cfg.2.2.2.2.2 x hx).2.2.2.2 l hl).trans hρcut)
    x₀ y hy z hr
  exact hh.trans (mul_le_mul_of_nonneg_right hlineA (Real.rpow_nonneg
    ((wmesh_pos N a b).le.trans hr) σ))

end Submission.Obl.br3_ren_wang.Narrow
