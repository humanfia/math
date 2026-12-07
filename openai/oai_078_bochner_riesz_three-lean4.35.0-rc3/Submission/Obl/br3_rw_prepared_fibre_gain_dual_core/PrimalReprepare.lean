/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/PrimalReprepare.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.PreparedReverse
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularizeBalanced
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.PrimalFromDual
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.PrimalPrefixRepair
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RepreparePowers
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreePruning

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Lib.BR3PreparedDualGain
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (Cfg grid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (Configuration)

/-- Actual primal preparation from the original two incidence rates.
The new block length is fixed before the original block length and scale.
Every output pencil lies in the original terminal representative pencil;
all binary reverse prefixes satisfy the desired sharp exponent. -/
theorem primal_repreparation {s d t v : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (hσ2 : d - t ≤ 2)
    (hΔ2 : s + t ≤ 2) (hv : 0 < v)
    (hR : Rate s d t) (hRdual : Rate (d - t) (s + t) t) :
    ∃ e η ψ : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ ∃ J : ℕ, 0 < J ∧
      ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 < m → Configuration ρ η s d m P T →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => blockGrid N k z = blockGrid N k x)).card =
          (P.filter (fun z => blockGrid N k z = blockGrid N k y)).card) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
          ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + e)) * m →
      ∃ (j : ℕ) (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
        mesh J j ≤ (2 * ρ) / 4 ∧ (2 * ρ) / 4 < mesh J (j - 1) ∧
        Q ⊆ P ∧ Q.Nonempty ∧ ρ ^ v * P.card ≤ (Q.card : ℝ) ∧
        0 < m' ∧ ρ ^ v * m ≤ (m' : ℝ) ∧
        (∀ x ∈ Q, W x ⊆ terminalPencil (mesh N n) P T x) ∧
        Configuration (2 * ρ) v s d m' Q W ∧
        (∀ k : ℕ, k ≤ j → ∀ x ∈ Q, ∀ y ∈ Q,
          (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
        (∀ k : ℕ, k ≤ j → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) ∧
        (∀ l ∈ Q.biUnion W, ∀ k : ℕ,
          (((reverseFibre Q W l).image (blockGrid 1 k)).card : ℝ) ≤
            (2 * ρ) ^ (-v) * ((2 : ℝ) ^ k) ^ (d - t)) ∧
        (∀ k : ℕ, ((Q.image (blockGrid 1 k)).card : ℝ) ≤
          (2 * ρ) ^ (-v) * ((2 : ℝ) ^ k) ^ d) := by
  classical
  have hΔ : 0 ≤ s + t := add_nonneg hs ht
  obtain ⟨ηK, hηK, hK⟩ := reflected_dual_rows_all_prefixes hσ hσ2 hΔ hΔ2 ht
    (show 0 < v / 2 by positivity) hRdual
  let χ := min (ηK / 4) (v / 100)
  have hχ : 0 < χ := by dsimp [χ]; positivity
  have hχη : χ ≤ ηK / 4 := min_le_left _ _
  have hχv : χ ≤ v / 100 := min_le_right _ _
  obtain ⟨e, he, heχ, hraw⟩ := exists_prepared_reverse_configuration hσ hΔ ht hχ
  obtain ⟨ψ₀, η₀, hψ₀, hη₀, hjoint⟩ := SoftProfiles.CardFree.joint_pruning
    hs hs1 hd hd2 ht hσ he hR
  let η := min (η₀ / 4) (v / 16)
  let ψ := min ψ₀ (v / 128)
  have hη : 0 < η := by dsimp [η]; positivity
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  have hη₀' : η ≤ η₀ := le_trans (min_le_left _ _) (by linarith)
  have hηv : η ≤ v / 16 := min_le_right _ _
  have hψ₀' : ψ ≤ ψ₀ := min_le_left _ _
  have hψv : ψ ≤ v / 128 := min_le_right _ _
  obtain ⟨Jd, hJd, Dd, hDd, hdualreg⟩ := regularize_balanced_configuration hχ
  obtain ⟨J, hJ, Dp, hDp, hprimal⟩ := primal_from_regularized_dual
    (show 0 < v / 8 by positivity)
  obtain ⟨Dn, hDn, hnorm⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < v / 4 by positivity)
    (show 0 < (2 * (3 : ℝ) ^ s) * (2 : ℝ) ^ (v / 2) by positivity)
  obtain ⟨Dt, hDt, hret⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < v / 2 by positivity) (show 0 < (2 : ℝ) by norm_num)
  refine ⟨e, η, ψ, he, hη, hψ, J, hJ, ?_⟩
  intro N hN
  obtain ⟨Dr, hDr, hrawN⟩ := hraw N hN
  obtain ⟨Dj, hDj, hjointN⟩ := hjoint N hN
  obtain ⟨Dk, hDk, hKN⟩ := hK N Jd hJd
  let A := (16 * (2 : ℝ) ^ N) ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨Dm, hDm, hmassBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < v / 16 by positivity) (show 0 < 4 * A by positivity)
  let C := ((2 : ℝ) ^ N) ^ d
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Db, hDb, hbitBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < v / 2 by positivity) (show 0 < C * (2 : ℝ) ^ v by positivity)
  refine ⟨min (1 / 4) (min Dr (min Dj (min Dk (min (Dd / 2)
    (min (Dp / 2) (min Dn (min Dt (min Dm Db)))))))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm cfg hregP hregT hprefix hfail
  obtain ⟨hρq, hρDr, hρDj, hρDk, hρDd, hρDp, hρDn, hρDt, hρDm, hρDb⟩ :
      ρ < 1 / 4 ∧ ρ < Dr ∧ ρ < Dj ∧ ρ < Dk ∧ ρ < Dd / 2 ∧
        ρ < Dp / 2 ∧ ρ < Dn ∧ ρ < Dt ∧ ρ < Dm ∧ ρ < Db := by
    simpa only [lt_min_iff] using hρD
  let δ := 2 * ρ
  let θ := ρ ^ (v / 8)
  let CP := ρ ^ (-η)
  let CT := ρ ^ (-η) * (3 : ℝ) ^ s
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρδ : ρ ≤ δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCT : 0 ≤ CT := by dsimp [CT]; positivity
  have hδDd : δ < Dd := by dsimp [δ]; linarith
  have hδDp : δ < Dp := by dsimp [δ]; linarith
  have hsmall : 2 * mesh N n ≤ ρ := by linarith
  have hcfgJ := cfg.weaken hρ hρ1.le hη₀' le_rfl le_rfl
  have cfgJ : Cfg ρ η₀ s d P m T :=
    ⟨hcfgJ.nonempty, hcfgJ.point_bound, hcfgJ.point_sep, hcfgJ.point_nc, hm, hcfgJ.frozen_fibers⟩
  have hiff := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_eq_iff_q
    N (blockGrid N) (fun _ _ _ => rfl)
  have hregP' := hregP
  simp only [← hiff] at hregP'
  have hregT' := hregT
  simp only [← hiff] at hregT'
  have hprefixJ (k : ℕ) (hk : k ≤ n) :
      ((P.image (grid (mesh N k))).card : ℝ) ≤ ρ ^ (-ψ₀) * (mesh N k) ^ (-d) := by
    have hh := (hprefix k hk).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (neg_le_neg hψ₀')) (by positivity))
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_image_card
      N (blockGrid N) (fun _ _ _ => rfl),
      Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.mesh_rpow_eq, neg_neg] using hh
  obtain ⟨G, hGT, hGmass, hGball, _, hGrev, _⟩ :=
    hjointN ρ hρ hρDj hρ1 n hscale hprev P m T cfgJ hregP' hregT' hprefixJ
  obtain ⟨F, W₀, M, hF, hW₀sub, hW₀, hM, cfgD, hrawmass, _, hFsep, _⟩ :=
    hrawN ρ hρ hρDr hρ1 n hscale hprev P m T G cfg.nonempty hm cfg.point_bound cfg.point_sep
      cfg.card_eq cfg.line_bound cfg.line_sep cfg.incident hGT hGmass
      (fun z r hr hr1 => by simpa only [mul_assoc] using hGball z r hr hr1)
      (fun b z r hr hr1 => by simpa only [mul_assoc] using hGrev b z r hr hr1) hfail
  obtain ⟨jD, hjDscale, hjDprev, hregularizeD⟩ := hdualreg δ hδ hδDd hδ1
  obtain ⟨Z, μ, V, hZW, hZ, hZret, hμ, hμret, hV, cfgV, hregZ, hregV⟩ :=
    hregularizeD χ (d - t) (s + t) M (W₀.image dual)
      (Submission.Lib.BR3PreparedDualGain.dualFamily P F) hM cfgD
  have hVambient : Z.biUnion V ⊆ P.image dual := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ((hV y hy).1 hx)
    exact mem_image_of_mem dual (mem_filter.mp hz).1
  have cfgVK := cfgV.weaken hδ hδ1 (show χ + χ ≤ ηK by linarith) le_rfl le_rfl
  have cfgK : Cfg δ ηK (d - t) (s + t) Z μ V :=
    ⟨cfgVK.nonempty, cfgVK.point_bound, cfgVK.point_sep, cfgVK.point_nc, hμ, cfgVK.frozen_fibers⟩
  have hprefixK (k : ℕ) (hk : k ≤ n) :
      ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-((v / 2) / 64)) * ((2 : ℝ) ^ (N * k)) ^ ((d - t) + t) := by
    rw [sub_add_cancel]
    exact (hprefix k hk).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  have hK1 := hKN ρ hρ hρDk hρ1 n hscale P cfg.point_sep hprefixK jD hjDscale hjDprev
    Z μ V cfgK hregZ hregV hVambient
  have hZret' : δ ^ χ * (W₀.card : ℝ) ≤ (Z.card : ℝ) := by
    simpa only [card_image_of_injective W₀ dual_injective] using hZret
  have hmassCoef : (4 * A) * ρ ^ (v / 8) ≤ ρ ^ (e + 2 * χ) :=
    coefficient_rpow_le hρ hρ1.le (by positivity) (hmassBudget ρ hρ hρDm)
      (by linarith)
  have hmass := retained_mass_fraction hρ hρδ he.le hχ.le hA
    (show 0 ≤ (P.card : ℝ) * m by positivity) hM.le (Nat.cast_nonneg W₀.card)
    (show 0 ≤ (μ : ℝ) by positivity) hrawmass hZret' hμret hmassCoef
  have hselectedMass : θ * (P.card : ℝ) * m ≤ ∑ y ∈ Z, ((V y).card : ℝ) := by
    have heq : (∑ y ∈ Z, ((V y).card : ℝ)) = (μ : ℝ) * Z.card := by
      calc
        _ = ∑ _y ∈ Z, (μ : ℝ) := sum_congr rfl (fun y hy => by rw [cfgV.card_eq y hy])
        _ = _ := by simp [mul_comm]
    rw [heq]
    simpa only [θ, mul_assoc] using hmass
  let A₀ := terminalPencil (mesh N n) P T
  have hAcard (x : Plane) (hx : x ∈ P) : (A₀ x).card = m :=
    (terminalPencil_card (mesh_pos N n) hsmall P T hx (cfg.line_sep x hx)).trans (cfg.card_eq x hx)
  have hAb (x : Plane) (hx : x ∈ P) (l : Plane) (hl : l ∈ A₀ x) :
      |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    obtain ⟨y, hy, hl⟩ := mem_biUnion.mp (terminalPencil_subset_original_union P T hx hl)
    exact cfg.line_bound y hy l hl
  have hCP1 : 1 ≤ CP := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by dsimp [η]; linarith [hη])
  have hPnc : Nonconcentrated δ d CP P := by
    intro z r hr hr1
    exact cfg.point_nc z r (hρδ.trans hr) hr1
  have hAnc (x : Plane) (hx : x ∈ P) : Nonconcentrated δ s CT (A₀ x) := by
    intro z r hr _hr1
    have hh := terminalPencil_frostman (m := m) (mesh_pos N n) (show mesh N n ≤ δ by linarith)
      hCP hs P T hx (fun z r hr => by
        simpa only [cfg.card_eq x hx] using (cfg.line_nc x hx).count_le hCP1 hs z r (hρδ.trans hr))
      z r hr
    simpa only [A₀, CT, CP, hAcard x hx] using hh
  have hFA (x : Plane) (hx : x ∈ P) : F x ⊆ A₀ x :=
    (hF x hx).trans (terminalSubpencil_subset P T G (hGT x hx))
  have hFinc (x : Plane) (hx : x ∈ P) (l : Plane) (hl : l ∈ F x) : |residual x l| ≤ δ :=
    terminalPencil_incident (mesh_pos N n) hsmall P T cfg.point_bound cfg.incident hx (hFA x hx hl)
  have hnormCoef : (2 * (3 : ℝ) ^ s) * ρ ^ (-(η + v / 8)) ≤ δ ^ (-(v / 2)) :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance hρ hρ1.le
      (by linarith) (by positivity) (by
        simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hnorm ρ hρ hρDn)
  have hnormLine : 2 * CT / θ ≤ δ ^ (-(v / 2)) := by
    convert hnormCoef using 1
    dsimp [CT, θ]
    rw [div_eq_mul_inv, ← Real.rpow_neg hρ.le,
      show -(η + v / 8) = -η + -(v / 8) by ring, Real.rpow_add hρ]
    ring
  have hCPCT : CP ≤ CT := by
    exact le_mul_of_one_le_right hCP (Real.one_le_rpow (by norm_num) hs)
  have hnormPoint : 2 * CP / θ ≤ δ ^ (-(v / 2)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCPCT (by norm_num)) hθ.le).trans hnormLine
  obtain ⟨j, hjscale, hjprev, hprimalδ⟩ := hprimal δ hδ hδDp hδ1
  obtain ⟨Q, m', W, hQP, hQ, hQret, hm', hmret, hWA, cfgQ, hregQ, hregW, hKQ⟩ :=
    hprimalδ (v / 2) s d (d - t) θ CP CT (δ ^ (-(v / 2))) P Z m A₀ F V
      hθ hCP hCT cfg.nonempty hm cfg.point_bound hPnc hAcard hAb hAnc hFA hFsep hFinc
      (fun y hy => (hV y hy).1) cfgV.point_sep hselectedMass hnormPoint hnormLine hK1
  have hretPower : ρ ^ v ≤ δ ^ (v / 8) * (θ / 2) :=
    retention_power_le hρ hρδ (by positivity)
      (coefficient_rpow_le hρ hρ1.le (by norm_num) (hret ρ hρ hρDt) (by linarith))
  have hweaken : δ ^ (-(v / 2)) ≤ δ ^ (-v) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hpointCoef : C * ρ ^ (-ψ) ≤ δ ^ (-v) :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance hρ hρ1.le
      (by linarith) hC.le (hbitBudget ρ hρ hρDb)
  refine ⟨j, Q, m', W, hjscale, hjprev, hQP, hQ,
    (mul_le_mul_of_nonneg_right hretPower (Nat.cast_nonneg _)).trans hQret, hm',
    (mul_le_mul_of_nonneg_right hretPower (Nat.cast_nonneg _)).trans hmret,
    hWA, cfgQ.weaken hδ hδ1 (by linarith) le_rfl le_rfl, hregQ, hregW, ?_, ?_⟩
  · intro l hl k
    exact (hKQ l hl k).trans (mul_le_mul_of_nonneg_right hweaken (by positivity))
  · intro k
    calc
      _ ≤ ((P.image (blockGrid 1 k)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (image_subset_image hQP))
      _ ≤ C * ρ ^ (-ψ) * ((2 : ℝ) ^ k) ^ d :=
        SoftProfiles.prefix_cap_at_bit_depth hρ hd hscale cfg.point_sep hprefix k
      _ ≤ _ := mul_le_mul_of_nonneg_right hpointCoef (by positivity)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
