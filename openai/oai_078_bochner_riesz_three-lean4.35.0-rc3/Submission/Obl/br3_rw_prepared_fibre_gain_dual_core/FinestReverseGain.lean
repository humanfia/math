/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/FinestReverseGain.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseRegularization
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.DualSourceCells
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReversePopulation
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseLayerBounds
import Submission.Lib.BR3AffineGain.SamplingCore.Packing
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Numerics

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Lib.BR3PreparedDualGain
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid tubeSupport)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (IncidenceBound)

/-- A genuine finest-scale fibre surplus gives a union gain from sharp
original source and reverse-population bounds. The reverse configuration
is constructed from terminal representatives and actual original points;
its regularization and point-density window are both proved adapters. -/
theorem finest_gain_of_incidence_bound {σ β u q t b : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hβu : β < u) (hu2 : u ≤ 2)
    (ht : 0 ≤ t) (htb : t < b) (hqu : u < q + t) (hG : IncidenceBound σ β b) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane),
      P.Nonempty → 0 < m →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ x ∈ P, (T x).card = m) →
      (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
      (∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') →
      (∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) →
      ρ ^ (-q) ≤ (m : ℝ) →
      (∀ x ∈ P, G x ⊆ T x) →
      (P.card : ℝ) * m / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) →
      (∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → ∀ l ∈ P.biUnion G,
        ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
          ρ ^ (-a) * (mesh N k) ^ t * P.card) →
      (∀ (c : ℤ × ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => (∃ l ∈ G x, grid (mesh N n) l = c) ∧ dist x z ≤ r)).card : ℝ) ≤
          ρ ^ (-a) * r ^ σ * ρ ^ t * P.card) →
      ρ ^ (-(t + a)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨w, hw, J, hJ, Dgain, hDgain, hexclude⟩ :=
    reverse_data_impossible hσ hβ hβu hu2 ht htb hG
  let a := min (w / 32) ((q + t - u) / 32)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haw : a ≤ w / 32 := min_le_left _ _
  have haq : a ≤ (q + t - u) / 32 := min_le_right _ _
  obtain ⟨Dlayer, hDlayer, _, hlayer⟩ := exists_reverse_degree_layer a ha
  obtain ⟨Dnorm, hDnorm, hnorm⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show 0 < (2 : ℝ) ^ w by positivity)
  obtain ⟨Ddegree, hDdegree, hdegreeBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show 0 < (2 : ℝ) ^ (t + w) by positivity)
  obtain ⟨Dpoly, hDpoly, hpolyBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < (3 : ℝ) by norm_num) (show 0 < 4096 * (2 : ℝ) ^ (7 : ℝ) by positivity)
  refine ⟨a, ha, ?_⟩
  intro N hN
  let A := (16 * (2 : ℝ) ^ N) ^ 4
  let K := 9 * (2 * (2 : ℝ) ^ N) ^ t
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Dmass, hDmass, hmassBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show 0 < 4 * A by positivity)
  obtain ⟨Dcount, hDcount, hcountBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show 0 < (1024 * A) * (2 : ℝ) ^ (-u) by positivity)
  obtain ⟨Dsource, hDsource, hsourceBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show 0 < K * (2 : ℝ) ^ w by positivity)
  let D := min (1 / 4) (min (Dgain / 2) (min (Dlayer / 2)
    (min Dnorm (min Ddegree (min Dpoly (min Dmass (min Dcount Dsource)))))))
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T G hP hm hPbox hPsep
    hTcard hTbox hTsep hTinc hmexcess hGT hGmass hsource hreverse
  obtain ⟨hρquarter, hρgain, hρlayer, hρnorm, hρdegree, hρpoly, hρmass, hρcount, hρsource⟩ :
      ρ < 1 / 4 ∧ ρ < Dgain / 2 ∧ ρ < Dlayer / 2 ∧ ρ < Dnorm ∧
        ρ < Ddegree ∧ ρ < Dpoly ∧ ρ < Dmass ∧ ρ < Dcount ∧ ρ < Dsource := by
    simpa only [D, lt_min_iff] using hρD
  let δ := 2 * ρ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hδgain : δ < Dgain := by dsimp [δ]; linarith
  have hδlayer : δ ≤ Dlayer := by dsimp [δ]; linarith
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have htwoa : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha.le
  obtain ⟨F, hF, hFmass, hFsep, hRsep⟩ :=
    exists_separated_terminal_graph hρ hρ1 N n hscale hprev P T G hGT hPsep hTsep
  have hFT (x : Plane) (hx : x ∈ P) : F x ⊆ terminalPencil (mesh N n) P T x :=
    (hF x hx).trans (terminalSubpencil_subset P T G (hGT x hx))
  have hFU : P.biUnion F ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact terminalPencil_subset_original_union P T hx (hFT x hx hl)
  have hmass₀ : (P.card : ℝ) * m ≤ (2 * A) * ∑ x ∈ P, ((F x).card : ℝ) := by
    change (∑ x ∈ P, ((G x).card : ℝ)) ≤ A * ∑ x ∈ P, ((F x).card : ℝ) at hFmass
    linarith
  have hFpos : 0 < ∑ x ∈ P, ((F x).card : ℝ) := by
    nlinarith [mul_pos hPpos hmpos]
  have hFupper : (∑ x ∈ P, ((F x).card : ℝ)) ≤ (P.card : ℝ) * m := by
    calc
      _ ≤ ∑ _x ∈ P, (m : ℝ) := by
        apply sum_le_sum
        intro x hx
        have hh := terminalPencil_card (mesh_pos N n) (by linarith : 2 * mesh N n ≤ ρ)
          P T hx (hTsep x hx)
        rw [← hTcard x hx, ← hh]
        exact Nat.cast_le.mpr (card_le_card (hFT x hx))
      _ = _ := by simp
  have hpacking : (P.card : ℝ) * m ≤ 4096 * ρ ^ (-4 : ℝ) := by
    have hPb : (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
      simpa [Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
        Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1.le P hPbox hPsep
    obtain ⟨x, hx⟩ := hP
    have hmb : (m : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
      simpa [hTcard x hx, Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
        Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1.le (T x) (hTbox x hx) (hTsep x hx)
    calc
      _ ≤ (64 * ρ ^ (-2 : ℝ)) * (64 * ρ ^ (-2 : ℝ)) := by gcongr
      _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hρ]; norm_num
  have hpoly : (∑ x ∈ P, ((F x).card : ℝ)) ≤ δ ^ (-7 : ℝ) := by
    apply hFupper.trans (hpacking.trans ?_)
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ 4096 * (2 : ℝ) ^ (7 : ℝ) by positivity)
      (hpolyBudget ρ hρ hρpoly) (x := -4) (y := -7) (by norm_num)
    have hmul : (2 : ℝ) ^ (7 : ℝ) * (4096 * ρ ^ (-4 : ℝ)) ≤
        (2 : ℝ) ^ (7 : ℝ) * δ ^ (-7 : ℝ) := by
      calc
        _ = (4096 * (2 : ℝ) ^ (7 : ℝ)) * ρ ^ (-4 : ℝ) := by ring
        _ ≤ ρ ^ (-7 : ℝ) := hh
        _ = (2 : ℝ) ^ (7 : ℝ) * δ ^ (-7 : ℝ) := by
          dsimp [δ]
          rw [Real.mul_rpow (by norm_num) hρ.le, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < (2 : ℝ) ^ (7 : ℝ))
  obtain ⟨W, M, hWF, hW, hM, hret, hdeg⟩ := hlayer δ hδ hδlayer P F hFpos hpoly
  have hWU : W ⊆ P.biUnion T := hWF.trans hFU
  have hretained : δ ^ a * ((P.card : ℝ) * m) ≤ (4 * A) * M * W.card := by
    calc
      _ ≤ δ ^ a * ((2 * A) * ∑ x ∈ P, ((F x).card : ℝ)) := by gcongr
      _ = (2 * A) * (δ ^ a * ∑ x ∈ P, ((F x).card : ℝ)) := by ring
      _ ≤ (2 * A) * ∑ l ∈ W, ((reverseFibre P F l).card : ℝ) := by gcongr
      _ ≤ (2 * A) * ∑ _l ∈ W, 2 * M := by gcongr; exact (hdeg _ ‹_ ∈ W›).2
      _ = _ := by simp; ring
  have hRball := terminal_reverse_ball_le N n P T G F hGT hF
    (fun _ r => ρ ^ (-a) * r ^ σ * ρ ^ t * P.card) hreverse
  have hmax (l : Plane) : ((reverseFibre P F l).card : ℝ) ≤
      256 * ρ ^ (-a) * ρ ^ t * P.card := by
    have hh := card_le_of_unit_ball_cap
      (show 0 ≤ ρ ^ (-a) * ρ ^ t * P.card by positivity) (reverseFibre P F l)
      (fun x hx => hPbox x (mem_filter.mp hx).1) (fun z => by
        simpa only [Real.one_rpow, mul_one] using hRball l z 1 hρ1.le le_rfl)
    convert hh using 1 <;> ring
  have hMmax : M ≤ 256 * ρ ^ (-a) * ρ ^ t * P.card := by
    obtain ⟨l, hl⟩ := hW
    exact (hdeg l hl).1.trans (hmax l)
  have hcardCoeff : (1024 * A) * ρ ^ (t - a) * δ ^ (-u) ≤ δ ^ a * ρ ^ (-q) := by
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ (1024 * A) * (2 : ℝ) ^ (-u) by positivity)
      (hcountBudget ρ hρ hρcount) (x := t - a - u) (y := a - q) (by linarith)
    have hpower : ρ ^ (t - a - u) = ρ ^ (t - a) * ρ ^ (-u) := by
      rw [show t - a - u = (t - a) + (-u) by ring, Real.rpow_add hρ]
    calc
      _ = ((1024 * A) * (2 : ℝ) ^ (-u)) * ρ ^ (t - a - u) := by
        dsimp [δ]
        rw [Real.mul_rpow (by norm_num) hρ.le, hpower]
        ring
      _ ≤ ρ ^ (a - q) := hh
      _ ≤ (2 : ℝ) ^ a * ρ ^ (a - q) := le_mul_of_one_le_left (by positivity) htwoa
      _ = _ := by dsimp [δ]; rw [Real.mul_rpow (by norm_num) hρ.le, mul_assoc, ← Real.rpow_add hρ]; congr 1
  have hWmany : δ ^ (-u) ≤ (W.card : ℝ) :=
    reverse_layer_card_lower hρ hδ hPpos hmpos.le hA (Nat.cast_nonneg _) hM.le
      hMmax hretained hmexcess hcardCoeff
  by_contra hfail
  have hUcap : ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + a)) * m := (lt_of_not_ge hfail).le
  have hWcap : (W.card : ℝ) ≤ ρ ^ (-(t + a)) * m :=
    (Nat.cast_le.mpr (card_le_card hWU)).trans hUcap
  have hMstrong : ρ ^ (t + 4 * a) * P.card ≤ M := by
    apply reverse_layer_degree_lower hA hmpos (Real.rpow_pos_of_pos hρ (-(t + a)))
      (Nat.cast_nonneg _) hM.le hretained hWcap
    have hh := coefficient_rpow_le hρ hρ1.le (show 0 ≤ 4 * A by positivity)
      (hmassBudget ρ hρ hρmass) (x := 3 * a) (y := a) (by linarith)
    calc
      _ = (4 * A) * ρ ^ (3 * a) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ ρ ^ a := hh
      _ ≤ δ ^ a := by dsimp [δ]; exact Real.rpow_le_rpow hρ.le (by linarith) ha.le
  have hMraw : δ ^ (t + w) * P.card ≤ M := by
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ (2 : ℝ) ^ (t + w) by positivity)
      (hdegreeBudget ρ hρ hρdegree) (x := t + w) (y := t + 4 * a) (by linarith)
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le] at hh
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hMstrong
  have hRratio : ρ ^ t * P.card ≤ ρ ^ (-(4 * a)) * M := by
    calc
      _ = ρ ^ (-(4 * a)) * (ρ ^ (t + 4 * a) * P.card) := by
        rw [← mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMstrong (by positivity)
  have hnormSmall : (2 : ℝ) ^ w * ρ ^ (w / 2) ≤ 1 := by
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ (2 : ℝ) ^ w by positivity)
      (hnorm ρ hρ hρnorm) (x := w / 2) (y := 0) (by linarith)
    simpa only [Real.rpow_zero] using hh
  have hnormCoef : ρ ^ (-(5 * a)) ≤ δ ^ (-w) := by
    simpa only [one_mul] using Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
      hρ hρ1.le (show 5 * a ≤ w / 2 by linarith) (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa only [one_mul] using hnormSmall)
  have hRnc (l : Plane) (hl : l ∈ W) : Nonconcentrated δ σ (δ ^ (-w)) (reverseFibre P F l) := by
    have hh := reverse_fibre_nonconcentrated (σ := σ) hρ (Real.rpow_nonneg hρ.le (-a))
      P F l (hdeg l hl).1 hRratio (by
        intro z r hr hr1
        simpa only [mul_assoc] using hRball l z r hr hr1)
      (by positivity : 0 ≤ ρ ^ (-(4 * a)))
    have hcoef : ρ ^ (-a) * ρ ^ (-(4 * a)) = ρ ^ (-(5 * a)) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    rw [hcoef] at hh
    intro z r hδr hr1
    exact (hh z r (by dsimp [δ] at hδr; linarith) hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormCoef
        (Real.rpow_nonneg (hδ.le.trans hδr) σ)) (Nat.cast_nonneg _))
  have hsourceCoef : K * ρ ^ (-a) ≤ δ ^ (-w) := by
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ K * (2 : ℝ) ^ w by positivity)
      (hsourceBudget ρ hρ hρsource) (x := w / 2) (y := 0) (by linarith)
    apply Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
      hρ hρ1.le (show a ≤ w / 2 by linarith) hK.le
    simpa only [Real.rpow_zero] using hh
  apply hexclude δ hδ hδgain hδ1 (W.image dual) (Submission.Lib.BR3PreparedDualGain.dualFamily P F) M (P.card : ℝ)
    hPpos hM (hW.image dual)
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp (hWU hl)
    simpa only [dual_zero, dual_one, abs_neg] using hTbox x hx l hl
  · intro y hy y' hy' hne
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hy'
    rw [dual_dist]
    exact hFsep l (hWF hl) l' (hWF hl') (fun he => hne (congrArg dual he))
  · simpa only [dual_card] using hWmany
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    simpa only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_dual, dual_card] using hdeg l hl
  · intro y hy v hv
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    simp only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_dual] at hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    simpa only [dual_zero, dual_one, abs_neg] using hPbox x (mem_filter.mp hx).1
  · intro y hy v hv v' hv' hne
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    simp only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_dual] at hv hv'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hv'
    rw [dual_dist]
    exact hRsep l x hx x' hx' (fun he => hne (congrArg dual he))
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    simpa only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_dual] using dual_nonconcentrated (hRnc l hl)
  · intro y hy v hv
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    simp only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_dual] at hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨hxP, hlF⟩ := mem_filter.mp hx
    rw [dual_residual]
    exact terminalPencil_incident (mesh_pos N n) (by linarith : 2 * mesh N n ≤ ρ)
      P T hPbox hTinc hxP (hFT x hxP hlF)
  · exact hMraw
  · intro k hδk x _
    have hsub : (Submission.Obl.br3_rw_multiscale_of_expansion.cell (W.image dual)
        (Submission.Obl.br3_rw_regularize.blockGrid J k) x).biUnion (Submission.Lib.BR3PreparedDualGain.dualFamily P F) ⊆
        (Submission.Obl.br3_rw_multiscale_of_expansion.cell (W.image dual)
          (Submission.Obl.br3_rw_regularize.blockGrid J k) x).biUnion
          (Submission.Lib.BR3PreparedDualGain.dualFamily P (terminalSubpencil (mesh N n) P T G)) := by
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hz
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      obtain ⟨hvP, hl⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨y, hy, mem_image_of_mem dual
        (mem_filter.mpr ⟨hvP, hF v hvP hl⟩)⟩
    have hWterminal : W ⊆ P.biUnion (terminalSubpencil (mesh N n) P T G) := by
      intro l hl
      obtain ⟨y, hy, hl⟩ := mem_biUnion.mp (hWF hl)
      exact mem_biUnion.mpr ⟨y, hy, hF y hy hl⟩
    have hh := dual_cell_original_source_bound hρ hρ1.le ha.le ht N n hscale P W T G hGT
      hWterminal hsource J k (by dsimp [δ] at hδk; linarith) x
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hh.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsourceCoef
        (Real.rpow_nonneg (mesh_pos J k).le t)) (Nat.cast_nonneg _)))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
