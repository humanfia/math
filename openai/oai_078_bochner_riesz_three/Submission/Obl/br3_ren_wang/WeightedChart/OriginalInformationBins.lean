-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/OriginalInformationBins.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalInformationClass
import Submission.Lib.BR3Homogenization.Homogenization
import Submission.Obl.br3_ren_wang.Supercritical.Model

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open scoped Classical

/-- The ORIGINAL conditional information density is bounded on both
sides by the surprise of its positive original atom. -/
theorem original_ratio_abs_le_log_atom
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) (ω : Ω) (hω : 0 < p ω) :
    |originalObservationLogRatio p x y c ω| ≤ -Real.log (p ω) := by
  rw [← original_density_eq_log_ratio p hp x y c ω hω]
  have hl := ReferenceInformation.log_atom_le_density p hp hp1 x y c ω hω
  have hu := ReferenceInformation.density_le_neg_log_atom p hp hp1 x y c ω hω
  exact abs_le.mpr ⟨by simpa only [neg_neg] using hl, hu⟩

/-- Binning is applied to the ORIGINAL observation values before any
chart change of law. A fixed fraction of every actual old event survives
inside one width-eps*L interval. The alphabet is independent of the mesh,
block sizes, original sets, or observation maps. -/
theorem exists_large_original_value_bin
    {Ω : Type*} (G : Finset Ω) (hG : G.Nonempty) (f : Ω → ℝ)
    {B L ε : ℝ} (hB : 0 ≤ B) (hL : 0 < L) (hε : 0 < ε)
    (hbound : ∀ ω ∈ G, |f ω| ≤ B * L) :
    ∃ (E : Finset Ω) (I : ℝ), E ⊆ G ∧
      (G.card : ℝ) / (2 * (⌊2 * B / ε⌋₊ + 1 : ℕ)) ≤ E.card ∧
      ∀ ω ∈ E, I - ε * L ≤ f ω ∧ f ω ≤ I := by
  obtain ⟨tag, Z, hmass, hcover, hbins⟩ :=
    Submission.Lib.BR3Homogenization.Homogenization.exists_binned_core
      (ι := Unit) (fun _ : Ω => (1 : ℝ)) G (fun _ ω => f ω / L + B) (fun _ => 2 * B)
      (a := ε) (θ := (G.card : ℝ) / 2)
      (fun _ => by positivity) hε (by exact div_pos (Nat.cast_pos.mpr hG.card_pos) (by norm_num))
      (by
        intro ω hω _
        have hb := abs_le.mp (hbound ω hω)
        constructor
        · have hh : -B ≤ f ω / L := (le_div_iff₀ hL).mpr (by nlinarith only [hb.1])
          linarith only [hh]
        · have hh : f ω / L ≤ B := (div_le_iff₀ hL).mpr hb.2
          linarith only [hh])
  have hZ : Z.Nonempty := by
    by_contra hn
    have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [he] at hcover
    simp only [sum_empty, sum_const, nsmul_eq_mul, mul_one] at hcover
    have hp : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
    linarith only [hcover, hp]
  obtain ⟨z, hz⟩ := hZ
  let E := G.filter (fun ω => tag ω = z)
  let I := (ε * (z () : ℝ) - B + ε) * L
  refine ⟨E, I, filter_subset _ _, ?_, ?_⟩
  · have hh := hmass z hz
    simp only [sum_const, nsmul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_unique,
      pow_one] at hh
    change (G.card : ℝ) / (2 * (⌊2 * B / ε⌋₊ + 1 : ℕ)) ≤ E.card
    calc
      _ = ((G.card : ℝ) / 2) / (⌊2 * B / ε⌋₊ + 1 : ℕ) := by
        rw [div_div]
      _ ≤ _ := hh
  · intro ω hω
    obtain ⟨hωG, htag⟩ := mem_filter.mp hω
    have hh := hbins ω hωG ()
    rw [htag] at hh
    have hlo : ε * (z () : ℝ) - B ≤ f ω / L := by linarith only [hh.1]
    have hhi : f ω / L < ε * (z () : ℝ) - B + ε := by linarith only [hh.2]
    have hlow := (le_div_iff₀ hL).mp hlo
    have hhigh := (div_lt_iff₀ hL).mp hhi
    dsimp only [I]
    constructor <;> nlinarith only [hlow, hhigh]

/-- A frozen sparse source has a fixed polynomial bound on its ORIGINAL
incidence alphabet, uniformly in the block sizes. -/
theorem original_incidence_count_le
    {ρ η s d : ℝ} {N n : ℕ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (src : Supercritical.Source ρ η s d N n P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ 1) (hs : s ≤ 1) (hd : d ≤ 2) :
    (P.card : ℝ) * m ≤ ρ ^ (-(5 : ℝ)) := by
  calc
    _ ≤ ρ ^ (-d - η) * ρ ^ (-s - η) :=
      mul_le_mul src.point_cap src.pencil_cap (Nat.cast_nonneg _) (Real.rpow_nonneg hρ.le _)
    _ = ρ ^ (-d - η + (-s - η)) := (Real.rpow_add hρ _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith only [hη, hs, hd])

/-- The frozen sparse source has at most rho^-5 original atoms for
eta<=1, s<=1, d<=2. Hence its ACTUAL original information can be binned
using a mesh-independent alphabet, for any actual selected old event. -/
theorem exists_large_original_information_bin
    {ρ η s d ε : ℝ} {N n : ℕ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (src : Supercritical.Source ρ η s d N n P m T)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : η ≤ 1) (hs : s ≤ 1) (hd : d ≤ 2) (hε : 0 < ε)
    (G : Finset (IΩ P T)) (hG : G.Nonempty) (x y c : IΩ P T → IΩ P T) :
    ∃ (E : Finset (IΩ P T)) (I : ℝ), E ⊆ G ∧
      (G.card : ℝ) / (2 * (⌊10 / ε⌋₊ + 1 : ℕ)) ≤ E.card ∧
      ∀ ω ∈ E, I - ε * Real.log (1 / ρ) ≤
        originalObservationLogRatio (fun _ : IΩ P T => unif P m) x y c ω ∧
        originalObservationLogRatio (fun _ : IΩ P T => unif P m) x y c ω ≤ I := by
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hT := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  have hD : (0 : ℝ) < (P.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr hP.card_pos) (Nat.cast_pos.mpr hm)
  have hcap := original_incidence_count_le src hρ hρ1.le hη hs hd
  have hlog : Real.log ((P.card : ℝ) * m) ≤ 5 * Real.log (1 / ρ) := by
    have hh := Real.log_le_log hD hcap
    rw [Real.log_rpow hρ] at hh
    simp only [one_div, Real.log_inv]
    linarith only [hh]
  have hbound : ∀ ω ∈ G,
      |originalObservationLogRatio (fun _ : IΩ P T => unif P m) x y c ω| ≤
        5 * Real.log (1 / ρ) := by
    intro ω hω
    have hh := original_ratio_abs_le_log_atom (fun _ : IΩ P T => unif P m)
      (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) x y c ω (unif_pos hP hm)
    simp only [unif, one_div, Real.log_inv, neg_neg] at hh
    simpa only [unif, one_div] using hh.trans hlog
  simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using
    exists_large_original_value_bin G hG
      (fun ω => originalObservationLogRatio (fun _ : IΩ P T => unif P m) x y c ω)
      (B := 5) (by norm_num) (Real.log_pos ((one_lt_div hρ).mpr hρ1)) hε hbound

end Submission.Obl.br3_ren_wang.WeightedChart
