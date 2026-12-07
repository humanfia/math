/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedFrameProjection.lean,
branch x0145, written after eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedPointCore
import Submission.Lib.BR3OriginalMiddle.PairedPointSliceCaps
import Submission.Lib.BR3OriginalMiddle.PairedProjectionCover
import Submission.Lib.BR3OriginalMiddle.OriginalParentIncidences
import Submission.Lib.BR3OriginalMiddle.NestedPointRestrictions

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

noncomputable def pairedCoreProductConstant (K L : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (L i * K i * ![(7 : ℝ), 25] i) / (1 / 28 : ℝ) ^ 3

/-- The full finite X/Z test. Two NAMED ORIGINAL column products and
an actual joint law suffice. One point core and one finite parent
produce the `x+z` point cap, while preserving the ORIGINAL pre-slice
free-label law and ORIGINAL target covers. -/
theorem exists_paired_frame_projection_data {P Θ : Type*} [Fintype P] [Fintype Θ]
    {ρ u v α : ℝ} (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (X Y0 W0 Z0 Y1 W1 Z1 : P → ℝ)
    (hY : ∀ y, Y1 y = Y0 y + α * u * X y)
    (hW : ∀ y, W1 y = W0 y + α * v * X y)
    (old : Fin 2 → P → ℝ) (q : P → ℝ)
    (hold : ∀ i y, 0 ≤ old i y) (hq : ∀ y, 0 ≤ q y)
    (hold1 : ∀ i, ∑ y, old i y = 1) (hq1 : ∑ y, q y = 1)
    (K L : Fin 2 → ℝ) (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i)
    (hdom : ∀ i y, q y ≤ L i * old i y)
    (hprod : ∀ i a,
      fiberIn (old i) univ (fun y => fun g => pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g y) a ≤
        K i * ∏ g, fiberIn (old i) univ (pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g) (a g))
    {AX AZ x z A : ℝ} (hAX : 0 ≤ AX) (hAZ : 0 ≤ AZ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hA : 0 < A)
    (hXcap : ∀ t R, ρ ≤ R → setMass (old 0) (univ.filter (fun y => |X y - t| ≤ R)) ≤ AX * R ^ x)
    (hZcap : ∀ t R, ρ ≤ R → setMass (old 1) (univ.filter (fun y => |Z1 y - t| ≤ R)) ≤ AZ * R ^ z)
    (lam : Θ → ℝ) (joint : P → Θ → ℝ)
    (hjoint : ∀ y θ, 0 ≤ joint y θ) (hrow : ∀ y, ∑ θ, joint y θ = q y)
    (hcomp : ∀ y θ, joint y θ ≤ A * q y * lam θ)
    (original : Θ → Finset P) (target : P → Θ → ℝ) (dc dr : Θ → ℝ)
    (hc : ∀ θ, |dc θ| ≤ 1 / 2) (hr : ∀ θ, |dr θ| ≤ 1 / 2)
    (hsource : ∀ y θ, 0 < joint y θ → y ∈ original θ)
    (hshear : ∀ y θ, 0 < joint y θ → target y θ =
      Z1 y + dc θ * W1 y + dr θ * Y1 y + dc θ * dr θ * X y)
    (M : ℕ) (hcard : ∀ θ, ((original θ).image (fun y => FiniteBlocks.bin ρ (target y θ))).card ≤ M) :
    ∃ μ : P → ℝ, ∃ G : P → Θ → Prop,
      (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = 1 ∧
      (∀ tL tZ R, ρ ≤ R →
        setMass μ (univ.filter (fun y => |pairedAlong u v Y1 W1 y / 4 - tL| ≤ R ∧ |Z1 y / 4 - tZ| ≤ R)) ≤
          (pairedCoreProductConstant K L 1 * 56 *
            (pairedCoreProductConstant K L 0 * (2 * L 0 * AX) * (4 / α) ^ x) *
            (2 * L 1 * AZ) * (8 : ℝ) ^ (x + z)) * R ^ (x + z)) ∧
      (1 / (2 * A) ≤ ∑ y, ∑ θ, if G y θ then μ y * lam θ else 0) ∧
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ y, G y θ → ∃ c ∈ S,
        |Z1 y / 4 - (-stripFlip u v (dc θ) (dr θ)) * (pairedAlong u v Y1 W1 y / 4) - c| ≤ ρ) := by
  have hL0 := hL 0
  have hL1 := hL 1
  have hK0 := hK 0
  have hK1 := hK 1
  have hbudget : 1 / 2 ≤ setMass q univ - 7 * (1 / 28 : ℝ) := by
    change 1 / 2 ≤ (∑ y, q y) - 7 * (1 / 28 : ℝ)
    rw [hq1]
    norm_num
  obtain ⟨E, _, hEhalf, hpcoredom, hproducts, hparents⟩ := exists_paired_frame_point_core hρ hunit
    X Y0 W0 Z0 Y1 W1 Z1 hY hW old q hold hq hold1 hq1 K L hK hL hdom hprod
    univ (by norm_num : (0 : ℝ) < 1 / 28) hbudget
  have hE : 0 < setMass q E := lt_of_lt_of_le (by norm_num) hEhalf
  let p := finiteCoreNormalizedLaw q E
  have hp : ∀ y, 0 ≤ p y := finiteCoreNormalizedLaw_nonneg q hq E hE
  have hp1 : ∑ y, p y = 1 := finiteCoreNormalizedLaw_total q E hE
  have hKnew (i : Fin 2) : 0 ≤ pairedCoreProductConstant K L i := by
    unfold pairedCoreProductConstant
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (hL i) (hK i))
      fin_cases i <;> norm_num
    · norm_num
  have hprodnew : ∀ i a,
      fiberIn p univ (fun y => fun g => pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g y) a ≤
        pairedCoreProductConstant K L i * ∏ g,
          fiberIn p univ (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g) (a g) := hproducts
  have hXnew : ∀ t R, ρ ≤ R → setMass p (univ.filter (fun y => |X y - t| ≤ R)) ≤ (2 * L 0 * AX) * R ^ x := by
    intro t R hR
    calc
      _ ≤ ∑ y ∈ univ.filter (fun y => |X y - t| ≤ R), (2 * L 0) * old 0 y := by
        apply sum_le_sum
        intro y _
        exact (hpcoredom y).trans (by nlinarith only [hdom 0 y])
      _ = (2 * L 0) * setMass (old 0) (univ.filter (fun y => |X y - t| ≤ R)) := (mul_sum _ _ _).symm
      _ ≤ (2 * L 0) * (AX * R ^ x) := mul_le_mul_of_nonneg_left (hXcap t R hR) (by positivity)
      _ = _ := by ring
  have hZnew : ∀ t R, ρ ≤ R → setMass p (univ.filter (fun y => |Z1 y - t| ≤ R)) ≤ (2 * L 1 * AZ) * R ^ z := by
    intro t R hR
    calc
      _ ≤ ∑ y ∈ univ.filter (fun y => |Z1 y - t| ≤ R), (2 * L 1) * old 1 y := by
        apply sum_le_sum
        intro y _
        exact (hpcoredom y).trans (by nlinarith only [hdom 1 y])
      _ = (2 * L 1) * setMass (old 1) (univ.filter (fun y => |Z1 y - t| ≤ R)) := (mul_sum _ _ _).symm
      _ ≤ (2 * L 1) * (AZ * R ^ z) := mul_le_mul_of_nonneg_left (hZcap t R hR) (by positivity)
      _ = _ := by ring
  obtain ⟨y, hyE, hqy⟩ := (sum_pos_iff_of_nonneg (fun y _ => hq y)).mp hE
  let a := pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 y
  let b := FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 y)
  let parent := fun y => (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 y,
    FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 y))
  let F := univ.filter (fun y => pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 y = a ∧
    FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 y) = b)
  have hyF : y ∈ F := mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
  have hpy : 0 < p y := by
    change 0 < (if y ∈ E then q y else 0) / setMass q E
    rw [ite_eq_left hyE]
    exact div_pos hqy hE
  have hF : 0 < setMass p F := hpy.trans_le (single_le_sum (fun y _ => hp y) hyF)
  have hraw : 0 < fiberIn q E parent (a, b) := hqy.trans_le
    (single_le_sum (fun y _ => hq y) (mem_filter.mpr ⟨hyE, rfl⟩))
  have hratio := hparents a b hraw
  have hpfiber : fiberIn p univ parent (a, b) = setMass p F := by
    simp only [fiberIn, setMass, parent, F, Prod.mk.injEq]
  change _ ≤ (2 / (1 / 28 : ℝ)) * fiberIn p univ parent (a, b) at hratio
  rw [hpfiber] at hratio
  norm_num only [div_div, div_one, one_mul, mul_one] at hratio
  have hEF : 0 < setMass q (E ∩ F) := by
    have hmass := finiteCoreNormalizedLaw_window_mass q E F
    exact (div_pos_iff_of_pos_right hE).mp (by rw [← hmass]; exact hF)
  have htwice := finiteCoreNormalizedLaw_twice q E F hE hEF
  let μ := finiteCoreNormalizedLaw q (E ∩ F)
  let G := fun y θ => y ∈ E ∩ F ∧ 0 < joint y θ
  have hμ : ∀ y, 0 ≤ μ y := finiteCoreNormalizedLaw_nonneg q hq (E ∩ F) hEF
  refine ⟨μ, G, hμ, finiteCoreNormalizedLaw_total q (E ∩ F) hEF, ?_, ?_, ?_⟩
  · intro tL tZ R hR
    have hRpos : 0 < R := hρ.trans_le hR
    have hscale (B t : ℝ) (h : |B / 4 - t| ≤ R) : |B - 4 * t| ≤ 4 * R := by
      rw [show B - 4 * t = 4 * (B / 4 - t) by ring, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have hsub : univ.filter (fun y => |pairedAlong u v Y1 W1 y / 4 - tL| ≤ R ∧ |Z1 y / 4 - tZ| ≤ R) ⊆
        univ.filter (fun y => |pairedAlong u v Y1 W1 y - 4 * tL| ≤ 4 * R ∧ |Z1 y - 4 * tZ| ≤ 4 * R) := by
      intro y hy
      obtain ⟨_, hL, hZ⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, hscale _ _ hL, hscale _ _ hZ⟩
    have hcap := paired_frame_double_slice_cap p hp hp1 hρ hunit hα hα1 X Y0 W0 Z0 Y1 W1 Z1
      hY hW (pairedCoreProductConstant K L) hKnew (by norm_num : (0 : ℝ) ≤ 56)
      (by positivity : 0 ≤ 2 * L 0 * AX) (by positivity : 0 ≤ 2 * L 1 * AZ) hx hz
      hprodnew hXnew hZnew a b hF hratio (4 * tL) (4 * tZ) (4 * R) (by linarith only [hR, hρ])
    change setMass (finiteCoreNormalizedLaw p F) _ ≤ _ at hcap
    change finiteCoreNormalizedLaw p F = μ at htwice
    rw [htwice] at hcap
    calc
      _ ≤ setMass μ (univ.filter (fun y => |pairedAlong u v Y1 W1 y - 4 * tL| ≤ 4 * R ∧ |Z1 y - 4 * tZ| ≤ 4 * R)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hμ y)
      _ ≤ _ := hcap
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hRpos.le,
          show (8 : ℝ) ^ (x + z) = (2 : ℝ) ^ (x + z) * (4 : ℝ) ^ (x + z) from
            by simpa only [show (2 : ℝ) * 4 = 8 from by norm_num] using
              (Real.mul_rpow (z := x + z) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4))]
        ring
  · have hheavy : setMass q (E ∩ F) ≤ 2 * setMass (fun y => ∑ θ, joint y θ) (E ∩ F) := by
      simp_rw [hrow]
      have hmass := hEF.le
      linarith only [hmass]
    simpa only [μ, G] using original_parent_incidence_mass q lam joint hjoint hA hcomp (E ∩ F) hEF hheavy
  · intro θ
    have herrors (w : P) (θ : Θ) (hw : G w θ) :
        |X w - (a 0 : ℝ) * ρ| ≤ ρ ∧ |stripNormal u v 0 0 (Y1 w) (W1 w) - (b : ℝ) * ρ| ≤ ρ := by
      have hwF := (mem_filter.mp (mem_inter.mp hw.1).2).2
      exact paired_parent_bin_errors hρ X Y0 W0 Z0 Y1 W1 Z1 hY hW w a b hwF.1 hwF.2
    obtain ⟨S, hS, hcov⟩ := paired_projection_cover_from_original_bins original G X Y1 W1 Z1 target dc dr
      hρ hunit hc hr (fun w θ hw => hsource w θ hw.2)
      (fun w θ hw => (herrors w θ hw).1) (fun w θ hw => (herrors w θ hw).2)
      (fun w θ hw => hshear w θ hw.2) θ
    exact ⟨S, hS.trans (hcard θ), hcov⟩

end Submission.Lib.BR3OriginalMiddle
