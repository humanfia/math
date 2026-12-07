/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/OriginalMiddleProjection.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.WeightedParentSelection
import Submission.Lib.BR3OriginalMiddle.OriginalParentIncidences
import Submission.Lib.BR3OriginalMiddle.PairedPointSliceCaps
import Submission.Lib.BR3OriginalMiddle.FrameProjectionCover

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- A complete finite middle-plane projection test on one WHOLE
ORIGINAL parent. The point comparison is the original column inside
that parent, and the label comparison stays the pre-slice direction
row. All covers use only original target support. -/
theorem exists_original_middle_projection_data {P Θ : Type*}
    [Fintype P] [Fintype Θ]
    (p : P → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (lam : Θ → ℝ) (hlam : ∀ θ, 0 ≤ lam θ) (hlam1 : ∑ θ, lam θ = 1)
    (joint : P → Θ → ℝ) (hjoint : ∀ x θ, 0 ≤ joint x θ)
    (hjoint1 : ∑ x, ∑ θ, joint x θ = 1)
    (X Y W Z : P → ℝ) (target : P → Θ → ℝ) (dc dr slope : Θ → ℝ)
    {ρ δ L K AU q : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 0 < L)
    (hK : 0 ≤ K) (hAU : 0 ≤ AU) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hcomp : ∀ x θ, joint x θ ≤ L * p x * lam θ)
    (hc : ∀ θ, |dc θ| ≤ 1 / 2) (hr : ∀ θ, |dr θ| ≤ 1 / 2)
    (hsep : ∀ θ, 0 < lam θ → δ ≤ |dc θ|)
    (hslope : ∀ θ, 0 < lam θ → slope θ = -dr θ / dc θ)
    (hprod : ∀ a, fiberIn p univ (fun x => fun g => frameGroupCode ρ X Y W Z g x) a ≤
      K * ∏ g, fiberIn p univ (frameGroupCode ρ X Y W Z g) (a g))
    (hUcap : ∀ tY tW R, ρ ≤ R →
      setMass p (univ.filter (fun x => |Y x - tY| ≤ R ∧ |W x - tW| ≤ R)) ≤ AU * R ^ q)
    (original : Θ → Finset P)
    (hsource : ∀ x θ, 0 < joint x θ → x ∈ original θ)
    (hshear : ∀ x θ, 0 < joint x θ → target x θ =
      Z x + dc θ * W x + dr θ * Y x + dc θ * dr θ * X x)
    (M : ℕ) (hcard : ∀ θ, ((original θ).image (fun x => FiniteBlocks.bin ρ (target x θ))).card ≤ M) :
    ∃ μ : P → ℝ, ∃ G : P → Θ → Prop,
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      (∀ tY tW R, ρ ≤ R →
        setMass μ (univ.filter (fun x => |Y x / 4 - tY| ≤ R ∧ |W x / 4 - tW| ≤ R)) ≤
          (256 * L * K * AU) * R ^ q) ∧
      (1 / (2 * L) ≤ ∑ x, ∑ θ, if G x θ then μ x * lam θ else 0) ∧
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ (2 * frameProjectionNeighborCount δ + 1) * M ∧
        ∀ x, G x θ → ∃ c ∈ S, |W x / 4 - slope θ * (Y x / 4) - c| ≤ ρ) := by
  let fresh := fun x => ∑ θ, joint x θ
  have hfresh (x : P) : 0 ≤ fresh x := sum_nonneg (fun θ _ => hjoint x θ)
  have hfresh1 : ∑ x, fresh x = 1 := hjoint1
  have hfreshdom (x : P) : fresh x ≤ L * p x := by
    calc
      _ ≤ ∑ θ, L * p x * lam θ := sum_le_sum (fun θ _ => hcomp x θ)
      _ = L * p x := by rw [← mul_sum, hlam1, mul_one]
  let floor := 1 / (4 * L)
  have hfloorpos : 0 < floor := by dsimp only [floor]; positivity
  have hbudget : L * floor ≤ 1 / 4 := by dsimp only [floor]; field_simp; norm_num
  obtain ⟨x, hMp, hMf, hheavy, hfloor⟩ := exists_dominated_product_parent p fresh hp hfresh hp1 hfresh1
    (frameGroupCode ρ X Y W Z 0) (frameGroupCode ρ X Y W Z 2) hL.le hfloorpos.le hbudget hfreshdom
  let a := frameGroupCode ρ X Y W Z 0 x
  let b := frameGroupCode ρ X Y W Z 2 x
  let E := univ.filter (fun y => frameGroupCode ρ X Y W Z 0 y = a ∧ frameGroupCode ρ X Y W Z 2 y = b)
  have hM : 0 < setMass p E := by
    simpa only [E, a, b, setMass, fiberIn, Prod.mk.injEq] using hMp
  have hheavyE : setMass p E ≤ 2 * setMass fresh E := by
    simpa only [E, a, b, setMass, fiberIn, Prod.mk.injEq] using hheavy
  have hfloorE : floor * (fiberIn p univ (frameGroupCode ρ X Y W Z 0) a *
      fiberIn p univ (frameGroupCode ρ X Y W Z 2) b) ≤ setMass p E := by
    simpa only [E, a, b, setMass, fiberIn, Prod.mk.injEq] using hfloor
  have hratio : fiberIn p univ (frameGroupCode ρ X Y W Z 0) a *
      fiberIn p univ (frameGroupCode ρ X Y W Z 2) b ≤ (4 * L) * setMass p E := by
    calc
      _ ≤ setMass p E / floor := (le_div_iff₀ hfloorpos).mpr (by simpa only [mul_comm floor] using hfloorE)
      _ = _ := by dsimp only [floor]; simp only [one_div, div_inv_eq_mul]; ring
  let μ := finiteCoreNormalizedLaw p E
  let G := fun y θ => y ∈ E ∧ 0 < joint y θ
  have hμ : ∀ y, 0 ≤ μ y := finiteCoreNormalizedLaw_nonneg p hp E hM
  refine ⟨μ, G, hμ, finiteCoreNormalizedLaw_total p E hM, ?_, ?_, ?_⟩
  · intro tY tW R hR
    have hRpos : 0 < R := hρ.trans_le hR
    have hscaled (A t : ℝ) (h : |A / 4 - t| ≤ R) : |A - 4 * t| ≤ 4 * R := by
      have heq : A - 4 * t = 4 * (A / 4 - t) := by ring
      rw [heq, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have hsub : univ.filter (fun y => |Y y / 4 - tY| ≤ R ∧ |W y / 4 - tW| ≤ R) ⊆
        univ.filter (fun y => |Y y - 4 * tY| ≤ 4 * R ∧ |W y - 4 * tW| ≤ 4 * R) := by
      intro y hy
      obtain ⟨_, hyY, hyW⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, hscaled _ _ hyY, hscaled _ _ hyW⟩
    have hcap := frame_middle_slice_cap p hp hρ X Y W Z hK
      (show 0 ≤ 4 * L by positivity) hAU hq hprod hUcap a b hM hratio
      (4 * tY) (4 * tW) (4 * R) (by linarith only [hR, hρ])
    have h8 : (8 : ℝ) ^ q ≤ 64 := by
      calc
        _ ≤ (8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2
        _ = _ := by norm_num
    calc
      _ ≤ setMass μ (univ.filter (fun y => |Y y - 4 * tY| ≤ 4 * R ∧ |W y - 4 * tW| ≤ 4 * R)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hμ y)
      _ ≤ (K * (4 * L) * AU * (2 : ℝ) ^ q) * (4 * R) ^ q := hcap
      _ = (4 * L * K * AU) * (8 : ℝ) ^ q * R ^ q := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hRpos.le,
          show (8 : ℝ) ^ q = (2 : ℝ) ^ q * (4 : ℝ) ^ q from
            by simpa only [show (2 : ℝ) * 4 = 8 from by norm_num] using
              (Real.mul_rpow (z := q) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4))]
        ring
      _ ≤ (4 * L * K * AU) * 64 * R ^ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (by positivity)) (Real.rpow_nonneg hRpos.le _)
      _ = _ := by ring
  · simpa only [G, μ] using original_parent_incidence_mass p lam joint hjoint hL hcomp E hM hheavyE
  · intro θ
    by_cases hθ : 0 < lam θ
    · have herrors (y : P) (hy : y ∈ E) :
          |X y - (a 0 : ℝ) * ρ| ≤ ρ ∧ |Z y - (b 3 : ℝ) * ρ| ≤ ρ :=
        frame_parent_bin_errors hρ X Y W Z y a b (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2
      obtain ⟨S, hS, hcov⟩ := frame_projection_cover_from_original_bins
        (fun _ : Unit => original θ) (fun y _ => G y θ) X Y W Z
        (fun y _ => target y θ) (fun _ => dc θ) (fun _ => dr θ)
        (x0 := (a 0 : ℝ) * ρ) (z0 := (b 3 : ℝ) * ρ) hρ hδ
        (fun _ => hc θ) (fun _ => hr θ) (fun _ => hsep θ hθ)
        (fun y _ hy => hsource y θ hy.2)
        (fun y _ hy => (herrors y hy.1).1) (fun y _ hy => (herrors y hy.1).2)
        (fun y _ hy => hshear y θ hy.2) ()
      refine ⟨S, hS.trans (Nat.mul_le_mul_left _ (hcard θ)), ?_⟩
      intro y hy
      simpa only [hslope θ hθ] using hcov y hy
    · refine ⟨∅, by simp, ?_⟩
      intro y hy
      have hz : lam θ = 0 := le_antisymm (not_lt.mp hθ) (hlam θ)
      have hd := hcomp y θ
      rw [hz, mul_zero] at hd
      exact False.elim (not_lt_of_ge hd hy.2)

end Submission.Lib.BR3OriginalMiddle
