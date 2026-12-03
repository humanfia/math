/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalMeshSupport.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalMeshSupport.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalSupportGeometry

/-! Choose the physical mesh after the actual coefficients, before grouping. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open scoped NNReal
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

noncomputable section

def originalSupportVolume {W : ℕ} (p : OriginalPath W) (Nk L δ₀ : ℝ)
    (f : ℝ → ℝ) (b : Fin p.C) (n : ℕ) (width : ℝ) : ℝ :=
  432*(2*((1+6*p.κ^3+18*p.κ^5)*delta Nk (p.r (p.lev b+n))/width)+2) *
    (((2:ℝ)^p.T (p.lev b))⁻¹ *
      (2*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)+2*p.κ))^3 * p.κ^2 *
    Nk^((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
      (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L))

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem originalSupportVolume_pos (hN : 0 < Nk) (b : Fin p.C) (n : ℕ)
    {width : ℝ} (hw : 0 < width) :
    0 < originalSupportVolume p Nk L δ₀ f b n width := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  dsimp only [originalSupportVolume,delta,Submission.Obl.k4_quadratic_finite_greedy_cover.δ]
  positivity

include hp in
/-- A common physical mesh resolves the actual potential and both
native quadratic signs. No power of its reciprocal enters the census. -/
theorem exists_original_mesh_support (hN : 1 ≤ Nk)
    (b o : Fin p.C) (hwo : p.world o = p.world b) (hB : 0 < B (p.world b))
    (n : ℕ) (hn : p.lev b+n < m)
    (S : Set Incidence) (hSb : S ⊆ p.counted b) (hSo : S ⊆ p.counted o)
    (hSopen : ∀ z ∈ S, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
      z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
    (hSterm : ∀ z ∈ S, ∃ b', p.lev b'=m-1 ∧ p.world b'=p.world b ∧ z ∈ p.counted b')
    (P : MvPolynomial (Fin 3) ℝ) {width : ℝ} (hwidth : 0 < width)
    (hmdo : delta Nk (p.r (p.lev b+n)) ≤ delta Nk (p.r (p.lev o))) :
    ∃ bm : ℝ≥0, 0 < bm ∧ ∃ Sj : Finset (Fin 4 → ℤ),
      (Sj.card:ℝ)*(bm:ℝ)^3 ≤ originalSupportVolume p Nk L δ₀ f b n width ∧
      (∀ z ∈ S, jointCode bm width (originalSupportBase p b z)
        (eval (point z.1 z.2) (p.test o)) ∈ Sj) ∧
      ∀ z ∈ p.counted b, ∀ z' ∈ p.counted b,
        baseCode bm (originalSupportBase p b z) =
          baseCode bm (originalSupportBase p b z') →
        |originalSupportPotential p b P (originalSupportBase p b z)-
          originalSupportPotential p b P (originalSupportBase p b z')| ≤ width := by
  have hN0 := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let Ccell := Nk^Mp+2*p.κ+1
  let Ctest := 162*Nk^Mp*(1+2*Nk^Mp)^2
  let Cpot := Submission.Lib.K4ChartLifting.coeffL1 P*(1+2*Nk^Mp)^P.totalDegree
  have hCcell : 0 ≤ Ccell := by dsimp [Ccell]; positivity
  have hCtest : 0 ≤ Ctest := by dsimp [Ctest]; positivity
  have hCpot : 0 ≤ Cpot := mul_nonneg (Submission.Lib.K4ChartLifting.coeffL1_nonneg P)
    (by positivity)
  let Cbig := 1+Ccell+Ctest*Ccell+Cpot*Ccell
  have hCbig1 : 1 ≤ Cbig := by
    dsimp only [Cbig]
    nlinarith [mul_nonneg hCtest hCcell,mul_nonneg hCpot hCcell]
  have hCbig : 0 < Cbig := zero_lt_one.trans_le hCbig1
  have hCcellbig : Ccell ≤ Cbig := by
    dsimp only [Cbig]
    nlinarith [mul_nonneg hCtest hCcell,mul_nonneg hCpot hCcell]
  have hCtestbig : Ctest*Ccell ≤ Cbig := by
    dsimp only [Cbig]
    nlinarith [mul_nonneg hCtest hCcell,mul_nonneg hCpot hCcell]
  have hCpotbig : Cpot*Ccell ≤ Cbig := by
    dsimp only [Cbig]
    nlinarith [mul_nonneg hCtest hCcell,mul_nonneg hCpot hCcell]
  let res := ((2:ℝ)^p.T (p.lev b))⁻¹ *
    (2*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)+2*p.κ) *
      ((2:ℝ)^p.T (p.lev b)/(2:ℝ)^p.T (p.lev b+n))
  have hres : 0 < res := by dsimp [res]; positivity
  let md := delta Nk (p.r (p.lev b+n))
  have hmd : 0 < md := by
    dsimp [md,delta,Submission.Obl.k4_quadratic_finite_greedy_cover.δ]
    positivity
  let small := min res (min 1 (min (B (p.world b)/(2*p.κ)) (min md width)))
  have hsmall : 0 < small := by
    dsimp only [small]
    exact lt_min hres (lt_min zero_lt_one (lt_min (div_pos hB (by positivity))
      (lt_min hmd hwidth)))
  let bm : ℝ≥0 := ⟨small/Cbig, by positivity⟩
  have hbm : 0 < (bm:ℝ) := div_pos hsmall hCbig
  have hbmC : (bm:ℝ)*Cbig = small := by
    dsimp only [bm]
    exact div_mul_cancel₀ small hCbig.ne'
  have hbmres : (bm:ℝ) ≤ res := by
    calc
      _ ≤ (bm:ℝ)*Cbig := le_mul_of_one_le_right hbm.le hCbig1
      _ = small := hbmC
      _ ≤ res := min_le_left _ _
  have hle1 : (bm:ℝ)*Ccell ≤ 1 := by
    calc
      _ ≤ (bm:ℝ)*Cbig := mul_le_mul_of_nonneg_left hCcellbig hbm.le
      _ = small := hbmC
      _ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hleB : Ctest*((bm:ℝ)*Ccell) ≤ B (p.world b)/(2*p.κ) := by
    calc
      _ = (bm:ℝ)*(Ctest*Ccell) := by ring
      _ ≤ (bm:ℝ)*Cbig := mul_le_mul_of_nonneg_left hCtestbig hbm.le
      _ = small := hbmC
      _ ≤ _ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlemd : Ctest*((bm:ℝ)*Ccell) ≤ md := by
    calc
      _ = (bm:ℝ)*(Ctest*Ccell) := by ring
      _ ≤ (bm:ℝ)*Cbig := mul_le_mul_of_nonneg_left hCtestbig hbm.le
      _ = small := hbmC
      _ ≤ _ := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hlepot : Cpot*((bm:ℝ)*Ccell) ≤ width := by
    calc
      _ = (bm:ℝ)*(Cpot*Ccell) := by ring
      _ ≤ (bm:ℝ)*Cbig := mul_le_mul_of_nonneg_left hCpotbig hbm.le
      _ = small := hbmC
      _ ≤ _ := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Sj,hcard,hcover⟩ := original_joint_support hp hN b o hwo hB n hn S hSb hSo
    hSopen hSterm hbm hwidth hmdo hbmres hle1 hleB hlemd
  refine ⟨bm,by exact_mod_cast hbm,Sj,hcard,hcover,?_⟩
  intro z hz z' hz' hcell
  exact originalSupportPotential_cell_bound hp hN b P hbm hle1 hlepot hz hz' hcell

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
