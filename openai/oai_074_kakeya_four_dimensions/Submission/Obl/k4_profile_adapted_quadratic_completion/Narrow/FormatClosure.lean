import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankWidth
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.T1DensityNumerics

/-!
# Fixed polynomial format of the actual output family

All exponents below are fixed before the final tolerance:
* a retained class has old-cell density at least `N^-(MF + 2 Mp + 11)`, when `ε_class`, `share`
  and `β` are at least `N^-1`, `N^-1` and `N^-MF`, and the old determinant is at least
  `(N^Mp)^-2`;
* each class has at most `N^(1 + 3 MD + MF + 2 Mp + 11)` planks;
* the whole family has at most `N^M` charts, and every chart is formatted at `(M, max Df 2)` with
  slack `N^ε_out`, where `M = max (MS + MP) (plankOutputExponent Mp Mf MT MD MP)`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame)

noncomputable section
set_option autoImplicit false

/-- **Retained class density.** A fixed inverse power bounds the old-cell density of a retained
class from below. -/
theorem retained_class_density_power {N epsClass share β detOld mass old : ℝ} {MF Mp : ℕ}
    (hN : 2 ≤ N) (hε : N⁻¹ ≤ epsClass) (hshare : N⁻¹ ≤ share) (hβ : (N ^ MF)⁻¹ ≤ β)
    (hdet : (N ^ Mp)⁻¹ ^ 2 ≤ detOld) (hold : 0 < old) (hratio : epsClass * old ≤ mass) :
    (N ^ (MF + 2 * Mp + 11))⁻¹ ≤ oldCellDensity mass (share * β * detOld / 4) old := by
  have hN0 : 0 < N := by linarith
  have hNi : 0 < N⁻¹ := inv_pos.mpr hN0
  have hε0 : 0 ≤ epsClass := hNi.le.trans hε
  have hs0 : 0 ≤ share := hNi.le.trans hshare
  have hb0 : 0 ≤ β := (inv_nonneg.mpr (pow_nonneg hN0.le _)).trans hβ
  have hd0 : 0 ≤ detOld := (pow_nonneg (inv_nonneg.mpr (pow_nonneg hN0.le _)) _).trans hdet
  have hlow := oldCellDensity_relative_lower hold
    (by positivity : 0 ≤ share * β * detOld / 4) hratio
  refine le_trans ?_ hlow
  have h9 : (484 : ℝ) ≤ N ^ 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 9
    norm_num at h
    linarith
  have hnum : N⁻¹ * N⁻¹ * (N ^ MF)⁻¹ * (N ^ Mp)⁻¹ ^ 2 ≤ epsClass * share * β * detOld :=
    mul_le_mul (mul_le_mul (mul_le_mul hε hshare hNi.le hε0) hβ
      (inv_nonneg.mpr (pow_nonneg hN0.le _)) (mul_nonneg hε0 hs0)) hdet
      (pow_nonneg (inv_nonneg.mpr (pow_nonneg hN0.le _)) _) (mul_nonneg (mul_nonneg hε0 hs0) hb0)
  calc (N ^ (MF + 2 * Mp + 11))⁻¹
      = N⁻¹ * N⁻¹ * (N ^ MF)⁻¹ * (N ^ Mp)⁻¹ ^ 2 / N ^ 9 := by
        rw [show MF + 2 * Mp + 11 = 1 + 1 + MF + Mp * 2 + 9 by ring, pow_add, pow_add, pow_add,
          pow_add, pow_mul]
        field_simp
    _ ≤ epsClass * share * β * detOld / 484 :=
        div_le_div₀ (by positivity) hnum (by norm_num) h9
    _ = epsClass * (share * β * detOld / 4) / 121 := by ring

/-- **Plank count per class.** With `C ≤ N`, a mesh at most `N^MD` and the retained class density,
each class has at most `N^(1 + 3 MD + MF + 2 Mp + 11)` planks. -/
theorem class_plank_count_of_density {N C ε lineMass epsClass share β detOld mass old : ℝ}
    {D n MD MF Mp : ℕ} (hN : 2 ≤ N) (hD : 1 ≤ D) (hC0 : 0 ≤ C) (hC : C ≤ N) (hε1 : ε ≤ 1)
    (hline : lineMass ≤ 1) (hDpow : (D : ℝ) ≤ N ^ MD) (hε : N⁻¹ ≤ epsClass)
    (hshare : N⁻¹ ≤ share) (hβ : (N ^ MF)⁻¹ ≤ β) (hdet : (N ^ Mp)⁻¹ ^ 2 ≤ detOld)
    (hold : 0 < old) (hratio : epsClass * old ≤ mass)
    (hn : (n : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) /
      oldCellDensity mass (share * β * detOld / 4) old) * lineMass) :
    (n : ℝ) ≤ N ^ (1 + 3 * MD + (MF + 2 * Mp + 11)) := by
  have hN0 : 0 < N := by linarith
  have hρ := retained_class_density_power hN hε hshare hβ hdet hold hratio
  have hρ0 : 0 < oldCellDensity mass (share * β * detOld / 4) old :=
    lt_of_lt_of_le (inv_pos.mpr (pow_pos hN0 _)) hρ
  exact class_plank_count_power (by linarith) hD hC0 (by simpa only [pow_one] using hC) hρ0 hρ
    hε1 hline hn hDpow

section Closure

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)

include hp ha in
/-- **Format closure of the actual family.** The whole family has at most `N^M` charts, and every
chart is formatted at `(M, max Df 2)` with slack `N^ε_out`. -/
theorem actual_family_format_closure (hN : 2 ≤ N) (hσ : σ ≤ 1) (hw : 0 < width)
    {MT MD MP MS : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT) (hmesh : (D : ℝ) ≤ N ^ MD)
    (hn : ∀ l, ((family l).n : ℝ) ≤ N ^ MP) (hSl : (Sl.card : ℝ) ≤ N ^ MS)
    {εOut : ℝ} (hslack : N ^ α ≤ N ^ εOut) (hsize : 64 * p.κ ^ 2 ≤ N ^ εOut)
    (hB : ∀ w, 0 < B w) :
    (Fintype.card (ClassPlankLabel Sl family) : ℝ) ≤
        N ^ (max (MS + MP) (plankOutputExponent Mp Mf MT MD MP)) ∧
      ∀ i : ClassPlankLabel Sl family,
        gchart N (max (MS + MP) (plankOutputExponent Mp Mf MT MD MP)) (max Df 2) (N ^ εOut)
          (p.T a.level) (p.bin (a.original i.1.val.1) : ℝ) (p.r a.level)
          (B (p.world (a.original i.1.val.1))) (Ev (p.world (a.original i.1.val.1)))
          (classPlankCenter family i) (classPlankSpeed family i) (classPlankMatrix family i)
          (p.test (a.original i.1.val.1)) (classPlankAssignment family i)
          (classPlankIncidences family i) True := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  refine ⟨?_, fun i => ?_⟩
  · exact (classPlankLabel_card hN0.le family hSl hn).trans
      (pow_le_pow_right₀ hN1 (le_max_left _ _))
  · exact gchart_mono (classPlankFamily_charts' hp ha family hN hσ hw hT hmesh hn hslack hsize hB i)
      hN1 (le_max_right _ _) le_rfl (Real.rpow_pos_of_pos hN0 _) le_rfl (hB _).le id

end Closure

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
