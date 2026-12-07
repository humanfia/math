import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FrameCells
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.IsotropicFrameBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PacketLocalization

/-!
Manufacture the enlarged physical coarse region containing every whole
original reference that touches one original-parent native coarse cell.
All geometric costs are in K, kappa and the original grid error; no atlas
determinant gain or raw coefficient-format exponent enters.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

def originalCoarseCellRadius (N δ₀ L κ K : ℝ) : ℝ :=
  1 + (K + 4 * κ ^ 2 + 1) * (1 + (N ^ (2 * δ₀ * L) / 4) * (2 + K + 2 * κ ^ 2))

def originalCoarseCellVolumeFactor (N δ₀ L κ K : ℝ) : ℝ :=
  (16 * κ ^ 2 * N ^ (2 * δ₀ * L)) * (2 * originalCoarseCellRadius N δ₀ L κ K) ^ 3

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
theorem originalPlankFrame_base_scale_bound (hN : 1 ≤ N) (b : Fin p.C)
    (anchor : Trajectory) (hanchor : anchor ∈ p.assigned b) {K : ℝ}
    (hvel : ‖planarVelocity anchor‖ ≤ K) :
    let F := originalPlankFrame p b
    (F.q⁻¹ + (∑ i : Fin 2, ∑ j : Fin 2, |F.D⁻¹ i j|) * (2 + ‖F.u‖)) * F.q ≤
      1 + (N ^ (2 * δ₀ * L) / 4) * (2 + K + 2 * p.κ ^ 2) := by
  let F := originalPlankFrame p b
  have hq : 0 < F.q := originalClockLength_pos p b
  have hu : ‖F.u‖ ≤ K + 2 * p.κ ^ 2 :=
    original_center_velocity_bound hp b anchor hanchor hvel
  have hS := originalPlankFrame_inverse_budget hp hN b
  have hm : ((∑ i : Fin 2, ∑ j : Fin 2, |F.D⁻¹ i j|) * F.q) * (2 + ‖F.u‖) ≤
      (N ^ (2 * δ₀ * L) / 4) * (2 + K + 2 * p.κ ^ 2) :=
    mul_le_mul hS (by linarith) (by positivity) (by positivity)
  calc
    _ = 1 + ((∑ i : Fin 2, ∑ j : Fin 2, |F.D⁻¹ i j|) * F.q) * (2 + ‖F.u‖) := by
      rw [add_mul, inv_mul_cancel₀ hq.ne']
      ring
    _ ≤ _ := add_le_add le_rfl hm

include hp in
/-- One actual touching line anchors the WHOLE original child packet inside
the displayed enlarged native cell of its original parent frame. -/
theorem original_packet_in_parent_coarse_cell (hN : 1 ≤ N) (parent child : Fin p.C)
    (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * originalClockLength p child = originalClockLength p parent)
    (code : Fin 3 → ℤ) (anchor : Incidence) (hanchor : anchor ∈ p.packet child)
    (hparent : anchor.1 ∈ p.assigned parent) {K : ℝ} (hvel : ‖planarVelocity anchor.1‖ ≤ K)
    (hcode : ∀ i, ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint anchor) i⌋ = code i)
    (z : Incidence) (hz : z ∈ p.packet child) :
    basePoint z ∈ (originalPlankFrame p parent).obsBase ⁻¹'
      nativeCellBox D code (originalCoarseCellRadius N δ₀ L p.κ K) := by
  let F := originalPlankFrame p parent
  let M := K + 4 * p.κ ^ 2 + 1
  let G := 1 + (N ^ (2 * δ₀ * L) / 4) * (2 + K + 2 * p.κ ^ 2)
  let A := originalCoarseCellRadius N δ₀ L p.κ K
  have hK : 0 ≤ K := (norm_nonneg _).trans hvel
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hM : 0 < M := by dsimp [M]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hq : 0 < F.q := originalClockLength_pos p parent
  have hqc : 0 < originalClockLength p child := originalClockLength_pos p child
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hphysical := original_packet_physical_diameter hp child anchor.1 hanchor.1 hvel z anchor hz hanchor
  have hxy : ∀ i, |basePoint z i - basePoint anchor i| ≤ originalClockLength p child * M := by
    intro i
    fin_cases i
    · exact hphysical 0
    · exact hphysical 1
    · exact hphysical 2
  have hvar := frame_base_coordinate_sub_le F hq
    (mul_nonneg hqc.le hM.le) hxy
  have hscale := originalPlankFrame_base_scale_bound hp hN parent anchor.1 hparent hvel
  have hscaled : (F.q⁻¹ + (∑ i : Fin 2, ∑ j : Fin 2, |F.D⁻¹ i j|) * (2 + ‖F.u‖)) *
      (originalClockLength p child * M) ≤ (A - 1) / D := by
    calc
      _ = (((F.q⁻¹ + (∑ i : Fin 2, ∑ j : Fin 2, |F.D⁻¹ i j|) * (2 + ‖F.u‖))) * F.q) * M / D := by
        change _ = (_ * originalClockLength p parent) * M / D
        rw [← hclock]
        field_simp
      _ ≤ G * M / D := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale hM.le) hDp.le
      _ = _ := by dsimp [A, G, M, originalCoarseCellRadius]; ring
  intro i
  have ha := floor_cell_corner_distance D hD (hcode i)
  calc
    |F.obsBase (basePoint z) i - (code i : ℝ) / D| ≤
        |F.obsBase (basePoint z) i - F.obsBase (basePoint anchor) i| +
          |F.obsBase (basePoint anchor) i - (code i : ℝ) / D| := by
      convert abs_add_le (F.obsBase (basePoint z) i - F.obsBase (basePoint anchor) i)
        (F.obsBase (basePoint anchor) i - (code i : ℝ) / D) using 1 <;> ring
    _ ≤ (A - 1) / D + 1 / D := add_le_add ((hvar i).trans hscaled) ha
    _ = A / D := by ring

include hp in
/-- The physical region just manufactured has explicit subpower volume
times the ORIGINAL child clock cube. -/
theorem original_parent_coarse_region_volume (hN : 1 ≤ N) (parent : Fin p.C)
    (D : ℕ) (hD : 1 ≤ D) {q : ℝ} (hclock : (D : ℝ) * q = originalClockLength p parent)
    (code : Fin 3 → ℤ) {K : ℝ} (hK : 0 ≤ K) :
    volume ((originalPlankFrame p parent).obsBase ⁻¹'
      nativeCellBox D code (originalCoarseCellRadius N δ₀ L p.κ K)) ≤
        ENNReal.ofReal (originalCoarseCellVolumeFactor N δ₀ L p.κ K * q ^ 3) := by
  let F := originalPlankFrame p parent
  let A := originalCoarseCellRadius N δ₀ L p.κ K
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < F.q := originalClockLength_pos p parent
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hA : 0 ≤ A := by dsimp [A, originalCoarseCellRadius]; positivity
  have hF : IsUnit F.D.det := by
    apply isUnit_iff_ne_zero.mpr
    change ((4 * p.κ) • p.frame parent).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) (hp.chart parent).1
  rw [frame_nativeCellBox_volume F hq hF D hD code hA]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((16 * p.κ ^ 2 * N ^ (2 * δ₀ * L)) * (originalClockLength p parent) ^ 3) *
        (2 * A / D) ^ 3 := mul_le_mul_of_nonneg_right
          (originalPlankFrame_volume_budget hp hN parent) (by positivity)
    _ = originalCoarseCellVolumeFactor N δ₀ L p.κ K * q ^ 3 := by
      rw [← hclock]
      dsimp [originalCoarseCellVolumeFactor, A]
      field_simp
      <;> ring

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
