/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeRowGeometry.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeRowGeometry.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeLongRows
import Submission.Lib.K4ChartLifting.Normalized
import Submission.Lib.K4ChartLifting.NormAngular

/-! The actual affine rows and bounded velocities in each original native frame. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

def originalFrame {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : Frame where
  t₀ := originalClockStart p b
  q := originalClockLength p b
  c := p.center b
  u := p.velocity b
  D := p.frame b

def nativePlanarVelocity {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (l : Trajectory) : Plane :=
  velocity ((originalFrame p b).normTraj l)

def spacetimeVector (v : Plane) : Base := WithLp.toLp 2 ![1,v 0,v 1]

theorem measurable_nativePlanarVelocity {W : ℕ} (p : OriginalPath W) (b : Fin p.C) :
    Measurable (nativePlanarVelocity p b) := by
  unfold nativePlanarVelocity velocity
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro j
  fin_cases j <;> dsimp [Frame.normTraj,Frame.normCoeff] <;> fun_prop

theorem native_base_in_clock {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (l : Trajectory) (τ : ℝ) :
    originalBaseEncoding p b hQ (basePoint ((nativeClockEncoding p b).symm (l,τ))) =
      WithLp.toLp 2 ![τ,planarPoint ((originalFrame p b).normTraj l) τ 0,
        planarPoint ((originalFrame p b).normTraj l) τ 1] := by
  let F := originalFrame p b
  have hq : F.q ≠ 0 := (originalClockLength_pos p b).ne'
  have ht : (F.t₀+F.q*τ-F.t₀)/F.q=τ := by field_simp; ring
  have hplanar := F.planarPoint_normTraj hq l (F.t₀+F.q*τ)
  rw [ht] at hplanar
  change planarPoint ((originalFrame p b).normTraj l) τ =
    Matrix.toEuclideanLin (p.frame b)⁻¹
      (planarPoint l (F.t₀+F.q*τ)-p.center b-(F.t₀+F.q*τ) • p.velocity b) at hplanar
  rw [originalBaseEncoding_apply]
  change WithLp.toLp 2
    ![(2 : ℝ)^p.T (p.lev b)*(F.t₀+F.q*τ)-(p.bin b : ℝ),
      (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint l (F.t₀+F.q*τ)-p.center b-(F.t₀+F.q*τ) • p.velocity b)) 0,
      (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint l (F.t₀+F.q*τ)-p.center b-(F.t₀+F.q*τ) • p.velocity b)) 1] = _
  have htime : (2 : ℝ)^p.T (p.lev b)*(F.t₀+F.q*τ)-(p.bin b : ℝ)=τ := by
    dsimp only [F,originalFrame,originalClockStart,originalClockLength]
    field_simp
    <;> ring
  rw [htime,← hplanar]

theorem native_base_row {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (l : Trajectory) (σ τ : ℝ) :
    originalBaseEncoding p b hQ (basePoint ((nativeClockEncoding p b).symm (l,τ))) =
      originalBaseEncoding p b hQ (basePoint ((nativeClockEncoding p b).symm (l,σ))) +
        (τ-σ) • spacetimeVector (nativePlanarVelocity p b l) := by
  rw [native_base_in_clock,native_base_in_clock]
  ext j
  fin_cases j <;> simp [spacetimeVector,nativePlanarVelocity,velocity,
    Submission.Obl.k4_quadratic_finite_greedy_cover.y,
    Submission.Obl.k4_quadratic_finite_greedy_cover.x] <;> ring

theorem unit_native_base_row {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (l : Trajectory) (σ τ : ℝ) :
    WithLp.toLp 2 (originalUnitBaseEncoding p b hQ hκ
      (basePoint ((nativeClockEncoding p b).symm (l,τ)))) =
      WithLp.toLp 2 (originalUnitBaseEncoding p b hQ hκ
        (basePoint ((nativeClockEncoding p b).symm (l,σ)))) +
          ((τ-σ)/(2*p.κ)) • spacetimeVector (nativePlanarVelocity p b l) := by
  have hh := native_base_row p b hQ l σ τ
  ext j
  simp only [originalUnitBaseEncoding,MeasurableEquiv.coe_trans,Function.comp_apply,
    PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [unitBaseEncoding_apply,unitBaseEncoding_apply]
  have hc := congrArg (fun x : Base => x j) hh
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hc
  rw [hc]
  ring

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- The actual full-block projected chart bound controls native speed;
large raw velocity or inverse-frame coefficients cause no loss. -/
theorem nativePlanarVelocity_bound (b : Fin p.C) (l : Trajectory) (hl : l ∈ p.assigned b) :
    ‖nativePlanarVelocity p b l‖ ≤ 2*p.κ := by
  let F := originalFrame p b
  have hq : 0 < F.q := originalClockLength_pos p b
  have hend : F.t₀+F.q = ((p.bin b : ℝ)+1)/(2 : ℝ)^p.T (p.lev b) := by
    dsimp only [F,originalFrame,originalClockStart,originalClockLength]
    ring
  have hfit : ∀ t ∈ Icc F.t₀ (F.t₀+F.q),
      ‖Matrix.toEuclideanLin F.D⁻¹ (planarPoint l t-F.c-t • F.u)‖ ≤ p.κ := by
    intro t ht
    rw [hend] at ht
    exact (((hp.chart b).2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).1
  have h0 := F.norm_planar_normTraj_le hq l hfit 0 ⟨le_rfl,zero_le_one⟩
  have h1 := F.norm_planar_normTraj_le hq l hfit 1 ⟨zero_le_one,le_rfl⟩
  change ‖velocity (F.normTraj l)‖ ≤ _
  rw [velocity_eq_sub]
  exact (norm_sub_le _ _).trans (by linarith only [h0,h1])

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
