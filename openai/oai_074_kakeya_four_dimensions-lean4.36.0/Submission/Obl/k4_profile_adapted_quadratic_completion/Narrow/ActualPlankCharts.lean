import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.FormattedPlankClasses
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.LiftedPlankBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PlankCharts

/-! The actual whole class/plank priorities give literal frozen-interface charts. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Frame Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame originalPlankFrame_sizes)

noncomputable section

def plankOutputExponent (Mp Mf MT H countPower : ℕ) : ℕ :=
  max (2 * (Mp + MT + 4) + 3)
    (max (Mp + MT + 4 + H + 6) (max Mf countPower + 5))

theorem plank_class_atom_budget {N : ℝ} (hN : 2 ≤ N) {Mf MC C : ℕ}
    (hC : (C : ℝ) ≤ N ^ MC) :
    2 * N ^ Mf + 2 + 16 * (C : ℝ) ≤ N ^ (max Mf MC + 5) := by
  have hN1 : 1 ≤ N := by linarith
  have hf : N ^ Mf ≤ N ^ max Mf MC := pow_le_pow_right₀ hN1 (le_max_left _ _)
  have hc : (C : ℝ) ≤ N ^ max Mf MC := hC.trans
    (pow_le_pow_right₀ hN1 (le_max_right _ _))
  have h1 : 1 ≤ N ^ max Mf MC := one_le_pow₀ hN1
  have h20 : 20 ≤ N ^ 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 5
    norm_num only [show (2 : ℝ)^5 = 32 by norm_num] at hh
    linarith
  calc _ ≤ 20 * N ^ max Mf MC := by linarith
       _ ≤ N ^ 5 * N ^ max Mf MC := mul_le_mul_of_nonneg_right h20 (by positivity)
       _ = _ := by rw [← pow_add]; congr 1; omega

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {Hset : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e Hset)

include hp ha in
/-- Manufacture every format, measurability, frame-size and lifting condition of the
literal output chart from the actual original atlas and its returned native plank. -/
theorem chart_of_actual_class_plank (hN : 2 ≤ N) (hσ : σ ≤ 1)
    {MT MH MC : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT)
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ)
    {D C : ℕ} (q : Fin C → PhysicalPlank D) (j : Fin C)
    (hmesh : (D : ℝ) ≤ N ^ MH) (hcount : (C : ℝ) ≤ N ^ MC)
    (cp up : Plane) (Qp : Matrix (Fin 2) (Fin 2) ℝ) (hQp : Qp.det ≠ 0)
    (hcu : ‖cp‖ + ‖up‖ ≤ 2)
    (hbudget : (∑ i : Fin 2, ∑ k : Fin 2, (|Qp i k| + |Qp⁻¹ i k|)) ≤ 32 * (D : ℝ))
    (hentries : (∑ i : Fin 2, ∑ k : Fin 2, |Qp i k|) ≤ 16)
    (hfit : ∀ l ∈ plankClassAssignment a v width code (originalPlankFrame p (a.original v)) q j,
      ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Matrix.toEuclideanLin Qp⁻¹
        (nativePlankStart (originalPlankFrame p (a.original v)) l +
          t • nativePlankSpeed (originalPlankFrame p (a.original v)) l - cp - t • up)‖ ≤ 2)
    {κout : ℝ} (hslack : N ^ α ≤ κout) (hsize : 64 * p.κ ^ 2 ≤ κout)
    (hB : 0 < B (p.world (a.original v))) :
    let F := originalPlankFrame p (a.original v)
    gchart N (plankOutputExponent Mp Mf MT MH MC) (max Df 2) κout (p.T a.level)
      (p.bin (a.original v) : ℝ) (p.r a.level) (B (p.world (a.original v)))
      (Ev (p.world (a.original v))) (F.liftCenter cp up) (F.liftSpeed up)
      (F.D * Qp) (p.test (a.original v))
      (plankClassAssignment a v width code F q j) (plankClassIncidences a v width code F q j) True := by
  dsimp only
  let F := originalPlankFrame p (a.original v)
  let M := Mp + MT + 4
  let Mo := plankOutputExponent Mp Mf MT MH MC
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  have hT' : (2 : ℝ) ^ p.T (p.lev (a.original v)) ≤ N ^ MT := by
    simpa only [hv.1] using hT
  obtain ⟨ht, hq, hcu₀, hFbudget⟩ := original_plank_lift_inputs hp hN hσ (a.original v) hT'
  have hFentries : (∑ i : Fin 2, ∑ k : Fin 2, |F.D i k|) ≤ N ^ M := by
    have hnon : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, |F.D⁻¹ i k| := by positivity
    simp only [Finset.sum_add_distrib] at hFbudget
    linarith only [hFbudget, hnon]
  have hMo₁ : 2 * M + 3 ≤ Mo := by dsimp [M, Mo, plankOutputExponent]; omega
  have hMo₂ : M + MH + 6 ≤ Mo := by dsimp [M, Mo, plankOutputExponent]; omega
  have hMo₃ : max Mf MC + 5 ≤ Mo := by dsimp [Mo, plankOutputExponent]; omega
  have hMf : Mf ≤ Mo := by omega
  have hcuout : ‖F.liftCenter cp up‖ + ‖F.liftSpeed up‖ ≤ N ^ Mo :=
    (lifted_plank_center_bound F hN ht hq hcu₀ hFentries cp up hcu).trans
      (pow_le_pow_right₀ hN1 hMo₁)
  have hbudgetout : (∑ i : Fin 2, ∑ k : Fin 2,
      (|(F.D * Qp) i k| + |(F.D * Qp)⁻¹ i k|)) ≤ N ^ Mo :=
    (lifted_plank_matrix_bound F Qp hN hFbudget hbudget hmesh).trans
      (pow_le_pow_right₀ hN1 hMo₂)
  have hsizeout : (∑ i : Fin 2, ∑ k : Fin 2, |(F.D * Qp) i k|) ≤ κout / (2 : ℝ) ^ p.T a.level := by
    have hh := original_lifted_plank_size hp (a.original v) Qp hentries
    rw [hv.1] at hh
    exact hh.trans (div_le_div_of_nonneg_right hsize (by positivity))
  have hclock : F.t₀ = (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level := by
    change (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) = _
    rw [hv.1]
  have hscale : F.q = 1 / (2 : ℝ) ^ p.T a.level := by
    change ((2 : ℝ) ^ p.T (p.lev (a.original v)))⁻¹ = _
    rw [hv.1, one_div]
  have hFdet : F.D.det ≠ 0 := (originalPlankFrame_sizes hp hN hσ (a.original v) hT').2.1.ne_zero
  have hκ2 : 2 ≤ κout := by
    have hk := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hp.one_le_slack 2
    norm_num only [one_pow] at hk
    linarith
  have hatoms : 2 * N ^ Mf + 2 + 16 * (C : ℝ) ≤ N ^ Mo :=
    (plank_class_atom_budget hN hcount).trans (pow_le_pow_right₀ hN1 hMo₃)
  apply chart_of_native_plank hc hN1 hMf (le_max_left _ _)
    (Real.rpow_pos_of_pos hN0 _) hslack hB.le F hclock hscale hFdet cp up Qp hQp
    (A' := plankClassAssignment a v width code F q j)
    (F' := plankClassIncidences a v width code F q j)
    hcuout hbudgetout hsizeout (fun l hl => hl.1.1) (fun z hz => hz.1) (fun z hz => hz.2)
    (measurableSet_plankClassAssignment ha v width code F q j)
    (measurableSet_plankClassIncidences ha v width code F q j)
  · intro copy
    obtain ⟨hA, hF⟩ := formatted_plank_class ha v hw code F q j copy
    have hsmall : N ^ Mf + 2 + 16 * (C : ℝ) ≤ 2 * N ^ Mf + 2 + 16 * (C : ℝ) := by
      linarith [pow_nonneg hN0.le Mf]
    exact ⟨gfmt_mono (hsmall.trans hatoms) le_rfl hA, gfmt_mono hatoms le_rfl hF⟩
  · intro l hl t ht
    rw [nativePlankTrace]
    exact (hfit l hl t ht).trans hκ2

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
