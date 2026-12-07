import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralHomotopy
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Lib.ReebFlow.Contact

/-! # Transport from the two grading paths to their common terminal edge -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Estimates.SpectralWindows
open Set Filter
open scoped Topology Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- Remove the spinor while fixing its potential and curvature. The initial
configuration is the solution, so its energy estimate also controls the graph
norm at the initial end of this edge. -/
def damped (u : Configuration I M) (s : ℝ) : Configuration I M :=
  {u with spinor := fun x ↦ (1-s) • u.spinor x}

theorem damped_zero (u : Configuration I M) : damped u 0 = u := by
  cases u
  simp [damped]

theorem damped_one (u : Configuration I M) :
    damped u 1 = ⟨u.potential,u.curvature,0⟩ := by
  simp [damped,Pi.zero_def]

theorem damped_smooth {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (s : ℝ) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (damped u s).spinor :=
  ((1-s) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The difference of the *given* degrees equals the index of a finite window
cover on the edge that varies only the spinor. Positive bands on that edge are
transported between any two fixed positive gaps. -/
theorem grading_difference_edge {r : ℝ} {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {d k : ℤ}
    (hd : HasGrading g r u d) (hk : HasGrading g r ⟨u.potential,u.curvature,0⟩ k) :
    (∃ P : Cover 0 1 (fun s w ↦ hessianGap g r (damped u s) 1 w),
      k-d = P.index (fun s w ↦ windowRank g r (damped u s) 1 w)) ∧
    ∀ x y : ℝ, x ≤ y → ∀ l w : ℝ, 0 < l → 0 < w →
      (∀ v ∈ Icc x y, inGap g r (damped u v) 1 l ∧ inGap g r (damped u v) 1 w) →
      (windowRank g r (damped u x) 1 l : ℤ) - windowRank g r (damped u x) 1 w =
      (windowRank g r (damped u y) 1 l : ℤ) - windowRank g r (damped u y) 1 w := by
  let gap (t s w : ℝ) := hessianGap g r (damped u s) t w
  let rank (t s w : ℝ) : ℤ := windowRank g r (damped u s) t w
  have hcP : Continuous (g.frame.components u.potential) := continuous_pi fun j ↦
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)).continuous
  obtain ⟨loc,transport⟩ := Submission.Weinstein.hessianSpectralWindows E H I M a c g r
    (fun z ↦ damped u z.2) Prod.fst (fun z ↦ damped_smooth hu z.2)
    (hcP.comp continuous_snd)
    (((continuous_const.sub (continuous_snd.comp continuous_fst)).smul (hu.continuous.comp continuous_snd)))
    continuous_fst
  have localGap (p : unitInterval × unitInterval) : ∃ w : ℝ, ∀ᶠ q : unitInterval × unitInterval in 𝓝 p, gap q.1 q.2 w := by
    let incl (q : unitInterval × unitInterval) : ℝ × ℝ := (q.1,q.2)
    have hc : Continuous incl := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    obtain ⟨w,hw,h⟩ := loc (incl p)
    exact ⟨w,((hc.tendsto p).eventually h).mono fun _ hv ↦ ⟨hw,hv⟩⟩
  have compat (γ : ℝ → ℝ × ℝ) (hγ : Continuous γ) :
      Compatible (fun x w ↦ gap (γ x).1 (γ x).2 w) (fun x w ↦ rank (γ x).1 (γ x).2 w) := by
    intro x y l w hxy h
    have h₀ := h x (left_mem_Icc.mpr hxy)
    have hh := transport γ x y l w hγ hxy h₀.1.1 h₀.2.1 (fun v hv ↦
      ⟨(h v hv).1.2.1,(h v hv).2.2.1⟩)
    dsimp only [rank]
    omega
  have rightCover (t : unitInterval) : Nonempty (Cover 0 1 (gap t)) := by
    apply exists_cover zero_le_one
    intro s
    obtain ⟨w,hw⟩ := localGap (t,s)
    exact ⟨w,((continuous_const.prodMk continuous_id).tendsto s).eventually hw⟩
  obtain ⟨P⟩ := rightCover (1:unitInterval)
  obtain ⟨Q⟩ := rightCover (0:unitInterval)
  have hd' : HasGrading g r (damped u 0) d := by simpa only [damped_zero] using hd
  have hk' : HasGrading g r (damped u 1) k := by simpa only [damped_one] using hk
  obtain ⟨B,hBd⟩ := (grading_iff_index g r (damped u 0) d).1 hd'
  obtain ⟨T,hTk⟩ := (grading_iff_index g r (damped u 1) k).1 hk'
  have rect := rectangle_index gap rank localGap
    (fun s _ ↦ compat (fun t ↦ (t,s)) (continuous_id.prodMk continuous_const))
    (fun t _ ↦ compat (fun s ↦ (t,s)) (continuous_const.prodMk continuous_id)) B T Q P
  have hzero : Q.index (rank 0) = 0 := by
    apply index_zero_of_constant
    intro s _ w
    have hH : hessian g r (damped u s) 0 = hessian g r (damped u 0) 0 := by
      funext v x
      delta hessian
      simp only [damped,zero_mul,zero_smul]
    exact congrArg (fun F : (M → Variation) → M → Variation ↦
      (Module.finrank ℝ (Submodule.span ℝ {v | ∃ e ∈ Ico 0 w,
        ContMDiff I 𝓘(ℝ,Variation) ∞ v ∧ ∀ x, F v x = e • v x}) : ℤ)) hH
  refine ⟨⟨P,?_⟩,?_⟩
  · change k-d = P.index (rank 1)
    simpa only [hBd,hTk,hzero,sub_zero] using rect
  · intro x y hxy l w hl hw h
    exact transport (fun v ↦ (1,v)) x y w l (continuous_const.prodMk continuous_id) hxy
      hw hl (fun v hv ↦ (h v hv).symm)

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
