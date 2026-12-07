-- Adapted from this LOT tree, o058/x0147 at 8dc74d5, GradingEdge.lean.
-- Adapted from this LOT tree, o028/x0135, GradingEdge.lean.
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.WindowTransport

/-! The grading change on an edge which admits one common symmetric cut. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__chargeBoundInFixedGrading
open Set Filter
open scoped Manifold ContDiff Topology

private theorem index_of_common_cut {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ}
    (hc : SpectralWindows.Compatible gap rank) (P : SpectralWindows.Cover 0 1 gap)
    {w : ℝ} (hw : ∀ t ∈ Icc (0:ℝ) 1, gap t w) :
    P.index rank = rank 1 w - rank 0 w := by
  have inside (i : Fin (P.n+1)) : P.node i ∈ Icc (0:ℝ) 1 :=
    ⟨P.first.symm.le.trans (P.mono (Fin.zero_le i)), (P.mono (Fin.le_last i)).trans P.last.le⟩
  calc
    _ = ∑ i : Fin P.n, (rank (P.node i.succ) w - rank (P.node i.castSucc) w) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hc _ _ _ _ (P.mono i.castSucc_le_succ) fun t ht =>
        ⟨P.gaps i t ht, hw t ⟨(inside _).1.trans ht.1,ht.2.trans (inside _).2⟩⟩
    _ = _ := by rw [SpectralWindows.telescope (fun i => rank (P.node i) w),P.last,P.first]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- When a common positive cut works on the endpoint edge, the two full
straight-path gradings differ by exactly the change in the positive window. -/
theorem grading_difference_at_cut (r : ℝ) (u : ℝ → Configuration I M)
    (hu : ∀ s, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u s).spinor)
    (hB : Continuous (fun z : ℝ × M => g.frame.components (u z.1).potential z.2))
    (hψ : Continuous (fun z : ℝ × M => (u z.1).spinor z.2))
    {w : ℝ} (hw : ∀ s ∈ Icc (0:ℝ) 1, SpectralWindows.hessianGap g r (u s) 1 w)
    {j k : ℤ} (hj : HasGrading g r (u 0) j) (hk : HasGrading g r (u 1) k) :
    k-j = (windowRank g r (u 1) 1 w : ℤ) - windowRank g r (u 0) 1 w := by
  let F (x y : ℝ) := hessianWindow g r (u y) x
  have reg : WindowData.RegularSquare F := regular_hessian_square g r (fun z => u z.2)
    Prod.fst (fun z => hu z.2)
    (hB.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (hψ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) continuous_fst
  obtain ⟨b,t,l,h,hb,ht,hl,hh,he⟩ := reg.indices
  have hb' := WindowData.index_eq (reg.horizontal 0 (left_mem_Icc.mpr zero_le_one))
    hb ((hasGrading_iff_windowIndex g r (u 0) j).mp hj)
  have ht' := WindowData.index_eq (reg.horizontal 1 (right_mem_Icc.mpr zero_le_one))
    ht ((hasGrading_iff_windowIndex g r (u 1) k).mp hk)
  obtain ⟨L,hL⟩ := hl
  have hl₀ : l = 0 := hL.trans (SpectralWindows.index_zero_of_constant L (by
    intro s hs z
    have hW : F 0 s = F 0 0 := hessianWindow_rescale g
      (fun x i => by simp) (fun x => by simp)
    exact congrArg (fun W : WindowData => W.rank z) hW))
  obtain ⟨P,hP⟩ := hh
  have hh' := hP.trans (index_of_common_cut (reg.vertical 1 (right_mem_Icc.mpr zero_le_one)) P hw)
  change h = (windowRank g r (u 1) 1 w : ℤ) - windowRank g r (u 0) 1 w at hh'
  omega

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
