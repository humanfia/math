import Submission.Obl.Clifford__polynomialCompactness.Compactness
import Submission.Lib.CliffordTransport

/-! # Compactness for odd perturbations in graph coordinates -/
open Filter Set Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Obl.Clifford__polynomialCompactness
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

variable {U : ℕ → Scalar}

theorem extract_odd (hu : ∀ i, SmoothOdd (U i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closedBall (0:Base) 2,
      ‖iteratedFDeriv ℝ j (U i) z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (k : Scalar), StrictMono φ ∧ SmoothOdd k ∧
      ∀ j, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (U (φ i)))
        (iteratedFDeriv ℝ j k) atTop (ball (0:Base) (3/2)) := by
  choose M hM using hb
  have hK := isCompact_closedBall (0:Base) 2
  obtain ⟨φ,D,hφ,hD⟩ := extractJets hK (convex_closedBall ..) (fun i => (hu i).1) hM
  obtain ⟨f,hf,hj⟩ := smoothLimit isOpen_interior (fun i => (hu (φ i)).1)
    (fun j => (hD j).mono interior_subset)
  have hsub : closedBall (0:Base) (3/2) ⊆ interior (closedBall 0 2) :=
    (closedBall_subset_ball (by norm_num : (3:ℝ)/2 < 2)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  obtain ⟨u,hsm,_,heq⟩ := smoothCutoff hK isClosed_closedBall hsub hf
  let S := ball (0:Base) (3/2)
  have h' : S ⊆ interior (closedBall (0:Base) 2) := ball_subset_closedBall.trans hsub
  have hL (j) : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (U (φ i)))
      (iteratedFDeriv ℝ j u) atTop S := by
    apply ((hD j).mono (h'.trans interior_subset)).congr_right
    intro z hz
    exact (hj j (h' hz)).trans (((heq z (ball_subset_closedBall hz)).iteratedFDeriv ℝ j).self_of_nhds)
  have hl (z : Base) (hz : z ∈ S) : Tendsto (fun i => U (φ i) z) atTop (𝓝 (u z)) :=
    (JetTendsto.of_uniform (n := 0) (f := U ∘ φ)
      (Eventually.of_forall fun i => (hu (φ i)).1.contDiffAt) hsm.contDiffAt
      (fun j _ => hL j) (p := fun _ => z) (by
        rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)]
        exact tendsto_const_nhds)).value
  have ho (z : Base) (hz : z ∈ S) : u (turn z) = -u z := by
    have hz' : turn z ∈ S := by
      simpa [S,turn,mem_ball,Prod.norm_def] using hz
    exact tendsto_nhds_unique_of_eventuallyEq (hl _ hz') (hl z hz).neg
      (Eventually.of_forall fun i => (hu (φ i)).2 z)
  let k := fun z => (u z - u (turn z)) / 2
  have hs : SmoothOdd k := by
    have ht : ContDiff ℝ ∞ turn := contDiff_fst.prodMk contDiff_snd.neg
    refine ⟨(hsm.sub (hsm.comp ht)).div_const _,fun z => ?_⟩
    simp only [k,show turn (turn z) = z by simp [turn]]
    ring
  refine ⟨φ,k,hφ,hs,fun j => (hL j).congr_right ?_⟩
  intro z hz
  have hh : u =ᶠ[𝓝 z] k := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    dsimp only [k]
    rw [ho _ hw]
    ring
  exact (hh.iteratedFDeriv ℝ j).self_of_nhds

end Submission.Obl.Clifford__prescribedLocalStep
