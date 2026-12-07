import Submission.P2M.Context_634edbf2d65f4f6abd1caaf77ba302c2
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveCoordinateRatio_eq
import Mathlib.Analysis.Meromorphic.Basic
                                                                     
                                         

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution (n : ℕ) (i j : Fin (n + 1))
    (q : ℂ → CP n) (a : ℂ)
    (V : ℂ → Fin (n + 1) → ℂ) (hV : AnalyticAt ℂ V a)
    (hlift : ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0,
      q z = projectivizeVector n (V z) hz) :
    MeromorphicAt (fun z => projectiveCoordinateRatio n i j (q z)) a
      ∧ (V a j ≠ 0 → AnalyticAt ℂ (fun z => projectiveCoordinateRatio n i j (q z)) a) := by
  have hi := (analyticAt_pi_iff.mp hV) i
  have hj := (analyticAt_pi_iff.mp hV) j
  have heq : (fun z => V z i / V z j) =ᶠ[𝓝 a]
      (fun z => projectiveCoordinateRatio n i j (q z)) := by
    filter_upwards [hlift] with z hz
    obtain ⟨hne, heq⟩ := hz
    rw [heq, projectiveCoordinateRatio_eq]
  refine ⟨?_, fun hjne => ?_⟩
  · exact (hi.meromorphicAt.div hj.meromorphicAt).congr
      (heq.filter_mono nhdsWithin_le_nhds)
  · exact (hi.div hj hjne).congr heq

