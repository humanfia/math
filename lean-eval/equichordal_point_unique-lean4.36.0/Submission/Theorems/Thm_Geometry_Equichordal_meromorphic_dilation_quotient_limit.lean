import Submission.P2M.Sol_5f58e5d175264e3aa71542d5fc1894e2
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_dilation_quotient_limit (f : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (n : ℤ)
    (hf : MeromorphicAt f 0)
    (ho : meromorphicOrderAt f 0 = (n : WithTop ℤ)) :
    Tendsto (fun z => f (c * z) / f z) (𝓝[≠] (0 : ℂ)) (𝓝 (c ^ n)) := by
  first
    | (revert f c hc n hf ho; exact @_root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution)
    | (revert f c hc n hf ho; exact no_implicit_lambda% _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution)
    | (revert f c hc n hf ho; exact _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution)
    | (apply _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution <;> assumption)
    | exact _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution
    | (intros; apply _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution <;> assumption)
