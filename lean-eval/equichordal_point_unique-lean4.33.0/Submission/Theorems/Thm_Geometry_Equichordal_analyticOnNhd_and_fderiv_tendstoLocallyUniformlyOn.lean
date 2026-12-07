import Submission.P2M.Sol_342de6bafceb40f0985f0f2d150128f9
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticOnNhd_and_fderiv_tendstoLocallyUniformlyOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℕ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hfg : TendstoLocallyUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop U := by
  first
    | (revert E F f g U hU hf hfg; exact @_root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution)
    | (revert E F f g U hU hf hfg; exact no_implicit_lambda% _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution)
    | (revert E F f g U hU hf hfg; exact _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution)
    | (apply _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution <;> assumption)
    | exact _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution
    | (intros; apply _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution <;> assumption)
