import Submission.Lib.CliffordGaussianLower.Margin.Start
import Submission.Lib.CliffordGaussianLower.Margin.Core
import Submission.Lib.CliffordGaussianLower.Margin.Joint
/-! # Inner interval with quantitative angular slack -/

open Submission.Lib.CliffordGaussianLower.Road (Frame Cell inner innerFrames)
open Submission.Lib.CliffordGaussianLower.Road
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace Submission.Lib.CliffordGaussianLower.Taylor

theorem inner_strong : List.Forall₂ Strong innerFrames Road.inner :=
  .cons strong00 (.cons strong01 (.cons strong02 (.cons strong03 (.cons strong04 (.cons strong05 (.cons strong06 (.cons strong07 (.cons strong08 (.cons strong09 (.cons strong10 (.cons strong11 (.cons strong12 (.cons strong13 (.cons strong14 (.cons strong15 (.cons strong16 (.cons strong17 (.cons strong18 (.cons strong19 (.nil))))))))))))))))))))

end Submission.Lib.CliffordGaussianLower.Taylor
