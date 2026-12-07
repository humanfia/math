import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.NormNum

open Set

namespace Geometry.Equichordal

structure UpperCrosscut where
  path : C(Icc (0 : ℝ) 1, ℂ)
  injective : Function.Injective path
  left : ℝ
  right : ℝ
  left_lt_right : left < right
  endpoint_zero : path ⟨0, by norm_num⟩ = left
  endpoint_one : path ⟨1, by norm_num⟩ = right
  interior_upper : ∀ t : Set.Ioo (0 : ℝ) 1,
    0 < (path ⟨t, t.2.1.le, t.2.2.le⟩).im

end Geometry.Equichordal
