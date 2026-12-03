import Submission.Obl.hs304_exponential_trotter_space.SecondOrder
import Submission.Obl.hs304_exponential_trotter_space.CurveSpeed

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev realCurve (v : ContinuousMonoidHom (Multiplicative ℝ) G) : ℝ → G :=
  fun t => v (Multiplicative.ofAdd t)

theorem realCurve_oneParam (v : ContinuousMonoidHom (Multiplicative ℝ) G) : OneParam (realCurve v) := by
  intro s t
  exact map_mul v (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

theorem realCurve_continuous (v : ContinuousMonoidHom (Multiplicative ℝ) G) : Continuous (realCurve v) :=
  v.continuous.comp (by fun_prop)

theorem realCurve_injective : Function.Injective (realCurve (G := G)) := by
  intro v w h
  apply ContinuousMonoidHom.ext
  intro t
  exact congrFun h (Multiplicative.toAdd t)

theorem trotter_associative_commutative (l : GroupNorm G) {R C : ℝ}
    (hl : Continuous l) (hR : 0 < R) (hC : 1 ≤ C)
    (hesc : EscapeEstimate l R C) (hcomm : CommEstimate l R C)
    (A : ContinuousMonoidHom (Multiplicative ℝ) G → ContinuousMonoidHom (Multiplicative ℝ) G →
      ContinuousMonoidHom (Multiplicative ℝ) G)
    (hA : ∀ (v w : ContinuousMonoidHom (Multiplicative ℝ) G) (t : ℝ),
      Tendsto (fun n : ℕ =>
        (v (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ))) *
          w (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ)))) ^ (n + 1)) atTop
        (𝓝 ((A v w) (Multiplicative.ofAdd t)))) :
    (∀ u v w, A (A u v) w = A u (A v w)) ∧ (∀ v w, A v w = A w v) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hsep := eqOfTangentStatement l hR hC0 hcomm
  have htan := trotterTangentStatement l hR hC0 hcomm
  have hspeed : ∀ v : ContinuousMonoidHom (Multiplicative ℝ) G,
      ∃ L : ℝ, SpeedLE l (realCurve v) L := by
    intro v
    obtain ⟨L, hL, hs⟩ := exists_speedLE l hl hR hC hesc (realCurve v)
      (realCurve_continuous v) (realCurve_oneParam v)
    exact ⟨L, hs⟩
  have hprod : ∀ v w : ContinuousMonoidHom (Multiplicative ℝ) G,
      SecondOrder l (realCurve (A v w)) (fun t => realCurve v t * realCurve w t) := by
    intro v w
    obtain ⟨Lv, hv⟩ := hspeed v
    obtain ⟨Lw, hw⟩ := hspeed w
    exact secondOrder_of_trotter_limit l hl htan (realCurve v) (realCurve w) (realCurve (A v w))
      (realCurve_oneParam v) (realCurve_oneParam w)
      (hv.mono (le_max_left Lv Lw)) (hw.mono (le_max_right Lv Lw)) (hA v w)
  exact ⟨associative_of_tangent l hR hC0 hcomm hsep realCurve realCurve_injective A
    realCurve_oneParam hspeed hprod,
    commutative_of_tangent l hR hC0 hcomm hsep realCurve realCurve_injective A
      realCurve_oneParam hspeed hprod⟩

end Submission.Obl.hs304_exponential_trotter_space
