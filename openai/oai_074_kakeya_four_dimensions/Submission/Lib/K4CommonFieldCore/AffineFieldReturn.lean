/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/AffineFieldReturn.lean. -/
import Submission.Lib.K4CommonFieldCore.MixedFromField
import Submission.Lib.K4CommonFieldCore.FieldCoordinates

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- The original long-line argument removes the mixed term and returns
one affine first field and one constant second field in native coordinates.
This last algebraic step loses no original mass. -/
theorem affine_field_of_original_bilinear_fit {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (b v : α → ℝ) (v₀ : ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (G : Set (α × ℝ)) (hG : MeasurableSet G) (β : Fin 4 → ℝ) (c : ℝ)
    (menu : α → Finset (Fin 3 → ℝ)) {u w γ r C m L K B E₀ E₁ E₂ : ℝ}
    (hγ : 0 < γ) (hgap : γ ≤ |u-w|) (hr : 0 < r) (hC : 0 < C) (hm : 0 < m)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hE₀ : 0 ≤ E₀) (hE₂ : 0 ≤ E₂)
    (hu : |u| ≤ K) (hw : |w| ≤ K) (hβ : ∀ i, |β i| ≤ K) (hc : |c| ≤ K)
    (hdom : μ ≤ ENNReal.ofReal C • (ν.prod volume)) (hmass : ENNReal.ofReal m ≤ μ G)
    (htime : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (hfar₀ : ∀ p ∈ G, r ≤ |v p.1-(u+v₀)|)
    (hfar₁ : ∀ p ∈ G, r ≤ |v p.1-(w+v₀)|)
    (hcoords : ∀ p ∈ G,
      |gridX u w p.2 (b p.1+p.2*(v p.1-v₀))| ≤ B ∧
        |gridY u w p.2 (b p.1+p.2*(v p.1-v₀))| ≤ B)
    (hfield : ∀ p ∈ G,
      |f p 0-bilinearValue β (gridX u w p.2 (b p.1+p.2*(v p.1-v₀)))
        (gridY u w p.2 (b p.1+p.2*(v p.1-v₀)))| ≤ E₀ ∧ |f p 1-c| ≤ E₁)
    (hcard : ∀ l, ((menu l).card : ℝ) ≤ L)
    (hfit : ∀ p ∈ G, ∃ z ∈ menu p.1, |f p 0-z 0-z 1*p.2| ≤ E₂) :
    let Mix := 8*((24/(m/(C*L)))^2*(E₀+E₂))/(r/(2*K))^2
    ∃ z : Fin 4 → ℝ, (∀ i, |z i| ≤ K+4*K^3/γ) ∧
      ENNReal.ofReal m ≤ μ {p |
        |f p 0-(z 0+z 1*p.2+z 2*(b p.1+p.2*(v p.1-v₀)))| ≤ E₀+Mix*B^2 ∧
          |f p 1-z 3| ≤ E₁} := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have huv : u ≠ w := by
    intro hh
    rw [hh,sub_self,abs_zero] at hgap
    linarith
  let Mix := 8*((24/(m/(C*L)))^2*(E₀+E₂))/(r/(2*K))^2
  have hmix : |β 3| ≤ Mix := mixed_coefficient_bound_from_field_fit ν μ b v v₀
    (fun p => f p 0) G hG β menu huv hKp hr hC hm hL hE₀ hE₂ hu hw hdom hmass
    htime hfar₀ hfar₁ (fun p hp => (hfield p hp).1) hcard hfit
  let β' : Fin 3 → ℝ := ![β 0,β 1,β 2]
  have hβ' (i : Fin 3) : |β' i| ≤ K := by
    fin_cases i
    · exact hβ 0
    · exact hβ 1
    · exact hβ 2
  let C' := originalFieldCoefficients β' u w 0 0
  have hC' : ∀ i, |C' i| ≤ K+4*K^3/γ :=
    originalFieldCoefficients_bound β' hK hγ hgap hβ' hu hw
      (by simpa only [abs_zero] using hK0) (by simpa only [abs_zero] using hK0)
  have hchange (t z : ℝ) : C' 0+C' 1*t+C' 2*z =
      β 0+β 1*gridX u w t z+β 2*gridY u w t z := by
    have hh := originalFieldCoefficients_eval β' huv 0 0 (gridX u w t z) (gridY u w t z)
    simpa [C',grid_time huv,grid_position huv,β'] using hh
  let z : Fin 4 → ℝ := ![C' 0,C' 1,C' 2,c]
  refine ⟨z,?_,hmass.trans (measure_mono ?_)⟩
  · intro i
    fin_cases i
    · exact hC' 0
    · exact hC' 1
    · exact hC' 2
    · exact hc.trans (le_add_of_nonneg_right (by positivity))
  · intro p hp
    refine ⟨?_,(hfield p hp).2⟩
    change |f p 0-(C' 0+C' 1*p.2+C' 2*(b p.1+p.2*(v p.1-v₀)))| ≤ E₀+Mix*B^2
    rw [hchange]
    exact affine_error_of_bilinear (hfield p hp).1 hmix (hcoords p hp).1 (hcoords p hp).2

end Submission.Lib.K4CommonFieldCore
