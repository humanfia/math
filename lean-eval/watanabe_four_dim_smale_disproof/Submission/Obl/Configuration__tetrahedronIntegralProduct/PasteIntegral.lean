import Submission.Obl.Configuration__tetrahedronIntegralProduct.Splice

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Set MeasureTheory Submission.Lib.TetrahedronIntegral

noncomputable section

private theorem density_congr {η θ : ThreeForm PolarChart} (x : Total)
    (he : ∀ i, interior η (edgeProjection i x) = interior θ (edgeProjection i x)) :
    density η x = density θ x := by
  have h (i : Fin 6) : pull (edgeProjection i) (interior η) x =
      pull (edgeProjection i) (interior θ) x :=
    congrArg (fun f : PairChart [⋀^Fin 3]→L[ℝ] ℝ ↦
      f.compContinuousLinearMap (fderiv ℝ (edgeProjection i) x)) (he i)
  exact congrArg (fun f : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦ Lib.DiskGraphForms.edgeWedge f
    (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))) (funext h)

private theorem time_hyperplane_null (t : ℝ) :
    volume {x : Total | x 1 = t} = 0 := by
  have hm : MeasurableSet {x : Total | x 1 = t} :=
    isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin 18)).measure_preimage hm.nullMeasurableSet]
  exact Measure.pi_hyperplane (fun _ : Fin 18 ↦ (volume : Measure ℝ)) 1 t

/-- Integral of the smooth splice in chronological order. The two closed
time slabs cover the configuration domain and meet on a null hyperplane. -/
theorem integral_splice {p q : SmoothLoop} (u : Propagator p) (v : Propagator q)
    (hi : IntegrableOn (density (splice u.form v.form)) configurations) :
    (∫ x in configurations, density (splice u.form v.form) x) = u.integral + v.integral := by
  let A := timeSlab (Icc 0 (1 / 2))
  let B := timeSlab (Icc (1 / 2) 1)
  have hab : A ∪ B = configurations := by
    ext x
    constructor
    · rintro (⟨⟨hs, h₀, hm⟩, hv⟩ | ⟨⟨hs, hm, h₁⟩, hv⟩)
      · exact ⟨⟨hs, h₀, hm.trans (by norm_num)⟩, hv⟩
      · exact ⟨⟨hs, le_trans (by norm_num) hm, h₁⟩, hv⟩
    · rintro ⟨⟨hs, h₀, h₁⟩, hv⟩
      rcases le_total (x 1) (1 / 2) with hm | hm
      · exact .inl ⟨⟨hs, h₀, hm⟩, hv⟩
      · exact .inr ⟨⟨hs, hm, h₁⟩, hv⟩
  have hd : AEDisjoint volume A B :=
    measure_mono_null (fun _ ⟨ha, hb⟩ ↦ le_antisymm ha.1.2.2 hb.1.2.1)
      (time_hyperplane_null (1 / 2))
  have sep {x : Total} (hx : Function.Injective (vertex x)) (i : Fin 6) :
      (edgeProjection i x).2.1 ≠ (edgeProjection i x).2.2 := by
    apply hx.ne
    fin_cases i <;> decide
  have left : (∫ x in A, density (splice u.form v.form) x) = u.integral := by
    calc
      _ = ∫ x in A, density (pull (changeTime firstTime) u.form) x := by
        apply setIntegral_congr_fun (measurableSet_timeSlab measurableSet_Icc)
        intro x hx
        apply density_congr
        intro i
        exact (joined_interior_first u v (sep hx.2 i) hx.1.2.2).trans
          (interior_changeTime _ firstTime_smooth (sep hx.2 i)).symm
      _ = _ := by
        rw [integral_timeSlab_changeTime u.form firstTime_smooth firstTime_monotone
          measurableSet_Icc firstTime_injOn, firstTime_image, timeSlab_unit]
        rfl
  have right : (∫ x in B, density (splice u.form v.form) x) = v.integral := by
    calc
      _ = ∫ x in B, density (pull (changeTime secondTime) v.form) x := by
        apply setIntegral_congr_fun (measurableSet_timeSlab measurableSet_Icc)
        intro x hx
        apply density_congr
        intro i
        exact (joined_interior_second u v (sep hx.2 i) hx.1.1 hx.1.2.1).trans
          (interior_changeTime _ secondTime_smooth (sep hx.2 i)).symm
      _ = _ := by
        rw [integral_timeSlab_changeTime v.form secondTime_smooth secondTime_monotone
          measurableSet_Icc secondTime_injOn, secondTime_image, timeSlab_unit]
        rfl
  rw [← hab] at hi ⊢
  rw [setIntegral_union₀ hd (measurableSet_timeSlab measurableSet_Icc).nullMeasurableSet
    (hi.mono_set subset_union_left) (hi.mono_set subset_union_right), left, right]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
