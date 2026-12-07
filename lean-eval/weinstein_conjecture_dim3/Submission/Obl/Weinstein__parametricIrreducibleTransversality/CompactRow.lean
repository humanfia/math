import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.StabilizedChart

/-! # Finite stabilization after a compact change in an auxiliary equation -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Submission.Obl.Weinstein__irreducibleSliceProjectionChart
open Function Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace

variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace Y] in
private theorem fredholm_sub_compact {T C : X →L[ℝ] Y} (hT : T.IsFredholm)
    (hC : IsCompactOperator C) : (T-C).IsFredholm := by
  classical
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hT.eventually_nhds
  obtain ⟨s,_,hs,hcov⟩ := exists_finite_cover_balls_of_isCompact_closure
    (hC.isCompact_closure_image_closedBall 1) (half_pos hε)
  let V := Submodule.span ℝ s
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hs
  let B := V.orthogonalProjectionOnto.comp C
  let S := V.subtypeL.comp B
  have approx : ‖C-S‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
    intro x hx
    have mem : C x ∈ C '' closedBall 0 1 :=
      mem_image_of_mem _ (by simp [Metric.mem_closedBall, hx])
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov mem)
    change ‖C x - V.starProjection (C x)‖ ≤ _
    rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy : y ∈ V)).trans hxy.le
  have small : (T-(C-S)).IsFredholm := hball (by
    rw [dist_eq_norm,show T - (C-S) - T = -(C-S) by abel,norm_neg]
    exact approx.trans_lt (half_lt_self hε))
  have hS : LinearMap.HasFiniteRange (-S).toLinearMap := by
    change LinearMap.HasFiniteRange (-V.subtypeL.toLinearMap ∘ₗ B.toLinearMap)
    exact (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := B.toLinearMap)).comp_left (-V.subtypeL.toLinearMap)
  have h := small.add_hasFiniteRange hS
  rwa [show T - (C-S) + -S = T-C by abel] at h

/-- The true equation is allowed to differ from the chart equation by a
compact linear map. Its values do not affect any functional killing its range. -/
theorem chart_mod_compact {R : X → Y} {T : X →L[ℝ] Y}
    (ha : ContDiffAt ℝ ω R 0) (hz : R 0 = 0) (hd : HasFDerivAt R T 0)
    (hT : T.IsFredholm) (Q : P →L[ℝ] Y) (honto : Surjective (T.coprod Q))
    (C : X →L[ℝ] Y) (hC : IsCompactOperator C) :
    ∃ (d : ℕ) (O : Set (P × (Fin d → ℝ))) (φ : P × (Fin d → ℝ) → P × X),
      IsOpen O ∧ (∀ y ∈ O, ContDiffAt ℝ ω φ y ∧
        (∃ v : X, R (φ y).2 = Q (φ y).1 + C v) ∧
        (fderiv ℝ (fun t => (φ t).1) y).IsFredholm) ∧
      ∀ᶠ z in 𝓝 (0 : P × X), R z.2 = Q z.1 + C z.2 → ∃ y ∈ O, φ y = z := by
  let D := T-C
  have hD : D.IsFredholm := fredholm_sub_compact hT hC
  let : CompleteSpace D.range := hD.isClosed_range.completeSpace_coe
  let : FiniteDimensional ℝ (Y ⧸ D.range) := hD.finite_coker
  let K := D.rangeᗮ
  let : FiniteDimensional ℝ K := Module.Finite.equiv D.range.quotientEquivOrthogonal.toLinearEquiv
  obtain ⟨j,hj⟩ := (T.coprod Q).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr honto)
  let lift := (j.comp K.subtype).toContinuousLinearMap
  let G := (fst ℝ X P).comp lift
  let A := (snd ℝ X P).comp lift
  have lift_id (w : K) : T (G w) + Q (A w) = (w : Y) :=
    DFunLike.congr_fun hj (w : Y)
  let L := D.coprod (C.comp G)
  let f (z : X × K) := R z.1 - C z.1 + C (G z.2)
  have hL : L.IsFredholm := fredholm_finite_extension hD _
  have hf : ContDiffAt ℝ ω f 0 :=
    ((ha.comp 0 contDiffAt_fst).sub (C.contDiff.contDiffAt.comp 0 contDiffAt_fst)).add
      ((C.comp G).contDiff.contDiffAt.comp 0 contDiffAt_snd)
  have hf' : HasFDerivAt f L 0 := by
    have hdD : HasFDerivAt (fun x => R x - C x) D 0 := hd.sub C.hasFDerivAt
    have h₁ : HasFDerivAt (fun z : X × K => R z.1 - C z.1) (D.comp (fst ℝ X K)) 0 :=
      HasFDerivAt.comp 0 (show HasFDerivAt _ D (Prod.fst (0 : X × K)) from hdD) hasFDerivAt_fst
    exact h₁.add ((C.comp G).hasFDerivAt.comp (0 : X × K) hasFDerivAt_snd)
  have sur : Surjective (L.coprod (Q.comp A)) := by
    intro y
    let w := K.orthogonalProjectionOnto y
    have hm : y - (w : Y) ∈ D.range := by
      have hk : Kᗮ = D.range := by simpa only [K, Submodule.orthogonal_orthogonal_eq_closure] using hD.isClosed_range.submodule_topologicalClosure_eq
      rw [← hk]
      exact K.sub_starProjection_mem_orthogonal y
    obtain ⟨x,hx⟩ := hm
    refine ⟨((x+G w,w),w),?_⟩
    change D (x+G w) + C (G w) + Q (A w) = y
    change D x = y - (w : Y) at hx
    rw [map_add,hx]
    change y - (w:Y) + (T (G w) - C (G w)) + C (G w) + Q (A w) = y
    rw [← lift_id w]
    abel
  obtain ⟨d,O,ψ,hO,_,hp,hcov⟩ := affine_forcing_chart hf (by simp [f,hz]) hf' hL Q A sur
  let φ (y : P × (Fin d → ℝ)) := ((ψ y).1,(ψ y).2.1)
  refine ⟨d,O,φ,hO,fun y hy => ?_,?_⟩
  · obtain ⟨hr,he,hp'⟩ := hp y hy
    refine ⟨hr.fst.prodMk hr.snd.fst,⟨(ψ y).2.1 - G (ψ y).2.2,?_⟩,hp'⟩
    change R (ψ y).2.1 - C (ψ y).2.1 + C (G (ψ y).2.2) = Q (ψ y).1 at he
    change R (ψ y).2.1 = Q (ψ y).1 + C _
    rw [map_sub,← he]
    abel
  · let insert (z : P × X) : P × (X × K) := (z.1,z.2,0)
    have hi : Continuous insert := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    filter_upwards [(hi.tendsto 0).eventually hcov] with z hz'
    intro he
    obtain ⟨y,hy,eq⟩ := hz' (by simp [insert, f, he])
    exact ⟨y,hy,congrArg (fun p : P × (X × K) => (p.1,p.2.1)) eq⟩

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
