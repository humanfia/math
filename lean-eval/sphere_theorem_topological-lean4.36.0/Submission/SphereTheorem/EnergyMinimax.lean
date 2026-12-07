import Submission.SphereTheorem.Minimax

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

namespace GlobalEnergyReplacement

open AlternatingBasedBrokenLoop
open GlobalReplacement

noncomputable def vertexDataSquaredLength {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) : ℝ :=
  ∑ index : Fin pairCount,
    ((dist (vertices.1 index.castSucc) (vertices.2 index)) ^ 2 +
      (dist (vertices.2 index) (vertices.1 index.succ)) ^ 2)

noncomputable def vertexDataEnergy {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) : ℝ :=
  (pairCount : ℝ) * vertexDataSquaredLength vertices

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_vertexDataEnergy (pairCount : ℕ) :
    Continuous (vertexDataEnergy (M := M) :
      VertexData (M := M) pairCount → ℝ) := by
  unfold vertexDataEnergy vertexDataSquaredLength
  fun_prop

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexDataEnergy_le_of_fine {pairCount : ℕ}
    {edgeBound : ℝ} (hedgeBound : 0 ≤ edgeBound)
    {vertices : VertexData (M := M) pairCount}
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataEnergy vertices ≤
      2 * (pairCount : ℝ) ^ 2 * edgeBound ^ 2 := by
  unfold vertexDataEnergy vertexDataSquaredLength
  have hedge : ∀ index : Fin pairCount,
      dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
          dist (vertices.2 index) (vertices.1 index.succ) ^ 2 ≤
        2 * edgeBound ^ 2 := by
    intro index
    have hleft :=
      (sq_le_sq₀ dist_nonneg hedgeBound).2 (hfine index).1
    have hright :=
      (sq_le_sq₀ dist_nonneg hedgeBound).2 (hfine index).2
    nlinarith
  calc
    (pairCount : ℝ) *
        ∑ index : Fin pairCount,
          (dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
            dist (vertices.2 index) (vertices.1 index.succ) ^ 2) ≤
        (pairCount : ℝ) * ∑ _index : Fin pairCount,
          (2 * edgeBound ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum fun index _ => hedge index
      · positivity
    _ = 2 * (pairCount : ℝ) ^ 2 * edgeBound ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem half_sq_le_sq_add_sq_of_le_add
    {distance left right : ℝ}
    (hdistance : 0 ≤ distance) (_hleft : 0 ≤ left) (_hright : 0 ≤ right)
    (htriangle : distance ≤ left + right) :
    distance ^ 2 / 2 ≤ left ^ 2 + right ^ 2 := by
  have hsquare : distance ^ 2 ≤ (left + right) ^ 2 := by
    nlinarith [mul_self_le_mul_self hdistance htriangle]
  nlinarith [sq_nonneg (left - right)]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem eq_add_and_eq_of_half_sq_eq
    {distance left right : ℝ}
    (hdistance : 0 ≤ distance) (hleft : 0 ≤ left) (hright : 0 ≤ right)
    (htriangle : distance ≤ left + right)
    (hequality : distance ^ 2 / 2 = left ^ 2 + right ^ 2) :
    distance = left + right ∧ left = right := by
  have hsquare : distance ^ 2 ≤ (left + right) ^ 2 := by
    nlinarith [mul_self_le_mul_self hdistance htriangle]
  have hsides : left = right := by
    nlinarith [sq_nonneg (left - right)]
  constructor
  · nlinarith [mul_self_le_mul_self hdistance htriangle]
  · exact hsides

noncomputable def IsOddEnergyCritical {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) : Prop :=
  ∀ index : Fin pairCount,
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) ^ 2 / 2 =
      dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
        dist (vertices.2 index) (vertices.1 index.succ) ^ 2

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_pairEnergy_eq_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) ^ 2 +
        dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ) ^ 2 =
      dist (vertices.1 index.castSucc) (vertices.1 index.succ) ^ 2 / 2 := by
  obtain ⟨hleft, hright⟩ :=
    replaceOddVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  rw [hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem geodesicVertexData_energy_eq
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius edgeBound : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound)
    (hfine :
      GlobalReplacement.IsFineVertexData edgeBound
        (FillingSampling.geodesicVertexData
          pairCount p velocity period)) :
    vertexDataEnergy
        (FillingSampling.geodesicVertexData
          pairCount p velocity period) =
      (period * ‖velocity‖) ^ 2 / 2 := by
  let vertices :=
    FillingSampling.geodesicVertexData pairCount p velocity period
  have hedgeRadius : edgeBound ≤ radius := by
    have hedgeNonnegative : 0 ≤ edgeBound := by
      have hleft :
          0 ≤ period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
        positivity
      exact hleft.trans hsegment
    linarith
  have hfixed :
      GlobalReplacement.replaceOddVertices
          (I := I) radius hradius hglobal vertices =
        vertices :=
    FillingSampling.replaceOddVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod
        hradius hglobal (hsegment.trans hedgeRadius)
  have hpair : ∀ index : Fin (pairCount + 1),
      dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
          dist (vertices.2 index) (vertices.1 index.succ) ^ 2 =
        (period * ‖velocity‖ / ((pairCount : ℝ) + 1)) ^ 2 / 2 := by
    intro index
    have henergy :=
      replaceOddVertices_pairEnergy_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hfine index
    rw [hfixed] at henergy
    rw [FillingSampling.geodesicVertexData_even_skip_distance
      (I := I) pairCount p velocity period radius hperiod
        hradius hglobal (hsegment.trans hedgeRadius) index] at henergy
    exact henergy
  unfold vertexDataEnergy vertexDataSquaredLength
  push_cast
  change ((pairCount : ℝ) + 1) *
      (∑ index : Fin (pairCount + 1),
        (dist
            ((FillingSampling.geodesicVertexData
              pairCount p velocity period).1 index.castSucc)
            ((FillingSampling.geodesicVertexData
              pairCount p velocity period).2 index) ^ 2 +
          dist
            ((FillingSampling.geodesicVertexData
              pairCount p velocity period).2 index)
            ((FillingSampling.geodesicVertexData
              pairCount p velocity period).1 index.succ) ^ 2)) =
    (period * ‖velocity‖) ^ 2 / 2
  rw [Finset.sum_congr rfl fun index _ => hpair index,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
  field_simp

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_energy_le_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataEnergy
        (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataEnergy vertices := by
  unfold vertexDataEnergy
  unfold vertexDataSquaredLength
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro index _
    change
      dist (vertices.1 index.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index) ^ 2 +
          dist ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index)
            (vertices.1 index.succ) ^ 2 ≤
        dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
          dist (vertices.2 index) (vertices.1 index.succ) ^ 2
    rw [replaceOddVertices_pairEnergy_eq_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
    exact half_sq_le_sq_add_sq_of_le_add
      dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
  · positivity

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_energy_lt_of_fine_not_critical
    {pairCount : ℕ} (hpairCount : 0 < pairCount)
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsOddEnergyCritical vertices) :
    vertexDataEnergy
        (replaceOddVertices (I := I) radius hradius hglobal vertices) <
      vertexDataEnergy vertices := by
  classical
  unfold IsOddEnergyCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  unfold vertexDataEnergy
  unfold vertexDataSquaredLength
  apply mul_lt_mul_of_pos_left
  · apply Finset.sum_lt_sum
    · intro index _
      change
        dist (vertices.1 index.castSucc)
              ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).2 index) ^ 2 +
            dist ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).2 index)
              (vertices.1 index.succ) ^ 2 ≤
          dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
            dist (vertices.2 index) (vertices.1 index.succ) ^ 2
      rw [replaceOddVertices_pairEnergy_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
      exact half_sq_le_sq_add_sq_of_le_add
        dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
    · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
      change
        dist (vertices.1 strictIndex.castSucc)
              ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).2 strictIndex) ^ 2 +
            dist ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).2 strictIndex)
              (vertices.1 strictIndex.succ) ^ 2 <
          dist (vertices.1 strictIndex.castSucc)
              (vertices.2 strictIndex) ^ 2 +
            dist (vertices.2 strictIndex)
              (vertices.1 strictIndex.succ) ^ 2
      rw [replaceOddVertices_pairEnergy_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine
          strictIndex]
      exact lt_of_le_of_ne
        (half_sq_le_sq_add_sq_of_le_add
          dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _))
        hne
  · exact_mod_cast hpairCount

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexDataSquaredLength_eq_boundary_add_interior
    {pairCount : ℕ}
    (vertices : VertexData (M := M) (pairCount + 1)) :
    vertexDataSquaredLength vertices =
      dist (vertices.1 0) (vertices.2 0) ^ 2 +
        (∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
                (vertices.1 index.castSucc.succ) ^ 2 +
            dist (vertices.1 index.castSucc.succ)
                (vertices.2 index.succ) ^ 2)) +
        dist (vertices.2 (Fin.last pairCount))
            (vertices.1 (Fin.last (pairCount + 1))) ^ 2 := by
  unfold vertexDataSquaredLength
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [Finset.sum_add_distrib]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last,
    Nat.succ_eq_add_one]
  ring

noncomputable def IsEvenEnergyCritical {pairCount : ℕ}
    (vertices : VertexData (M := M) (pairCount + 1)) : Prop :=
  ∀ index : Fin pairCount,
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) ^ 2 / 2 =
      dist (vertices.2 index.castSucc)
          (vertices.1 index.castSucc.succ) ^ 2 +
        dist (vertices.1 index.castSucc.succ)
          (vertices.2 index.succ) ^ 2

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem IsOddEnergyCritical.vertexDataEnergy_le_of_even_eq
    {pairCount : ℕ}
    {vertices candidate : VertexData (M := M) pairCount}
    (hcritical : IsOddEnergyCritical vertices)
    (heven : candidate.1 = vertices.1) :
    vertexDataEnergy vertices ≤ vertexDataEnergy candidate := by
  unfold vertexDataEnergy vertexDataSquaredLength
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro index _
    rw [← hcritical index, heven]
    exact half_sq_le_sq_add_sq_of_le_add
      dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
  · positivity

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem IsEvenEnergyCritical.vertexDataEnergy_le_of_odd_endpoints_eq
    {pairCount : ℕ}
    {vertices candidate : VertexData (M := M) (pairCount + 1)}
    (hcritical : IsEvenEnergyCritical vertices)
    (hodd : candidate.2 = vertices.2)
    (hfirst : candidate.1 0 = vertices.1 0)
    (hlast : candidate.1 (Fin.last (pairCount + 1)) =
      vertices.1 (Fin.last (pairCount + 1))) :
    vertexDataEnergy vertices ≤ vertexDataEnergy candidate := by
  unfold vertexDataEnergy
  apply mul_le_mul_of_nonneg_left
  · rw [vertexDataSquaredLength_eq_boundary_add_interior vertices,
      vertexDataSquaredLength_eq_boundary_add_interior candidate,
      hodd, hfirst, hlast]
    apply add_le_add_left
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro index _
    rw [← hcritical index]
    exact half_sq_le_sq_add_sq_of_le_add
      dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
  · positivity

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_pairEnergy_eq_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc)
          ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ) ^ 2 +
        dist ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ)
          (vertices.2 index.succ) ^ 2 =
      dist (vertices.2 index.castSucc) (vertices.2 index.succ) ^ 2 / 2 := by
  obtain ⟨hleft, hright⟩ :=
    replaceEvenVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  rw [hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_squaredLength_le_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataSquaredLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataSquaredLength vertices := by
  rw [vertexDataSquaredLength_eq_boundary_add_interior
      (replaceEvenVertices (I := I) radius hradius hglobal vertices),
    vertexDataSquaredLength_eq_boundary_add_interior vertices]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [GlobalReplacement.replaceEvenVertices,
      GlobalReplacement.replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [GlobalReplacement.replaceEvenVertices,
      GlobalReplacement.replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  apply add_le_add
  · apply add_le_add_right
    apply Finset.sum_le_sum
    intro index _
    rw [replaceEvenVertices_pairEnergy_eq_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
    exact half_sq_le_sq_add_sq_of_le_add
      dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
  · rfl

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_squaredLength_lt_of_fine_not_critical
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsEvenEnergyCritical vertices) :
    vertexDataSquaredLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) <
      vertexDataSquaredLength vertices := by
  classical
  unfold IsEvenEnergyCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  rw [vertexDataSquaredLength_eq_boundary_add_interior
      (replaceEvenVertices (I := I) radius hradius hglobal vertices),
    vertexDataSquaredLength_eq_boundary_add_interior vertices]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [GlobalReplacement.replaceEvenVertices,
      GlobalReplacement.replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [GlobalReplacement.replaceEvenVertices,
      GlobalReplacement.replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_right
    apply Finset.sum_lt_sum
    · intro index _
      rw [replaceEvenVertices_pairEnergy_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
      exact half_sq_le_sq_add_sq_of_le_add
        dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
    · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
      rw [replaceEvenVertices_pairEnergy_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine
          strictIndex]
      exact lt_of_le_of_ne
        (half_sq_le_sq_add_sq_of_le_add
          dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _))
        hne
  · rfl

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_energy_le_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataEnergy
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataEnergy vertices := by
  unfold vertexDataEnergy
  exact mul_le_mul_of_nonneg_left
    (replaceEvenVertices_squaredLength_le_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine)
    (by positivity)

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_energy_lt_of_fine_not_critical
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsEvenEnergyCritical vertices) :
    vertexDataEnergy
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) <
      vertexDataEnergy vertices := by
  unfold vertexDataEnergy
  apply mul_lt_mul_of_pos_left
  · exact replaceEvenVertices_squaredLength_lt_of_fine_not_critical
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine hcritical
  · positivity

noncomputable def IsEnergyCycleCritical {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1)) : Prop :=
  IsOddEnergyCritical vertices ∧
    IsEvenEnergyCritical
      (replaceOddVertices (I := I) radius hradius hglobal vertices)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_energy_le_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataEnergy
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) ≤
      vertexDataEnergy vertices := by
  have hoddFine :=
    replaceOddVertices_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine
  exact (replaceEvenVertices_energy_le_of_fine
    (I := I) radius edgeBound hradius hglobal htwo
      (replaceOddVertices (I := I) radius hradius hglobal vertices)
      hoddFine).trans
    (replaceOddVertices_energy_le_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_energy_lt_of_fine_not_critical
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsEnergyCycleCritical
      (I := I) radius hradius hglobal vertices) :
    vertexDataEnergy
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) <
      vertexDataEnergy vertices := by
  rw [IsEnergyCycleCritical, not_and_or] at hcritical
  rcases hcritical with hodd | heven
  · exact (replaceEvenVertices_energy_le_of_fine
      (I := I) radius edgeBound hradius hglobal htwo
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices
            hfine)).trans_lt
      (replaceOddVertices_energy_lt_of_fine_not_critical
        (I := I) (by omega) radius edgeBound hradius hglobal htwo
          vertices hfine hodd)
  · exact (replaceEvenVertices_energy_lt_of_fine_not_critical
      (I := I) radius edgeBound hradius hglobal htwo
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices hfine)
        heven).trans_le
      (replaceOddVertices_energy_le_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem pairLength_sq_le_two_mul_pairEnergy
    {first middle last : M} :
    (dist first middle + dist middle last) ^ 2 ≤
      2 * (dist first middle ^ 2 + dist middle last ^ 2) := by
  nlinarith [sq_nonneg (dist first middle - dist middle last)]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexDataLength_sq_le_two_mul_energy {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) :
    vertexDataLength vertices ^ 2 ≤ 2 * vertexDataEnergy vertices := by
  let pairLength : Fin pairCount → ℝ := fun index =>
    dist (vertices.1 index.castSucc) (vertices.2 index) +
      dist (vertices.2 index) (vertices.1 index.succ)
  let pairEnergy : Fin pairCount → ℝ := fun index =>
    dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
      dist (vertices.2 index) (vertices.1 index.succ) ^ 2
  have hcauchy :
      (∑ index, pairLength index) ^ 2 ≤
        (∑ index, pairLength index ^ 2) * (pairCount : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin pairCount))
      pairLength (fun _ => (1 : ℝ))
    simpa only [mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_pow, Nat.cast_ofNat,
      Nat.cast_id] using h
  have hpairs :
      (∑ index, pairLength index ^ 2) ≤
        ∑ index, 2 * pairEnergy index := by
    apply Finset.sum_le_sum
    intro index _
    exact pairLength_sq_le_two_mul_pairEnergy
  unfold vertexDataLength vertexDataEnergy vertexDataSquaredLength
  change (∑ index, pairLength index) ^ 2 ≤
    2 * ((pairCount : ℝ) * ∑ index, pairEnergy index)
  calc
    (∑ index, pairLength index) ^ 2 ≤
        (∑ index, pairLength index ^ 2) * (pairCount : ℝ) := hcauchy
    _ ≤ (∑ index, 2 * pairEnergy index) * (pairCount : ℝ) := by
      exact mul_le_mul_of_nonneg_right hpairs (by positivity)
    _ = 2 * ((pairCount : ℝ) * ∑ index, pairEnergy index) := by
      rw [← Finset.mul_sum]
      ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem half_length_sq_le_energy {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) :
    vertexDataLength vertices ^ 2 / 2 ≤ vertexDataEnergy vertices := by
  linarith [vertexDataLength_sq_le_two_mul_energy vertices]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem IsOddEnergyCritical.distance_add_and_equal
    {pairCount : ℕ} {vertices : VertexData (M := M) pairCount}
    (hcritical : IsOddEnergyCritical vertices) (index : Fin pairCount) :
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) =
          dist (vertices.1 index.castSucc) (vertices.2 index) +
            dist (vertices.2 index) (vertices.1 index.succ) ∧
      dist (vertices.1 index.castSucc) (vertices.2 index) =
        dist (vertices.2 index) (vertices.1 index.succ) := by
  exact eq_add_and_eq_of_half_sq_eq
    dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
      (hcritical index)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem IsEvenEnergyCritical.distance_add_and_equal
    {pairCount : ℕ}
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hcritical : IsEvenEnergyCritical vertices) (index : Fin pairCount) :
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) =
          dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ) ∧
      dist (vertices.2 index.castSucc)
          (vertices.1 index.castSucc.succ) =
        dist (vertices.1 index.castSucc.succ)
          (vertices.2 index.succ) := by
  exact eq_add_and_eq_of_half_sq_eq
    dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
      (hcritical index)

omit [CompleteSpace E] [Nonempty M] in
theorem midpointOrFirst_eq_of_distance_add_and_equal
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (first middle last : M)
    (hfirstBound : dist first middle ≤ edgeBound)
    (hlastBound : dist middle last ≤ edgeBound)
    (hdistance :
      dist first last = dist first middle + dist middle last)
    (hequal : dist first middle = dist middle last) :
    ShortEndpointPair.midpointOrFirst
      (I := I) radius hradius hglobal (first, last) = middle := by
  have hshort : dist last first ≤ radius := by
    rw [dist_comm]
    calc
      dist first last =
          dist first middle + dist middle last := hdistance
      _ ≤ edgeBound + edgeBound :=
        add_le_add hfirstBound hlastBound
      _ = 2 * edgeBound := by ring
      _ ≤ radius := htwo
  rw [ShortEndpointPair.midpointOrFirst_eq
      (I := I) radius hradius hglobal (first, last) hshort]
  by_cases hfirst : first = middle
  · have hlast : middle = last := by
      apply dist_eq_zero.mp
      rw [← hequal, ← hfirst]
      exact dist_self first
    have hlastFirst : last = first := (hfirst.trans hlast).symm
    let endpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, last), hshort⟩
    have hselfShort : (first, first) ∈
        ShortEndpointPair.set (M := M) radius := by
      change dist first first ≤ radius
      simpa using hradius.le
    let selfEndpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, first), hselfShort⟩
    have hendpoints : endpoints = selfEndpoints := by
      apply Subtype.ext
      exact Prod.ext rfl hlastFirst
    obtain ⟨hmidpoint, _⟩ :=
      ShortEndpointPair.midpoint_half_distances
        (I := I) radius hradius hglobal selfEndpoints
    change ShortEndpointPair.midpoint
        (I := I) radius hradius hglobal endpoints = middle
    rw [hendpoints, ← hfirst]
    have hzero :
        dist first
            (ShortEndpointPair.midpoint
              (I := I) radius hradius hglobal selfEndpoints) = 0 := by
      simpa only [selfEndpoints, dist_self, zero_div] using hmidpoint
    exact (dist_eq_zero.mp hzero).symm
  · have hlast : middle ≠ last := by
      intro hmiddleLast
      have hzero : dist first middle = 0 := by
        rw [hequal, hmiddleLast, dist_self]
      exact hfirst (dist_eq_zero.mp hzero)
    obtain ⟨initial, hbase, hnorm, hmiddle, hend, _hsegment⟩ :=
      exists_globalGeodesicOrbit_midpoint_of_equal_distance_add
        (I := I) hfirst hlast hdistance hequal
    have hnormDistance : ‖initial.2‖ = dist first last := by
      rw [hnorm, hdistance, ← hequal]
      ring
    let state :
        ↥(boundedSpeedStates (I := I) (M := M) radius) :=
      ⟨initial, by
        change ‖initial.2‖ ≤ radius
        rw [hnormDistance, ← dist_comm last first]
        exact hshort⟩
    let endpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, last), hshort⟩
    have hmap :
        ShortEndpointPair.map
            (I := I) radius hradius hglobal state =
          endpoints := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase
      · change
          (globalGeodesicOrbit
            (I := I) (M := M) initial 1).1 = last
        exact hend
    rw [ShortEndpointPair.midpoint_eq_expMap_half_of_map_eq
      (I := I) radius hradius hglobal state endpoints hmap]
    change expMap (I := I) (M := M) initial.1
        ((1 / 2 : ℝ) • initial.2) = middle
    rw [expMap_smul]
    exact hmiddle

omit [CompleteSpace E] [Nonempty M] in
theorem IsOddEnergyCritical.replaceOddVertices_odd_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) pairCount}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : IsOddEnergyCritical vertices)
    (index : Fin pairCount) :
    (replaceOddVertices
        (I := I) radius hradius hglobal vertices).2 index =
      vertices.2 index := by
  let first := vertices.1 index.castSucc
  let middle := vertices.2 index
  let last := vertices.1 index.succ
  obtain ⟨hdistance, hequal⟩ :=
    hcritical.distance_add_and_equal index
  change dist first last = dist first middle + dist middle last at hdistance
  change dist first middle = dist middle last at hequal
  have hshort : dist last first ≤ radius := by
    rw [dist_comm]
    calc
      dist first last =
          dist first middle + dist middle last := hdistance
      _ ≤ edgeBound + edgeBound :=
        add_le_add (hfine index).1 (hfine index).2
      _ = 2 * edgeBound := by ring
      _ ≤ radius := htwo
  change ShortEndpointPair.midpointOrFirst
      (I := I) radius hradius hglobal (first, last) = middle
  rw [ShortEndpointPair.midpointOrFirst_eq
      (I := I) radius hradius hglobal (first, last) hshort]
  by_cases hfirst : first = middle
  · have hlast : middle = last := by
      apply dist_eq_zero.mp
      rw [← hequal, ← hfirst]
      exact dist_self first
    have hlastFirst : last = first := (hfirst.trans hlast).symm
    let endpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, last), hshort⟩
    have hselfShort : (first, first) ∈
        ShortEndpointPair.set (M := M) radius := by
      change dist first first ≤ radius
      simpa using hradius.le
    let selfEndpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, first), hselfShort⟩
    have hendpoints : endpoints = selfEndpoints := by
      apply Subtype.ext
      exact Prod.ext rfl hlastFirst
    obtain ⟨hmidpoint, _⟩ :=
      ShortEndpointPair.midpoint_half_distances
        (I := I) radius hradius hglobal selfEndpoints
    change ShortEndpointPair.midpoint
        (I := I) radius hradius hglobal endpoints = middle
    rw [hendpoints, ← hfirst]
    have hzero :
        dist first
            (ShortEndpointPair.midpoint
              (I := I) radius hradius hglobal selfEndpoints) = 0 := by
      simpa only [selfEndpoints, dist_self, zero_div] using hmidpoint
    exact (dist_eq_zero.mp hzero).symm
  · have hlast : middle ≠ last := by
      intro hmiddleLast
      have hzero : dist first middle = 0 := by
        rw [hequal, hmiddleLast, dist_self]
      exact hfirst (dist_eq_zero.mp hzero)
    obtain ⟨initial, hbase, hnorm, hmiddle, hend, _hsegment⟩ :=
      exists_globalGeodesicOrbit_midpoint_of_equal_distance_add
        (I := I) hfirst hlast hdistance hequal
    have hnormDistance : ‖initial.2‖ = dist first last := by
      rw [hnorm, hdistance, ← hequal]
      ring
    let state :
        ↥(boundedSpeedStates (I := I) (M := M) radius) :=
      ⟨initial, by
        change ‖initial.2‖ ≤ radius
        rw [hnormDistance, ← dist_comm last first]
        exact hshort⟩
    let endpoints :
        ↥(ShortEndpointPair.set (M := M) radius) :=
      ⟨(first, last), hshort⟩
    have hmap :
        ShortEndpointPair.map
            (I := I) radius hradius hglobal state =
          endpoints := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase
      · change
          (globalGeodesicOrbit
            (I := I) (M := M) initial 1).1 = last
        exact hend
    rw [ShortEndpointPair.midpoint_eq_expMap_half_of_map_eq
      (I := I) radius hradius hglobal state endpoints hmap]
    change expMap (I := I) (M := M) initial.1
        ((1 / 2 : ℝ) • initial.2) = middle
    rw [expMap_smul]
    exact hmiddle

omit [CompleteSpace E] [Nonempty M] in
theorem IsOddEnergyCritical.replaceOddVertices_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) pairCount}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : IsOddEnergyCritical vertices) :
    replaceOddVertices (I := I) radius hradius hglobal vertices =
      vertices := by
  apply Prod.ext
  · rfl
  · funext index
    exact hcritical.replaceOddVertices_odd_eq
      (I := I) radius edgeBound hradius hglobal htwo hfine index

omit [CompleteSpace E] [Nonempty M] in
theorem IsEvenEnergyCritical.replaceEvenVertices_interior_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : IsEvenEnergyCritical vertices)
    (index : Fin pairCount) :
    (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          index.castSucc.succ =
      vertices.1 index.castSucc.succ := by
  let first := vertices.2 index.castSucc
  let middle := vertices.1 index.castSucc.succ
  let last := vertices.2 index.succ
  obtain ⟨hdistance, hequal⟩ :=
    hcritical.distance_add_and_equal index
  have hfirstBound : dist first middle ≤ edgeBound := by
    simpa only [first, middle] using (hfine index.castSucc).2
  have hlastBound : dist middle last ≤ edgeBound := by
    have hindex : index.succ.castSucc = index.castSucc.succ :=
      Fin.ext rfl
    simpa only [middle, last, hindex] using (hfine index.succ).1
  have hmidpoint :=
    midpointOrFirst_eq_of_distance_add_and_equal
    (I := I) radius edgeBound hradius hglobal htwo
      first middle last hfirstBound hlastBound hdistance hequal
  simpa only [GlobalReplacement.replaceEvenVertices,
    GlobalReplacement.replacementEvenVertices,
    Fin.cases_succ, Fin.lastCases_castSucc] using hmidpoint

omit [CompleteSpace E] [Nonempty M] in
theorem IsEvenEnergyCritical.replaceEvenVertices_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : IsEvenEnergyCritical vertices) :
    GlobalReplacement.replaceEvenVertices
        (I := I) radius hradius hglobal vertices =
      vertices := by
  apply Prod.ext
  · funext index
    refine Fin.cases ?_ (Fin.lastCases ?_ fun interior => ?_) index
    · simp only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices,
        Fin.cases_zero]
    · simp only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_last]
      exact congrArg vertices.1
        (show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
    · simpa only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_castSucc] using
        hcritical.replaceEvenVertices_interior_eq
          (I := I) radius edgeBound hradius hglobal htwo hfine interior
  · rfl

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replacementCycleVertices_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices) :
    GlobalReplacement.replacementCycleVertices
        (I := I) radius hradius hglobal vertices =
      vertices := by
  have hodd :=
    hcritical.1.replaceOddVertices_eq
      (I := I) radius edgeBound hradius hglobal htwo hfine
  have heven : IsEvenEnergyCritical vertices := by
    simpa only [hodd] using hcritical.2
  unfold GlobalReplacement.replacementCycleVertices
  rw [hodd]
  exact heven.replaceEvenVertices_eq
    (I := I) radius edgeBound hradius hglobal htwo hfine

omit [CompleteSpace E] [Nonempty M] in
theorem isEnergyCycleCritical_iff_replacement_energy_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    IsEnergyCycleCritical (I := I) radius hradius hglobal vertices ↔
      vertexDataEnergy
          (GlobalReplacement.replacementCycleVertices
            (I := I) radius hradius hglobal vertices) =
        vertexDataEnergy vertices := by
  constructor
  · intro hcritical
    rw [hcritical.replacementCycleVertices_eq
      (I := I) radius edgeBound hradius hglobal htwo hfine]
  · intro henergy
    by_contra hcritical
    have hstrict :=
      replacementCycleVertices_energy_lt_of_fine_not_critical
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hfine hcritical
    rw [henergy] at hstrict
    exact lt_irrefl _ hstrict

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_idempotent {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount) :
    replaceOddVertices (I := I) radius hradius hglobal
        (replaceOddVertices (I := I) radius hradius hglobal vertices) =
      replaceOddVertices (I := I) radius hradius hglobal vertices := by
  rfl

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_isOddCritical_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices) :
    IsOddCritical
      (replaceOddVertices (I := I) radius hradius hglobal vertices) := by
  intro index
  obtain ⟨hleft, hright⟩ :=
    replaceOddVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  change
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) =
      dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) +
        dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ)
  rw [hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_isCycleCritical
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices) :
    IsCycleCritical (I := I) radius hradius hglobal
      (replaceOddVertices (I := I) radius hradius hglobal vertices) := by
  constructor
  · exact replaceOddVertices_isOddCritical_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine
  · rw [replaceOddVertices_idempotent
      (I := I) radius hradius hglobal vertices]
    intro index
    exact (hcritical.2.distance_add_and_equal index).1

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_even_edge_equal
    {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (index : Fin pairCount) :
    dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index.castSucc)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1
            index.castSucc.succ) =
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1
            index.castSucc.succ)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index.succ) :=
  (hcritical.2.distance_add_and_equal index).2

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaceOdd_energy_eq
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices) :
    vertexDataEnergy
        (replaceOddVertices (I := I) radius hradius hglobal vertices) =
      vertexDataEnergy vertices := by
  unfold vertexDataEnergy vertexDataSquaredLength
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  change
    dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) ^ 2 +
        dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ) ^ 2 =
      dist (vertices.1 index.castSucc) (vertices.2 index) ^ 2 +
        dist (vertices.2 index) (vertices.1 index.succ) ^ 2
  rw [replaceOddVertices_pairEnergy_eq_of_fine
    (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
  exact hcritical.1 index

omit [CompleteSpace E] [Nonempty M] in
theorem replaced_odd_edges_equal_of_fine
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.castSucc)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index) =
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.succ) := by
  obtain ⟨hleft, hright⟩ :=
    replaceOddVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  change
    dist (vertices.1 index.castSucc)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index) =
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index)
        (vertices.1 index.succ)
  rw [hleft, hright]

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_left_edge_eq_first
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (index : Fin (pairCount + 1)) :
    dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.castSucc)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index) =
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 0)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 0) := by
  induction index using Fin.induction with
  | zero => rfl
  | succ index induction =>
      calc
        dist
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).1 index.succ.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index.succ) =
            dist
              ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).2 index.castSucc)
              ((replaceOddVertices
                (I := I) radius hradius hglobal vertices).1
                  index.castSucc.succ) :=
          (hcritical.replaced_even_edge_equal
            radius hradius hglobal index).symm
        _ = dist
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2
                index.castSucc) :=
          (replaced_odd_edges_equal_of_fine
            (I := I) radius edgeBound hradius hglobal htwo vertices hfine
              index.castSucc).symm
        _ = dist
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).1 0)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 0) := induction

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_right_edge_eq_first
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (index : Fin (pairCount + 1)) :
    dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.succ) =
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 0)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 0) := by
  rw [← hcritical.replaced_left_edge_eq_first
    radius edgeBound hradius hglobal htwo hfine index]
  exact (replaced_odd_edges_equal_of_fine
    (I := I) radius edgeBound hradius hglobal htwo vertices hfine index).symm

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_first_edge_pos
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (henergy : 0 < vertexDataEnergy vertices) :
    0 <
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 0)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 0) := by
  apply lt_of_le_of_ne dist_nonneg
  intro hzero
  have hleft : ∀ index : Fin (pairCount + 1),
      dist
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) = 0 := by
    intro index
    rw [hcritical.replaced_left_edge_eq_first
      radius edgeBound hradius hglobal htwo hfine index, hzero]
  have hright : ∀ index : Fin (pairCount + 1),
      dist
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).1 index.succ) = 0 := by
    intro index
    rw [hcritical.replaced_right_edge_eq_first
      radius edgeBound hradius hglobal htwo hfine index, hzero]
  have hreplacementZero :
      vertexDataEnergy
          (replaceOddVertices (I := I) radius hradius hglobal vertices) =
        0 := by
    unfold vertexDataEnergy vertexDataSquaredLength
    simp_rw [hleft, hright, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_add, Finset.sum_const_zero, mul_zero]
  have hsourceZero : vertexDataEnergy vertices = 0 := by
    rw [← hcritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal htwo hfine]
    exact hreplacementZero
  linarith

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_left_edge_pos
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (henergy : 0 < vertexDataEnergy vertices)
    (index : Fin (pairCount + 1)) :
    0 <
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.castSucc)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index) := by
  rw [hcritical.replaced_left_edge_eq_first
    radius edgeBound hradius hglobal htwo hfine index]
  exact hcritical.replaced_first_edge_pos
    radius edgeBound hradius hglobal htwo hfine henergy

omit [CompleteSpace E] [Nonempty M] in
theorem IsEnergyCycleCritical.replaced_right_edge_pos
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical :
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices)
    (henergy : 0 < vertexDataEnergy vertices)
    (index : Fin (pairCount + 1)) :
    0 <
      dist
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index)
        ((replaceOddVertices
          (I := I) radius hradius hglobal vertices).1 index.succ) := by
  rw [hcritical.replaced_right_edge_eq_first
    radius edgeBound hradius hglobal htwo hfine index]
  exact hcritical.replaced_first_edge_pos
    radius edgeBound hradius hglobal htwo hfine henergy

set_option maxHeartbeats 500000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_energyCritical_of_fine_sweep_width_lower
    {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (initial :
      unitInterval → VertexData (M := M) (pairCount + 1))
    (hinitial : ∀ parameter,
      initial parameter ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
    (hcontinuousInitial : Continuous initial)
    (lower : ℝ)
    (hwidthLower : ∀ index : ℕ,
      ∃ parameter : unitInterval,
        lower ≤
          vertexDataEnergy
            ((replacementCycleVertices
              (I := I) radius hradius hglobal)^[index]
                (initial parameter))) :
    ∃ vertices ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      IsEnergyCycleCritical (I := I) radius hradius hglobal vertices ∧
        lower ≤ vertexDataEnergy vertices := by
  let compactSet : Set (VertexData (M := M) (pairCount + 1)) :=
    fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      VertexData (M := M) (pairCount + 1) →
        VertexData (M := M) (pairCount + 1) :=
    replacementCycleVertices (I := I) radius hradius hglobal
  let energy : VertexData (M := M) (pairCount + 1) → ℝ :=
    vertexDataEnergy (M := M)
  have hcompact : IsCompact compactSet :=
    isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  have hcontinuousReplacement : ContinuousOn replacement compactSet :=
    continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousEnergy : ContinuousOn energy compactSet :=
    (continuous_vertexDataEnergy
      (M := M) (pairCount + 1)).continuousOn
  have hmaps : MapsTo replacement compactSet compactSet :=
    replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  let sequence :=
    ReplacementMinimaxSequence.ofIterate
      initial hinitial hcontinuousInitial
        hcontinuousReplacement hcontinuousEnergy hmaps
  have hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point := by
    intro point hpoint
    exact replacementCycleVertices_energy_le_of_fine
      (I := I) radius edgeBound hradius hglobal htwo point hpoint.2
  have hwidth : ∀ index, lower ≤ sequence.width index := by
    intro index
    obtain ⟨parameter, hparameter⟩ := hwidthLower index
    exact hparameter.trans (sequence.isMaximum index parameter)
  have hstrict : ∀ point ∈ compactSet,
      ¬IsEnergyCycleCritical (I := I) radius hradius hglobal point →
        energy (replacement point) < energy point := by
    intro point hpoint hcritical
    exact replacementCycleVertices_energy_lt_of_fine_not_critical
      (I := I) radius edgeBound hradius hglobal htwo point hpoint.2
        hcritical
  exact sequence.exists_critical_limit_of_width_lower
    hcompact hcontinuousReplacement hcontinuousEnergy hmaps
      hnonincreasing lower hwidth
      (IsEnergyCycleCritical (I := I) radius hradius hglobal) hstrict

end GlobalEnergyReplacement

end Submission.SphereTheorem
