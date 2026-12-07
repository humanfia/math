import Submission.Obl.Surgery__localizedTetrahedronTori.ChamberCoordinates

/-! Exact evaluation of the labelled period on an auxiliary torus. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib TetrahedronIntegral TetrahedronLocalization TetrahedronTorus
open Submission.Obl.Configuration__existsClutchingPropagator
open Equiv NormedSpace Metric Filter Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

def tripleVolume : Triple [⋀^Fin 3]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating with
    cont := by
      change Continuous (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
      exact continuous_id.matrix_det }

theorem tripleVolume_basis : tripleVolume (Pi.basisFun ℝ (Fin 3)) = 1 := by
  change Matrix.detRowAlternating _ = _
  rw [← Pi.basisFun_det, Module.Basis.det_self]

abbrev cell := chamber chamberRegions.piece 1

theorem mem_cell {z : Total} :
    z ∈ cell ↔ parameter z ∈ window ×ˢ window ∧ ∀ i, vertex z i ∈ room i := by
  constructor
  · intro h
    exact ⟨(h.2 0).1, fun i ↦ (h.2 i).2⟩
  · rintro ⟨hq,hv⟩
    have hI : window ⊆ Icc 0 1 := fun x ⟨hl,hr⟩ ↦ ⟨hl.le, by linarith⟩
    refine ⟨⟨⟨hI hq.1,hI hq.2⟩, fun i j he ↦ ?_⟩, fun i ↦ ⟨hq,hv i⟩⟩
    by_contra h
    exact Set.disjoint_left.mp (room_disjoint h) (he ▸ hv i) (hv j)

theorem smooth_projection (e : Fin 6) : ContDiff ℝ ∞ (edgeProjection e) := by
  unfold edgeProjection parameter vertex
  fun_prop

theorem cell_open : IsOpen cell := by
  rw [show cell = (parameter ⁻¹' (window ×ˢ window)) ∩ ⋂ i, (fun z ↦ vertex z i) ⁻¹' room i
      from Set.ext fun z ↦ by simp [mem_cell]]
  have hp : Continuous parameter := by unfold parameter; fun_prop
  have hv (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by unfold vertex; fun_prop
  exact ((isOpen_Ioo.prod isOpen_Ioo).preimage hp).inter
    (isOpen_iInter_of_finite (fun i ↦ (isOpen_room i).preimage (hv i)))

private theorem room_angular_zero (e : Fin 6) {z : Total} (hz : z ∈ cell) :
    pull (pairDirection 1 ∘ edgeProjection e) DiskAngular.normalizedAngular z = 0 := by
  let g (w : Total) : ℝ := (normalize (chord (edgeProjection e w))) 0
  have he : pairDirection 1 ∘ edgeProjection e =ᶠ[𝓝 z] (fun r : ℝ ↦ r • axis) ∘ g := by
    filter_upwards [cell_open.mem_nhds hz] with w hw
    have hv := (mem_cell.mp hw).2
    have hm := pairMask_rooms (endpoints_distinct e) (z := edgeProjection e w)
      (hv (startVertex e)) (hv (endVertex e))
    simp [pairDirection, g, hm, tilt_one]
  rw [pull_eventuallyEq he]
  have hn : chord (edgeProjection e z) ≠ 0 := sub_ne_zero.mpr (hz.1.2.ne (endpoints_distinct e)).symm
  have hnorm : DifferentiableAt ℝ (fun w ↦ NormedSpace.normalize (chord (edgeProjection e w))) z :=
    ((smooth_normalize hn).differentiableAt (by simp)).comp (f := chord ∘ edgeProjection e) z
      ((smooth_chord.comp (smooth_projection e)).differentiable (by simp) z)
  have hD : DifferentiableAt ℝ g z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.comp z hnorm
  exact DiskGraphForms.pullback_through_lower_dimension hD (by fun_prop) (by simp)
    (DiskAngular.normalizedAngular _)

/-- Row order for the six triples, expressed in the original chart coordinates. -/
def coordinateOrder : Perm (Fin 18) :=
  Equiv.ofBijective ![6,2,7, 3,0,10, 1,4,5, 8,11,12, 9,14,15, 13,16,17] (by decide)

theorem coordinateOrder_sign : Perm.sign coordinateOrder = 1 := by decide

def columnWeight (c : ℝ) (j : Fin 18) : ℝ := if j = 2 then c else 1

def coordinateRows (c : ℝ) (e : Fin 6) : Total →L[ℝ] Triple :=
  ContinuousLinearMap.pi fun j ↦
    let i := coordinateOrder (finProdFinEquiv (e,j))
    columnWeight c i • EuclideanSpace.proj i

theorem coordinateRows_apply (c : ℝ) (e : Fin 6) (j : Fin 3) (z : Total) :
    coordinateRows c e z j = columnWeight c (coordinateOrder (finProdFinEquiv (e,j))) *
      z (coordinateOrder (finProdFinEquiv (e,j))) := rfl

theorem localTriple_projection (c : ℝ) (e : Fin 6) {z : Total} (hz : z ∈ cell) :
    localTriple c (edgeProjection e z) e = coordinateRows c e z := by
  have h₀ := phase_on_window (mem_cell.mp hz).1.1
  have h₁ := phase_on_window (mem_cell.mp hz).1.2
  ext j
  rw [coordinateRows_apply]
  fin_cases e <;> fin_cases j <;> simp [localTriple, edgeProjection, Matrix.cons_val, h₀, h₁,
    coordinateOrder, columnWeight, finProdFinEquiv, vertex, parameter] at *

theorem edge_on_cell (c : ℝ) (e : Fin 6) {z : Total} (hz : z ∈ cell) :
    pull (edgeProjection e) (interior (auxiliaryForm 1 (localCoordinates c) tripleVolume)) z =
      tripleVolume.compContinuousLinearMap (coordinateRows c e) := by
  have hn : (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 := hz.1.2.ne (endpoints_distinct e)
  have hp := (smooth_projection e).differentiable (by simp) z
  rw [pull_eq_of_value _ (auxiliaryForm_interior 1 (localCoordinates c) tripleVolume hn)]
  unfold auxiliaryInterior
  rw [pull_add, pull_compose _ hp ((smoothAt_pairDirection 1 hn).differentiableAt (by simp)),
    room_angular_zero e hz, zero_add, pull_compose _ hp ((localCoordinates c).smooth.differentiable (by simp) _)]
  have he : (localCoordinates c).toFun ∘ edgeProjection e =ᶠ[𝓝 z] (coordinateRows c e) := by
    filter_upwards [cell_open.mem_nhds hz] with w hw
    have h := (mem_cell.mp hw).2
    exact (localCoordinates_rooms c e (z := edgeProjection e w) (h _) (h _)).trans
      (localTriple_projection c e hw)
  unfold pull
  rw [he.fderiv_eq, (coordinateRows c e).fderiv]

private theorem coordinate_matrix (c : ℝ) :
    let P := finProdFinEquiv (m := 6) (n := 3)
    let M := (Matrix.diagonal (columnWeight c)).submatrix coordinateOrder id
    (Matrix.of fun r j : Fin 6 × Fin 3 ↦ coordinateRows c r.1
      (EuclideanSpace.basisFun (Fin 18) ℝ (P j)) r.2) = M.submatrix P P := by
  let P := finProdFinEquiv (m := 6) (n := 3)
  let M := (Matrix.diagonal (columnWeight c)).submatrix coordinateOrder id
  show (Matrix.of fun r j : Fin 6 × Fin 3 ↦ coordinateRows c r.1
      (EuclideanSpace.basisFun (Fin 18) ℝ (P j)) r.2) = M.submatrix P P
  
  ext r j
  change coordinateRows c r.1 (EuclideanSpace.basisFun (Fin 18) ℝ (P j)) r.2 = _
  rw [coordinateRows_apply, EuclideanSpace.basisFun_apply]
  change columnWeight c (coordinateOrder (P r)) * (EuclideanSpace.single (P j) 1 (coordinateOrder (P r))) =
      Matrix.diagonal (columnWeight c) (coordinateOrder (P r)) (P j)
  by_cases h : coordinateOrder (P r) = P j <;>
      simp [EuclideanSpace.single, h]

private theorem det_coordinate_matrix (c : ℝ) :
    (Matrix.of fun r j : Fin 6 × Fin 3 ↦ coordinateRows c r.1
        (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv j)) r.2).det = c := by
  rw [coordinate_matrix c, Matrix.det_submatrix_equiv_self, Matrix.det_permute,
    coordinateOrder_sign, Matrix.det_diagonal]
  simp [columnWeight]

private theorem incidence_value {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (w : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (B : Triple [⋀^Fin 3]→L[ℝ] ℝ) (G : Fin k → P →L[ℝ] Triple)
    (v : Fin k × Fin 3 → P) (a : ℝ)
    (hw : ∀ e, w e = B.compContinuousLinearMap (G e)) (hv : B (Pi.basisFun ℝ (Fin 3)) = 1)
    (hm : (Matrix.of fun r j : Fin k × Fin 3 ↦ G r.1 (v j) r.2).det = a) :
    DiskGraphForms.edgeWedge w v = a := by
  rw [show w = _ from funext hw]
  have h := edgeWedge_incidence (fun _ ↦ B) G v
  rw [hm, hv] at h
  simpa using h

private theorem density_of_incidence (f : ThreeForm PolarChart) (z : Total)
    (B : Triple [⋀^Fin 3]→L[ℝ] ℝ) (G : Fin 6 → Total →L[ℝ] Triple) (c : ℝ)
    (h : ∀ e, pull (edgeProjection e) (interior f) z = B.compContinuousLinearMap (G e))
    (hb : B (Pi.basisFun ℝ (Fin 3)) = 1)
    (hm : (Matrix.of fun r j : Fin 6 × Fin 3 ↦ G r.1
        (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv j)) r.2).det = c) :
    density f z = c := by
  exact incidence_value (fun e ↦ pull (edgeProjection e) (interior f) z) B G
    (fun j ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv j)) c h hb hm

theorem density_on_cell (c : ℝ) {z : Total} (hz : z ∈ cell) :
    density (auxiliaryForm 1 (localCoordinates c) tripleVolume) z = c := by
  apply density_of_incidence _ _ tripleVolume (coordinateRows c)
  · exact fun e ↦ edge_on_cell c e hz
  · exact tripleVolume_basis
  · exact det_coordinate_matrix c

theorem cell_nonempty : cell.Nonempty := by
  let z : Total := WithLp.toLp 2 ![1/128,1/128, 0,0,0,0, 10,0,0,0, 20,0,0,0, 30,0,0,0]
  refine ⟨z, mem_cell.mpr ⟨?_,fun i ↦ ?_⟩⟩
  · change (0 < (1/128 : ℝ) ∧ (1/128 : ℝ) < 1/64) ∧ 0 < (1/128 : ℝ) ∧ (1/128 : ℝ) < 1/64
    norm_num
  · have he : vertex z i = EuclideanSpace.single 0 (labelPosition i) := by
      ext j
      fin_cases i <;> fin_cases j <;> norm_num [z, vertex, labelPosition, EuclideanSpace.single,
        Matrix.cons_val]
    rw [he]
    change |(EuclideanSpace.single 0 (labelPosition i) : E) 0 - labelPosition i| < 1 ∧ _
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, sub_self, abs_zero, zero_lt_one,
      true_and, PiLp.norm_single, Real.norm_eq_abs]
    fin_cases i <;> norm_num [labelPosition]

theorem cell_bounded : Bornology.IsBounded cell := by
  refine (Metric.isBounded_iff_subset_ball (0 : Total)).mpr ⟨1000, fun z hz ↦ ?_⟩
  obtain ⟨hq,hv⟩ := mem_cell.mp hz
  have h (j : Fin 18) : ‖z j‖ ≤ 100 := by
    have indices : ∀ k : Fin 18, k = 0 ∨ k = 1 ∨
        ∃ i l : Fin 4, k = ⟨2 + 4 * i.val + l.val, by omega⟩ := by decide
    rcases indices j with rfl | rfl | ⟨i,l,rfl⟩
    · rcases hq.1 with ⟨hl,hr⟩
      change 0 < z 0 at hl
      change z 0 < 1/64 at hr
      rw [Real.norm_of_nonneg hl.le]
      linarith
    · rcases hq.2 with ⟨hl,hr⟩
      change 0 < z 1 at hl
      change z 1 < 1/64 at hr
      rw [Real.norm_of_nonneg hl.le]
      linarith
    · exact (PiLp.norm_apply_le (vertex z i) l).trans (hv i).2.le
  have hs : ∑ i, ‖z i‖ ^ 2 ≤ ∑ _ : Fin 18, (100 : ℝ)^2 :=
    Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  rw [← EuclideanSpace.norm_sq_eq] at hs
  norm_num at hs
  rw [mem_ball_zero_iff]
  nlinarith

theorem cell_volume_pos : 0 < volume.real cell := by
  exact ENNReal.toReal_pos (cell_open.measure_pos volume cell_nonempty).ne'
    cell_bounded.measure_lt_top.ne

/-- In the selected chart the entire labelled density is the constant c. -/
theorem auxiliary_labelled_period (c : ℝ) :
    labelledPeriod (auxiliaryTorus 1 (localCoordinates c) tripleVolume) chamberRegions =
      volume.real cell * c := by
  change (∫ z in cell, density (auxiliaryForm 1 (localCoordinates c) tripleVolume) z) = _
  rw [setIntegral_congr_fun cell_open.measurableSet (fun z hz ↦ density_on_cell c hz),
    setIntegral_const, smul_eq_mul]

theorem realize_labelled_period (a : ℝ) : ∃ T : CutTorus, labelledPeriod T chamberRegions = a :=
  ⟨_, (auxiliary_labelled_period (a / volume.real cell)).trans (by field_simp [cell_volume_pos.ne'])⟩

end

end Submission.Obl.Surgery__localizedTetrahedronTori
