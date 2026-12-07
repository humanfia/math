import Submission.Lib.TetrahedronDegree
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
Adapted from this LOT tree, o012, x0027 commit 018de52,
Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/Radial.lean.

# Radial extension of the six directions

Add one positive radius to each sphere factor. In the quaternionic frames,
the derivative in a radius is its radial unit vector. The angular derivatives
are therefore the lower-right block after the six radial columns are grouped
first. The upper-right block has no effect on the determinant.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Equiv Matrix NormedSpace
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree Submission.Lib.DiskAngular
open scoped ContDiff

noncomputable section

abbrev Slots := Fin 6 × Fin 4
abbrev Tangents := Fin 6 × Fin 3
abbrev ThickSpace := Slots → ℝ

private def frameRows (x : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (Matrix.vecCons x (sphereFrame x) i) j

private theorem frameRows_det {x : E} (hx : ‖x‖ = 1) : (frameRows x).det = 1 := by
  have h : (frameRows x).det = (‖x‖ ^ 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, frameRows, sphereFrame, Matrix.det_fin_three,
      Fin.succAbove, Matrix.submatrix_apply, WithLp.ofLp_toLp, Real.norm_eq_abs]
    ring
  simpa [hx] using h

private def groupSlots : Fin 6 ⊕ Tangents ≃ Slots where
  toFun := Sum.elim (fun i ↦ (i,0)) (fun ij ↦ (ij.1,ij.2.succ))
  invFun := fun p ↦ Fin.cases (.inl p.1) (fun j ↦ .inr (p.1,j)) p.2
  left_inv := by rintro (i|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨i,j⟩; cases j using Fin.cases <;> rfl

private def frameBlocks (u : Fin 6 → E) : Matrix Slots Slots ℝ :=
  (Matrix.blockDiagonal (fun i ↦ frameRows (u i))).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

def columnVector (M : Matrix Slots Slots ℝ) (e : Fin 6) (c : Slots) : E :=
  WithLp.toLp 2 (fun j ↦ M (e,j) c)

private theorem frameBlocks_mul (M : Matrix Slots Slots ℝ) (u : Fin 6 → E)
    (e : Fin 6) (j : Fin 4) (c : Slots) :
    (frameBlocks u * M) (e,j) c = inner ℝ (Matrix.vecCons (u e) (sphereFrame (u e)) j)
      (columnVector M e c) := by
  simp [Matrix.mul_apply, frameBlocks, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    PiLp.inner_apply, frameRows, columnVector, mul_comm]

/-- Matrix expansion in radial and tangent coordinates. A varying edge direction is
allowed to have a radial component in its ambient differential. -/
theorem radial_matrix_det (M : Matrix Slots Slots ℝ) (u : Fin 6 → E) (r : Fin 6 → ℝ)
    (D : Fin 6 → Tangents → E) (hu : ∀ i, ‖u i‖ = 1)
    (hr : ∀ e i, columnVector M e (i,0) = if e = i then u e else 0)
    (hD : ∀ e i j, columnVector M e (i,j.succ) = r e • D e (i,j)) :
    M.det = (∏ i, r i ^ 3) * (Matrix.of (fun a b : Tangents ↦
        inner ℝ (sphereFrame (u a.1) a.2) (D a.1 b))).det := by
  let N := frameBlocks u * M
  have hN : N.det = M.det := by
    dsimp only [N]
    rw [Matrix.det_mul, frameBlocks, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    simp [frameRows_det, hu]
  let B : Matrix (Fin 6) Tangents ℝ := Matrix.of fun i ej ↦ N (i,0) (ej.1,ej.2.succ)
  let A : Matrix Tangents Tangents ℝ := Matrix.of fun a b ↦ inner ℝ (sphereFrame (u a.1) a.2) (D a.1 b)
  let T := (Matrix.diagonal (fun ej : Tangents ↦ r ej.1)) * A
  have horth (e : Fin 6) (j : Fin 4) : inner ℝ (Matrix.vecCons (u e) (sphereFrame (u e)) j) (u e) =
      if j = 0 then 1 else 0 :=
    (orthonormal_iff_ite.mp (sphereFrame_orthonormal (hu e))) j 0
  have hblocks : N.submatrix groupSlots groupSlots = Matrix.fromBlocks 1 B 0 T := by
    ext i j
    rcases i with e|⟨e,a⟩ <;> rcases j with i|⟨i,b⟩
    · change N (e,0) (i,0) = (1 : Matrix (Fin 6) (Fin 6) ℝ) e i
      by_cases he : e = i <;> simp [N, frameBlocks_mul, hr, he, Matrix.one_apply, hu]
    · rfl
    · change N (e,a.succ) (i,0) = 0
      by_cases he : e = i
      · subst i
        simpa [N, frameBlocks_mul, hr] using horth e a.succ
      · simp [N, frameBlocks_mul, hr, he]
    · change N (e,a.succ) (i,b.succ) = T (e,a) (i,b)
      simp [N, frameBlocks_mul, hD, T, A, real_inner_smul_right]
  have he := congrArg Matrix.det hblocks
  rw [Matrix.det_submatrix_equiv_self, hN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at he
  rw [he, show T = _ from rfl, Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp [A]

/-- The eighteen angular slots carry the original configuration coordinates. -/
def sourceCoordinates : ThickSpace →L[ℝ] Total :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 18 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j ↦ ContinuousLinearMap.proj
      ((finProdFinEquiv.symm j : Tangents).1, (finProdFinEquiv.symm j : Tangents).2.succ)))

theorem sourceCoordinates_apply (x : ThickSpace) (j : Fin 18) :
    sourceCoordinates x j =
      x ((finProdFinEquiv.symm j : Tangents).1, (finProdFinEquiv.symm j : Tangents).2.succ) := rfl

private theorem sourceCoordinates_radius (i : Fin 6) :
    sourceCoordinates (Pi.basisFun ℝ Slots (i,0)) = 0 := by
  apply PiLp.ext
  intro k
  change sourceCoordinates _ k = 0
  simp [sourceCoordinates_apply, Pi.basisFun_apply]

private theorem sourceCoordinates_tangent (i : Fin 6) (j : Fin 3) :
    sourceCoordinates (Pi.basisFun ℝ Slots (i,j.succ)) =
      EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv (i,j)) := by
  apply PiLp.ext
  intro k
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Tangents ≃ Fin 18).surjective k
  change sourceCoordinates _ _ = _
  simp [sourceCoordinates_apply, Pi.basisFun_apply, Pi.single_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Multiply each evaluated direction by its own radial variable. -/
def radialExtension {p : SmoothLoop} (g : DirectionMap p) (x : ThickSpace) : ThickSpace :=
  fun ej ↦ x (ej.1,0) * edgeMap g ej.1 (sourceCoordinates x) ej.2

theorem edge_smooth_unit {p : SmoothLoop} (g : DirectionMap p) {z : Total}
    (hz : z ∈ configurations) (e : Fin 6) :
    ContDiffAt ℝ ∞ (edgeMap g e) z ∧ ‖edgeMap g e z‖ = 1 := by
  let y := edgeProjection e z
  have hne : y.2.1 ≠ y.2.2 := by apply hz.2.ne; fin_cases e <;> decide
  have he : ContDiff ℝ ∞ (edgeProjection e) := by delta edgeProjection parameter vertex; fun_prop
  let w := Configuration__existsClutchingPropagator.pairPolar y
  have hu : ‖w.2.2.2‖ = 1 := norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact ⟨((g.smooth w hz.1 (norm_nonneg _) hu).comp y
    (Configuration__existsClutchingPropagator.smoothAt_pairPolar hne)).comp z he.contDiffAt,
    g.unit w hz.1 (norm_nonneg _) hu⟩

theorem smoothAt_radialExtension {p : SmoothLoop} (g : DirectionMap p) {x : ThickSpace}
    (hx : sourceCoordinates x ∈ configurations) :
    ContDiffAt ℝ ∞ (radialExtension g) x := by
  apply contDiffAt_pi.mpr
  intro ej
  have he := (edge_smooth_unit g hx ej.1).1.comp x sourceCoordinates.contDiff.contDiffAt
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slots ↦ ℝ) (ej.1,0)).contDiff.contDiffAt).mul
    (((EuclideanSpace.proj ej.2 : E →L[ℝ] ℝ).contDiff.contDiffAt).comp x he)

private def radialDifferential {p : SmoothLoop} (g : DirectionMap p) (x : ThickSpace)
    (e : Fin 6) : ThickSpace →L[ℝ] E :=
  x (e,0) • (fderiv ℝ (edgeMap g e) (sourceCoordinates x)).comp sourceCoordinates +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slots ↦ ℝ) (e,0)).smulRight
      (edgeMap g e (sourceCoordinates x))

private theorem radial_hasFDerivAt {p : SmoothLoop} (g : DirectionMap p) {x : ThickSpace}
    (hx : sourceCoordinates x ∈ configurations) :
    HasFDerivAt (radialExtension g)
      (ContinuousLinearMap.pi (fun ej : Slots ↦ (EuclideanSpace.proj ej.2).comp
        (radialDifferential g x ej.1))) x := by
  apply hasFDerivAt_pi.mpr
  intro ej
  have h := (((edge_smooth_unit g hx ej.1).1.differentiableAt (by simp)).hasFDerivAt.comp x
    sourceCoordinates.hasFDerivAt)
  exact (EuclideanSpace.proj ej.2).hasFDerivAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slots ↦ ℝ) (ej.1,0)).hasFDerivAt.smul h)

/-- The six factors of (r^3) in polar change of variables preserve the sign
of the frozen Jacobian on positive radii. Source and target use the same slot order. -/
theorem det_radialExtension {p : SmoothLoop} (g : DirectionMap p) {x : ThickSpace}
    (hx : sourceCoordinates x ∈ configurations) :
    (fderiv ℝ (radialExtension g) x).det =
      (∏ i : Fin 6, x (i,0) ^ 3) * jacobian g (sourceCoordinates x) := by
  let z := sourceCoordinates x
  let u (e : Fin 6) := edgeMap g e z
  let D (e : Fin 6) (a : Tangents) :=
    fderiv ℝ (edgeMap g e) z (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv a))
  let M := LinearMap.toMatrix (Pi.basisFun ℝ Slots) (Pi.basisFun ℝ Slots)
    (fderiv ℝ (radialExtension g) x).toLinearMap
  have hm (e : Fin 6) (c : Slots) :
      columnVector M e c = radialDifferential g x e (Pi.basisFun ℝ Slots c) := by
    apply PiLp.ext
    intro j
    change M (e,j) c = _
    rw [show M (e,j) c = fderiv ℝ (radialExtension g) x (Pi.basisFun ℝ Slots c) (e,j)
      by simp [M]]
    rw [(radial_hasFDerivAt g hx).fderiv]
    rfl
  have hr (e i : Fin 6) : columnVector M e (i,0) = if e = i then u e else 0 := by
    rw [hm]
    simp only [radialDifferential, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, sourceCoordinates_radius,
      map_zero, smul_zero, zero_add]
    simp [Pi.basisFun_apply, Pi.single_apply, u, z, ite_smul]
  have hd (e i : Fin 6) (j : Fin 3) :
      columnVector M e (i,j.succ) = x (e,0) • D e (i,j) := by
    rw [hm]
    simp only [radialDifferential, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, sourceCoordinates_tangent]
    simp [Pi.basisFun_apply, D, z]
  let J : Matrix (Fin 18) (Fin 18) ℝ := Matrix.of (fun i j ↦
    let ej : Tangents := finProdFinEquiv.symm i
    inner ℝ (sphereFrame (u ej.1) ej.2)
      (fderiv ℝ (edgeMap g ej.1) z (EuclideanSpace.basisFun (Fin 18) ℝ j)))
  have hJ : (Matrix.of (fun a b : Tangents ↦ inner ℝ (sphereFrame (u a.1) a.2) (D a.1 b))) =
      J.submatrix finProdFinEquiv finProdFinEquiv := by ext a b; simp [J, D]
  change LinearMap.det (fderiv ℝ (radialExtension g) x).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ Slots) (fderiv ℝ (radialExtension g) x).toLinearMap,
    radial_matrix_det M u (fun e ↦ x (e,0)) D (fun e ↦ (edge_smooth_unit g hx e).2) hr hd,
    hJ, Matrix.det_submatrix_equiv_self]
  rfl

/-- Insert independent radii into a configuration. -/
def insertRadii (r : Fin 6 → ℝ) (z : Total) : ThickSpace :=
  fun ej ↦ Fin.cases (r ej.1) (fun j ↦ z (finProdFinEquiv (ej.1,j))) ej.2

theorem source_insertRadii (r : Fin 6 → ℝ) (z : Total) :
    sourceCoordinates (insertRadii r z) = z := by
  apply PiLp.ext
  intro k
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Tangents ≃ Fin 18).surjective k
  change sourceCoordinates _ _ = _
  simp [sourceCoordinates_apply, insertRadii]

theorem insertRadii_source (x : ThickSpace) :
    insertRadii (fun i ↦ x (i,0)) (sourceCoordinates x) = x := by
  funext ⟨i,j⟩
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [insertRadii, sourceCoordinates_apply]

def radialDomain : Set ThickSpace :=
  {x | sourceCoordinates x ∈ configurationInterior ∧ ∀ i : Fin 6, x (i,0) ∈ Set.Ioo 0 1}

theorem interior_subset : configurationInterior ⊆ configurations :=
  fun _ hx ↦ ⟨⟨Set.Ioo_subset_Icc_self hx.1.1, Set.Ioo_subset_Icc_self hx.1.2⟩, hx.2⟩

theorem open_configurationInterior : IsOpen configurationInterior := by
  have hp : Continuous parameter := by delta parameter; fun_prop
  have hv (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by delta vertex; fun_prop
  change IsOpen ((parameter ⁻¹' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)) ∩ {z : Total | Function.Injective (vertex z)})
  refine ((isOpen_Ioo.prod isOpen_Ioo).preimage hp).inter ?_
  change IsOpen {z : Total | ∀ i j : Fin 4, vertex z i = vertex z j → i = j}
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  by_cases he : i = j
  · simp [he]
  · simp only [he, imp_false]
    exact isOpen_ne_fun (hv i) (hv j)

theorem open_radialDomain : IsOpen radialDomain := by
  change IsOpen ((sourceCoordinates ⁻¹' configurationInterior) ∩ {x : ThickSpace | ∀ i : Fin 6, x (i,0) ∈ Set.Ioo 0 1})
  refine (open_configurationInterior.preimage sourceCoordinates.continuous).inter ?_
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply (i,0))

/-- The point of the twenty-four-dimensional target with the specified directions and radii. -/
def sphericalTarget (r : Fin 6 → ℝ) (y : Fin 6 → Metric.sphere (0 : E) 1) : ThickSpace :=
  fun ej ↦ r ej.1 * (y ej.1).val ej.2

theorem radial_output_iff {p : SmoothLoop} (g : DirectionMap p)
    {r : Fin 6 → ℝ} (hr : ∀ e, 0 < r e) (y : Fin 6 → Metric.sphere (0 : E) 1)
    {x : ThickSpace} (hx : x ∈ radialDomain) :
    radialExtension g x = sphericalTarget r y ↔
      (∀ e : Fin 6, x (e,0) = r e) ∧ ∀ e, edgeMap g e (sourceCoordinates x) = (y e).val := by
  constructor
  · intro h
    have hv (e : Fin 6) : x (e,0) • edgeMap g e (sourceCoordinates x) = r e • (y e).val :=
      PiLp.ext (fun j ↦ congrFun h (e,j))
    have hrad (e : Fin 6) : x (e,0) = r e := by
      have hlen := congrArg norm (hv e)
      have hunit : ‖(y e).val‖ = 1 := by simp
      simpa [norm_smul, (edge_smooth_unit g (interior_subset hx.1) e).2, hunit,
        abs_of_pos (hx.2 e).1, abs_of_pos (hr e)] using hlen
    exact ⟨hrad, fun e ↦ smul_right_injective E (hr e).ne' ((hrad e) ▸ hv e)⟩
  · rintro ⟨hrad,hdir⟩
    funext ej
    simp [radialExtension, sphericalTarget, hrad, hdir]

/-- Thickening a finite regular fiber on the spheres gives a finite regular fiber with the
same signed count at every target having those directions and radii in the open unit interval. -/
theorem radial_signed_fiber {p : SmoothLoop} (g : DirectionMap p) (k : ℤ)
    (r : Fin 6 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo 0 1) (y : Fin 6 → Metric.sphere (0 : E) 1)
    (u : Finset Total)
    (hu : ∀ z, z ∈ u ↔ z ∈ configurationInterior ∧ ∀ e, edgeMap g e z = (y e).val)
    (hreg : ∀ z ∈ u, jacobian g z ≠ 0)
    (hk : (∑ z ∈ u, if 0 < jacobian g z then (1 : ℤ) else -1) = k) :
    ∃ t : Finset ThickSpace,
      (∀ x, x ∈ t ↔ x ∈ radialDomain ∧ radialExtension g x = sphericalTarget r y) ∧
      (∀ x ∈ t, (fderiv ℝ (radialExtension g) x).det ≠ 0) ∧
      (∑ x ∈ t, if 0 < (fderiv ℝ (radialExtension g) x).det then (1 : ℤ) else -1) = k := by
  classical
  let f : Total ↪ ThickSpace := ⟨insertRadii r, Function.LeftInverse.injective (source_insertRadii r)⟩
  have hdet (z : Total) (hz : z ∈ u) :
      (fderiv ℝ (radialExtension g) (f z)).det = (∏ i, r i ^ 3) * jacobian g z := by
    have h := interior_subset ((hu z).mp hz).1
    have he : sourceCoordinates (f z) = z := source_insertRadii _ _
    rw [det_radialExtension g (by rwa [he]), he]
    rfl
  have hrpos : 0 < ∏ i, r i ^ 3 := Finset.prod_pos (fun i _ ↦ pow_pos (hr i).1 3)
  refine ⟨u.map f, fun x ↦ ?_, ?_, ?_⟩
  · constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      have he : sourceCoordinates (f z) = z := source_insertRadii _ _
      have hd : f z ∈ radialDomain := ⟨by simpa only [he] using ((hu z).mp hz).1, hr⟩
      exact ⟨hd, (radial_output_iff g (fun e ↦ (hr e).1) y hd).mpr
        ⟨fun _ ↦ rfl, by simpa only [he] using ((hu z).mp hz).2⟩⟩
    · rintro ⟨hd,heq⟩
      obtain ⟨hr',hu'⟩ := (radial_output_iff g (fun e ↦ (hr e).1) y hd).mp heq
      refine Finset.mem_map.mpr ⟨sourceCoordinates x, (hu _).mpr ⟨hd.1,hu'⟩, ?_⟩
      change insertRadii r (sourceCoordinates x) = x
      rw [← funext hr']
      exact insertRadii_source x
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
    rw [hdet z hz]
    exact mul_ne_zero hrpos.ne' (hreg _ hz)
  · rw [Finset.sum_map]
    refine (Finset.sum_congr rfl (fun z hz ↦ ?_)).trans hk
    simp only [hdet z hz, mul_pos_iff_of_pos_left hrpos]

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
