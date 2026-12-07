import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.GenericTargets

/-!
# Regular fibers in the frozen sphere frame

Pair each of the six outputs with the three tangent vectors at a fixed
target. This Euclidean-coordinate map has exactly the determinant in
`jacobian` at its preimages. The inverse function theorem isolates
each regular solution, so compactness makes a regular fiber finite.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Submission.Lib.DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop}

/-- Chart coordinates in fixed target frames. The target itself may vary
between applications, but is held fixed when differentiating in the source. -/
def projected (G : DirectionMap p) (u : Fin 6 → E) (z : Total) : Total :=
  WithLp.toLp 2 fun i ↦
    let s := finProdFinEquiv.symm i
    inner ℝ (sphereFrame (u s.1) s.2) (edgeMap G s.1 z)

theorem smooth_edgeMap (G : DirectionMap p) {z : Total} (hz : z ∈ configurationInterior) (e : Fin 6) :
    ContDiffAt ℝ ∞ (edgeMap G e) z := by
  let w := edgeProjection e z
  have hne : w.2.1 ≠ w.2.2 := hz.2.ne (vertices_ne e)
  have hq : w.1 ∈ square := ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
  have hp := smoothAt_pairPolar (z := w) hne
  have hs := G.smooth (pairPolar w) hq (norm_nonneg _)
    (NormedSpace.norm_normalize (sub_ne_zero.mpr hne.symm))
  have he : ContDiff ℝ ∞ (edgeProjection e) := by unfold edgeProjection parameter vertex; fun_prop
  exact (hs.comp w hp).comp z he.contDiffAt

theorem smooth_projected (G : DirectionMap p) (u : Fin 6 → E)
    {z : Total} (hz : z ∈ configurationInterior) : ContDiffAt ℝ ∞ (projected G u) z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  let s : Fin 6 × Fin 3 := finProdFinEquiv.symm i
  exact (innerSL ℝ (sphereFrame (u s.1) s.2)).contDiff.contDiffAt.comp z (smooth_edgeMap G hz s.1)

theorem det_projected (G : DirectionMap p) {u : Fin 6 → E} {z : Total}
    (hz : z ∈ configurationInterior) (hy : ∀ e, edgeMap G e z = u e) :
    (fderiv ℝ (projected G u) z).det = jacobian G z := by
  let F := projected G u
  let b := (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis
  change LinearMap.det (fderiv ℝ F z).toLinearMap = _
  rw [← LinearMap.det_toMatrix b]
  unfold jacobian
  congr 1
  ext i j
  let s : Fin 6 × Fin 3 := finProdFinEquiv.symm i
  let g := edgeMap G s.1
  let a := sphereFrame (u s.1) s.2
  let C : Total →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : fderiv ℝ (C ∘ F) z = C.comp (fderiv ℝ F z) :=
    C.hasFDerivAt.comp z ((smooth_projected G u hz).differentiableAt (by simp)).hasFDerivAt |>.fderiv
  have h : fderiv ℝ (C ∘ F) z = (innerSL ℝ a).comp (fderiv ℝ g z) :=
    (innerSL ℝ a).hasFDerivAt.comp z ((smooth_edgeMap G hz s.1).differentiableAt (by simp)).hasFDerivAt |>.fderiv
  have he := congrArg (fun L : Total →L[ℝ] ℝ ↦ L (b j)) (hd.symm.trans h)
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  change (fderiv ℝ F z (b j)) i = inner ℝ (sphereFrame (edgeMap G s.1 z) s.2) (fderiv ℝ g z (b j))
  rw [hy]
  exact he

/-- A fiber consisting entirely of regular points is discrete, without
any restrictions on the target tuple. -/
theorem isDiscrete_regular_fiber (G : DirectionMap p) (y : Fin 6 → E)
    (hreg : ∀ z ∈ configurationInterior, (∀ e, edgeMap G e z = y e) → jacobian G z ≠ 0) :
    IsDiscrete {z ∈ configurationInterior | ∀ e, edgeMap G e z = y e} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro z ⟨hz,hy⟩
  let F := projected G y
  let L := fderiv ℝ F z
  have hd : L.det ≠ 0 := (det_projected G hz hy) ▸ hreg z hz hy
  have hk : L.toLinearMap.ker = ⊥ := not_ne_iff.mp (hd ∘ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr)
  let e := ContinuousLinearEquiv.ofBijective L hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  have hF := smooth_projected G y hz
  have hs : HasStrictFDerivAt F e.toContinuousLinearMap z :=
    hF.hasStrictFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  let W := hs.toOpenPartialHomeomorph F
  have hzW : z ∈ W.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨W.source, W.open_source, ?_⟩
  ext a
  constructor
  · rintro ⟨ha,_,hval⟩
    apply W.injOn ha hzW
    change projected G y a = projected G y z
    simp [projected, hval, hy]
  · rintro rfl
    exact ⟨hzW,hz,hy⟩

theorem finite_regular_fiber (G : DirectionMap p) (y : Fin 6 → E) (hy : y ∉ exceptional)
    (hreg : ∀ z ∈ configurationInterior, (∀ e, edgeMap G e z = y e) → jacobian G z ≠ 0) :
    {z ∈ configurationInterior | ∀ e, edgeMap G e z = y e}.Finite := by
  have hc := isCompact_preimage G (isCompact_singleton (x := y)) (by simpa using hy)
  simp only [mem_singleton_iff, funext_iff] at hc
  exact hc.finite (isDiscrete_regular_fiber G y hreg)

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
