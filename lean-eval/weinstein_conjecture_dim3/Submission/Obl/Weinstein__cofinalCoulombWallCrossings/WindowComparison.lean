import Submission.Lib.CoulombGalerkin

/-! Changing the orthonormal coordinates of a Coulomb window preserves the
physical fields, the graph ball, the harmonic height and the metric descent. -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.CoulombGalerkin Submission.Lib.FramedHessianL2
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace

section Coordinates
variable {V V' Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [AddCommGroup Z] [Module ℝ Z]

private theorem measured_injective (f : V →ₗ[ℝ] Z) (pair : Z → Z → ℝ)
    (hf : ∀ x y, ⟪x,y⟫ = pair (f x) (f y)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪x,x⟫ = pair (f x) (f x) := hf x x
    _ = pair (f 0) (f 0) := by rw [hx,map_zero]
    _ = 0 := (hf 0 0).symm.trans (inner_zero_left _)

private theorem common_coordinates (f : V →ₗ[ℝ] Z) (f' : V' →ₗ[ℝ] Z)
    (range_eq : range f = range f') (pair : Z → Z → ℝ)
    (hf : ∀ x y, ⟪x,y⟫ = pair (f x) (f y)) (hf' : ∀ x y, ⟪x,y⟫ = pair (f' x) (f' y)) :
    ∃ e : V ≃ₗᵢ[ℝ] V', ∀ x, f' (e x) = f x := by
  let a := LinearEquiv.ofInjective f (measured_injective f pair hf)
  let b := LinearEquiv.ofInjective f' (measured_injective f' pair hf')
  let c := LinearEquiv.ofEq (LinearMap.range f) (LinearMap.range f') (SetLike.coe_injective range_eq)
  let e := (a.trans c).trans b.symm
  have he (x : V) : f' (e x) = f x := congrArg Subtype.val (b.apply_symm_apply (c (a x)))
  exact ⟨e.isometryOfInner (fun x y => by rw [hf',he,he,← hf]),he⟩
end Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  {g : Background a c} {n : ℕ} (W W' : Window g n)

/-- The change of basis for the spatial modes and the based scalar primitives. -/
structure WindowChange where
  spatial : Modes W.spatialRank ≃ₗᵢ[ℝ] Modes W'.spatialRank
  exactModes : Modes W.exactRank ≃ₗᵢ[ℝ] Modes W'.exactRank
  field_eq : ∀ d, W'.field (spatial d) = W.field d
  primitive_eq : ∀ z, W'.primitive (exactModes z) = W.primitive z

def compareWindows : WindowChange W W' := by
  let pair (f k : M → Variation) := ∫ x, ⟪fiberEquiv (f x),fiberEquiv (k x)⟫ ∂g.vol
  let exactPair (f k : M → ℝ) := ∫ x, ∑ j, g.frame.deriv j f x * g.frame.deriv j k x ∂g.vol
  let hs := common_coordinates W.field W'.field (W.field_range.trans W'.field_range.symm)
    pair W.field_metric W'.field_metric
  let he := common_coordinates W.primitive W'.primitive (W.primitive_range.trans W'.primitive_range.symm)
    exactPair W.exact_metric W'.exact_metric
  exact ⟨hs.choose,he.choose,hs.choose_spec,he.choose_spec⟩

namespace WindowChange
variable {W W'} (e : WindowChange W W')

theorem graph (d : Modes W.spatialRank) : W'.graphNorm (e.spatial d) = W.graphNorm d := by
  simp only [Window.graphNorm,e.spatial.norm_map,e.field_eq]

theorem harmonic_map : W.harmonic.map e.spatial.toLinearEquiv.toLinearMap = W'.harmonic := by
  ext v
  obtain ⟨d,rfl⟩ := e.spatial.surjective v
  rw [Submodule.mem_map_equiv]
  change e.spatial.symm (e.spatial d) ∈ W.harmonic ↔ _
  rw [e.spatial.symm_apply_apply,W.harmonic_spec,W'.harmonic_spec,e.field_eq]

theorem height (d : Modes W.spatialRank) : W'.height (e.spatial d) = W.height d := by
  have pr := Submodule.starProjection_map_apply e.spatial W.harmonic (e.spatial d)
  simp only [e.harmonic_map,e.spatial.symm_apply_apply] at pr
  change Real.sqrt (1+‖W'.harmonic.starProjection (e.spatial d)‖^2) = Real.sqrt (1+‖W.harmonic.starProjection d‖^2)
  rw [pr,e.spatial.norm_map]

theorem phase (d : Modes W.spatialRank) (u : Modes W.exactRank) :
    W'.phaseMap (e.spatial d) (e.exactModes u) = e.spatial (W.phaseMap d u) := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨v,rfl⟩ := e.spatial.surjective v
  rw [e.spatial.inner_map_map,W'.phase_pair,W.phase_pair,e.primitive_eq,e.field_eq,e.field_eq]

theorem phase_adjoint (d v : Modes W.spatialRank) :
    (W'.phaseMap (e.spatial d)).adjoint (e.spatial v) = e.exactModes ((W.phaseMap d).adjoint v) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨z,rfl⟩ := e.exactModes.surjective z
  rw [e.exactModes.inner_map_map,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,e.phase,e.spatial.inner_map_map]

end WindowChange
end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
