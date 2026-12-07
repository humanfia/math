-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PhysicalWeightBranches.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RadialWeightField

/-! In physical coordinates an intermediate barycentric height locally
selects finitely many smooth functions. Their derivatives agree in the
continuous direction supplied by the radial retraction. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Filter Topology Geometry LeanEval.KnotTheory
open scoped ContDiff

/-- Scalar smooth formulas from which a function locally takes its values.
Their derivatives have the designated slope along the designated direction. -/
structure ScalarBranchesAt (h : R3 → ℝ) (x u : R3) (slope : ℝ) where
  branches : Finset (R3 → ℝ)
  smooth : ∀ H ∈ branches, ContDiffAt ℝ ∞ H x
  derivative : ∀ H ∈ branches, fderiv ℝ H x u = slope
  select : ∀ᶠ y in 𝓝 x, ∃ H ∈ branches, h y = H y

namespace SimplexCoordinates
variable {K : SimplicialComplex ℝ R3} {S : Set R3} {χ : R3 ≃ₜ R3}
  (C : SimplexCoordinates K χ) (B : MarkedWeights K S)

include C in
theorem inverse_affine_germ (s : K.faces) {x : R3} (hx : x ∈ convexHull ℝ (s.val : Set R3))
    (W : R3 →ᵃ[ℝ] ℝ) :
    ∃ H : R3 → ℝ, ContDiffAt ℝ ∞ H (χ x) ∧
      H ∘ χ =ᶠ[𝓝[convexHull ℝ (s.val : Set R3)] x] W := by
  let v := C.branch s
  have sm := C.smooth s x hx
  have inj := C.nonsingular s x hx
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ v x)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have d : HasFDerivAt v (L : R3 →L[ℝ] R3) x := (sm.differentiableAt (by simp)).hasFDerivAt
  let g := sm.localInverse d (by simp)
  let Wc : R3 →ᴬ[ℝ] ℝ := ⟨W,W.continuous_of_finiteDimensional⟩
  refine ⟨Wc ∘ g,?_,?_⟩
  · rw [C.agrees s hx]
    exact Wc.contDiff.contDiffAt.comp _ (sm.to_localInverse d (by simp))
  · have left : ∀ᶠ y in 𝓝 x, g (v y) = y := (sm.hasStrictFDerivAt d (by simp)).eventually_left_inverse
    filter_upwards [left.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy ys
    change W (g (χ y)) = W y
    rw [C.agrees s ys,hy]

include C in
private theorem inverse_height_germ (s : K.faces) {x : R3} (hx : x ∈ convexHull ℝ (s.val : Set R3)) :
    ∃ H : R3 → ℝ, ContDiffAt ℝ ∞ H (χ x) ∧
      H ∘ χ =ᶠ[𝓝[convexHull ℝ (s.val : Set R3)] x] B.weight := by
  obtain ⟨W,_,form,_,_,_⟩ := B.formulas s.val s.property
  obtain ⟨H,sm,eq⟩ := C.inverse_affine_germ s hx W
  exact ⟨H,sm,eq.trans (Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => (form h).symm))⟩

theorem physical_weight_branches (fin : K.faces.Finite) {x : R3}
    (hx : x ∈ interior K.space) (pos : 0 < B.weight x) :
    Nonempty (ScalarBranchesAt (B.weight ∘ χ.symm) (χ x) (C.radialField B x) (1-B.weight x)) := by
  classical
  let := fin.to_subtype
  let I := {s : K.faces // x ∈ convexHull ℝ (s.val : Set R3)}
  let := Fintype.ofFinite I
  choose H smooth formula using fun s : I => C.inverse_height_germ B s.val s.property
  have near (s : I) : ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ (s.val.val : Set R3) →
      H s (χ y) = B.weight y := eventually_nhdsWithin_iff.mp (formula s)
  have read : ∀ᶠ y in 𝓝 x, ∃ s : I, B.weight y = H s (χ y) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx,eventually_incident_faces fin x,
      eventually_all.mpr near] with y hy incident forms
    obtain ⟨t,ht,yt⟩ := K.mem_space_iff.mp hy
    let s : I := ⟨⟨t,ht⟩,incident ⟨t,ht⟩ yt⟩
    exact ⟨s,(forms s yt).symm⟩
  refine ⟨⟨Finset.univ.image H,?_,?_,?_⟩⟩
  · intro W hw
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
    exact smooth s
  · intro W hw
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
    exact C.radial_derivative B s.val s.property pos (H s) ((smooth s).differentiableAt (by simp)) (formula s)
  · have back : Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by simpa using χ.symm.continuous.tendsto (χ x)
    filter_upwards [back.eventually read] with y ⟨s,hs⟩
    exact ⟨H s,Finset.mem_image_of_mem H (Finset.mem_univ _),hs.trans (congrArg (H s) (χ.apply_symm_apply y))⟩

end SimplexCoordinates
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
