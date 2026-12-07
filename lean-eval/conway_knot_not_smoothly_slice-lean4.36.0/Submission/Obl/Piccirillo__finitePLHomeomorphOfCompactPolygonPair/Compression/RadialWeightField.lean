-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RadialWeightField.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.WeightTransversality

/-! The velocity of barycentric retraction in piecewise regular coordinates.
The definitions agree across simplex boundaries and the resulting field is
tangent to every marked subcomplex. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology Geometry LeanEval.KnotTheory
open scoped ContDiff

/-- Smooth extensions of an ambient coordinate change on each simplex. -/
structure SimplexCoordinates (K : SimplicialComplex ℝ R3) (χ : R3 ≃ₜ R3) where
  branch : K.faces → R3 → R3
  agrees : ∀ (s : K.faces), EqOn χ (branch s) (convexHull ℝ (s.val : Set R3))
  smooth : ∀ (s : K.faces) (x : R3), x ∈ convexHull ℝ (s.val : Set R3) →
    ContDiffAt ℝ ∞ (branch s) x
  nonsingular : ∀ (s : K.faces) (x : R3), x ∈ convexHull ℝ (s.val : Set R3) →
    Injective (fderiv ℝ (branch s) x)

variable {K : SimplicialComplex ℝ R3} {S : Set R3} {χ : R3 ≃ₜ R3}

theorem eventually_incident_faces (fin : K.faces.Finite) (x : R3) :
    ∀ᶠ y in 𝓝 x, ∀ s : K.faces, y ∈ convexHull ℝ (s.val : Set R3) →
      x ∈ convexHull ℝ (s.val : Set R3) := by
  let := fin.to_subtype
  apply eventually_all.mpr
  intro s
  by_cases hx : x ∈ convexHull ℝ (s.val : Set R3)
  · exact .of_forall fun _ _ => hx
  · have cl := (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy h
    exact (hy h).elim

namespace MarkedWeights
variable (B : MarkedWeights K S)

/-- The normalized marked barycenter has weight one. -/
theorem project_weight {s : Finset R3} (hs : s ∈ K.faces) {x : R3}
    (hx : x ∈ convexHull ℝ (s : Set R3)) (pos : 0 < B.weight x) :
    B.weight (B.project x) = 1 := by
  obtain ⟨W,_,agree,_,ones,_⟩ := B.formulas s hs
  have p := B.normalized_in_face hs hx pos
  have constant : EqOn W (AffineMap.const ℝ R3 (1:ℝ)) ((s : Set R3) ∩ S) :=
    fun y hy => (ones y hy.1 hy.2).1
  exact (agree (B.project_mem hs hx pos)).trans
    (AffineMap.eqOn_affineSpan constant (convexHull_subset_affineSpan _ p))

theorem project_continuousAt {x : R3} (h : 0 < B.weight x) : ContinuousAt B.project x :=
  (B.weight.continuous.continuousAt.inv₀ h.ne').smul B.numerator.continuous.continuousAt

end MarkedWeights

namespace SimplexCoordinates
variable (C : SimplexCoordinates K χ) (B : MarkedWeights K S)

private def containing {x : R3} (hx : x ∈ K.space) :
    {s : K.faces // x ∈ convexHull ℝ (s.val : Set R3)} :=
  Classical.choice (show Nonempty {s : K.faces // x ∈ convexHull ℝ (s.val : Set R3)} from by
    obtain ⟨s,hs,hm⟩ := K.mem_space_iff.mp hx
    exact ⟨⟨⟨s,hs⟩,hm⟩⟩)

/-- The physical velocity corresponding to the straight segment from a
point to its marked barycenter. Its argument is in the simplicial domain. -/
def radialField (x : R3) : R3 := by
  classical
  exact if hx : x ∈ K.space then fderiv ℝ (C.branch (containing hx).val) x (B.project x-x) else 0

theorem radialField_on (s : K.faces) {x : R3} (hx : x ∈ convexHull ℝ (s.val : Set R3))
    (pos : 0 < B.weight x) :
    C.radialField B x = fderiv ℝ (C.branch s) x (B.project x-x) := by
  classical
  have xs := K.convexHull_subset_space s.property hx
  let t := (containing xs).val
  have xt : x ∈ convexHull ℝ (t.val : Set R3) := (containing xs).property
  obtain ⟨m,hm,xm,least⟩ := exists_minimal_carrier K xs
  have sub (u : K.faces) (xu : x ∈ convexHull ℝ (u.val : Set R3)) :
      convexHull ℝ (m : Set R3) ⊆ convexHull ℝ (u.val : Set R3) :=
    convexHull_mono (Finset.coe_subset.mpr (least u.val u.property xu))
  rw [radialField,dite_eq_left xs]
  exact derivative_on_chord (convex_convexHull ℝ _) xm (B.project_mem hm xm pos) xm
    ((C.smooth t x xt).differentiableAt (by simp)).hasFDerivAt
    ((C.smooth s x hx).differentiableAt (by simp)).hasFDerivAt
    (fun y hy => (C.agrees t (sub t xt hy)).symm.trans (C.agrees s (sub s hx hy)))

theorem radialField_continuous (fin : K.faces.Finite) :
    ContinuousOn (C.radialField B) (K.space ∩ {x | 0 < B.weight x}) := by
  let := fin.to_subtype
  intro x hx V hV
  have germs (s : K.faces) : ∀ᶠ y in 𝓝 x, x ∈ convexHull ℝ (s.val : Set R3) →
      fderiv ℝ (C.branch s) y (B.project y-y) ∈ V := by
    by_cases xs : x ∈ convexHull ℝ (s.val : Set R3)
    · have A := (C.smooth s x xs).continuousAt_fderiv (by simp)
      have H := A.clm_apply ((B.project_continuousAt hx.2).sub continuousAt_id)
      filter_upwards [H ((C.radialField_on B s xs hx.2) ▸ hV)] with y hy _
      exact hy
    · exact .of_forall fun _ h => (xs h).elim
  change ∀ᶠ y in 𝓝[K.space ∩ {y | 0 < B.weight y}] x, C.radialField B y ∈ V
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_incident_faces fin x),
    mem_nhdsWithin_of_mem_nhds (eventually_all.mpr germs)] with y hy face near
  obtain ⟨s,hs,ys⟩ := K.mem_space_iff.mp hy.1
  let u : K.faces := ⟨s,hs⟩
  rw [C.radialField_on B u ys hy.2]
  exact near u (face u ys)

/-- If a physical function restricts on a face to the marked height, its
radial derivative is exactly the remaining weight. Only its germ on the
closed face is used. -/
theorem radial_derivative (s : K.faces) {x : R3} (hx : x ∈ convexHull ℝ (s.val : Set R3))
    (pos : 0 < B.weight x) (H : R3 → ℝ) (dH : DifferentiableAt ℝ H (χ x))
    (height : H ∘ χ =ᶠ[𝓝[convexHull ℝ (s.val : Set R3)] x] B.weight) :
    fderiv ℝ H (χ x) (C.radialField B x) = 1 - B.weight x := by
  obtain ⟨W,_,form,_,_,_⟩ := B.formulas s.val s.property
  let Wc : R3 →ᴬ[ℝ] ℝ := ⟨W,W.continuous_of_finiteDimensional⟩
  have eq : H ∘ C.branch s =ᶠ[𝓝[convexHull ℝ (s.val : Set R3)] x] Wc := by
    filter_upwards [self_mem_nhdsWithin,height] with y hy eq
    exact (congrArg H (C.agrees s hy).symm).trans (eq.trans (form hy))
  have d := (show HasFDerivAt H (fderiv ℝ H (χ x)) (C.branch s x) from
    C.agrees s hx ▸ dH.hasFDerivAt).comp x ((C.smooth s x hx).differentiableAt (by simp)).hasFDerivAt
  have px := B.project_mem s.property hx pos
  have chord := derivative_on_chord_of_germ (convex_convexHull ℝ _) hx px hx d Wc.hasFDerivAt eq
  rw [C.radialField_on B s hx pos]
  change fderiv ℝ H (χ x) (fderiv ℝ (C.branch s) x (B.project x-x)) = W.linear (B.project x-x) at chord
  exact chord.trans ((W.linear_apply_vsub (B.project x) x).trans
    (congrArg₂ (· - ·) ((form px).symm.trans (B.project_weight s.property hx pos)) (form hx).symm))

theorem radial_tangent (s : K.faces) {x : R3} (hx : x ∈ convexHull ℝ (s.val : Set R3))
    (pos : 0 < B.weight x) (ρ : R3 → ℝ) (dρ : DifferentiableAt ℝ ρ (χ x))
    (flat : ∀ y ∈ convexHull ℝ (s.val : Set R3), ρ (χ y) = 0) :
    fderiv ℝ ρ (χ x) (C.radialField B x) = 0 := by
  rw [C.radialField_on B s hx pos]
  have d := (show HasFDerivAt ρ (fderiv ℝ ρ (χ x)) (C.branch s x) from
    C.agrees s hx ▸ dρ.hasFDerivAt).comp x ((C.smooth s x hx).differentiableAt (by simp)).hasFDerivAt
  exact derivative_on_chord (convex_convexHull ℝ _) hx (B.project_mem s.property hx pos) hx d
    (hasFDerivAt_const (0:ℝ) x) (fun y hy => (congrArg ρ (C.agrees s hy).symm).trans (flat y hy))

end SimplexCoordinates
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
