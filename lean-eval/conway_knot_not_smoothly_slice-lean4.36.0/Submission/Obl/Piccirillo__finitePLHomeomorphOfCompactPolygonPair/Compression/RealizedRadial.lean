-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RealizedRadial.lean.
import Submission.Lib.LiftedPolyhedra
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PhysicalWeightBranches

/-! Physical velocity of normalized marked barycenters in a lifted finite
complex. Distinct sheets over the same vertex may have different marks. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace RealizedRadial

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
  (F : LiftedCells q T ι) [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
  {χ : R3 ≃ₜ R3} (C : SimplexCoordinates T χ) (M : Finset F.vertices)

theorem has_carrier (w : body F.faces) : ∃ i : ι, w.val ∈ face (F.lifts i) := by
  obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp w.property
  obtain ⟨i,rfl⟩ := F.in_faces.mp hs
  exact ⟨i,hw⟩

abbrev position (w : F.vertices → ℝ) : R3 := evaluate F.pos w
abbrev markedPoint (w : F.vertices → ℝ) : R3 := position F (project M w)

theorem in_hull {i : ι} {w : F.vertices → ℝ} (hw : w ∈ face (F.lifts i)) :
    position F w ∈ F.hull i := (F.image_weights i).subset (mem_image_of_mem _ hw)

theorem marked_in_hull {i : ι} {w : F.vertices → ℝ} (hw : w ∈ face (F.lifts i))
    (pos : 0 < mass M w) : markedPoint F M w ∈ F.hull i :=
  in_hull F (face_mono Finset.inter_subset_left (project_mem hw pos))

theorem position_continuous : Continuous (position F) := (evaluate F.pos).continuous_of_finiteDimensional

private theorem eventually_incident (w : body F.faces) :
    ∀ᶠ u : body F.faces in 𝓝 w, ∀ i : ι, u.val ∈ face (F.lifts i) → w.val ∈ face (F.lifts i) := by
  apply eventually_all.mpr
  intro i
  by_cases hw : w.val ∈ face (F.lifts i)
  · exact .of_forall fun _ _ => hw
  · have cl := ((compact_face (F.lifts i)).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : body F.faces → (F.vertices → ℝ))))
    filter_upwards [cl.isOpen_compl.mem_nhds hw] with u hu h
    exact (hu h).elim

/-- The velocity is computed on any lifted simplex containing the weight
vector. The second endpoint belongs to each of those simplices as well. -/
def velocity (w : body F.faces) : R3 :=
  let i := (has_carrier F w).choose
  fderiv ℝ (C.branch ⟨F.simplex i,F.cell i⟩) (position F w.val) (markedPoint F M w.val-position F w.val)

theorem velocity_on (w : body F.faces) (i : ι) (wi : w.val ∈ face (F.lifts i)) (pos : 0 < mass M w.val) :
    velocity F C M w = fderiv ℝ (C.branch ⟨F.simplex i,F.cell i⟩) (position F w.val)
      (markedPoint F M w.val-position F w.val) := by
  let j := (has_carrier F w).choose
  have wj : w.val ∈ face (F.lifts j) := (has_carrier F w).choose_spec
  let a : T.faces := ⟨F.simplex j,F.cell j⟩
  let b : T.faces := ⟨F.simplex i,F.cell i⟩
  have xh : position F w.val ∈ F.hull j ∩ F.hull i := ⟨in_hull F wj,in_hull F wi⟩
  have ph : markedPoint F M w.val ∈ F.hull j ∩ F.hull i := ⟨marked_in_hull F M wj pos,marked_in_hull F M wi pos⟩
  exact derivative_on_chord ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)) xh ph xh
    ((C.smooth a _ xh.1).differentiableAt (by simp)).hasFDerivAt
    ((C.smooth b _ xh.2).differentiableAt (by simp)).hasFDerivAt
    (fun y hy => (C.agrees a hy.1).symm.trans (C.agrees b hy.2))

theorem velocity_continuous : ContinuousOn (velocity F C M) {w : body F.faces | 0 < mass M w.val} := by
  intro w hw V hV
  have pos : 0 < mass M w.val := hw
  have cx : Continuous (fun u : body F.faces => position F u.val) :=
    (position_continuous F).comp continuous_subtype_val
  have proj := (continuousOn_project M).continuousAt ((isOpen_lt continuous_const (continuous_mass M)).mem_nhds pos)
  have cp : ContinuousAt (fun u : body F.faces => markedPoint F M u.val) w :=
    (position_continuous F).continuousAt.comp (proj.comp (x := w) continuousAt_subtype_val)
  have valid (i : ι) : ∀ᶠ u : body F.faces in 𝓝 w, w.val ∈ face (F.lifts i) →
      fderiv ℝ (C.branch ⟨F.simplex i,F.cell i⟩) (position F u.val)
        (markedPoint F M u.val-position F u.val) ∈ V := by
    by_cases wi : w.val ∈ face (F.lifts i)
    · have d := (C.smooth ⟨F.simplex i,F.cell i⟩ _ (in_hull F wi)).continuousAt_fderiv (by simp)
      have h := (d.comp (x := w) cx.continuousAt).clm_apply (cp.sub cx.continuousAt)
      filter_upwards [h ((velocity_on F C M w i wi pos) ▸ hV)] with u hu _
      exact hu
    · exact .of_forall fun _ h => (wi h).elim
  change ∀ᶠ u in 𝓝[{z : body F.faces | 0 < mass M z.val}] w, velocity F C M u ∈ V
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_incident F w),
    mem_nhdsWithin_of_mem_nhds (eventually_all.mpr valid)] with u hu inc forms
  obtain ⟨i,wi⟩ := has_carrier F u
  rw [velocity_on F C M u i wi hu]
  exact forms i (inc i wi)

/-- Affine expression for the total marked mass in each projected cell.
Only the lifted vertices in that cell enter the expression. -/
theorem affine_mass (i : ι) :
    ∃ W : R3 →ᵃ[ℝ] ℝ, ∀ w ∈ face (F.lifts i), W (position F w) = mass M w := by
  obtain ⟨A,eq⟩ := affine_inverse_on_face (F.independent i)
  let l : (F.vertices → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ M, LinearMap.proj j
  refine ⟨l.toAffineMap.comp A,fun w hw => ?_⟩
  change l (A (evaluate F.pos w)) = _
  rw [eq w hw]
  simp [l,mass,LinearMap.sum_apply]

theorem chord_slope (w : body F.faces) (i : ι) (wi : w.val ∈ face (F.lifts i))
    (pos : 0 < mass M w.val) (W : R3 →ᵃ[ℝ] ℝ)
    (val : ∀ u ∈ face (F.lifts i), W (position F u) = mass M u)
    {H : R3 → ℝ} (sm : DifferentiableAt ℝ H (χ (position F w.val)))
    (germ : H ∘ χ =ᶠ[𝓝[F.hull i] (position F w.val)] W) :
    fderiv ℝ H (χ (position F w.val)) (velocity F C M w) = 1-mass M w.val := by
  let s : T.faces := ⟨F.simplex i,F.cell i⟩
  let x := position F w.val
  have hx : x ∈ F.hull i := in_hull F wi
  have hm := project_mem wi pos
  have hp := marked_in_hull F M wi pos
  let Wc : R3 →ᴬ[ℝ] ℝ := ⟨W,W.continuous_of_finiteDimensional⟩
  have eq : H ∘ C.branch s =ᶠ[𝓝[F.hull i] x] Wc := by
    filter_upwards [self_mem_nhdsWithin,germ] with y hy e
    exact (congrArg H (C.agrees s hy).symm).trans e
  have deriv := (show HasFDerivAt H (fderiv ℝ H (χ x)) (C.branch s x) from
    C.agrees s hx ▸ sm.hasFDerivAt).comp x ((C.smooth s x hx).differentiableAt (by simp)).hasFDerivAt
  have chord := derivative_on_chord_of_germ (convex_convexHull ℝ _) hx hp hx deriv Wc.hasFDerivAt eq
  rw [velocity_on F C M w i wi pos]
  change fderiv ℝ H (χ x) (fderiv ℝ (C.branch s) x (markedPoint F M w.val-x)) = W.linear (markedPoint F M w.val-x) at chord
  refine chord.trans ((W.linear_apply_vsub (markedPoint F M w.val) x).trans ?_)
  exact congrArg₂ (· - ·) ((val _ (face_mono Finset.inter_subset_left hm)).trans
    (mass_of_face (face_mono Finset.inter_subset_right hm))) (val _ wi)

/-- The velocity is tangent to a physical level whenever one of the incident
lifted simplices is contained in that level. -/
theorem chord_tangent (w : body F.faces) (i : ι) (wi : w.val ∈ face (F.lifts i))
    (pos : 0 < mass M w.val) (ρ : R3 → ℝ) (sm : DifferentiableAt ℝ ρ (χ (position F w.val)))
    (level : ∀ y ∈ F.hull i, ρ (χ y) = 0) :
    fderiv ℝ ρ (χ (position F w.val)) (velocity F C M w) = 0 := by
  let s : T.faces := ⟨F.simplex i,F.cell i⟩
  have hx := in_hull F wi
  rw [velocity_on F C M w i wi pos]
  have deriv := (show HasFDerivAt ρ (fderiv ℝ ρ (χ (position F w.val))) (C.branch s (position F w.val)) from
    C.agrees s hx ▸ sm.hasFDerivAt).comp _ ((C.smooth s _ hx).differentiableAt (by simp)).hasFDerivAt
  exact derivative_on_chord (convex_convexHull ℝ _) hx (marked_in_hull F M wi pos) hx deriv
    (hasFDerivAt_const (0:ℝ) _) (fun y hy => (congrArg ρ (C.agrees s hy).symm).trans (level y hy))

end RealizedRadial
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
