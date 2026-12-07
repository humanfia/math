-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ResolveSeams.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ResolveSeams.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ResolveSeams.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ShiftInTube

/-! Removing a paired seam from a marked disk by its two opposite corner shifts. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ProjectedTube

open Set Function

noncomputable section

variable {X Y E V : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [AddCommGroup V] [Module ℝ V] {q : Y → E} {K P : Set Y} {ε r : ℝ}
  (T : ProjectedTube q K P ε)

/-- Select the quadrant according to which of the two switched seams
the source point belongs to. -/
def sideOf (H : Set X) (x : X) : Bool := by
  classical
  exact decide (x ∈ H)

def resolve (small : r ≤ ε) (H : Set X) (f : X → Y) (x : X) : Y :=
  T.shift small (sideOf H x) (f x)

theorem continuous_resolve [TopologicalSpace X] (small : r ≤ ε) (H : Set X) (f : X → Y) (cf : Continuous f)
    (closed : IsClosed P) (outer : ∀ y : P, y.val ∈ frontier P → r ≤ radial (T.chart.symm y).val.2)
    (separated : ∀ x ∈ frontier H, f x ∉ P) : Continuous (T.resolve small H f) := by
  classical
  have shape (x : X) : T.resolve small H f x =
      if x ∈ H then T.shift small true (f x) else T.shift small false (f x) := by
    by_cases hx : x ∈ H <;> simp [resolve,sideOf,hx]
  apply Continuous.congr _ (fun x => (shape x).symm)
  exact Continuous.if (fun x hx => (T.shift_out small true (separated x hx)).trans
    (T.shift_out small false (separated x hx)).symm)
    ((T.shift_continuous small true closed outer).comp cf) ((T.shift_continuous small false closed outer).comp cf)

theorem resolve_out (small : r ≤ ε) {H : Set X} {f : X → Y} {x : X} (h : f x ∉ P) :
    T.resolve small H f x = f x := T.shift_out small _ h

theorem resolve_range (small : r ≤ ε) (H : Set X) (f : X → Y) : range (T.resolve small H f) ⊆ range f ∪ P := by
  rintro _ ⟨x,rfl⟩
  by_cases h : f x ∈ P
  · exact Or.inr ((T.shift_mem_iff small _ _).mpr h)
  · exact Or.inl (T.resolve_out small h ▸ mem_range_self x)

theorem resolve_formulas (small : r ≤ ε) (H : Set X) (f : X → Y) (parameter : X → V)
    (old : ∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ M ∈ F, q (f x) = M (parameter x)) :
    ∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ M ∈ F, q (T.resolve small H f x) = M (parameter x) := by
  classical
  choose G hG using T.shift_physical_formulas small
  obtain ⟨F,old⟩ := old
  refine ⟨Finset.image₂ AffineMap.comp (Finset.univ.biUnion G) F,fun x => ?_⟩
  obtain ⟨B,hB,select⟩ := old x
  obtain ⟨A,hA,finish⟩ := hG (sideOf H x) (f x)
  exact ⟨_,Finset.mem_image₂.mpr ⟨A,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hA⟩,B,hB,rfl⟩,
    finish.trans (congrArg A select)⟩

/-- An old point in the tube lies on one of the two switched, adjacent
pairs of rays before their vertices are beveled. -/
def OnRays (H : Set X) (f : X → Y) : Prop :=
  ∀ x (hx : f x ∈ P), ∃ t : ℝ, (T.chart.symm ⟨f x,hx⟩).val.2 = crossingBranch 0 (sideOf H x) t

/-- Two resolved rays give the same output only at the same old point
with the same choice of quadrant. The two source parameters may lie in
different planar regions. -/
theorem shift_fiber_on_rays (small : r ≤ ε) (pos : 0 < r) (s t : Bool) (X₀ Y₀ : P)
    {u v : ℝ} (hu : (T.chart.symm X₀).val.2 = crossingBranch 0 s u)
    (hv : (T.chart.symm Y₀).val.2 = crossingBranch 0 t v)
    (eq : T.shift small s X₀.val = T.shift small t Y₀.val) : X₀ = Y₀ ∧ s = t := by
  let a := T.chart.symm X₀
  let b := T.chart.symm Y₀
  have se : T.shiftWithin small s X₀ = T.shiftWithin small t Y₀ :=
    Subtype.ext ((T.shift_in small _ X₀).symm.trans (eq.trans (T.shift_in small _ Y₀)))
  have mark := T.chart.injective se
  have base := congrArg (fun z : K ×ˢ SpatialPrism.square ε => z.val.1) mark
  change a.val.1 = b.val.1 at base
  have uv : shiftCorner r s a.val.2 = shiftCorner r t b.val.2 :=
    congrArg (fun z : K ×ˢ SpatialPrism.square ε => z.val.2) mark
  change a.val.2 = _ at hu
  change b.val.2 = _ at hv
  rw [hu,hv,shift_on_rays,shift_on_rays] at uv
  have both : (s,u) = (t,v) := branch_injective pos uv
  have horizontal : a.val.2 = b.val.2 :=
    hu.trans ((congrArg (fun z : Bool × ℝ => crossingBranch 0 z.1 z.2) both).trans hv.symm)
  have same : X₀ = Y₀ := T.chart.symm.injective (Subtype.ext (Prod.ext base horizontal))
  exact ⟨same,congrArg Prod.fst both⟩

/-- The transverse bevel separates all collisions in the whole tube.
Every other coincidence is an unchanged coincidence of the old map. -/
theorem resolve_coincidences (small : r ≤ ε) (pos : 0 < r) (H : Set X) (f : X → Y)
    (rays : T.OnRays H f)
    (distinct : ∀ x y, f x ∈ P → f x = f y → sideOf H x = sideOf H y → x = y)
    (x y : X) : T.resolve small H f x = T.resolve small H f y ↔
      x = y ∨ (f x ∉ P ∧ f x = f y) := by
  constructor
  · intro eq
    by_cases inside : f x ∈ P
    · have rin : T.resolve small H f y ∈ P := eq ▸ (T.shift_mem_iff small _ _).mpr inside
      have hiy := (T.shift_mem_iff small _ _).mp rin
      obtain ⟨u,hu⟩ := rays x inside
      obtain ⟨v,hv⟩ := rays y hiy
      obtain ⟨same,label⟩ := T.shift_fiber_on_rays small pos (sideOf H x) (sideOf H y)
        ⟨f x,inside⟩ ⟨f y,hiy⟩ hu hv eq
      exact Or.inl (distinct x y inside (congrArg Subtype.val same) label)
    · have other : f y ∉ P := by
        intro hy
        have iny : T.resolve small H f y ∈ P := (T.shift_mem_iff small (sideOf H y) (f y)).mpr hy
        have inx : T.resolve small H f x ∈ P := eq ▸ iny
        exact inside ((T.shift_mem_iff small (sideOf H x) (f x)).mp inx)
      exact Or.inr ⟨inside,(T.resolve_out small inside).symm.trans (eq.trans (T.resolve_out small other))⟩
  · rintro (rfl|⟨out,e⟩)
    · rfl
    · exact (T.resolve_out small out).trans (e.trans (T.resolve_out small (e ▸ out)).symm)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ProjectedTube
