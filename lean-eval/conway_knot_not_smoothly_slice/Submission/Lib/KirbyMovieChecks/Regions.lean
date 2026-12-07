-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.AffineImages
import Submission.Lib.KirbyBands

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

namespace Region

variable {d : ℕ}

def singleton (p : Polyhedron d) : Region d := [p]

theorem singleton_points (p : Polyhedron d) : points (singleton p) = Polyhedron.points p := by
  ext; simp [points, singleton]

theorem append_points (r s : Region d) : points (r ++ s) = points r ∪ points s := by
  ext; simp [points, or_and_right, exists_or]

def removePoly (r : Region d) (p : Polyhedron d) : Region d :=
  r.flatMap (fun q => Polyhedron.subtract q p)

theorem removePoly_points (r : Region d) (p : Polyhedron d) :
    points (removePoly r p) = points r \ Polyhedron.points p := by
  ext x
  change (∃ q ∈ _, x ∈ _) ↔ (∃ q ∈ r, x ∈ Polyhedron.points q) ∧ _
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hvx, hpx⟩ := (Polyhedron.subtract_correct v p x).mp ⟨q, hq, hx⟩
    exact ⟨⟨v, hv, hvx⟩, hpx⟩
  · rintro ⟨⟨v,hv,hvx⟩, hp⟩
    obtain ⟨q, hq, hx⟩ := (Polyhedron.subtract_correct v p x).mpr ⟨hvx, hp⟩
    exact ⟨q, List.mem_flatMap.mpr ⟨v,hv,hq⟩, hx⟩

/-- Interpret a list of exact affine projections as a union of their images. -/
theorem evaluated_union {α : Type*} {l : List α} {toPoly : α → Option (Polyhedron d)}
    {S : α → Set (Fin d → ℚ)} (hf : ∀ a p, toPoly a = some p → Polyhedron.points p = S a)
    {r : Region d} (he : l.mapM toPoly = some r) (x : Fin d → ℚ) :
    x ∈ points r ↔ ∃ a ∈ l, x ∈ S a := by
  induction l generalizing r with
  | nil =>
    have hr : ([] : Region d) = r := Option.some.inj he
    simp [← hr, points]
  | cons a l ih =>
    rw [List.mapM_cons] at he
    cases ha : toPoly a with
    | none => simp [ha] at he
    | some p =>
      cases hl : l.mapM toPoly with
      | none => simp [ha,hl] at he
      | some s =>
        simp [ha,hl] at he
        subst r
        change (∃ q ∈ p :: s, x ∈ Polyhedron.points q) ↔ _
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, hf a p ha, ← ih hl]
        rfl

def loopRegion (l : Loop) : Option (Region 3) :=
  (edges l).mapM fun e => (Cell.edge e).poly

theorem loopRegion_correct {l : Loop} {r : Region 3} (h : loopRegion l = some r) :
    points r = locus l := by
  ext x
  exact evaluated_union (toPoly := fun e => (Cell.edge e).poly)
    (fun e _ hp => (Cell.poly_correct hp).trans (Cell.edge_points e)) h x

def separatedTest (r s : Region d) : Bool :=
  r.all fun p => s.all fun q => Constraint.refutes (p ++ q)

theorem disjoint_of_test {r s : Region d} (h : separatedTest r s = true) :
    Disjoint (points r) (points s) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
  apply Constraint.refutes_sound _ (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq) x
  change x ∈ Polyhedron.points (p ++ q)
  rw [Polyhedron.points_append]
  exact ⟨hpx,hqx⟩

end Region

/-- Identify the planar coordinates of a patch with a two-entry vector. -/
def planeVec (p : Plane) : Fin 2 → ℚ := ![p.1,p.2]

theorem planeVec_injective : Function.Injective planeVec := by
  intro a b h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

namespace Rectangles

private def box (s : SignTest) (x₀ x₁ y₀ y₁ : ℚ) : Polyhedron 2 :=
  [⟨s,-x₀,![1,0]⟩, ⟨s,x₁,![-1,0]⟩, ⟨s,-y₀,![0,1]⟩, ⟨s,y₁,![0,-1]⟩]

private theorem closed_box (x₀ x₁ y₀ y₁ : ℚ) (p : Plane) :
    planeVec p ∈ Polyhedron.points (box .nonnegative x₀ x₁ y₀ y₁) ↔
    p ∈ rectangle x₀ x₁ y₀ y₁ := by
  delta rectangle
  rw [Set.mem_prod]
  simp [Polyhedron.points, box, Constraint.Holds, Constraint.value, SignTest.holds,
    Fin.sum_univ_two, planeVec, Set.mem_Icc]
  grind

private theorem open_box (x₀ x₁ y₀ y₁ : ℚ) (p : Plane) :
    planeVec p ∈ Polyhedron.points (box .positive x₀ x₁ y₀ y₁) ↔
    p ∈ inside x₀ x₁ y₀ y₁ := by
  delta inside
  rw [Set.mem_prod]
  simp [Polyhedron.points, box, Constraint.Holds, Constraint.value, SignTest.holds,
    Fin.sum_univ_two, planeVec, Set.mem_Ioo]
  grind

def boundary (x₀ x₁ y₀ y₁ : ℚ) : Region 2 :=
  Region.removePoly (Region.singleton (box .nonnegative x₀ x₁ y₀ y₁)) (box .positive x₀ x₁ y₀ y₁)

theorem boundary_spec (x₀ x₁ y₀ y₁ : ℚ) (p : Plane) :
    planeVec p ∈ Region.points (boundary x₀ x₁ y₀ y₁) ↔ p ∈ rim x₀ x₁ y₀ y₁ := by
  delta rim
  simp only [boundary, Region.removePoly_points, Region.singleton_points, Set.mem_sdiff,
    closed_box, open_box]

def pantsRegion : Region 2 :=
  ((Region.singleton (box .nonnegative 0 5 0 3)).removePoly (box .positive 1 2 1 2)).removePoly
    (box .positive 3 4 1 2)

theorem pants_spec (p : Plane) : planeVec p ∈ Region.points pantsRegion ↔ p ∈ pants := by
  delta pants
  simp [pantsRegion, Region.removePoly_points, Region.singleton_points, closed_box, open_box,
    not_or, and_assoc]

end Rectangles
end Submission.Lib.KirbyMovieChecks
