-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PhysicalFaces.lean.
-- Adapted from o150/x0392 at 715ed45, PhysicalFaces.lean.
import Mathlib
import ChallengeDeps

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Interpolation of arbitrary vertex scalars detects affine independence of the vertex
positions. -/
theorem independent_of_interpolation (s : Finset R3) (p : R3 → R3)
    (interpolate : ∀ w : R3 → ℝ, ∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, A (p j) = w j) :
    AffineIndependent ℝ (fun i : s => p i) := by
  classical
  by_contra dep
  obtain ⟨I,z,hL,hR⟩ := Convex.radon_partition dep
  let w (x : R3) := if hx : x ∈ s then if (⟨x,hx⟩ : s) ∈ I then (0:ℝ) else 1 else 0
  obtain ⟨A,ha⟩ := interpolate w
  have left : EqOn A (AffineMap.const ℝ R3 0) ((fun i : s => p i) '' I) := by
    rintro _ ⟨i,hi,rfl⟩
    rw [ha _ i.2]
    simp [w,i.2,hi]
  have right : EqOn A (AffineMap.const ℝ R3 1) ((fun i : s => p i) '' Iᶜ) := by
    rintro _ ⟨i,hi,rfl⟩
    rw [ha _ i.2]
    simp [w,i.2,show i ∉ I from hi]
  have hl : A z = 0 := AffineMap.eqOn_affineSpan left (convexHull_subset_affineSpan _ hL)
  have hr : A z = 1 := AffineMap.eqOn_affineSpan right (convexHull_subset_affineSpan _ hR)
  linarith

/-- On two incident affine faces, a local immersion is injective across the entire pair.
A physical coincidence would persist along both radii from their common point. -/
theorem injective_on_incident {D H J : Set R3} (hd : H ⊆ D) (jd : J ⊆ D)
    (ch : Convex ℝ H) (cj : Convex ℝ J) {f : R3 → R3}
    (loc : IsLocallyInjective (D.domRestrict f)) (A B : R3 →ᵃ[ℝ] R3)
    (ah : EqOn f A H) (bj : EqOn f B J) {a : R3} (ha : a ∈ H ∩ J)
    {x y : R3} (hx : x ∈ H) (hy : y ∈ J) (eq : f x = f y) : x = y := by
  let u (t : unitInterval) : D := ⟨AffineMap.lineMap a x (t:ℝ),hd (ch.lineMap_mem ha.1 hx t.2)⟩
  let v (t : unitInterval) : D := ⟨AffineMap.lineMap a y (t:ℝ),jd (cj.lineMap_mem ha.2 hy t.2)⟩
  have cu : Continuous u := ((AffineMap.lineMap (k := ℝ) a x).continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _
  have cv : Continuous v := ((AffineMap.lineMap (k := ℝ) a y).continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _
  have same : D.domRestrict f ∘ u = D.domRestrict f ∘ v := by
    funext t
    change f (AffineMap.lineMap a x (t:ℝ)) = f (AffineMap.lineMap a y (t:ℝ))
    rw [ah (ch.lineMap_mem ha.1 hx t.2),bj (cj.lineMap_mem ha.2 hy t.2),A.apply_lineMap,B.apply_lineMap,
      ← ah ha.1,← bj ha.2,← ah hx,← bj hy,eq]
  have uv := (T2Space.isSeparatedMap (D.domRestrict f)).eq_of_comp_eq loc cu cv same 0
    (Subtype.ext (by simp [u,v]))
  simpa [u,v] using congrArg Subtype.val (congrFun uv 1)

/-- Disjoint subfaces of an independent family have disjoint convex images. -/
theorem disjoint_small_images {s t : Finset R3} (p : R3 → R3)
    (ind : AffineIndependent ℝ (fun i : ↥(s ∪ t) => p i)) (hs : Disjoint s t) :
    Disjoint (convexHull ℝ (p '' (s : Set R3))) (convexHull ℝ (p '' (t : Set R3))) := by
  classical
  let V := s ∪ t
  let S : Set V := {i | i.val ∈ s}
  let T : Set V := {i | i.val ∈ t}
  have image (r : Finset R3) (sub : r ⊆ V) :
      (fun i : V => p i) '' {i : V | i.val ∈ r} = p '' (r : Set R3) := by
    ext x
    exact ⟨fun ⟨i,hi,he⟩ => ⟨i.val,hi,he⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,sub hi⟩,hi,he⟩⟩
  apply Set.disjoint_left.mpr
  intro z hz hw
  rw [← image s Finset.subset_union_left] at hz
  rw [← image t Finset.subset_union_right] at hw
  obtain ⟨i,hi,hj⟩ := ind.exists_mem_inter_of_exists_mem_inter_affineSpan
    (convexHull_subset_affineSpan _ hz) (convexHull_subset_affineSpan _ hw)
  exact Finset.disjoint_left.mp hs hi hj

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
