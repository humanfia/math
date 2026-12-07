import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepArcs
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.PolyArcRealize

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set LeanEval.KnotTheory
open Schoenflies (Plane IsArcBetween IsPolygonal)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc side)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid (pack lift)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
  (isPolyArcCarrier_of_isPolygonal PolyArc.prefixCarrier_zero PolyArc.prefixCarrier_succ PolyArc.mem_prefixCarrier_iff)

private noncomputable def planeRead : R3 →ᵃ[ℝ] Plane := AffineMap.fst.comp pack.symm.toAffineEquiv.toAffineMap

private theorem planeRead_lift (x : Plane) : planeRead (lift x) = x :=
  congrArg Prod.fst (pack.symm_apply_apply (x,1))

/-- The image of a straight planar chord under an injective finite-affine
spatial map is a spatial polygonal arc, in the triangle-move representation. -/
theorem chord_image {a b : Plane} (ne : a ≠ b) {f : Plane → R3}
    (cf : ContinuousOn f (segment ℝ a b)) (inj : InjOn f (segment ℝ a b))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (sel : ∀ x ∈ segment ℝ a b, ∃ L ∈ F, f x = L x) :
    PolyArc (f a) (f b) (f '' segment ℝ a b) := by
  classical
  let U := lift '' segment ℝ a b
  have maps : MapsTo planeRead U (segment ℝ a b) := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [planeRead_lift] using hx
  have ii : InjOn planeRead U := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg lift (by simpa only [planeRead_lift] using eq)
  have imageChord : lift '' segment ℝ a b = segment ℝ (lift a) (lift b) := by
    rw [← convexHull_pair,lift.image_convexHull,image_pair,convexHull_pair]
  have sub : side (lift a) (lift b) ⊆ U := imageChord.ge
  have neq : lift a ≠ lift b := fun eq => ne (by simpa only [planeRead_lift] using congrArg planeRead eq)
  have res := DiskSweep.arc_of_formula_selection (cf.comp planeRead.continuous_of_finiteDimensional.continuousOn maps)
    (inj.comp ii maps) (F.image fun L => L.comp planeRead) (fun x hx => by
      obtain ⟨L,hL,eq⟩ := sel _ (maps hx)
      exact ⟨_,Finset.mem_image_of_mem _ hL,eq⟩) neq sub
  change PolyArc (f (planeRead (lift a))) (f (planeRead (lift b)))
    ((f ∘ planeRead) '' segment ℝ (lift a) (lift b)) at res
  rw [planeRead_lift,planeRead_lift,← imageChord,image_image] at res
  simpa only [Function.comp_apply,planeRead_lift] using res

/-- Any simple planar polygonal arc has a spatial polygonal image under a
finite-affine chart, including on domains with empty planar interior. -/
theorem polygonal_arc_image {S : Set Plane} {a b : Plane} (arc : IsArcBetween S a b)
    (poly : IsPolygonal S) {f : Plane → R3} (cf : ContinuousOn f S) (inj : InjOn f S)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (sel : ∀ x ∈ S, ∃ L ∈ F, f x = L x) :
    PolyArc (f a) (f b) (f '' S) := by
  obtain ⟨n,A,rfl,rfl,rfl⟩ := isPolyArcCarrier_of_isPolygonal arc poly
  have es (i : ℕ) (hi : i ≤ n) : A.edge i ⊆ A.carrier := fun _ hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have edge (i : ℕ) (hi : i ≤ n) :
      PolyArc (f (A.vertex i)) (f (A.vertex (i+1))) (f '' A.edge i) :=
    chord_image A.vertex_ne (cf.mono (es i hi)) (inj.mono (es i hi)) F (fun x hx => sel x (es i hi hx))
  have firstEdges (k : ℕ) : k ≤ n → PolyArc (f (A.vertex 0)) (f (A.vertex (k+1))) (f '' A.prefixCarrier k) := by
    induction k with
    | zero => intro _; rw [PolyArc.prefixCarrier_zero]; exact edge 0 (Nat.zero_le _)
    | succ k ih =>
      intro hk
      rw [PolyArc.prefixCarrier_succ,image_union]
      apply (ih (by omega)).join (edge _ hk)
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      have sub : A.prefixCarrier k ⊆ A.carrier := by
        intro z hz
        obtain ⟨i,hi,hz⟩ := PolyArc.mem_prefixCarrier_iff.mp hz
        exact es i (by omega) hz
      have yx := inj (es _ hk hy) (sub hx) eq
      exact congrArg f (A.prefixCarrier_meet hk x hx (yx ▸ hy))
  exact firstEdges n (le_refl _)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
