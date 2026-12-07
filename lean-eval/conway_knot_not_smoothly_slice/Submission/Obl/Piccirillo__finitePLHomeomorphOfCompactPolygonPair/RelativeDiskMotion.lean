import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.LocalizedRounding

open Set Function Metric LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- A continuous family of smooth knots in the C¹ topology is projected. -/
theorem projected_of_knot_family (J : unitInterval → Knot)
    (c : Continuous (fun p : unitInterval × ℝ => (J p.1).curve p.2))
    (d : Continuous (fun p : unitInterval × ℝ => deriv (J p.1).curve p.2)) :
    ProjectedFamily (fun t s => (J t).curve s) :=
  projectedFamily_of_regular (F := fun t => (J t).curve) (v := fun t => deriv (J t).curve) c d
    (fun t s => ((J t).smooth.differentiable (by simp) s).hasDerivAt)
    (fun t s => (J t).immersion s) (fun t => (J t).periodic) (fun t => (J t).injOn)

/-- Relative finite PL disk with its full square boundary parametrized
by an embedding of the plane with finitely many affine formulas. -/
def HasPolyhedralDiskIn (P : PLKnot) (W : Set R3) : Prop :=
  ∃ D : (ℝ × ℝ) → R3, Continuous D ∧ Injective D ∧
    (∃ E : Finset ((ℝ × ℝ) →ᵃ[ℝ] R3), ∀ x, ∃ T ∈ E, D x = T x) ∧
    MapsTo D parameterSquare W ∧ D '' frontier parameterSquare = P.image

/-- Compose localized polygon rounding, an independently parametrized
returned-rim motion, and an embedded smooth disk. Only the two endpoint
images of the smooth knot motion need to match. -/
theorem disk_of_moving_smooth_boundary (P : PLKnot) {F : unitInterval → ℝ → R3}
    (family : ProjectedFamily F) (start : F 0 = parameter P)
    (J : unitInterval → Knot)
    (c : Continuous (fun p : unitInterval × ℝ => (J p.1).curve p.2))
    (d : Continuous (fun p : unitInterval × ℝ => deriv (J p.1).curve p.2))
    (join : range (J 1).curve = range (F 1)) (f : ℂ → R3)
    {V : Set ℂ} {W : Set R3} (oV : IsOpen V) (dom : closedBall 0 1 ⊆ V)
    (sf : ContDiffOn ℝ ∞ f V) (fi : InjOn f (closedBall 0 1))
    (reg : ∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x)) (ow : IsOpen W)
    (track : MapsTo f (closedBall 0 1) W) (inside : ∀ t s, F t s ∈ W)
    (swept : ∀ t s, (J t).curve s ∈ W)
    (rim : range (fun s => f (diskCircle s)) = range (J 0).curve) :
    HasPolyhedralDiskIn P W := by
  have cf := family.match_samples_in_open ow inside (J 1).smooth.continuous
    (J 1).periodic (J 1).injOn join
  let G (t : unitInterval) := (J (unitInterval.symm t)).curve
  have gF : ProjectedFamily G := (projected_of_knot_family J c d).reparam _
    unitInterval.continuous_symm (fun _ s => s) continuous_snd (fun _ => strictMono_id) (fun _ _ => rfl)
  have circ (s : ℝ) : diskCircle s ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr (diskCircle_norm s).le
  have p₀ : G 0 = (J 1).curve := by simp [G]
  have p₁ : G 1 = (J 0).curve := by simp [G]
  have cg := gF.match_samples_in_open ow (fun t s => swept (unitInterval.symm t) s)
    (sf.continuousOn.comp_continuous diskCircle_smooth.continuous (fun s => dom (circ s)))
    (fun s => congrArg f (diskCircle_periodic s))
    (fun s hs z hz eq => diskCircle_injective hs hz (fi (circ s) (circ z) eq)) (p₁ ▸ rim)
  rw [start] at cf
  rw [p₀] at cg
  obtain ⟨g,a,A,hg,off,ia,boundary,inner⟩ := finitePL_square_of_sampled_rim P f oV dom sf fi reg ow track (cf.trans cg)
  exact embedded_square_of_finitePL P hg off ia boundary inner

/-- One support-controlled rounding works for every later disk, every
choice of its boundary clock, and every rim motion inside the open set. -/
theorem polygon_disk_in_of_smooth_motion (P : PLKnot) (simple : P.IsSimple) {W : Set R3}
    (ow : IsOpen W) (pw : P.image ⊆ W) :
    ∃ (J : Knot) (H : TopAmbientIsotopy) (K : Set R3),
      IsCompact K ∧ K ⊆ W ∧ EqOn (H.H 1) id Kᶜ ∧
      (∀ s, H.H 1 (parameter P s) = J.curve s) ∧ P.HasSmoothRepresentative J ∧
      ∀ (f : ℂ → R3) (V : Set ℂ), IsOpen V → closedBall 0 1 ⊆ V →
        ContDiffOn ℝ ∞ f V → InjOn f (closedBall 0 1) →
        (∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x)) → MapsTo f (closedBall 0 1) W →
        ∀ M : unitInterval → Knot,
          Continuous (fun p : unitInterval × ℝ => (M p.1).curve p.2) →
          Continuous (fun p : unitInterval × ℝ => deriv (M p.1).curve p.2) →
          range (M 0).curve = f '' sphere (0:ℂ) 1 → range (M 1).curve = range J.curve →
          (∀ t s, (M t).curve s ∈ W) → HasPolyhedralDiskIn P W := by
  obtain ⟨K,ck,kw,d,hd,round⟩ := compactly_supported_rounding P simple ow pw
  let φ : ContDiffBump (0 : ℝ) := ⟨d/4,d/2,by positivity,by linarith⟩
  obtain ⟨J,H,j,off,move,_,rep,cf,slices,inside,a,ha,secants⟩ := round φ (half_lt_self hd)
  refine ⟨J,H,K,ck,kw,off,move,rep,fun f V oV dom sf fi reg track M c diff rim last swept => ?_⟩
  apply disk_of_moving_smooth_boundary P (ProjectedFamily.of_secants cf slices ha secants)
    (roundingPath_zero ..) M c diff (last.trans (congrArg range ((roundingPath_one ..).trans j.symm)).symm)
    f oV dom sf fi reg ow track (fun t s => kw (interior_subset (inside t s))) swept
  exact (range_comp f diskCircle).trans ((congrArg (f '' ·) diskCircle_range).trans rim.symm)

/-- Choose one rounding of a marked polygon. Any smooth spanning disk
whose rim moves to that rounding yields a piecewise affine spanning disk
for the original polygon. -/
theorem polygon_disk_of_smooth_motion (P : PLKnot) (simple : P.IsSimple) :
    ∃ J : Knot, P.HasSmoothRepresentative J ∧ ∀ (f : ℂ → R3) (V : Set ℂ),
      IsOpen V → closedBall 0 1 ⊆ V → ContDiffOn ℝ ∞ f V → InjOn f (closedBall 0 1) →
      (∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x)) →
      SmoothMotion (f '' sphere (0:ℂ) 1) (range J.curve) → HasPolyhedralDiskIn P univ := by
  obtain ⟨J,F,rep,pF,p₀,p₁⟩ := polygon_rounding_family P simple
  refine ⟨J,rep,fun f V oV dom sf fi reg motion => ?_⟩
  obtain ⟨G,c,d,beginning,ending⟩ := motion
  apply disk_of_moving_smooth_boundary P pF p₀ G c d (p₁ ▸ ending) f oV dom sf fi reg
    isOpen_univ (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  exact (range_comp f diskCircle).trans (((congrArg (f '' ·) diskCircle_range).trans beginning.symm))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
