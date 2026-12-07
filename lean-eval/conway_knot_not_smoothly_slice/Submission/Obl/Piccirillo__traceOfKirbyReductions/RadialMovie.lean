import Submission.Obl.Piccirillo__traceOfKirbyReductions.RadialCuffs
import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetMovie
import Submission.Obl.Piccirillo__traceOfKirbyReductions.ImmersedCurves

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyPants Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants (cuffPlane cuffCenter cuffRadius base middleWindow cuff_knot)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (direction_smooth)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (RegularAt regularAt_of_leftInverse)
open scoped Topology ContDiff unitInterval

noncomputable section

theorem smooth_radial_rounds (e : RealPlane ≃ₜ RealPlane) (se : ContDiff ℝ ∞ e) (si : ContDiff ℝ ∞ e.symm)
    (k : (i : Fin 3) → PlanarClock (e '' (middleWindow i).rim))
    {red : ℝ → R3} (rr : RegularParameter red) (G : Plane → R3) (sG : ContDiff ℝ ∞ G)
    (iG : InjOn G base) (rG : ∀ x ∈ base, Injective (fderiv ℝ G x))
    (clear : Disjoint (G '' base) (range red)) :
    ∃ J : Fin 3 → Knot, (∀ i, range (J i).curve = G '' (cuffPlane i '' circle1)) ∧
      (Pairwise fun i j => Disjoint (range (J i).curve) (range (J j).curve)) ∧
      EquivalentRounds univ (Fin.cons red (fun i => G ∘ e.symm ∘ (k i).curve))
        (Fin.cons red (fun i => (J i).curve)) := by
  let δ (i : Fin 3) := e.symm ∘ (k i).curve
  have rim (i : Fin 3) : range (δ i) = (middleWindow i).rim := by
    change range (⇑e.symm ∘ (k i).curve) = _
    rw [range_comp,(k i).image]; exact e.symm_image_image _
  have inside (i : Fin 3) (s) : δ i s ∈ (middleWindow i).rim := (rim i).le (mem_range_self s)
  have smoothC (i : Fin 3) (s) : ContDiffAt ℝ ∞ (onCircle i) (δ i s) := by
    have hd := direction_smooth (radial_pos (inside i s))
    have sc : ContDiff ℝ ∞ (cuffPlane i) := by unfold cuffPlane; fun_prop
    have D : ContDiffAt ℝ ∞ (fun x : Plane => x-cuffCenter i) (δ i s) := contDiffAt_id.sub contDiffAt_const
    change ContDiffAt ℝ ∞ (cuffPlane i ∘ (Submission.Obl.Piccirillo__existsCollaredSliceDisk.direction ∘ fun x : Plane => x-cuffCenter i)) (δ i s)
    exact sc.contDiffAt.comp _ (hd.comp (f := fun x : Plane => x-cuffCenter i) (δ i s) D)
  have cδ (i : Fin 3) : Continuous (δ i) := e.symm.continuous.comp (k i).cont
  have pδ (i : Fin 3) : Periodic (δ i) period := (k i).per.comp e.symm
  have sideδ (i : Fin 3) : SmoothSides (fun z : ℝ × ℝ => δ i z.2) :=
    (k i).straight.smoothSides.comp (si.of_le (by simp))
  have invR (x : Plane) : RegularAt e.symm x := regularAt_of_leftInverse (g := ⇑e) si.contDiffAt
    (se.differentiable (by simp) _) (Eventually.of_forall e.right_inv)
  have lδ (i : Fin 3) : LowerChords (δ i) := (k i).lower.map_immersion (k i).cont e.symm
    (fun _ => si.contDiffAt) (fun _ => (invR _).inj)
  let B (i : Fin 3) (z : ℝ × ℝ) := radialStep i z.1 (δ i z.2)
  let F (i : Fin 3) := G ∘ B i
  have sidesB (i) : SmoothSides (B i) := (sideδ i).lerp
    ((sideδ i).comp_at (onCircle i) (fun _ s => (smoothC i s).of_le (by simp)))
  have cB (i) : Continuous (B i) := by
    have cd := (cδ i).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have atC : Continuous (onCircle i ∘ δ i) := continuous_iff_continuousAt.mpr
      (fun s => (smoothC i s).continuousAt.comp (cδ i).continuousAt)
    have cC := atC.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    exact cd.add (continuous_fst.smul (cC.sub cd))
  have Bb (t : I) (i : Fin 3) (s) : B i (t,s) ∈ base := radial_mem_base t (inside i s)
  have co (t : I) (i : Fin 3) : LowerChords (fun s => F i (t,s)) := by
    have low : LowerChords (fun s => B i (t,s)) := (lδ i).of_domination (fun s =>
      ⟨1,zero_lt_one,10,by norm_num,fun x _ y _ => radial_lower t (inside i x) (inside i y)⟩)
    exact low.map_immersion ((cB i).comp (continuous_const.prodMk continuous_id)) G
      (fun _ => sG.contDiffAt) (fun s => rG _ (Bb t i s))
  have monotoneB (t : I) (i : Fin 3) : InjOn (fun s => F i (t,s)) (Ico 0 period) := by
    intro x hx y hy eq
    have same := iG (Bb t i x) (Bb t i y) eq
    have d := radial_lower t (inside i x) (inside i y)
    change radialStep i t (δ i x) = radialStep i t (δ i y) at same
    rw [same,dist_self,mul_zero] at d
    exact (k i).inj hx hy (e.symm.injective (dist_le_zero.mp d))
  have hd (t : I) (i : Fin 3) : Disjoint (range red) (range (fun s => F i (t,s))) := by
    apply clear.symm.mono_right
    rintro _ ⟨s,rfl⟩; exact ⟨_,Bb t i s,rfl⟩
  have apart (t : I) : Pairwise fun i j => Disjoint (range (fun s => F i (t,s))) (range (fun s => F j (t,s))) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    exact disjoint_left.mp (radial_apart t ne) (mem_image_of_mem _ (inside i x))
      ⟨_,inside j y,iG (Bb t j y) (Bb t i x) eq⟩
  obtain ⟨move,reg⟩ := rounded_cuff_movie rr F (fun i => (sG.continuous.comp (cB i)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun t i => (pδ i).comp (G ∘ radialStep i t)) monotoneB
    (fun i => (sidesB i).comp (sG.of_le (by simp))) co hd apart
  have start : (fun i s => F i (0,s)) = (fun i => G ∘ e.symm ∘ (k i).curve) := by
    funext i s; simp [F,B,radialStep,δ]
  have last (i : Fin 3) : range (fun s => F i (1,s)) = G '' (cuffPlane i '' circle1) := by
    have val : (fun s => F i (1,s)) = G ∘ onCircle i ∘ δ i := by funext s; simp [F,B,radialStep]
    rw [val,range_comp,range_comp,rim,onCircle_image]
  choose J im using fun i => cuff_knot G iG i (fun x hx => ⟨sG.contDiffAt,rG x hx⟩)
  have clocks := retime_link (Fin.cons red (fun i s => F i (1,s))) (Fin.cons red (fun i => (J i).curve))
    (Fin.cases rr (reg 1)) (Fin.cases rr fun i => regular_parameter_of_knot (J i))
    (Fin.cases rfl fun i => (last i).trans (im i).symm) (by
      have H := disjoint_cons (hd 1) (apart 1)
      have images (i : Fin 4) : range ((Fin.cons (α := fun _ => ℝ → R3) red (fun i s => F i (1,s))) i) =
          Fin.cons (α := fun _ => Set R3) (range red) (fun i => range (fun s => F i (1,s))) i :=
        Fin.cases rfl (fun _ => rfl) i
      intro i j ne; simpa only [images,show ((1 : I) : ℝ) = 1 by rfl] using H ne)
    isOpen_univ (fun _ => subset_univ _)
  refine ⟨J,im,?_,(start ▸ move).trans clocks⟩
  intro i j ne
  have a := apart 1 ne
  have eq (u : Fin 3) : range (fun s => F u (1,s)) = range (J u).curve := (last u).trans (im u).symm
  simpa only [show ((1 : I) : ℝ) = 1 by rfl,eq] using a

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
