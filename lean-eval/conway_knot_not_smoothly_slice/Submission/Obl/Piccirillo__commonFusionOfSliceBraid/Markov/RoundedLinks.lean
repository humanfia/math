import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.RoundingMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinkConvolution

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.ProjectedCurveSmoothing Lib.KnotMotion Lib.OrientedPolygonMoves
open Piccirillo__inscribedPolygonRoundings (parameter_continuous parameter_periodic)
open Piccirillo__projectVertexStep (RegularParameter regularParameter_of_simple range_polygon_parameter)
open Piccirillo__traceOfKirbyReductions (link_isotopy_to_convolution separated_convolution_blends)
open scoped Topology unitInterval
noncomputable section

/-- A compatible smooth rounding of every component, with both a simultaneous
oriented ambient identification and finite PL comparison of fine samples. -/
structure Rounded {ι : Type*} (P : ι → PLKnot) (J : ι → Knot) : Prop where
  disjoint : Pairwise fun i j => Disjoint (range (J i).curve) (range (J j).curve)
  samples : SampleRelated (fun i => loop (P i)) (fun i => unitClock (J i).curve)
  ambient : ∃ H : TopAmbientIsotopy, ∀ i s, H.H 1 (loop (P i) s) = unitClock (J i).curve s

theorem rounded_links {ι : Type} [Fintype ι] (P : ι → PLKnot) (simple : ∀ i, (P i).IsSimple)
    (apart : Pairwise fun i j => Disjoint (P i).image (P j).image) :
    ∃ r > (0:ℝ), ∀ φ : ContDiffBump (0:ℝ), φ.rOut ≤ r →
      ∃ J : ι → Knot, (∀ i, (J i).curve = mollify φ (parameter (P i))) ∧ Rounded P J := by
  classical
  let f (i : ι) := parameter (P i)
  have reg (i : ι) : RegularParameter (f i) := regularParameter_of_simple _ (simple i)
  have dis : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j ne
    simpa only [f,range_polygon_parameter] using apart ne
  obtain ⟨a,ap,iso⟩ := link_isotopy_to_convolution f reg dis
  choose b bp blend_ok using fun i => rounding_motion (P i) (simple i)
  choose c cp make using fun i => smooth_roundings_of_projected (q := fun _ : Unit => f i)
    ((parameter_continuous (P i)).comp continuous_snd) (fun _ => parameter_periodic (P i))
    (fun _ => (reg i).inj) (projected_parameter _ (simple i)).2
  let pairs := {p : ι × ι // p.1 ≠ p.2}
  choose d dp sep using fun p : pairs => separated_convolution_blends (reg p.1.1) (reg p.1.2) (dis p.2)
  obtain ⟨s,sp,sb⟩ := common_positive_radius (fun i => min (b i) (c i)) (fun i => lt_min (bp i) (cp i))
  obtain ⟨u,up,ud⟩ := common_positive_radius d dp
  refine ⟨min a (min s u),lt_min ap (lt_min sp up),fun φ size => ?_⟩
  obtain ⟨sa,su⟩ := le_min_iff.mp size
  obtain ⟨ss,small⟩ := le_min_iff.mp su
  choose J hJ _ _ using fun i => make i φ (ss.trans ((sb i).trans (min_le_right ..)))
  let K (i : ι) := J i ()
  have eq (i : ι) : (K i).curve = mollify φ (f i) := hJ i ()
  let g (v : I) (i : ι) := blend v (f i) (mollify φ (f i))
  have blend_dis (v : I) : Pairwise fun i j => Disjoint (range (g v i)) (range (g v j)) :=
    fun i j ne => sep (⟨(i,j),ne⟩ : pairs) φ (small.trans (ud _)) v v
  have initial (i : ι) : g 0 i = f i := by funext t; simp [g,blend]
  have final (i : ι) : g 1 i = (K i).curve := by funext t; simp [g,blend,eq]
  have smooth (i : ι) := mollify_smooth φ (parameter_continuous (P i))
  have cont (i : ι) : Continuous (fun z : I × ℝ => g z.1 i z.2) := by
    have cf := (reg i).cont.comp (continuous_snd (X := I))
    have cg := (smooth i).continuous.comp (continuous_snd (X := I))
    exact cf.add ((continuous_subtype_val.comp continuous_fst).smul (cg.sub cf))
  have ok (i : ι) := blend_ok i φ (ss.trans ((sb i).trans (min_le_left ..)))
  have rel := sample_related_of_period_family g cont
    (fun v i => blend_periodic (reg i).per (mollify_periodic φ (reg i).per) v)
    (fun v i => (ok i).1 v) (fun v i j => @blend_dis v i j) (fun i => (ok i).2) 0 1
  obtain ⟨H,action⟩ := iso φ sa
  refine ⟨K,eq,fun i j ne => ?_,?_,⟨H,fun i t => ?_⟩⟩
  · simpa only [final] using (show Disjoint (range (g 1 i)) (range (g 1 j)) from blend_dis 1 ne)
  · simpa only [initial,final,f,unitClock_parameter] using rel
  · have h := action i (t*period)
    change H.H 1 (unitClock (parameter (P i)) t) = unitClock (mollify φ (f i)) t at h
    simpa only [unitClock_parameter,eq] using h

/-- Smooth comparisons between compatible roundings give finite PL comparisons
of the original polygons, including different numbers and positions of corners. -/
theorem matches_of_rounded_motion {ι : Type} [Fintype ι] {P Q : ι → PLKnot}
    (J : I → ι → Knot) (hp : Rounded P (J 0)) (hq : Rounded Q (J 1))
    (value : ∀ i, Continuous (fun z : I × ℝ => (J z.1 i).curve z.2))
    (vel : ∀ i, Continuous (fun z : I × ℝ => deriv (J z.1 i).curve z.2))
    (apart : ∀ a, Pairwise fun i j => Disjoint (range (J a i).curve) (range (J a j).curve)) :
    Matches P Q :=
  ((hp.samples.trans (sample_related_of_smooth_family J value vel (fun t i j => @apart t i j) 0 1)).trans hq.samples.symm).polygons

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
