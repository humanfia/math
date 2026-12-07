-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedCoordinates.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedLevel
import Submission.Lib.RoundTubeGeometry.Square
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart
import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Bidisk

/-! A spatial open chart from the round model to the tube of a smooth knot.
Every level of its radial coordinate agrees with the physical framed level. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.RoundTubeGeometry (polarChart normal normal_cont positive_base place normal_place phase_place)
open Submission.Obl.Piccirillo__normalSectionOfZeroFraming (radius_norm)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (mem_circle)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain tube_continuousOn)
open Submission.Obl.Piccirillo__placeDrillOnMeridianFiber (tube_injective)
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel (open_image open_chart)

private abbrev pairMap := Complex.equivRealProdCLM

private def encodeRound (p : Circle × ℂ) : Plane × Plane := (pairMap (p.1:ℂ),pairMap p.2)

private theorem continuous_encodeRound : Continuous encodeRound :=
  (pairMap.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (pairMap.continuous.comp continuous_snd)

private theorem encodeRound_inj : Injective encodeRound := by
  intro a b h
  exact Prod.ext (Subtype.ext (pairMap.injective (congrArg Prod.fst h)))
    (pairMap.injective (congrArg Prod.snd h))

def framedRead (x : R3) : Plane × Plane := encodeRound (polarChart.symm x)

theorem framedRead_angle (x : R3) : (framedRead x).1 ∈ circle1 := by
  apply mem_circle.mpr
  rw [radius_norm]
  change ‖pairMap.symm (pairMap ((polarChart.symm x).1:ℂ))‖ = 1
  rw [pairMap.symm_apply_apply]
  exact Circle.norm_coe _

theorem framedRead_radius (x : R3) : radius (framedRead x).2 = ‖normal x‖ := by
  rw [radius_norm]
  exact congrArg norm (pairMap.symm_apply_apply (normal x))

/-- The round model realizes every pair of physical coordinates whose normal
radius is less than one, and each such point has a unique pair. -/
theorem framedRead_realizes {u v : Plane} (hu : u ∈ circle1) (hv : radius v < 1) :
    ∃ x : R3, framedRead x = (u,v) ∧ ‖normal x‖ = radius v := by
  let a : Circle := ⟨pairMap.symm u,mem_sphere_zero_iff_norm.mpr ((radius_norm u).symm.trans (mem_circle.mp hu))⟩
  let b := pairMap.symm v
  have nb : ‖b‖ = radius v := (radius_norm v).symm
  have pos : 0 < 1+b.re := by linarith only [nb,hv,neg_abs_le b.re,Complex.abs_re_le_norm b]
  let x : R3 := place (a:ℂ) b
  have hx : polarChart.symm x = (a,b) := Prod.ext (phase_place a pos) (normal_place a pos.le)
  refine ⟨x,?_,?_⟩
  · unfold framedRead
    rw [hx]
    exact Prod.ext (pairMap.apply_symm_apply u) (pairMap.apply_symm_apply v)
  · exact (congrArg norm (normal_place a pos.le)).trans nb

def framedRoundDomain : Set R3 := {x | ‖normal x‖ < 1}

theorem framedRoundDomain_open : IsOpen framedRoundDomain := isOpen_lt normal_cont.norm continuous_const

private theorem framedRoundDomain_target : framedRoundDomain ⊆ polarChart.target :=
  fun x hx => positive_base (r := ‖normal x‖) le_rfl hx

/-- A continuous injective map between open subsets of three-space is the
restriction of an open partial homeomorphism. -/
theorem open_chart_of_injOn {V : Set R3} (ho : IsOpen V) (ne : V.Nonempty)
    {f : R3 → R3} (hc : ContinuousOn f V) (hi : InjOn f V) :
    ∃ c : OpenPartialHomeomorph R3 R3, c.source = V ∧ EqOn c f V := by
  have om : IsOpenMap (V.domRestrict f) := by
    intro A hA
    change IsOpen ((fun p : V => f p.val) '' A)
    rw [← image_image f Subtype.val A]
    have inside : Subtype.val '' A ⊆ V := fun _ ⟨p,_,he⟩ => he ▸ p.property
    exact open_image (ho.isOpenMap_subtype_val _ hA) (hc.mono inside) (hi.mono inside)
  have emb := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hc) (injOn_iff_injective.mp hi) om
  obtain ⟨c,hs,hv⟩ := open_chart emb.isEmbedding ho ne (Subset.rfl)
  exact ⟨c,hs,fun x hx => hv ⟨x,hx⟩⟩

theorem framed_round_chart {K : Knot} {t : Tube} (ht : IsZeroFraming K t) :
    ∃ c : OpenPartialHomeomorph R3 R3, c.source = framedRoundDomain ∧
      EqOn c (t ∘ framedRead) framedRoundDomain := by
  have hc : ContinuousOn framedRead framedRoundDomain := continuous_encodeRound.comp_continuousOn
    (polarChart.symm.continuousOn.mono framedRoundDomain_target)
  have maps : MapsTo framedRead framedRoundDomain tubeDomain := fun x hx =>
    ⟨framedRead_angle x,(framedRead_radius x).trans_lt (lt_trans hx (by norm_num : (1:ℝ) < 2))⟩
  have inj : InjOn framedRead framedRoundDomain := fun _ hx _ hy eq =>
    polarChart.symm.injOn (framedRoundDomain_target hx) (framedRoundDomain_target hy) (encodeRound_inj eq)
  have ne : framedRoundDomain.Nonempty := by
    let p : R3 := place ((1:Circle):ℂ) 0
    exact ⟨p,by change ‖normal (place ((1:Circle):ℂ) 0)‖ < 1; rw [normal_place (v:=0) 1 (by norm_num)]; norm_num⟩
  exact open_chart_of_injOn framedRoundDomain_open ne ((tube_continuousOn ht).comp hc maps)
    ((tube_injective ht).comp inj maps)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
