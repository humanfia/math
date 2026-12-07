import Submission.Lib.TubeGerms
import Submission.Lib.KirbyReparam
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Transport
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.CollarMotion

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MarkedHandles hiding Plane
open Submission.Lib.PantsBlock (Tube Admissible Charts)
open Submission.Lib.MeridianModels (narrow)
open Submission.Lib.TubeGerms
open Submission.Lib.KirbyStage (attach_mem_tubeImage HandleDomain)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
  (circle_compact direction direction_mem mem_circle radius_smul radius_zero)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeImage_closed)
open scoped ContDiff

noncomputable section

/-- The two supported extensions agree parametrically at the intermediate tube. -/
theorem match_through {K W : Set R3} {v m s : Tube} (oW : IsOpen W) (kw : K ⊆ W)
    (p : Nonempty (GermPath K v m)) (q : Nonempty (GermPath K m s)) :
    Nonempty (CollarMatch W v s) := by
  obtain ⟨d⟩ := collar_match_of_path p.some oW kw
  obtain ⟨e⟩ := collar_match_of_path q.some oW kw
  refine ⟨⟨d.map.trans e.map, e.smooth.comp d.smooth, d.smooth_inv.comp e.smooth_inv,
    fun x => (e.height _).trans (d.height x), ?_, min d.width e.width,
    lt_min d.positive e.positive, ?_⟩⟩
  · intro x hx
    change e.map (d.map x) = x
    rw [d.fixed hx]
    exact e.fixed hx
  · intro z hz h hh
    have hw : radius z.2 < min d.width e.width := hz.2
    obtain ⟨hd, he⟩ := lt_min_iff.mp hw
    change e.map (d.map (v z, h)) = (s z, h)
    rw [d.match_tube z ⟨hz.1, hd⟩ h hh, e.match_tube z ⟨hz.1, he⟩ h hh]

/-- Keep both tubes of the other component and the red circle fixed. -/
def room (s v : Bool → Tube) (i : Bool) : Set R3 :=
  ((tubeImage (s (!i)) ∪ tubeImage (v (!i))) ∪ redCircle)ᶜ

private theorem red_closed : IsClosed redCircle := by
  have hf : Continuous floorPoint := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (circle_compact.image hf).isClosed

theorem room_open {J : Bool → Knot} {s v : Bool → Tube}
    (hs : Admissible J s) (hv : Admissible J v) (i : Bool) : IsOpen (room s v i) :=
  (((tubeImage_closed (hs.1 (!i))).union (tubeImage_closed (hv.1 (!i)))).union red_closed).isOpen_compl

private theorem core_in_tube {K : Knot} {t : Tube} (ht : IsZeroFraming K t) :
    range K.curve ⊆ tubeImage t := by
  rw [← ht.2.2.2.1]
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, 0), ⟨hu, by change radius 0 ≤ 3 / 2; rw [radius_zero]; norm_num⟩, rfl⟩

private theorem apart {J : Bool → Knot} {t : Bool → Tube} (ht : Admissible J t) (i : Bool) :
    Disjoint (tubeImage (t i)) (tubeImage (t (!i))) := by
  cases i
  · exact ht.2.1
  · exact ht.2.1.symm

theorem core_in_room {J : Bool → Knot} {s v : Bool → Tube}
    (hs : Admissible J s) (hv : Admissible J v) (i : Bool) : range (J i).curve ⊆ room s v i := by
  intro x hx h
  have xs := core_in_tube (hs.1 i) hx
  have xv := core_in_tube (hv.1 i) hx
  rcases h with (h | h) | h
  · exact disjoint_left.mp (apart hs i) xs h
  · exact disjoint_left.mp (apart hv i) xv h
  · exact disjoint_left.mp (hs.2.2 i) xs h

theorem regular_of_zero {K : Knot} {s : Tube} (hs : IsZeroFraming K s) :
    Regular (range K.curve) s :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

private def flipLin (b : Bool) : Plane ≃L[ℝ] Plane :=
  if b then
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  else ContinuousLinearEquiv.refl ℝ Plane

private theorem flipLin_apply (b : Bool) (v : Plane) : flipLin b v = flip b v := by
  cases b <;> rfl

private theorem radius_flip (b : Bool) (v : Plane) : radius (flip b v) = radius v := by
  cases b <;> simp [Submission.Lib.TubeGerms.flip, radius]

private theorem flip_smul (b : Bool) (k : ℝ) (v : Plane) : flip b (k • v) = k • flip b v := by
  simpa only [flipLin_apply] using (flipLin b).map_smul k v

private theorem signed_subset (a b : Bool) (s : Tube) :
    tubeImage (signedTube a b s) ⊆ tubeImage s := by
  rintro _ ⟨⟨u,w⟩, ⟨hu, hw⟩, rfl⟩
  refine ⟨(flip a u, flip b w), ⟨mem_circle.mpr ((radius_flip a u).trans (mem_circle.mp hu)), ?_⟩, rfl⟩
  exact (radius_flip b w).le.trans hw

/-- The angular and normal signs act on entire disks and commute with narrowing. -/
private theorem signed_charts {T : Set TraceSpace} (s : Bool → Tube) (a b : Bool → Bool) (k : ℝ)
    (h : Charts (fun i => narrow k (s i)) T) :
    Charts (fun i => narrow k (signedTube (a i) (b i) (s i))) T := by
  let L (i : Bool) : HandleDomain ≃L[ℝ] HandleDomain :=
    (flipLin (a i)).prodCongr (flipLin (b i))
  have eq (i : Bool) (p : HandleDomain) :
      L i p = (flip (a i) p.1, flip (b i) p.2) :=
    Prod.ext (flipLin_apply _ _) (flipLin_apply _ _)
  apply Submission.Lib.KirbyReparam.charts_reparam L _ _ _ h
  · intro i p
    rw [eq]
    simp only [twoHandle, mem_ofPred_eq, radius_flip]
  · intro i p
    rw [eq]
    simp only [overlap, twoHandle, mem_ofPred_eq, radius_flip]
  · intro i p _
    simp only [Function.comp_apply, eq, attach, narrow, signedTube, radius_flip, flip_smul]

/-- Two localized matches of germs give charts for both full prescribed tubes. -/
theorem charts_of_matches {J : Bool → Knot} {s v : Bool → Tube} {T : Set TraceSpace}
    (hs : Admissible J s) (hv : Admissible J v) (charts : Charts s T)
    (localMatches : ∀ i, ∃ a b : Bool, Nonempty (CollarMatch (room s v i) (v i) (signedTube a b (s i)))) :
    Charts v T := by
  classical
  choose a b witnesses using localMatches
  let u (i : Bool) := signedTube (a i) (b i) (s i)
  let M (i : Bool) : CollarMatch (room s v i) (v i) (u i) := (witnesses i).some
  let e (i : Bool) := FloorEquiv.of_fixed_drill (M i).map (M i).smooth (M i).smooth_inv (M i).height
    (fun x hx _ => (M i).fixed fun h => h.1 (Or.inr hx))
    (fun x hx _ => (M i).fixed fun h => (not_lt_of_ge hx.le) h.2)
  let k := min 1 (min (M false).width (M true).width)
  have hk : k ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (lt_min (M false).positive (M true).positive), min_le_left ..⟩
  have width (i : Bool) : k ≤ (M i).width := by
    cases i
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  have send (i : Bool) (p : HandleDomain) (hp : p ∈ overlap) :
      (M i).map (attach (narrow k (v i)) p) = attach (narrow k (u i)) p := by
    refine (M i).match_tube (direction p.1, k • p.2) ?_ (1 - radius p.1)
      ⟨by linarith [hp.1.1], by linarith [hp.2]⟩
    refine ⟨direction_mem (zero_lt_one.trans hp.2), ?_⟩
    change radius (k • p.2) < _
    rw [radius_smul, abs_of_pos hk.1]
    exact (mul_lt_of_lt_one_right hk.1 hp.1.2).trans_le (width i)
  have hc : Charts (fun i => narrow k (u i)) T :=
    signed_charts s a b k ((charts_narrow hs hk).mp charts)
  apply (charts_narrow hv hk).mpr
  apply ((e false).trans (e true)).pull_charts _ hc
  intro i p hp
  change (M true).map ((M false).map (attach (narrow k (v i)) p)) = attach (narrow k (u i)) p
  cases i
  · rw [send false p hp]
    apply (M true).fixed
    intro h
    exact h.1 (Or.inl (Or.inl (signed_subset _ _ _ (tubeImage_narrow_subset _ hk
      (attach_mem_tubeImage _ hp)))))
  · have fix : (M false).map (attach (narrow k (v true)) p) = attach (narrow k (v true)) p :=
      (M false).fixed fun h => h.1 (Or.inl (Or.inr (tubeImage_narrow_subset _ hk
        (attach_mem_tubeImage _ hp))))
    rw [fix, send true p hp]

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
