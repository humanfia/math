-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/UpperClocks.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/UpperClocks.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.SpatialCircuits

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Equiv Equiv.Perm LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Piccirillo__polygonalClosureOfBoundaryClass
open scoped unitInterval

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

def upperClock (q : Side B) (t : ℝ) : ℝ :=
  if 1/2 ≤ t then L.gapTime q (2*t-1) else clock B q (2*t)

theorem upperClock_continuous (q : Side B) : Continuous (L.upperClock q) := by
  refine Continuous.if_le (by unfold gapTime; fun_prop) ((clock B q).continuous.comp (by fun_prop))
    continuous_const continuous_id ?_
  intro t h
  change (1/2:ℝ) = t at h
  subst t
  norm_num [L.gapTime_zero,finish]

theorem upperClock_increasing (q : Side B) : StrictMonoOn (L.upperClock q) (Icc 0 1) := by
  intro t ht u hu h
  have inc := (exists_side_clock B q.1 q.2).choose_spec.2.2.1
  have small {s : ℝ} (ms : s ∈ Icc 0 1) (lh : ¬ 1/2 ≤ s) : 2*s ∈ Icc 0 1 :=
    ⟨by linarith [ms.1],by linarith⟩
  simp only [upperClock]
  split_ifs with a b b
  · exact L.gapTime_mono q (by linarith)
  · linarith
  · have before : clock B q (2*t) < finish B q := inc (small ht a) (by simp) (by linarith)
    have after := (L.gapTime_mono q).monotone (show 0 ≤ 2*u-1 by linarith)
    rw [L.gapTime_zero] at after
    exact before.trans_le after
  · exact inc (small ht a) (small hu b) (by linarith)

theorem upperClock_start (q : Side B) : L.upperClock q 0 = start B q := by norm_num [upperClock,start]

theorem upperClock_end (q : Side B) : L.upperClock q 1 = L.nextTime q := by norm_num [upperClock,L.gapTime_one]

theorem upperClock_path (q : Side B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rimParameter (owner B q) (L.upperClock q t) = L.path ∅ q t := by
  simp only [upperClock,path,pairing_empty,one_apply]
  split_ifs with h
  · rfl
  · change _ = sidePath B q.1 q.2 (2*t)
    exact clock_eq B q ⟨by linarith [ht.1],by linarith⟩

private theorem upperClock_mod (q : Side B) : ∃ m : ℤ,
    L.upperClock q 1 = L.upperClock (L.successor q) 0 + m := by
  rw [L.upperClock_end,L.upperClock_start]
  simp only [nextTime]
  split_ifs
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩

theorem resolution_empty : resolution L ∅ = L.successor := by simp [resolution,pairing_empty]

/-- Traversal of the unswitched circuit gives exactly the original marked
rim in its positive orientation, with an increasing degree-one clock. -/
theorem upper_circuit_clock (q : Side B) : ∃ e : ℝ ≃o ℝ,
    (∀ t, e (t+1) = e t + 1) ∧ ∀ t, L.planarLoop ∅ q t = rimParameter (owner B q) (e t) := by
  let p := L.successor
  let m := Circuit.length p q
  let c := start B q
  let f (r : Side B) (u : ℝ) := phaseCircle (L.upperClock r u - c)
  have join (r) : f r 1 = f (p r) 0 := by
    obtain ⟨k,hk⟩ := L.upperClock_mod r
    exact phaseCircle_eq.mpr ⟨k,by change L.upperClock r 1 - c = L.upperClock (L.successor r) 0-c+k; linarith⟩
  have fc (r) : Continuous (f r) := phaseCircle_continuous.comp ((L.upperClock_continuous r).sub continuous_const)
  let g : C(ℝ,Circle) := ⟨Circuit.walk p f q,Circuit.walk_continuous p f join (fun r => (fc r).continuousOn) q⟩
  have gzero : g 0 = phaseCircle 0 := by
    change f ((p ^ ⌊(0:ℝ)⌋) q) (Int.fract 0) = _
    simp [f,L.upperClock_start,c]
  have edges (j : ℤ) : ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ u : I, g (j+u) = phaseCircle (θ u) := by
    let r := (p^j) q
    let θ : C(I,ℝ) := ⟨fun u => L.upperClock r u-c,((L.upperClock_continuous r).comp continuous_subtype_val).sub continuous_const⟩
    refine ⟨θ,fun u v h => sub_lt_sub_right (L.upperClock_increasing r u.2 v.2 h) _,fun u => ?_⟩
    rw [add_comm]
    exact Circuit.walk_edge p f join q j u.2
  obtain ⟨k,a,hk,az,shift,lift⟩ := polygon_angular_clock g
    (Nat.cast_pos.mpr (Circuit.length_pos p q)) gzero (Circuit.walk_periodic p f q) edges
  let e := a.trans (OrderIso.addRight c)
  have read (t : ℝ) : L.planarLoop ∅ q t = rimParameter (owner B q) (e t) := by
    let t' := t*(m:ℝ)
    let r := (p^⌊t'⌋) q
    let u := Int.fract t'
    have ho : owner B r = owner B q := (L.sameCycle_iff.mp (show p.SameCycle q r from ⟨_,rfl⟩)).symm
    have eh : phaseCircle (a t) = phaseCircle (L.upperClock r u-c) := lift t
    obtain ⟨z,hz⟩ := phaseCircle_eq.mp eh
    have eq : rimParameter (owner B r) (e t) = rimParameter (owner B r) (L.upperClock r u) :=
      (rimParameter_eq_iff _ ..).mpr ⟨z,by change a t+c = _; linarith⟩
    rw [←ho,eq,L.upperClock_path r ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩]
    unfold planarLoop
    rw [L.resolution_empty]
    rfl
  have drift (t : ℝ) : e (t+1) = e t + k := by change a (t+1)+c = a t+c+k; rw [shift]; ring
  have k1 : k = 1 := by
    by_contra ne
    have kbig : 1 < k := by omega
    let u := e.symm (e 0 + 1)
    have eu : e u = e 0+1 := e.apply_symm_apply _
    have u0 : 0 < u := e.lt_iff_lt.mp (by rw [eu]; linarith)
    have u1 : u < 1 := by
      have de := drift 0
      rw [zero_add] at de
      exact e.lt_iff_lt.mp (by rw [eu,de]; exact add_lt_add_right (by exact_mod_cast kbig) _)
    have equal : L.planarLoop ∅ q u = L.planarLoop ∅ q 0 := by rw [read,read,eu,rimParameter_periodic]
    exact u0.ne' (L.planar_simple ∅ q ⟨u0.le,u1⟩ (by simp) equal)
  exact ⟨e,fun t => by simpa [k1] using drift t,read⟩

/-- The top end of the resolution family still denotes the original
oriented link with exactly its frozen rim clocks. -/
theorem upper_link (hn : 0 < B.bands) :
    Lib.RibbonBoundary.LinkIsotopic (L.spatialLoop ∅) (Lib.RibbonBoundary.rims d B.spatial false) := by
  have carried (q : Side B) : Lib.OrientedBraidClosure.Carries id (L.spatialLoop ∅ q)
      (Lib.RibbonBoundary.rims d B.spatial false (owner B q)) := by
    obtain ⟨e,shift,h⟩ := L.upper_circuit_clock q
    exact ⟨e,shift,fun t => (congrArg B.spatial (h t)).trans (spatial_rim_parameter d _ _ _).symm⟩
  refine ⟨Lib.PolygonRounding.identityIsotopy,fun q => ⟨_,carried q⟩,fun k => ?_⟩
  obtain ⟨q,rfl⟩ := owner_surjective B hn k
  exact ⟨q,carried q⟩

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
