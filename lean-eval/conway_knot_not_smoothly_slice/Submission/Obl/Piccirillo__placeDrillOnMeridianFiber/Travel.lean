import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Approach

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Filter Topology Function Metric
open LeanEval.KnotTheory Lib.KnotTrace Lib.MeridianModels
open Lib.MarkedHandles (tubeImage floorPoint redCircle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (RegularAt)
open scoped ContDiff

noncomputable section

/-- Contract a disk through a closed range of positive normal radii. -/
private theorem move_radii {A : Set R3} (hA : IsClosed A) {f : Plane → R3}
    (sf : ContDiff ℝ ∞ f) {U : Set Plane} (hU : IsOpen U) (hi : InjOn (xy ∘ f) U)
    (reg : ∀ x ∈ U, RegularAt (xy ∘ f) x) {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    (domain : ∀ r ∈ Icc b a, MapsTo (fun v : Plane => r • v) disk2 U)
    (clear : ∀ r ∈ Icc b a, ∀ v ∈ circle1, f (r • v) ∉ A) :
    Moves A (fun v => f (a • v)) (fun v => f (b • v)) := by
  let r (s : ℝ) := (1-s)*a+s*b
  have rb (s : ℝ) (hs : s ∈ Icc 0 1) : r s ∈ Icc b a := by
    constructor <;> dsimp [r]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hba)]
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hba)]
  have sr : ContDiff ℝ ∞ r := by dsimp [r]; fun_prop
  let H (s : ℝ) (v : Plane) := f (r s • v)
  have path := move_disks hA H (sf.comp ((sr.comp contDiff_fst).smul contDiff_snd))
    (fun s hs => scaled_chart f hU hi reg (hb.trans_le (rb s hs).1) (domain _ (rb s hs)))
    (fun s hs => clear _ (rb s hs))
  simpa [H,r] using path

namespace Approach

variable {t : Bool → Tube} {u : Plane} (D : Approach (t false) u)

/-- The rim of the normal disk never meets the blue attaching tube during
the last contraction. It stays in the two-ball, clear of the green tube. -/
private theorem last_clear {J : Knot} (fr : IsZeroFraming J (t false)) (hu : u ∈ circle1)
    {k : ℝ} (hk : k ∈ Ioc 0 1) (green : Disjoint (tubeImage (narrow k (t true))) (closedBall 0 2))
    {r : ℝ} (hr : r ∈ Icc (7/4*k) D.b) {v : Plane} (hv : v ∈ circle1) :
    D.H 1 (r • v) ∉ obstacles t k := by
  have rpos : 0 < r := lt_of_lt_of_le (mul_pos (by norm_num) hk.1) hr.1
  have mem := D.contains r ⟨rpos.le,hr.2⟩ (show v ∈ disk2 from hv.le)
  have rad : radius (r • v) = r := by rw [radius_smul,abs_of_pos rpos,mem_circle.mp hv,mul_one]
  rintro (hb|hg)
  · rw [D.finish _ mem] at hb
    obtain ⟨⟨w,z⟩,⟨hw,hz⟩,eq⟩ := hb
    change t false (w,k • z) = t false (u,r • v) at eq
    have rz : radius (k • z) ≤ k * (3/2) := by
      rw [radius_smul,abs_of_pos hk.1]
      exact mul_le_mul_of_nonneg_left hz hk.1.le
    have vz : radius (k • z) < 2 := by linarith [hk.2]
    have rv : radius (r • v) < 2 := by linarith [hr.2,D.le_one]
    have equal := tube_injective fr (show (w,k • z) ∈ _ from ⟨hw,vz⟩)
      (show (u,r • v) ∈ _ from ⟨hu,rv⟩) eq
    have er : radius (k • z) = r := (congrArg (fun p : Plane × Plane => radius p.2) equal).trans rad
    linarith [hr.1,hk.1]
  · exact disjoint_left.mp green hg ((D.charts 1 (by constructor <;> norm_num)).2 _ mem).2

theorem travel {J : Knot} (fr : IsZeroFraming J (t false)) (hu : u ∈ circle1)
    {k : ℝ} (hk : k ∈ Ioc 0 1) (small : 7/4*k ≤ D.b)
    (closed : IsClosed (obstacles t k)) (clear : Disjoint (obstacles t k) D.track)
    (green : Disjoint (tubeImage (narrow k (t true))) (closedBall 0 2)) :
    Moves (obstacles t k) (floorPoint ∘ D.Q) (fun v => narrow k (t false) (u,(7/4:ℝ) • v)) := by
  have ss (s : ℝ) : ContDiff ℝ ∞ (D.H s) := D.smooth.comp (contDiff_const.prodMk contDiff_id)
  have proj0 : xy ∘ D.H 0 = D.Q := by funext v; rw [comp_apply,D.start,xy_floor]
  have first : Moves (obstacles t k) (D.H 0) (fun v => D.H 0 (D.b • v)) := by
    have m := move_radii closed (ss 0) isOpen_univ (proj0 ▸ D.injective_Q.injOn)
      (fun v _ => proj0 ▸ (show RegularAt D.Q v from
        ⟨D.Q.contDiff.contDiffAt,by rw [D.Q.fderiv]; exact D.injective_Q⟩))
      D.le_one D.pos (fun _ _ _ _ => mem_univ _)
      (fun r hr v hv => disjoint_left.mp clear.symm
        (Or.inl (show D.H 0 (r • v) ∈ _ from ⟨(r,v),⟨hr,hv⟩,rfl⟩)))
    simpa only [one_smul] using m
  let middle (s : ℝ) (v : Plane) := D.H s (D.b • v)
  have sm : ContDiff ℝ ∞ (uncurry middle) := D.smooth.comp
    (contDiff_fst.prodMk ((contDiff_const (c := D.b)).smul contDiff_snd))
  have second := move_disks closed middle sm (fun s hs => scaled_chart _ D.open_V (D.charts s hs).1
    (fun x hx => ((D.charts s hs).2 x hx).1) D.pos (D.contains D.b ⟨D.pos.le,le_rfl⟩))
    (fun s hs v hv => disjoint_left.mp clear.symm (Or.inr
      (show middle s v ∈ _ from ⟨(s,v),⟨hs,hv⟩,rfl⟩)))
  have one : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have lo : 0 < 7/4*k := mul_pos (by norm_num) hk.1
  have third := move_radii closed (ss 1) D.open_V (D.charts 1 one).1
    (fun x hx => ((D.charts 1 one).2 x hx).1) small lo
    (fun r hr => D.contains r ⟨lo.le.trans hr.1,hr.2⟩)
    (fun _ hr _ hv => D.last_clear fr hu hk green hr hv)
  obtain ⟨e,es,ei,eh,fix,em⟩ := (first.trans second).trans third
  refine ⟨e,es,ei,eh,fix,fun p hp => ?_⟩
  have h := em hp
  change e (D.H 0 p.1,p.2) = (D.H 1 ((7/4*k) • p.1),p.2) at h
  rw [D.start,D.finish _ (D.contains _ ⟨lo.le,small⟩ (drill_disk hp))] at h
  simpa only [comp_apply,liftDisk,narrow,smul_smul,mul_comm (7/4 : ℝ) k] using h

end Approach
end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
