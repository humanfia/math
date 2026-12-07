import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Model
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube
import Submission.Lib.KirbyMeridians.Absorb

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Lib.KirbyMeridians (extendedFloor)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__compressZeroFramingInCollar
open scoped Topology ContDiff

noncomputable section

def openTube (t : Tube) (b : ℝ) : Set R3 := t '' (circle1 ×ˢ {v | radius v < b})

def basePart : Set Model := {p | 1 < radius p.1 ∧ radius p.2 < 2}

def localPart (t : Tube) (S : Set FourSpace) : Set FourSpace := {a ∈ S | a.1 ∈ openTube t 2}

theorem zero_open : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const

theorem handle_open : IsOpen twoHandle := (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
  (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

theorem base_open : IsOpen basePart := (isOpen_lt (continuous_const (y := (1:ℝ))) (radius_cont.comp continuous_fst)).inter
  (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

theorem tube_inj {K : Knot} {t : Tube} (hf : IsZeroFraming K t) : InjOn t tubeDomain := by
  obtain ⟨_,q,_,h⟩ := tube_coordinates hf
  exact h.injOn

theorem openTube_open {K : Knot} {t : Tube} (hf : IsZeroFraming K t) {b : ℝ} (hb : b ≤ 2) :
    IsOpen (openTube t b) := by
  obtain ⟨ho,q,qs,qt⟩ := tube_coordinates hf
  have cs : ContinuousOn q (t '' tubeDomain) := fun x hx => (qs x hx).continuousAt.continuousWithinAt
  have he : openTube t b = (t '' tubeDomain) ∩ (fun x => radius (q x).2) ⁻¹' Iio b := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp' : p ∈ tubeDomain := ⟨hp.1,hp.2.trans_le hb⟩
      exact ⟨mem_image_of_mem _ hp',by simpa [qt hp'] using hp.2⟩
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,⟨hp.1,by simpa [qt hp] using h⟩,rfl⟩
  rw [he]
  exact (radius_cont.comp_continuousOn cs.snd).isOpen_inter_preimage ho isOpen_Iio

private theorem compact_disk (r : ℝ) : IsCompact {v : Plane | radius v ≤ r} := by
  apply (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_le radius_cont continuous_const)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius v).trans hv

theorem outer_closed {K : Knot} {t : Tube} (hf : IsZeroFraming K t) : IsClosed (outerTube t) :=
  ((circle_compact.prod (compact_disk _)).image_of_continuousOn ((tube_continuousOn hf).mono
    fun p hp => ⟨hp.1,lt_of_le_of_lt hp.2 (by norm_num : (15:ℝ)/8 < 2)⟩)).isClosed

theorem outer_sub (t : Tube) : outerTube t ⊆ openTube t 2 :=
  image_mono fun p hp => ⟨hp.1,lt_of_le_of_lt hp.2 (by norm_num : (15:ℝ)/8 < 2)⟩

theorem carved_open {K : Knot} {t : Tube} {u : Plane} (hf : IsZeroFraming K t) (hu : u ∈ circle1) :
    IsOpen (fiberCarved t u) := by
  let D := {v : Plane | radius v ≤ 7/4}
  let C := {v : Plane | radius v = 7/4}
  have cs : ContinuousOn (fun v => t (u,v)) D :=
    (tube_continuousOn hf).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hu,lt_of_le_of_lt hv (by norm_num : (7:ℝ)/4 < 2)⟩)
  have cd : IsCompact D := compact_disk _
  have sub : C ⊆ D := fun v h => (show radius v = 7/4 from h).le
  have cc := cd.of_isClosed_subset (isClosed_eq radius_cont continuous_const) sub
  exact zero_open.sdiff (((cc.image_of_continuousOn (cs.mono sub)).isClosed.prod isClosed_Ici).union
    ((cd.image_of_continuousOn cs).isClosed.prod isClosed_singleton))

theorem far_carved {t : Tube} {u : Plane} (hu : u ∈ circle1) {a : FourSpace}
    (h : a ∈ zeroHandle) (far : a.1 ∉ openTube t 2) : a ∈ fiberCarved t u := by
  refine ⟨h,?_⟩
  rintro (⟨⟨v,hv,he⟩,_⟩ | ⟨⟨v,hv,he⟩,_⟩)
  · apply far
    exact ⟨(u,v),⟨hu,by change radius v < 2; change radius v = 7/4 at hv; linarith⟩,he⟩
  · apply far
    exact ⟨(u,v),⟨hu,by change radius v < 2; change radius v ≤ 7/4 at hv; linarith⟩,he⟩

private def polarDomain : Set Model := {p | 0 < radius p.1 ∧ radius p.2 < 2}

private theorem polar_open : IsOpen polarDomain :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) (radius_cont.comp continuous_fst)).inter
    (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

/-- Positive core radii parametrize the full negative-height tube and its
continuation up to height one. -/
private theorem polar_coord {K : Knot} {t : Tube} (hf : IsZeroFraming K t) :
    ∃ P : Coord polarDomain (openTube t 2 ×ˢ Iio 1), P.f = attach t := by
  obtain ⟨vo,q,qs,qt⟩ := tube_coordinates hf
  let S := openTube t 2 ×ˢ Iio (1:ℝ)
  have so : IsOpen S := vo.prod isOpen_Iio
  let inv (a : FourSpace) : Model := ((1-a.2) • (q a.1).1,(q a.1).2)
  have dir' {p : Model} (hp : p ∈ polarDomain) : (direction p.1,p.2) ∈ tubeDomain :=
    ⟨direction_mem hp.1,hp.2⟩
  have fm : MapsTo (attach t) polarDomain S := fun p hp =>
    ⟨⟨(direction p.1,p.2),dir' hp,rfl⟩,by change 1-radius p.1 < 1; linarith [hp.1]⟩
  have fl : LeftInvOn inv (attach t) polarDomain := by
    intro p hp
    change ((1-(1-radius p.1)) • (q (t (direction p.1,p.2))).1,(q (t (direction p.1,p.2))).2) = p
    rw [qt (dir' hp),sub_sub_cancel,smul_direction]
  have back (a : FourSpace) (ha : a ∈ S) : inv a ∈ polarDomain ∧ attach t (inv a) = a := by
    rcases a with ⟨x,h⟩
    obtain ⟨⟨⟨u,v⟩,hp,rfl⟩,(hh : h < 1)⟩ := ha
    have rr := mem_circle.mp hp.1
    have hh' : 0 < 1-h := by linarith
    have e : inv (t (u,v),h) = ((1-h) • u,v) := by simp [inv,qt hp]
    rw [e]
    have r : radius ((1-h) • u) = 1-h := by rw [radius_smul,abs_of_pos hh',rr,mul_one]
    refine ⟨⟨r.symm ▸ hh',hp.2⟩,?_⟩
    simp [attach,r,smul_smul,hh'.ne']
  have fs (p : Model) (hp : p ∈ polarDomain) : ContDiffAt ℝ ∞ (attach t) p := by
    let N (p : Model) := (direction p.1,p.2)
    have ns : ContDiffAt ℝ ∞ N p := ((direction_smooth hp.1).comp p contDiffAt_fst).prodMk contDiffAt_snd
    have as := (hf.1.contDiffAt (collar_open.mem_nhds (tubeDomain_subset (dir' hp)))).comp p ns
    have rs := (radius_smooth hp.1).comp p contDiffAt_fst
    apply (as.fst.prodMk (contDiffAt_const.sub rs)).congr_of_eventuallyEq
    filter_upwards [polar_open.mem_nhds hp] with b hb
    exact Prod.ext (congrArg Prod.fst (attach_unit t (direction_mem hb.1) b.2)).symm rfl
  have gs (a : FourSpace) (ha : a ∈ S) : ContDiffAt ℝ ∞ inv a := by
    have qsm := (qs a.1 ha.1).comp a contDiffAt_fst
    exact ((contDiffAt_const.sub contDiffAt_snd).smul qsm.fst).prodMk qsm.snd
  refine ⟨⟨attach t,inv,fm,fun a ha => (back a ha).1,fl,fun a ha => (back a ha).2,
    fun p hp => regularAt_of_leftInverse (fs p hp) ((gs _ (fm hp)).differentiableAt (by simp)) ?_,
    fun a ha => regularAt_of_leftInverse (gs a ha) ((fs _ (back a ha).1).differentiableAt (by simp)) ?_⟩,rfl⟩
  · filter_upwards [polar_open.mem_nhds hp] with p hp
    exact fl hp
  · filter_upwards [so.mem_nhds ha] with a ha
    exact (back a ha).2

theorem physical_coords {K : Knot} {t : Tube} (hf : IsZeroFraming K t) :
    ∃ (b : Coord basePart (localPart t zeroHandle))
      (h : Coord withoutCore (localPart t (extendedFloor (openTube t 1)))),
      b.f = attach t ∧ h.f = attach t := by
  obtain ⟨P,pf⟩ := polar_coord hf
  have baseSub : basePart ⊆ polarDomain := fun p hp => ⟨lt_trans zero_lt_one hp.1,hp.2⟩
  have coreSub : withoutCore ⊆ polarDomain := fun p hp =>
    ⟨(radius_nonneg _).lt_of_ne (Ne.symm (radius_eq_zero.not.mpr hp.2)),hp.1.1⟩
  let S := openTube t 2 ×ˢ Iio (1:ℝ)
  have bsub : localPart t zeroHandle ⊆ S := fun a ha => ⟨ha.2,(show a.2 < 0 from ha.1).trans zero_lt_one⟩
  have hsub : localPart t (extendedFloor (openTube t 1)) ⊆ S := fun a ha =>
    ⟨ha.2,ha.1.elim (fun hz => (show a.2 < 0 from hz).trans zero_lt_one) fun h => h.2⟩
  have baseMem (p : Model) (hp : p ∈ polarDomain) : p ∈ basePart ↔ P.f p ∈ localPart t zeroHandle := by
    have hv := (P.fm hp).1
    change (_ ∧ _) ↔ _ ∧ _
    rw [and_iff_left hp.2,and_iff_left hv,pf]
    change 1 < radius p.1 ↔ 1 - radius p.1 < 0
    constructor <;> intro h <;> linarith
  have coreMem (p : Model) (hp : p ∈ polarDomain) : p ∈ withoutCore ↔ P.f p ∈ localPart t (extendedFloor (openTube t 1)) := by
    have hv := (P.fm hp).1
    have hu := direction_mem hp.1
    have hi : t (direction p.1,p.2) ∈ openTube t 1 ↔ radius p.2 < 1 := by
      constructor
      · rintro ⟨q,hq,eq⟩
        have ee := tube_inj hf (show q ∈ tubeDomain from ⟨hq.1,hq.2.trans (by norm_num : (1:ℝ) < 2)⟩)
          (show (direction p.1,p.2) ∈ tubeDomain from ⟨hu,hp.2⟩) eq
        exact (congrArg Prod.snd ee) ▸ hq.2
      · intro h; exact ⟨(direction p.1,p.2),⟨hu,h⟩,rfl⟩
    have hn : p.1 ≠ 0 := radius_eq_zero.not.mp hp.1.ne'
    change ((_ ∧ _) ∧ _) ↔ _ ∧ _
    rw [and_iff_left hn,and_iff_right hp.2,and_iff_left hv,pf]
    change (1 < radius p.1 ∨ radius p.2 < 1) ↔
      1 - radius p.1 < 0 ∨ t (direction p.1,p.2) ∈ openTube t 1 ∧ 1 - radius p.1 < 1
    rw [hi,and_iff_left (by linarith [hp.1] : 1-radius p.1 < 1), sub_neg]
  exact ⟨P.restrict baseSub bsub baseMem,P.restrict coreSub hsub coreMem,pf,pf⟩

/-- In the positive-radius floor chart the geometric disk has exactly the
prescribed cap and rim in the model. -/
theorem carved_iff {K : Knot} {t : Tube} {u : Plane} (hf : IsZeroFraming K t) (hu : u ∈ circle1)
    {p : Model} (hp : p ∈ basePart) : attach t p ∈ fiberCarved t u ↔ p ∉ drill u := by
  have pos : 0 < radius p.1 := zero_lt_one.trans hp.1
  let dir := direction p.1
  let r := radius p.1
  have cd : dir ∈ circle1 := direction_mem pos
  have same {v : Plane} (hv : radius v ≤ 7/4) (he : t (u,v) = t (dir,p.2)) :
      u = dir ∧ v = p.2 :=
    Prod.mk.inj (tube_inj hf (show (u,v) ∈ tubeDomain from ⟨hu,hv.trans_lt (by norm_num : (7:ℝ)/4 < 2)⟩)
      (show (dir,p.2) ∈ tubeDomain from ⟨cd,hp.2⟩) he)
  have hzero : attach t p ∈ zeroHandle := by change 1-radius p.1 < 0; linarith [hp.1]
  change (_ ∧ ¬(_ ∨ _)) ↔ _
  rw [and_iff_right hzero,not_congr]
  constructor
  · rintro (⟨⟨v,hv,he⟩,hh⟩ | ⟨⟨v,hv,he⟩,hh⟩)
    · change radius v = 7/4 at hv
      obtain ⟨hd,hv'⟩ := same hv.le he
      change -2 ≤ 1-r at hh
      refine ⟨r,by rw [hd]; exact (smul_direction p.1).symm,hp.1,by linarith,?_,?_⟩
      · rw [← hv']; exact hv.le
      · exact Or.inr (hv' ▸ hv)
    · change radius v ≤ 7/4 at hv
      obtain ⟨hd,hv'⟩ := same hv he
      change 1-r = -2 at hh
      exact ⟨r,by rw [hd]; exact (smul_direction p.1).symm,hp.1,by linarith,hv' ▸ hv,Or.inl (by linarith)⟩
  · rintro ⟨s,hp1,hs,h3,hv,hface⟩
    have spos := zero_lt_one.trans hs
    have hr : r = s := by simp [r,hp1,radius_smul,abs_of_pos spos,mem_circle.mp hu]
    have hd : dir = u := by
      change r⁻¹ • p.1 = u
      rw [hr,hp1,smul_smul,inv_mul_cancel₀ spos.ne',one_smul]
    have hx : t (u,p.2) = (attach t p).1 := congrArg (fun v => t (v,p.2)) hd.symm
    rcases hface with h | h
    · exact Or.inr ⟨⟨p.2,hv,hx⟩,by change 1-r = -2; linarith⟩
    · exact Or.inl ⟨⟨p.2,h,hx⟩,by change -2 ≤ 1-r; linarith⟩

theorem base_filled {p : Model} (h : p ∈ basePart) : p ∈ filled := ⟨h.2,Or.inl h.1⟩

theorem handle_in_model {u : Plane} (hu : u ∈ circle1) : twoHandle ⊆ filled \ drill u := by
  intro p hp
  refine ⟨⟨hp.2.trans (by norm_num),Or.inr hp.2⟩,?_⟩
  rintro ⟨s,he,hs,_,_,h | h⟩
  · have e : radius p.1 = s := by simp [he,radius_smul,abs_of_pos (zero_lt_one.trans hs),mem_circle.mp hu]
    linarith [hp.1]
  · linarith [hp.2]

theorem model_cases {p : Model} (hp : p ∈ filled) : p ∈ basePart ∨ p ∈ twoHandle := by
  by_cases h : 1 < radius p.1
  · exact Or.inl ⟨h,hp.1⟩
  · exact Or.inr ⟨lt_of_le_of_lt (le_of_not_gt h) (by norm_num),hp.2.resolve_left h⟩

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
