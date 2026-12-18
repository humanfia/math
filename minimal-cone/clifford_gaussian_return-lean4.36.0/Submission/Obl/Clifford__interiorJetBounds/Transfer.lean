import Submission.Obl.Clifford__interiorJetBounds.Frame
import Submission.Obl.Clifford__interiorJetBounds.LocalBounds

/-! From jet estimates of the traces to estimates in the ambient variables. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordInterior
  Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds
open Submission.Obl.Clifford__interiorJetBounds.Frame

variable {H : Profile} {δ b : ℝ} {S : Set Profile} {C : Chart H δ b}

/-- Insert the chart into the augmented map, holding the two constraints fixed. -/
def insertChart (C : Chart H δ b) (z : Params) : Domain := (C.q z.1,z.2)

theorem insert_smooth (C : Chart H δ b) {z : Params} (hy : z.1 ∈ C.U) :
    ContDiffAt ℝ ∞ (insertChart C) z :=
  ((C.smooth_q z.1 hy).comp z contDiffAt_fst).prodMk contDiffAt_snd

theorem insert_injective (C : Chart H δ b) {z : Params} (hy : z.1 ∈ C.U) (hb : 0 < b) :
    Function.Injective (fderiv ℝ (insertChart C) z) := by
  let d : Domain → Params := fun p => (C.π p.1,p.2)
  have h0 : |(0:ℝ)| < b := by simpa
  have he : d ∘ insertChart C =ᶠ[𝓝 z] id := by
    filter_upwards [continuousAt_fst.eventually (C.isOpen.mem_nhds hy)] with w hw
    change (C.π (C.q w.1),w.2) = w
    rw [← C.zero _ hw,C.proj _ hw _ h0]
  have hp := C.smooth_π z.1 hy 0 h0
  rw [C.zero _ hy] at hp
  have hd : ContDiffAt ℝ ∞ d (insertChart C z) :=
    (hp.comp (f := Prod.fst) (insertChart C z) contDiffAt_fst).prodMk contDiffAt_snd
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hd.differentiableAt (by simp))
    ((insert_smooth C hy).differentiableAt (by simp)), fderiv_id] at h
  exact Function.LeftInverse.injective (g := fderiv ℝ d (insertChart C z))
    (fun v => DFunLike.congr_fun h v)

def Good (H : Profile) (w : Domain) : Prop :=
  (∀ᶠ p in 𝓝 w, ContDiffAt ℝ ∞ (Frame.frame H) p) ∧
    (fderiv ℝ (Frame.frame H) w).IsInvertible

theorem local_position (hS : ∀ V ∈ S, InBall H δ V) (ht : Traces C S)
    (z : Params) (hy : z.1 ∈ C.U) (hr : |z.2.1| < δ) (ha : 0 < z.2.2) (hb : 0 < b)
    (hg : Good H (insertChart C z)) : Local (family S) (position C z) := by
  have hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (position C) w := by
    filter_upwards [continuousAt_fst.eventually (C.isOpen.mem_nhds hy),
      (insert_smooth C hy).continuousAt.eventually hg.1] with w hw ht'
    exact (ht'.comp w (insert_smooth C hw)).fst
  have hd : Module.finrank ℝ Params = Module.finrank ℝ Point := by
    simp [Params,Y,Point,X,E,Module.finrank_prod]
  apply local_change hd hs _ (place_bound hS ht z hy hr ha hb)
  have he : Frame.frame H ∘ insertChart C =ᶠ[𝓝 z] fun w => (position C w,(0,1)) := by
    filter_upwards [continuousAt_fst.eventually (C.isOpen.mem_nhds hy)] with w hw
    refine Prod.ext rfl (Prod.ext ?_ (C.section_mem _ hw).2)
    change H (C.q w.1) = 0
    rw [← C.zero _ hw,C.value _ hw 0 (by simpa)]
  have h := he.fderiv_eq (𝕜 := ℝ)
  have hp := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [fderiv_comp z (hg.1.self_of_nhds.differentiableAt (by simp))
    ((insert_smooth C hy).differentiableAt (by simp)),
    (hp.prodMk (hasFDerivAt_const ((0,1) : ℝ × ℝ) z)).fderiv] at h
  have hi : Function.Injective ((fderiv ℝ (Frame.frame H) (insertChart C z)).comp
      (fderiv ℝ (insertChart C) z)) := hg.2.injective.comp (insert_injective C hy hb)
  rw [h] at hi
  exact fun _ _ hv => hi (Prod.ext hv rfl)

def unitScale (p : Point) := (Real.sqrt (level p))⁻¹
def unitRep (p : Point) := dilate (unitScale p) p

variable {p q : Point} {a r : ℝ}

theorem scale_section (hp : p ∈ unitSection) : unitScale p = 1 := by
  rw [unitScale,show level p = 1 from hp.2,Real.sqrt_one,inv_one]

theorem unit_scale_cont (hp : 0 < level p) : ContinuousAt unitScale p :=
  (smooth_level.continuous.continuousAt.sqrt).inv₀ (Real.sqrt_pos.2 hp).ne'

theorem unit_cont (hp : 0 < level p) : ContinuousAt unitRep p :=
  ((unit_scale_cont hp).smul continuousAt_fst).prodMk
    (((unit_scale_cont hp).pow 2).mul continuousAt_snd)

theorem unit_dilate (ha : 0 < a) (p : Point) : unitRep (dilate a p) = unitRep p := by
  have he : level (dilate a p) = a^2 * level p := by
    change dot (a • p.1) (a • p.1) + a ^ 2 * p.2 = _
    rw [dot_left,dot_right,← mul_assoc,← sq,← mul_add]
    rfl
  have hs : unitScale (dilate a p) * a = unitScale p := by
    rw [unitScale,he,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,
      mul_inv_rev, mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
    rfl
  change (unitScale (dilate a p) • a • p.1,unitScale (dilate a p)^2 * (a^2 * p.2)) = _
  rw [smul_smul, ← mul_assoc, ← mul_pow, hs]
  rfl

def RegularWidth (H : Profile) (δ : ℝ) : Prop :=
  ∀ q ∈ base H, ∀ r : ℝ, |r| ≤ δ →
    0 < level (tube H q r) ∧ Good H (q,r,unitScale (tube H q r))

theorem good_near (hh : Admissible H) (ht : Transverse H) (hq : q ∈ base H) :
    ∀ᶠ w in 𝓝 (q,(0:ℝ),(1:ℝ)), Good H w := by
  have hc : (q,(0:ℝ),(1:ℝ)) ∈ core H := ⟨hq,rfl⟩
  have hs := eventually_nhdsSet_iff_forall.mp (smooth_frame hh) _ hc
  exact hs.eventually_nhds.and ((deriv_smooth hs.self_of_nhds).continuousAt.eventually
    (frame_invertible hh ht _ hc).eventually_nhds)

theorem width_limit (hh : Admissible H) (ht : Transverse H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), RegularWidth H δ := by
  have hu : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ base H,
      0 < level (tube H q r) ∧ Good H (q,r,unitScale (tube H q r)) := by
    apply Submission.Obl.Clifford__radialParametrizations.tube (compact_base hh)
    intro q hq
    have h0 : 0 < level q := by rw [show level q = 1 from hq.1.2]; exact zero_lt_one
    have hsnd : Tendsto Prod.snd (𝓝 (0:ℝ) ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
    have hfst : Tendsto Prod.fst (𝓝 (0:ℝ) ×ˢ 𝓝 q) (𝓝 (0:ℝ)) := tendsto_fst
    have htube : Tendsto (fun z : ℝ × Point => tube H z.2 z.1) (𝓝 0 ×ˢ 𝓝 q) (𝓝 q) := by
      have hf := (smooth_tube (r := 0) hh (section_ne hq.1) (den_pos hq.1)).continuousAt.tendsto
      rw [tube_zero] at hf
      have hw := hf.comp (hsnd.prodMk_nhds hfst)
      exact hw
    have hc := (unit_scale_cont h0).tendsto.comp htube
    rw [scale_section hq.1] at hc
    exact (htube.eventually (smooth_level.continuous.continuousAt.eventually
      (lt_mem_nhds h0))).and ((hsnd.prodMk_nhds
        (hfst.prodMk_nhds hc)).eventually (good_near hh ht hq))
  obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with δ hδ q hq r hr
  exact hs (show r ∈ Metric.closedBall (0:ℝ) ε by
    rw [Metric.mem_closedBall,Real.dist_eq, sub_zero]
    exact hr.trans (le_of_lt hδ)) q hq

/-- The part of the tube where the cutoff can be nonzero, on the unit section. -/
def innerTube (H : Profile) (δ : ℝ) :=
  (fun t : Point × ℝ => unitRep (tube H t.1 t.2)) ''
    (base H ×ˢ Icc (-(3*δ/4)) (3*δ/4))

theorem inner_compact (hh : Admissible H) (hd : 0 < δ) (hw : RegularWidth H δ) :
    IsCompact (innerTube H δ) := by
  apply ((compact_base hh).prod isCompact_Icc).image_of_continuousOn
  rintro ⟨q,r⟩ ⟨hq,hr⟩
  have hl := (hw q hq r ((abs_le.mpr hr).trans (by linarith))).1
  exact ((unit_cont hl).comp (f := fun t : Point × ℝ => tube H t.1 t.2) (x := (q,r)) (smooth_tube (r := r) hh (section_ne hq.1)
    (den_pos hq.1)).continuousAt).continuousWithinAt

theorem cutoff_zero (hd : 0 < δ) (hr : 3 * δ / 4 < |r|) :
    1 - Real.smoothTransition (4 * (r / δ)^2 - 1) = 0 := by
  have h : 3/4 < |r/δ| := by
    rw [abs_div,abs_of_pos hd,lt_div_iff₀ hd]
    linarith
  have hj : 1 ≤ 4 * (r/δ)^2 - 1 := by nlinarith [sq_abs (r/δ)]
  rw [Real.smoothTransition.one_of_one_le hj,sub_self]

theorem in_inner {V : Profile} (hd : 0 < δ) (h : InBall H δ V) (hp : 0 ≤ p.2)
    (hv : V p ≠ 0) : unitRep p ∈ innerTube H δ := by
  obtain ⟨q,hq,hz,r,hr,a,ha,e⟩ := h.2.2.1 _ hp hv
  change p = dilate a (tube H q r) at e
  subst p
  rw [unit_dilate ha]
  refine ⟨(q,r),⟨⟨hq,hz⟩,abs_le.mp ?_⟩,rfl⟩
  by_contra! hc
  apply hv
  delta dilate
  rw [h.1.2.1 (tube H q r).1 (tube H q r).2 hq.1 _ ha, Prod.mk.eta,h.2.1 _ hq hz r hr, cutoff_zero (r := r) hd hc,
    zero_mul,mul_zero]

theorem local_outside (hS : ∀ V ∈ S, InBall H δ V) (hh : Admissible H)
    (hd : 0 < δ) (hw : RegularWidth H δ) (hp : p ∈ unitSection) (ha : 0 < p.2)
    (hout : p ∉ innerTube H δ) : Local (family S) p := by
  have hl : 0 < level p := by rw [show level p = 1 from hp.2]; exact zero_lt_one
  have he : unitRep p ∉ innerTube H δ := by
    rw [unitRep,scale_section hp,dilate_one]
    exact hout
  have hz : Local (fun _ : S => fun _ : Point => (0:ℝ)) p :=
    ⟨_,Metric.closedBall_mem_nhds p zero_lt_one,fun n => UJ.fixed S n
      (isCompact_closedBall _ _) (fun _ _ => contDiffAt_const)⟩
  apply local_congr hz
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds ha),
    (unit_cont hl).eventually ((inner_compact hh hd hw).isClosed.isOpen_compl.mem_nhds he)]
    with z hpos hz V
  exact of_not_not fun h => hz (in_inner hd (hS V.val V.prop) (le_of_lt hpos) h)

theorem local_inside (hS : ∀ V ∈ S, InBall H δ V) (hd : 0 < δ)
    (hw : RegularWidth H δ) (hb : 0 < b) (hc : Covers H δ b)
    (ht : ∀ C : Chart H δ b, Traces C S) (ha : 0 < p.2) (hin : p ∈ innerTube H δ) :
    Local (family S) p := by
  obtain ⟨⟨q,r⟩,⟨hq,hr⟩,rfl⟩ := hin
  have hrs : |r| < δ := (abs_le.mpr hr).trans_lt (by linarith)
  obtain ⟨hl,hg⟩ := hw q hq r hrs.le
  have hscale : 0 < unitScale (tube H q r) := inv_pos.mpr (Real.sqrt_pos.mpr hl)
  have hpos : 0 < q.2 := by
    by_contra! h
    exact ha.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
  obtain ⟨C,y,hy,e⟩ := hc q hq.1 hpos hq.2
  subst q
  exact local_position hS (ht C) (y,r,unitScale (tube H (C.q y) r)) hy hrs hscale hb hg

theorem interiorTraceTransfer : ∀ H : Profile, Admissible H → Transverse H →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b → Covers H δ b →
      ∀ S : Set Profile, (∀ V ∈ S, InBall H δ V) →
        (∀ C : Chart H δ b, Traces C S) → ∀ a : ℝ, 0 < a → JetBounds S a := by
  intro H hh ht
  filter_upwards [self_mem_nhdsWithin,width_limit hh ht] with δ hd hw b hb hc S hS htrace a ha j
  have hk : IsCompact (unitSection ∩ {p : Point | a ≤ p.2}) :=
    compact_section.inter_right (isClosed_le continuous_const continuous_snd)
  have hloc : ∀ p ∈ unitSection ∩ {p : Point | a ≤ p.2}, Local (family S) p := by
    rintro p ⟨hp,hp'⟩
    by_cases hin : p ∈ innerTube H δ
    · exact local_inside hS hd hw hb hc htrace (ha.trans_le hp') hin
    · exact local_outside hS hh hd hw hp (ha.trans_le hp') hin
  obtain ⟨M,hM⟩ := local_compact hk hloc j
  exact ⟨M,fun V hV p hp hap => hM ⟨V,hV⟩ p ⟨hp,hap⟩⟩

end Submission.Obl.Clifford__interiorJetBounds
