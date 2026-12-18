import Submission.Obl.Clifford__roundTube.Normalize
import Submission.Obl.Clifford__roundDescent.Patch
import Submission.Obl.Clifford__roundDescent.Disk
import Submission.Lib.CliffordJets

/-! Extending traces by the prescribed tube cutoff and weighted homogeneity. -/
noncomputable section
open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordGauge Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordJets (radius radius_smooth)
open Submission.Obl.Clifford__interiorJetBounds (unitScale unitRep scale_section unit_dilate
    cutoff_zero innerTube)
open Submission.Obl.Clifford__interiorJetBounds.Frame (level smooth_level compact_section
    dilate dilate_one tube_zero)
open scoped Topology ContDiff

namespace Submission.Obl.Clifford__roundDescent

variable {H : Profile} {δ : ℝ} {J : Y → X} {p : Point} {r a : ℝ} {k : ℕ}

def fade (δ r : ℝ) := 1 - Real.smoothTransition (4 * (r / δ)^2 - 1)

theorem sm_fade (δ : ℝ) : ContDiff ℝ ∞ (fade δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.div_const δ).pow 2)).sub contDiff_const))

theorem fade_zero (δ : ℝ) : fade δ 0 = 1 := by
  simp [fade, Real.smoothTransition.zero_of_nonpos]

theorem norm_smooth (hp : 0 < level p) : ContDiffAt ℝ ∞ unitRep p := by
  have ht : ContDiffAt ℝ ∞ unitScale p := (radius_smooth hp).inv (Real.sqrt_pos.mpr hp).ne'
  exact (ht.smul contDiffAt_fst).prodMk ((ht.pow 2).mul contDiffAt_snd)

theorem radius_dilate (ha : 0 < a) (p : Point) : radius (dilate a p) = a * radius p := by
  change Real.sqrt (level (dilate a p)) = _
  rw [Submission.Obl.Clifford__roundTube.dilate_level,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rfl

namespace Patch

variable (P : Patch H δ J) {f : Y → ℝ}

def factor (p : Point) := P.χ p * ((P.G p).2.2 * fade δ (P.G p).2.1)
def core (f : Y → ℝ) (p : Point) := P.factor p * f (P.G p).1
def field (f : Y → ℝ) (p : Point) := radius p * P.core f (unitRep p)

theorem off_core (f : Y → ℝ) (hp : p ∉ tsupport P.χ) : P.core f =ᶠ[𝓝 p] 0 := by
  filter_upwards [P.off hp] with q hq
  simp [core,factor,hq]

theorem sm_factor (hp : p ∈ tsupport P.χ) : ContDiffAt ℝ ∞ P.factor p := by
  have h := (P.ok hp).2.2.1
  exact P.sm.contDiffAt.mul (h.snd.snd.mul ((sm_fade δ).contDiffAt.comp p h.snd.fst))

theorem sm_core (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P.core f) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases h : p ∈ tsupport P.χ
  · exact (P.sm_factor h).mul (hf.contDiffAt.comp p (P.ok h).2.2.1.fst)
  exact contDiffAt_const.congr_of_eventuallyEq (P.off_core _ h)

theorem core_uj (D : DiskData k) : UJ unitSection 3 (fun i => P.core (D.f i)) := by
  let K := unitSection ∩ tsupport P.χ
  have hc : IsCompact K := compact_section.inter_right (isClosed_tsupport _)
  have h : UJ K 3 (fun i => P.core (D.f i)) :=
    (UJ.fixed (Ball k) 3 hc (fun _ hx => P.sm_factor hx.2)).mul
      ((UJ.fixed _ 3 hc (p := fun p => (P.G p).1) (fun _ hx => (P.ok hx.2).2.2.1.fst)).comp
        D.bd (fun _ _ hx => P.coordinates hx.2 hx.1.1))
  refine ⟨fun i _ _ => (P.sm_core (D.sm i)).contDiffAt,fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound j hj
  refine ⟨C,hC,fun i x hx => ?_⟩
  simp only [Pi.one_apply,mul_one]
  by_cases hs : x ∈ tsupport P.χ
  · exact hb i x ⟨hx,hs⟩
  rw [((P.off_core _ hs).iteratedFDeriv ℝ j).self_of_nhds]
  simpa using hC

/-- Near any nonvertex point with nonpositive level the extension vanishes.
For nearby points of positive level, the normalized last coordinate is below -1. -/
theorem field_off (f : Y → ℝ) (hp : p ≠ 0) (hl : level p ≤ 0) :
    P.field f =ᶠ[𝓝 p] 0 := by
  have hs : p.2 < 0 := lt_of_not_ge (fun h => hl.not_gt
    (Submission.Lib.CliffordStationary.mass_pos h hp))
  have ht : level p + p.2 < 0 := add_neg_of_nonpos_of_neg hl hs
  filter_upwards [(smooth_level.continuous.continuousAt.add continuousAt_snd).eventually
    (gt_mem_nhds ht)] with q hq
  change level q + q.2 < 0 at hq
  change Real.sqrt (level q) * P.core f (unitRep q) = 0
  rcases le_or_gt (level q) 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,zero_mul]
  have hq' : unitRep q ∉ tsupport P.χ := by
    intro hd
    have hu : -1 < (Real.sqrt (level q))⁻¹ ^ 2 * q.2 := (P.ok hd).1
    rw [inv_pow,Real.sq_sqrt h.le,← div_eq_inv_mul,lt_div_iff₀ h] at hu
    linarith
  rw [(P.off_core _ hq').eq_of_nhds,Pi.zero_apply,mul_zero]

theorem smooth_field (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (P.field f) {0}ᶜ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  rcases le_or_gt (level p) 0 with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (P.field_off f hp h)
  exact (radius_smooth h).mul ((P.sm_core hf).contDiffAt.comp p (norm_smooth h))

theorem field_uj (D : DiskData k) : UJ unitSection 3 (fun i => P.field (D.f i)) := by
  have h (q : Point) (hq : q ∈ unitSection) : 0 < level q :=
    zero_lt_one.trans_eq (Eq.symm hq.2)
  have hn : MapsTo unitRep unitSection unitSection := by
    intro q hq
    rwa [unitRep,scale_section hq,dilate_one]
  exact (UJ.fixed (Ball k) 3 compact_section (fun q hq => radius_smooth (h q hq))).mul
    ((UJ.fixed _ 3 compact_section (fun q hq => norm_smooth (h q hq))).comp (P.core_uj D)
      (fun _ => hn))

theorem homog (f : Y → ℝ) (ha : 0 < a) (p : Point) :
    P.field f (dilate a p) = a * P.field f p := by
  rw [field,field,unit_dilate ha,radius_dilate ha,mul_assoc]

theorem tube_eq (T : TubeChart H δ J) (f : Y → ℝ) {y : Y} (hy : y ∈ disk)
    (hr : |r| < δ) :
    P.field f (tube H (base J y) r) = fade δ r * f y := by
  have hq := T.bij.mapsTo hy
  let q := tube H (base J y) r
  have h : 0 < level q := positive_tube T P.inv hq.1 hq.2 hr
  have ha : 0 < unitScale q := inv_pos.mpr (Real.sqrt_pos.mpr h)
  have he : P.G (unitRep q) = (y,r,unitScale q) := P.inv y hy r hr _ ha
  change P.field f q = _
  rw [field,core,factor,he]
  dsimp only
  rcases le_or_gt |r| (3 * δ / 4) with hin|hout
  · have hc := P.one (unitRep q) ⟨(base J y,r),⟨hq,abs_le.mp hin⟩,rfl⟩
    have hmul : radius q * unitScale q = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'
    rw [hc,one_mul,← mul_assoc,← mul_assoc,hmul,one_mul]
  · have hz : fade δ r = 0 := cutoff_zero T.width hout
    simp [hz]

theorem base_eq (T : TubeChart H δ J) (f : Y → ℝ) {y : Y} (hy : y ∈ disk) :
    P.field f (base J y) = f y := by
  simpa only [tube_zero,fade_zero,one_mul] using
    P.tube_eq T f hy (show |(0:ℝ)| < δ by simpa using T.width)

theorem frame_eq (T : TubeChart H δ J) (f : Y → ℝ) {y : Y} (hy : y ∈ disk)
    (hr : |r| < δ) (ha : 0 < a) :
    P.field f (frame H J (y,r,a)) = a * (fade δ r * f y) := by
  change P.field f (dilate a (tube H (base J y) r)) = _
  rw [P.homog f ha,P.tube_eq T f hy hr]

theorem supported (hs : 0 ≤ p.2) (hp : P.field f p ≠ 0) :
    ∃ y ∈ disk, ∃ r : ℝ, |r| < δ ∧ ∃ a : ℝ, 0 < a ∧ p = frame H J (y,r,a) := by
  have hl : 0 < level p := lt_of_not_ge fun hl =>
    hp (mul_eq_zero_of_left (Real.sqrt_eq_zero_of_nonpos hl) _)
  have hm : unitRep p ∈ tsupport P.χ := by
    by_contra hn
    apply hp
    rw [field,(P.off_core _ hn).eq_of_nhds,Pi.zero_apply,mul_zero]
  have hy := P.coordinates hm (mul_nonneg (sq_nonneg _) hs)
  obtain ⟨_,he,_,hr,ha⟩ := P.ok hm
  refine ⟨_,hy,_,hr,radius p * (P.G (unitRep p)).2.2,
    mul_pos (Real.sqrt_pos.mpr hl) ha,?_⟩
  exact (Submission.Obl.Clifford__roundTube.restore_right hl he).symm

end Patch
end Submission.Obl.Clifford__roundDescent
