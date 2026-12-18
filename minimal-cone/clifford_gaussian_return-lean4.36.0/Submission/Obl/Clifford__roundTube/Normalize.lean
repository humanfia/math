import Submission.Obl.Clifford__roundTube.Frame

/-! Extend the inverse near the core to arbitrary positive dilations.
First move to the unit section, invert there, then restore the scale.
The normalization is defined and smooth on an open set containing the
rim since it only requires positivity of the total level. -/

open CliffordGaussianReturn hiding disk
open Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge Submission.Lib.CliffordRound
open Submission.Obl.Clifford__interiorJetBounds
open Submission.Obl.Clifford__radialParametrizations (dotSmooth invertible inverseCompact)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

open Submission.Obl.Clifford__interiorJetBounds.Frame
  (dilate level smooth_level dilate_one tube_zero)

variable {H : Profile} {J : Y → X} {g : Point → Params} {p : Point} {a : ℝ}

def scaleParams (a : ℝ) (w : Params) : Params := (w.1,w.2.1,a*w.2.2)

def restore (g : Point → Params) (p : Point) : Params :=
  scaleParams (Real.sqrt (level p)) (g (unitRep p))

theorem dilate_level (a : ℝ) (q : Point) : level (dilate a q) = a^2 * level q := by
  simp only [dilate,level,dot_left,dot_right]
  ring

theorem dilate_comp (a b : ℝ) (q : Point) :
    dilate a (dilate b q) = dilate (a*b) q := by
  simp only [dilate,smul_smul,mul_pow,mul_assoc]

theorem restore_left (ha : 0 < a) :
    restore g (dilate a p) = scaleParams (a * Real.sqrt (level p)) (g (unitRep p)) := by
  rw [restore,unit_dilate ha,dilate_level,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

theorem restore_right (hp : 0 < level p) (he : frame H J (g (unitRep p)) = unitRep p) :
    frame H J (restore g p) = p := by
  have h (b : ℝ) (w : Params) : frame H J (scaleParams b w) = dilate b (frame H J w) :=
    (dilate_comp b w.2.2 (tube H (base J w.1) w.2.1)).symm
  rw [restore,h,he,unitRep,dilate_comp,unitScale,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',dilate_one]

theorem restore_smooth (hp : 0 < level p) (hs : ContDiffAt ℝ ∞ g (unitRep p)) :
    ContDiffAt ℝ ∞ (restore g) p := by
  have hr := smooth_level.contDiffAt.sqrt hp.ne'
  have hu : ContDiffAt ℝ ∞ unitScale p := hr.inv (Real.sqrt_pos.mpr hp).ne'
  have hq : ContDiffAt ℝ ∞ unitRep p :=
    (hu.smul contDiffAt_fst).prodMk ((hu.pow 2).mul contDiffAt_snd)
  have hg := hs.comp p hq
  exact hg.fst.prodMk (hg.snd.fst.prodMk (hr.mul hg.snd.snd))

def atUnit (H : Profile) (J : Y → X) (g : Point → Params) (v : ℝ × Y) : Prop :=
  let q := tube H (base J v.2) v.1
  0 < level q ∧ g (unitRep q) = (v.2,v.1,unitScale q) ∧
    ∀ᶠ p in 𝓝 (unitRep q), frame H J (g p) = p ∧ ContDiffAt ℝ ∞ g p

def inverseAtScale (H : Profile) (J : Y → X) (G : Point → Params) (y : Y) (r : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    (∀ᶠ z in 𝓝 (y,r,a), G (frame H J z) = z) ∧
    ∀ᶠ p in 𝓝 (frame H J (y,r,a)), frame H J (G p) = p ∧ ContDiffAt ℝ ∞ G p

theorem extend_scale {y : Y} {r : ℝ} (h : ∀ᶠ v in 𝓝 (r,y), atUnit H J g v) :
    inverseAtScale H J (restore g) y r := by
  intro b hb
  constructor
  · have hc : Tendsto (fun z : Params => (z.2.1,z.1)) (𝓝 (y,r,b)) (𝓝 (r,y)) :=
      continuousAt_snd.fst.tendsto.prodMk_nhds continuousAt_fst.tendsto
    have ht : Tendsto (fun z : Params => z.2.2) (𝓝 (y,r,b)) (𝓝 b) :=
      continuousAt_snd.snd.tendsto
    filter_upwards [hc.eventually h,ht.eventually (lt_mem_nhds hb)] with z hz ha
    let q := tube H (base J z.1) z.2.1
    have hp : 0 < level q := hz.1
    have he : g (unitRep q) = (z.1,z.2.1,unitScale q) := hz.2.1
    change restore g (dilate z.2.2 q) = z
    rw [restore_left ha,he]
    exact Prod.ext rfl (Prod.ext rfl (mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hp).ne' _))
  · let q := tube H (base J y) r
    have hp : 0 < level q := h.self_of_nhds.1
    have hd : 0 < level (dilate b q) := by
      rw [dilate_level]
      exact mul_pos (sq_pos_of_pos hb) hp
    have hu := (unit_cont hd).tendsto
    rw [unit_dilate hb] at hu
    change ∀ᶠ p in 𝓝 (dilate b q), frame H J (restore g p) = p ∧ ContDiffAt ℝ ∞ (restore g) p
    filter_upwards [hu.eventually h.self_of_nhds.2.2,
      smooth_level.continuous.continuousAt.eventually (lt_mem_nhds hd)] with p h' hp'
    exact ⟨restore_right hp' h'.1, restore_smooth hp' h'.2⟩

/-- Uniformity in the transverse coordinate, including ambient neighborhoods
of all points of the closed disk. -/
theorem scale_inverse (hh : Admissible H) (ht : Transverse H) (hj : SectionChart H J) :
    ∃ G : Point → Params, ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ disk, inverseAtScale H J G y r := by
  obtain ⟨g,hg⟩ := core_inverse hh ht hj
  refine ⟨restore g,?_⟩
  apply Submission.Obl.Clifford__radialParametrizations.tube disk_geometry.1
  intro y hy
  have h : ∀ᶠ v in 𝓝 ((0:ℝ),y), atUnit H J g v := by
    let q (v : ℝ × Y) := tube H (base J v.2) v.1
    have hs : base J y ∈ unitSection := (hj.bij.mapsTo hy).1
    have hl : 0 < level (base J y) := by rw [show level (base J y) = 1 from hs.2]; exact zero_lt_one
    have hb : ContDiffAt ℝ ∞ (base J) y :=
      (hj.smooth y hy).self_of_nhds.prodMk (contDiffAt_const.sub dotSmooth.contDiffAt)
    have hy' : Tendsto Prod.snd (𝓝 ((0:ℝ),y)) (𝓝 y) := continuousAt_snd
    have hr' : Tendsto Prod.fst (𝓝 ((0:ℝ),y)) (𝓝 (0:ℝ)) := continuousAt_fst
    have hc : Tendsto q (𝓝 (0,y)) (𝓝 (base J y)) := by
      have h' := (Frame.smooth_tube (r := 0) hh (Frame.section_ne hs) (Frame.den_pos hs)).continuousAt.tendsto
      rw [tube_zero] at h'
      have t := h'.comp ((hb.continuousAt.tendsto.comp hy').prodMk_nhds hr')
      exact t
    have hu := (unit_cont hl).tendsto.comp hc
    have hsc := (unit_scale_cont hl).tendsto.comp hc
    rw [unitRep,scale_section hs,dilate_one] at hu
    rw [scale_section hs] at hsc
    have hw : Tendsto (fun v : ℝ × Y => (v.2,v.1,unitScale (q v))) (𝓝 (0,y)) (𝓝 (y,0,1)) :=
      hy'.prodMk_nhds (hr'.prodMk_nhds hsc)
    filter_upwards [hc.eventually (smooth_level.continuous.continuousAt.eventually
      (lt_mem_nhds hl)),hw.eventually (hg _ hy).1,hu.eventually (hg _ hy).2.eventually_nhds]
      with v hp he hs'
    exact ⟨hp,he,hs'⟩
  rw [← nhds_prod_eq]
  exact h.eventually_nhds.mono fun _ hv => extend_scale hv

end Submission.Obl.Clifford__roundTube
