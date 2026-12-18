import Submission.Obl.Clifford__gaussianProfile.Track

/-! # First exit for the driven triangle with a bound on the integral alone -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStrip (Signed)
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Obl.Clifford__gaussianDriveStep (first_order)
open Submission.Obl.Clifford__stripDrivenStep (moved moved_amp moved_zero moved_sm Family linear_scale)
open Submission.Obl.Clifford__continueProfile (uniform)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

variable {n : ℕ} {A a f : Function2} {S : Set Position} {t : ℝ} {Z : Family}

theorem stable (h : Meets (interior S) A) (ha : Amplitude A)
    (hz : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ∀ᶠ x in 𝓝 (0:Pair), Meets S (moved A Z x) := by
  let U := moved A Z
  have hc : ContDiff ℝ ∞ (Function.uncurry U) := moved_sm ha.1 hz
  have hd : ContDiff ℝ ∞ (fun x : Pair × Pair => fderiv ℝ (U x.1) x.2) :=
    ContDiff.fderiv (f := fun x : Pair × Pair => U x.1)
      (hc.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)
  let J (x : Pair × Pair) := (x.2,U x.1 x.2,dr (U x.1) x.2,dt (U x.1) x.2)
  have hj : Continuous J := continuous_snd.prodMk (hc.continuous.prodMk
    ((hd.continuous.clm_apply continuous_const).prodMk (hd.continuous.clm_apply continuous_const)))
  unfold Meets
  refine uniform compact (fun p hp => (hj.tendsto (0,p)).eventually ?_)
  change S ∈ 𝓝 (p,moved A Z 0 p,dr (moved A Z 0) p,dt (moved A Z 0) p)
  rw [moved_zero]
  exact mem_interior_iff_mem_nhds.mp (h p hp)

theorem light (hz : ContDiff ℝ ∞ (Function.uncurry Z))
    (hu : ∀ x, Amplitude (Z x)) (hm : mass (Z 0) ≤ 69000/(10^n)^2) :
    ∀ᶠ x in 𝓝 (0:Pair), mass (Z x) ≤ (263/10^n)^2 := by
  apply Cost.below (fun x => (hu x).1.continuous) (hu 0).1.continuous _ (by positivity)
    (hm.trans_lt (by rw [div_pow]; gcongr; norm_num))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply uniform compact
  intro p hp
  let h : Continuous (fun x : Pair × Pair => dist (Z 0 x.2) (Z x.1 x.2)) :=
    ((hu 0).1.continuous.comp continuous_snd).dist hz.continuous
  exact (h.tendsto _).eventually (gt_mem_nhds (by simp [hε]))

def Invert (n : ℕ) (f : Function2) (t : ℝ) (A : Function2) : Prop :=
  TrivialKernel 1 f t A ∧ ∀ V, Linearized 1 f t A V 1 → mass V ≤ 69000/(10^n)^2

theorem advance (h : Barrier n a f S) (ha : Continuous a) (hf : Signed f)
    (ht : t ∈ Ioc (0:ℝ) 1) (s : Leaf) (hi : Meets S s.A) (hs : Solves 1 f t s.A)
    (hb : mass (s.A-a) ≤ budget n t ^ 2) (hk : Invert n f t s.A) :
    ∃ r ∈ accessible n S a f, r < t := by
  obtain ⟨Z,z,hZ,hz,hlim,hsol⟩ := s.matchG.sequence hf hs hk.1
  have hl : Linearized 1 f t s.A (Z 0) (-1) := by
    refine ⟨hz 0,fun p hp => first_order s.matchG hf.smooth hs hZ hp hlim
      (hsol.mono fun i hi => hi.1.ne') ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hsol] with i hh
    simp only [mul_neg_one,← sub_eq_add_neg,hh.2 p hp,mul_zero]
  have hg : mass (Z 0) ≤ 69000/(10^n)^2 := by
    have hh := hk.2 ((-1:ℝ) • Z 0) (by simpa only [neg_mul_neg,one_mul] using linear_scale (-1) hl)
    rwa [CliffordStripMass.mass_smul,neg_sq,one_pow,one_mul] at hh
  have h₁ := hlim.eventually (stable (h.strict _ ht _ s.amp hi hs hb) s.amp hZ)
  have h₂ := hlim.eventually (light hZ hz hg)
  obtain ⟨i,⟨hp,hp'⟩,hi',hm,hlt⟩ :=
    (hsol.and (h₁.and (h₂.and (hlim.fst_nhds.eventually (gt_mem_nhds ht.1))))).exists
  refine ⟨t-(z i).1, enter h ⟨sub_nonneg.mpr hlt.le,(sub_le_self _ hp.le).trans ht.2⟩
    (moved_amp s.amp hz _) hi' hp' ?_,sub_lt_self t hp⟩
  have hh : mass ((z i).1 • Z (z i)) ≤ ((z i).1 * (263/10^n))^2 := by
    rw [CliffordStripMass.mass_smul,mul_pow]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  rw [show moved s.A Z (z i) - a = s.A-a + (z i).1 • Z (z i) from by unfold moved; abel,
    show budget n (t-(z i).1) = budget n t + (z i).1*(263/10^n) by unfold budget; ring]
  exact Cost.add (s.amp.1.continuous.sub ha) ((hz _).1.continuous.const_smul _)
    (positive n ⟨ht.1.le,ht.2⟩) (by positivity) hb hh

theorem contact (h : Barrier n a f S) (r : Reference 1 a f)
    (hk : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s : Leaf, Solves 1 f t s.A →
      mass (s.A-a) ≤ budget n t ^ 2 → Invert n f t s.A) :
    (0:ℝ) ∈ accessible n S a f := by
  have ha := r.amplitude.1.continuous
  have hf : Signed f := ⟨r.smooth,r.odd⟩
  have hc := isCompact_Icc.of_isClosed_subset (track_closed h ha hf) (fun _ ht => ht.1)
  obtain ⟨t,ht,ht'⟩ := hc.exists_isMinOn ⟨1,track_start h r⟩ continuousOn_id
  rcases ht.1.1.eq_or_lt with he|hp
  · rwa [he]
  obtain ⟨s,h₁,hs,h₂⟩ := ht.2
  obtain ⟨u,hu,hu'⟩ := advance h ha hf ⟨hp,ht.1.2⟩ s h₁ hs h₂ (hk _ ⟨hp,ht.1.2⟩ s hs h₂)
  exact (hu'.not_ge (ht' hu)).elim

end Submission.Obl.Clifford__gaussianProfile.Drive
