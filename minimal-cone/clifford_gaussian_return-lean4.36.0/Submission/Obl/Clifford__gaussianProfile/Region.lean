import Submission.Obl.Clifford__gaussianProfile.Levels

/-! # From strict comparison for the displacement to the continuation hypotheses

The closed set S may place joint constraints on the value and partial
derivatives. We also impose an independent uniform bound on the value,
which improves by the integral estimate and outer comparison. -/
open Set
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt dr_smooth dt_smooth)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordTrialChart (Model)
open Submission.Lib.CliffordFixed (U)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

variable {S : Set Position} {a f A V : Function2}

/-- The two simultaneous radial caps as a single continuous function. -/
def envelope : Band where
  R p := (1/10^6) / max (1/10) |p.1-1|
  Q _ := 1/10^6
  rad := by
    have hn (x : Pair) : max (1/10:ℝ) |x.1-1| ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left ..))
    fun_prop (disch := exact hn _)
  ang := continuous_const
  size := by
    intro p _
    have h := le_max_left (1/10:ℝ) |p.1-1|
    have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) h
    refine ⟨div_pos (by norm_num) hd, (div_le_iff₀ hd).mpr ?_, ?_, by norm_num, le_rfl⟩
    · linarith
    · rw [← mul_div_assoc,div_le_iff₀ hd]
      linarith only [le_max_right (1/10:ℝ) |p.1-1|]

theorem fits_envelope (h : ∀ p ∈ domain, |dr V p| ≤ 1/10^5 ∧
    |p.1-1| * |dr V p| ≤ 1/10^6 ∧ |dt V p| ≤ 1/10^6) : envelope.Fits V := by
  intro p hp
  obtain ⟨hr,hs,hq⟩ := h p hp
  have hd : 0 < max (1/10:ℝ) |p.1-1| := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  refine ⟨(le_div_iff₀ hd).mpr ?_,hq⟩
  rcases le_total (1/10:ℝ) |p.1-1| with h|h
  · rw [max_eq_right h,mul_comm]
    exact hs
  · rw [max_eq_left h]
    linarith

def subtractJet (a : Function2) (x : Position) : Position :=
  (x.1, x.2.1 - a x.1, x.2.2.1 - dr a x.1, x.2.2.2 - dt a x.1)

theorem subtractJet_cont (ha : Amplitude a) : Continuous (subtractJet a) :=
  continuous_fst.prodMk ((continuous_snd.fst.sub (ha.1.continuous.comp continuous_fst)).prodMk
    ((continuous_snd.snd.fst.sub ((dr_smooth ha.1).continuous.comp continuous_fst)).prodMk
     (continuous_snd.snd.snd.sub ((dt_smooth ha.1).continuous.comp continuous_fst))))

theorem subtractJet_apply (ha : Amplitude a) (hA : Amplitude A) (p : Pair) :
    subtractJet a (p,A p,dr A p,dt A p) =
    (p,(A-a) p,dr (A-a) p,dt (A-a) p) := by
  unfold dr dt
  rw [fderiv_sub (hA.1.differentiable (by simp) _)
    (ha.1.differentiable (by simp) _)]
  rfl

def restricted (a : Function2) (S : Set Position) : Set Position :=
  subtractJet a ⁻¹' (S ∩ {x | |x.2.1| ≤ 1/10^6})

theorem displace (ha : Amplitude a) (hA : Amplitude A) (hm : Meets (restricted a S) A) :
    Meets S (A-a) ∧ ∀ p ∈ domain, |(A-a) p| ≤ 1/10^6 := by
  have h (p) (hp : p ∈ domain) := hm p hp
  simp only [restricted,mem_preimage,subtractJet_apply ha hA,mem_inter_iff,mem_ofPred_eq] at h
  exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

theorem strict_region (ha : Amplitude a) (hA : Amplitude A) (hm : Meets (interior S) (A-a))
    (hv : ∀ p ∈ domain, |(A-a) p| ≤ 6/10^17) :
    Meets (interior (restricted a S)) A := by
  let K := interior S ∩ {x : Position | |x.2.1| < 1/10^6}
  have ho : IsOpen K :=
    isOpen_interior.inter (isOpen_lt continuous_snd.fst.abs continuous_const)
  have hi : subtractJet a ⁻¹' K ⊆ restricted a S :=
    fun x hx => ⟨interior_subset hx.1,(show |(subtractJet a x).2.1| < 1/10^6 from hx.2).le⟩
  intro p hp
  apply interior_maximal hi (ho.preimage (subtractJet_cont ha))
  rw [mem_preimage,subtractJet_apply ha hA]
  exact ⟨hm p hp,(hv p hp).trans_lt (by norm_num : (6:ℝ)/10^17 < 1/10^6)⟩

theorem enclose (ha : Sharp a) (hm : Model U a) (hr : Seed a f)
    (hζ : ∀ x, |f x| ≤ 2/10^30 * |x.2|)
    (hw : ∀ p ∈ domain, |f (CliffordTriangle.Triangle.chart a p)| ≤ 4/10^45)
    (hc : IsClosed S) (h₀ : ∀ p ∈ domain, (p,(0:ℝ),(0:ℝ),(0:ℝ)) ∈ interior S)
    (hd : ∀ V, Amplitude V → Meets S V → ∀ p ∈ domain, |dr V p| ≤ 1/10^5 ∧
      |p.1-1| * |dr V p| ≤ 1/10^6 ∧ |dt V p| ≤ 1/10^6)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ∀ A, Amplitude A → Solves 1 f t A →
      mass (A-a) ≤ (44/10^43*(1-t))^2 → Meets S (A-a) →
      (∀ p ∈ domain, |(A-a) p| ≤ 6/10^17 ∧ (p.1 ≤ 0.98 → |(A-a) p| ≤ 9/10^18) ∧
        (p.1 ∈ Icc 0.001 0.97 → |(A-a) p| ≤ 31/10^21) ∧
        (p.1 ∈ Icc 0.9 0.98 → |(A-a) p| ≤ 22/10^20)) →
      Meets (interior S) (A-a)) : Barrier 43 a f (restricted a S) := by
  have hj (A) (hA : Amplitude A) (hs : Meets (restricted a S) A) : envelope.Fits (A-a) :=
    fits_envelope (hd _ (Band.difference ha.amplitude hA) (displace ha.amplitude hA hs).1)
  have hrange (A) (hA : Amplitude A) (hs : Meets (restricted a S) A) : Range A := by
    apply envelope.range ha hA
    intro p hp
    have hh := hj A hA hs _ hp
    rw [dr,dt,fderiv_sub (hA.1.differentiable (by simp) _)
      (ha.amplitude.1.differentiable (by simp) _)] at hh
    exact ⟨(displace ha.amplitude hA hs).2 p hp,hh⟩
  refine ⟨(hc.inter (isClosed_le continuous_snd.fst.abs continuous_const)).preimage
    (subtractJet_cont ha.amplitude),hrange,?_,?_⟩
  · intro p hp
    simp only [restricted,mem_preimage,subtractJet,sub_self,mem_inter_iff,mem_ofPred_eq,abs_zero]
    exact ⟨interior_subset (h₀ p hp),by norm_num⟩
  · intro t ht A hA hs hsol hb
    have hmass : mass (A-a) ≤ 7/10^82 := by
      have hu : budget 43 t ≤ 264/10^43 := by unfold budget; linarith [ht.1]
      exact hb.trans ((pow_le_pow_left₀ (positive 43 ⟨ht.1.le,ht.2⟩).le hu 2).trans (by norm_num))
    have hf := hj A hA hs
    obtain ⟨hc',hd',hu⟩ := Finite.bounds (reference hr) hw ht hA (hrange A hA hs).margin hsol
    have hv {x} (hx : x ∈ domain) :=
      Outer.value ha hr (Rim.verified hm) hζ ht hA hf hsol hmass hd' hx
    apply strict_region ha.amplitude hA _ (fun _ hp => hv hp)
    rcases ht.2.eq_or_lt with ht'|ht'
    · have eq : EqOn (A-a) (fun _ => (0:ℝ)) domain :=
        fun p hp => sub_eq_zero.mpr (hu ht' hp)
      have hg := Submission.Obl.Clifford__stripRegularity.Descent.deriv_congr
        Submission.Obl.Clifford__stripRegularity.Descent.domain_unique eq
        (fun _ _ => differentiableAt_const _) (fun _ _ =>
          (Band.difference ha.amplitude hA).1.differentiable (by simp) _)
      intro p hp
      rw [dr,dt,hg hp,eq hp,fderiv_const_apply]
      exact h₀ p hp
    refine he t ⟨ht.1,ht'⟩ A hA hsol ?_ (displace ha.amplitude hA hs).1 ?_
    · rwa [show (44:ℝ)/10^43 = 1100*(4/10^45) by norm_num]
    have hV := Band.difference ha.amplitude hA
    exact fun p hp => ⟨hv hp,Samples.values hV hf ht hd' p hp⟩

end Submission.Obl.Clifford__gaussianProfile.Drive
