-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/MarkedLift.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.EndIsotopy

/-! Radial and longitudinal control of a lift of a marked open tube. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Function Metric Topology Filter Set
open Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy (compress_ends)

variable {A : Type*} [MetricSpace A] [CompactSpace A]

/-- The normal exponential, keeping the longitudinal coordinate. -/
def normalExp (p : LogSpace A) : A × ℂ := (p.1, (Complex.mk p.2.1 p.2.2).exp)

private theorem nearAxis {U : Set (A × ℂ)} (ho : IsOpen U) (hin : ∀ a, (a,0) ∈ U) :
    ∃ r > 0, ∀ (a : A) (z : ℂ), ‖z‖ < r → (a,z) ∈ U := by
  obtain ⟨W, V, _, Vop, hW, hV, hU⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) ho
    (show (univ : Set A) ×ˢ ({0} : Set ℂ) ⊆ U by rintro ⟨a,z⟩ ⟨_,hz⟩; obtain rfl : z = 0 := hz; exact hin a)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (Vop.mem_nhds (hV (mem_singleton _)))
  exact ⟨r,hr,fun a z h => hU ⟨hW (mem_univ a), hrV (mem_ball_zero_iff.mpr h)⟩⟩

omit [MetricSpace A] [CompactSpace A] in
private theorem exp_left {r : ℝ} (hr : 0 < r) (p : LogSpace A)
    (hp : p.2.1 ≤ Real.log (r/2)) : ‖(normalExp p).2‖ < r := by
  change ‖(Complex.mk p.2.1 p.2.2).exp‖ < r
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.mpr hp).trans_lt (by rw [Real.exp_log (half_pos hr)]; exact half_lt_self hr)

private theorem end_base (h : A × ℂ ≃ₜ A × ℂ) (axis : ∀ a, h (a,0) = (a,0))
    (F : LogSpace A ≃ₜ LogSpace A) (lift : ∀ p, normalExp (F p) = h (normalExp p)) :
    FixesBaseAtEnd F := by
  intro ε hε
  let U := {q : A × ℂ | dist (h q).1 q.1 < ε}
  have ho : IsOpen U := isOpen_lt (h.continuous.fst.dist continuous_fst) continuous_const
  have ha (a : A) : (a,0) ∈ U := by simpa [U,axis] using hε
  obtain ⟨r,hr,hU⟩ := nearAxis ho ha
  refine ⟨Real.log (r/2),fun p hp => ?_⟩
  have hl := congrArg Prod.fst (lift p)
  change (F p).1 = (h (normalExp p)).1 at hl
  rw [hl]
  exact hU _ _ (exp_left hr p hp)

private theorem end_radius (h : A × ℂ ≃ₜ A × ℂ) (axis : ∀ a, h (a,0) = (a,0))
    (F : LogSpace A ≃ₜ LogSpace A) (lift : ∀ p, normalExp (F p) = h (normalExp p))
    (R : ℝ) : (∃ l, ∀ p, p.2.1 ≤ l → (F p).2.1 ≤ R) ∧
      (∃ u, ∀ p, u ≤ p.2.1 → R ≤ (F p).2.1) := by
  have he (p : LogSpace A) : Real.exp (F p).2.1 = ‖(h (normalExp p)).2‖ := by
    exact (Complex.norm_exp (Complex.mk (F p).2.1 (F p).2.2)).symm.trans (congrArg (fun q : A × ℂ => ‖q.2‖) (lift p))
  constructor
  · let U := {q : A × ℂ | ‖(h q).2‖ < Real.exp R}
    have ho : IsOpen U := isOpen_lt h.continuous.snd.norm continuous_const
    have ha (a : A) : (a,0) ∈ U := by simpa [U,axis] using Real.exp_pos R
    obtain ⟨r,hr,hU⟩ := nearAxis ho ha
    refine ⟨Real.log (r/2),fun p hp => Real.exp_le_exp.mp ?_⟩
    rw [he]
    exact (hU _ _ (exp_left hr p hp)).le
  · let K := (univ : Set A) ×ˢ closedBall (0 : ℂ) (Real.exp R)
    have kc : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
    obtain ⟨B,hB,bd⟩ := ((kc.image h.symm.continuous).image continuous_snd).isBounded.exists_pos_norm_le
    refine ⟨Real.log (B+1),fun p hp => ?_⟩
    by_contra! hn
    have inK : h (normalExp p) ∈ K := ⟨trivial,mem_closedBall_zero_iff.mpr
      ((he p).symm.le.trans (Real.exp_le_exp.mpr hn.le))⟩
    have hbd := bd _ (mem_image_of_mem Prod.snd (mem_image_of_mem h.symm inK))
    rw [h.symm_apply_apply] at hbd
    change ‖(Complex.mk p.2.1 p.2.2).exp‖ ≤ B at hbd
    rw [Complex.norm_exp] at hbd
    have := Real.exp_le_exp.mpr hp
    rw [Real.exp_log (by positivity)] at this
    linarith

/-- A lift respecting the translation in the normal angle has bounded angular
displacement on each bounded range of log-radii, uniformly over the base. -/
private theorem strip_bound (F : LogSpace A ≃ₜ LogSpace A) {P : ℝ} (hP : 0 < P)
    (period : ∀ (a : A) s t, (F (a,s,t+P)).2.2 = (F (a,s,t)).2.2 + P) (r : ℝ) :
    ∃ C : ℝ, ∀ p : LogSpace A, |p.2.1| ≤ r → |(F p).2.2 - p.2.2| ≤ C := by
  let d (p : LogSpace A) := (F p).2.2 - p.2.2
  have hd : Continuous d := F.continuous.snd.snd.sub continuous_snd.snd
  let K := (univ : Set A) ×ˢ (Icc (-r) r ×ˢ Icc 0 P)
  have hc : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨B, ?_⟩
  rintro ⟨a,s,t⟩ hs
  have hp : Periodic (fun v => d (a,s,v)) P := fun v => by
    dsimp [d]
    rw [period]
    ring
  have h := hp.image_uIcc hP.ne' 0
  simp only [zero_add, uIcc_of_le hP.le] at h
  obtain ⟨w,hw,eq⟩ := h.symm ▸ mem_range_self (f := fun v => d (a,s,v)) t
  change ‖d (a,s,t)‖ ≤ B
  rw [← eq]
  exact hB (a,s,w) ⟨trivial, abs_le.mp hs, hw⟩

/-- Pointwise fixation of the marked core suffices for radially controlled
rescaling of a meridional lift. The normalization of the meridian gives the
indicated deck translation. -/
theorem isotopy_of_marked_lift (h : A × ℂ ≃ₜ A × ℂ) (axis : ∀ a, h (a,0) = (a,0))
    (F : LogSpace A ≃ₜ LogSpace A) (lift : ∀ p, normalExp (F p) = h (normalExp p))
    {P : ℝ} (hP : 0 < P)
    (deck : ∀ (a : A) s t, F (a,s,t+P) = ((F (a,s,t)).1, (F (a,s,t)).2.1, (F (a,s,t)).2.2+P)) :
    ∃ H : unitInterval → LogSpace A ≃ₜ LogSpace A,
      Continuous (fun q : unitInterval × LogSpace A => H q.1 q.2) ∧
      Continuous (fun q : unitInterval × LogSpace A => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl _ ∧ H 1 = F := by
  have axisInv (a : A) : h.symm (a,0) = (a,0) := h.symm_apply_eq.mpr (axis a).symm
  have invLift (p : LogSpace A) : normalExp (F.symm p) = h.symm (normalExp p) :=
    h.eq_symm_apply.mpr (by rw [← lift,F.apply_symm_apply])
  have ends := end_radius h axis F lift
  have endsInv := end_radius h.symm axisInv F.symm invLift
  obtain ⟨e,he⟩ := compress_ends (fun p : LogSpace A => p.2.1) (fun p => (F p).2.1)
    (fun r => by
      obtain ⟨s,hs⟩ := (ends r).2
      obtain ⟨u,hu⟩ := (endsInv r).2
      refine ⟨max s u, fun p => ⟨fun hp => hs p ((le_max_left ..).trans hp), fun hp => ?_⟩⟩
      simpa using hu (F p) ((le_max_right ..).trans hp))
    (fun r => by
      obtain ⟨s,hs⟩ := (ends r).1
      obtain ⟨u,hu⟩ := (endsInv r).1
      refine ⟨min s u, fun p => ⟨fun hp => hs p (hp.trans (min_le_left ..)), fun hp => ?_⟩⟩
      simpa using hu (F p) (hp.trans (min_le_right ..)))
  let k := (Homeomorph.refl A).prodCongr (e.toHomeomorph.prodCongr (Homeomorph.refl ℝ))
  let g := (k.symm.trans F).trans k
  have base (f : LogSpace A ≃ₜ LogSpace A) (hb : FixesBaseAtEnd f) :
      FixesBaseAtEnd ((k.symm.trans f).trans k) := by
    intro ε hε
    obtain ⟨s,hs⟩ := hb ε hε
    refine ⟨e s,fun p hp => hs (k.symm p) ((e.symm_apply_le).mpr hp)⟩
  have shift {p : LogSpace A} : g (p.1,p.2.1,p.2.2+P) =
      ((g p).1,(g p).2.1,(g p).2.2+P) := by
    change k (F (p.1,e.symm p.2.1,p.2.2+P)) = _
    rw [deck]
    rfl
  have invShift (a : A) (s t : ℝ) :
      (g.symm (a,s,t+P)).2.2 = (g.symm (a,s,t)).2.2 + P := by
    let p := g.symm (a,s,t)
    have eq := shift (p := p)
    rw [show g p = (a,s,t) from g.apply_symm_apply _] at eq
    exact congrArg (fun q : LogSpace A => q.2.2) (g.symm_apply_eq.mpr eq.symm)
  obtain ⟨H,hc,hi,h₀,h₁⟩ := isotopy_of_end_control g (base _ (end_base h axis F lift))
    (base _ (end_base h.symm axisInv F.symm invLift))
    (fun p => by simpa [k,g] using he (k.symm p))
    (fun r => by
      obtain ⟨u,hu⟩ := strip_bound g hP (fun a s t => congrArg (fun q : LogSpace A => q.2.2)
        (shift (p := (a,s,t)))) r
      obtain ⟨v,hv⟩ := strip_bound g.symm hP invShift r
      exact ⟨max u v, fun p hp => max_le_max (hu p hp) (hv p hp)⟩)
  refine ⟨fun t => (k.trans (H t)).trans k.symm,
    k.symm.continuous.comp (hc.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))),
    k.symm.continuous.comp (hi.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))), ?_, ?_⟩
  · apply Homeomorph.ext
    intro p
    change k.symm (H 0 (k p)) = p
    rw [h₀]
    exact k.symm_apply_apply _
  · apply Homeomorph.ext
    intro p
    change k.symm (H 1 (k p)) = F p
    rw [h₁]
    change k.symm (k (F (k.symm (k p)))) = _
    simp

end Submission.Obl.Piccirillo__matchProductTubesLocally
