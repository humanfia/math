import Submission.Obl.Clifford__uniformDisplacementCharts.Correction
import Submission.Obl.Clifford__uniformDisplacementCharts.Region

/-! Continue all the segments of a cylinder by the same finite subdivision.
At each stage the spatial correction is a globally smooth function of the
endpoint. The implicit identity holds on a neighborhood of every endpoint. -/
open CliffordGaussianReturn Filter Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__uniformDisplacementCharts

open Submission.Obl.Clifford__stripUniformJets (Sol)
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
open Submission.Obl.Clifford__stripUniformJets.Graph (mass_sm)

variable {o p e : Point} {H U W : Profile} {K : Set Point} {A r R d : ℝ}

def track (o e : Point) (w : Point → Point) (k : ℕ) (U : Profile) (x : Point) : Point :=
  o + (k:ℝ) • w x + U x • e

/-- A sufficient condition for the next point to lie in the set on
which the correction is available. -/
def Stays (K : Set Point) (o : Point) (H : Profile) (A R : ℝ) : Prop :=
  ∀ y : Point, 0 ≤ y.2 → ‖y-o‖ ≤ (1+A)*R → H y = 0 →
    ‖fderiv ℝ H y - fderiv ℝ H o‖ ≤ A*R → y ∈ K

theorem track_mem (hs : Stays K o H A R) (ht : 0 ≤ o.2)
    (he : ‖e‖ ≤ 1) (he' : e.2 = 0) (ha : 0 < A)
    {w : Point → Point} {k : ℕ} (hw : 0 ≤ (w p).2) (hk : (k:ℝ)*‖w p‖ ≤ R)
    (hu : ‖U p‖ ≤ A*((k:ℝ)*‖w p‖)) (hz : H (track o e w k U p) = 0)
    (hd : ‖fderiv ℝ H (track o e w k U p) - fderiv ℝ H o‖ ≤ A*((k:ℝ)*‖w p‖)) :
    track o e w k U p ∈ K := by
  have hA := mul_le_mul_of_nonneg_left hk ha.le
  refine hs _ ?_ ?_ hz (hd.trans hA)
  · change 0 ≤ o.2 + (k:ℝ)*(w p).2 + U p * e.2
    rw [he',mul_zero,add_zero]
    exact add_nonneg ht (mul_nonneg (by positivity) hw)
  · rw [track,add_assoc,add_sub_cancel_left,add_mul,one_mul]
    apply norm_add_le_of_le
    · rwa [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (hu.trans hA)

theorem Step.iterate (h : Step K H e A r W) (hs : Stays K o H A R)
    (ht : 0 ≤ o.2) (ho : o ∈ K) (hz : H o = 0)
    (he : ‖e‖ ≤ 1) (he' : e.2 = 0) (ha : 0 < A)
    {S : Set Point} {w : Point → Point} (hw : ContDiff ℝ ∞ w) (h0 : w o = 0)
    (hw' : ∀ p ∈ S, 0 ≤ (w p).2 ∧ ‖w p‖ < r)
    (k : ℕ) (hk : ∀ p ∈ S, (k:ℝ) * ‖w p‖ ≤ R) :
    ∃ U : Profile, ContDiff ℝ ∞ U ∧ U o = 0 ∧ ∀ p ∈ S,
      ‖U p‖ ≤ A*((k:ℝ) * ‖w p‖) ∧
      ‖fderiv ℝ H (track o e w k U p) - fderiv ℝ H o‖ ≤ A*((k:ℝ) * ‖w p‖) ∧
      track o e w k U p ∈ K ∧ ∀ᶠ y in 𝓝 p, H (track o e w k U y) = 0 := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0,contDiff_const,rfl,fun p _ => ?_⟩
    simp [track,ho,hz]
  | succ k ih =>
    obtain ⟨U,hU,hU0,hU'⟩ := ih (fun p hp =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
        (norm_nonneg (w p))).trans (hk p hp))
    let f := fun x => track o e w k U x + w x
    have hf : ContDiff ℝ ∞ f :=
      ((contDiff_const.add (contDiff_const.fun_smul hw)).add
        (hU.fun_smul contDiff_const)).add hw
    have hf0 : f o = o := by simp [f,track,h0,hU0]
    let V := fun x => U x + W (f x)
    have heq (x) : track o e w (k+1) V x = lifted e W (f x) := by
      simp only [track,V,lifted,f,Nat.cast_succ,add_smul,one_smul]
      abel
    refine ⟨V,hU.add (h.sm.comp hf),by simp [V,hf0,h.center o ho,hU0],fun p hp => ?_⟩
    obtain ⟨hup,hdu,hk',_⟩ := hU' p hp
    obtain ⟨hwv,hwd,hwz⟩ := h.move _ hk' _ (hw' p hp).2
    have hv : ‖V p‖ ≤ A*(((k+1:ℕ):ℝ) * ‖w p‖) := by
      refine (norm_add_le_of_le hup hwv).trans_eq ?_
      push_cast
      ring
    have hd : ‖fderiv ℝ H (track o e w (k+1) V p) - fderiv ℝ H o‖ ≤
        A*(((k+1:ℕ):ℝ) * ‖w p‖) := by
      rw [heq]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ H (track o e w k U p)) _).trans
        ((add_le_add hwd hdu).trans_eq ?_)
      push_cast
      ring
    have hvz : ∀ᶠ y in 𝓝 p, H (track o e w (k+1) V y) = 0 := by
      filter_upwards [(hf.continuous.tendsto p).eventually hwz] with y hy
      exact (congrArg H (heq y)).trans hy
    exact ⟨hv,hd,track_mem hs ht he he' ha (hw' p hp).1 (hk p hp) hv hvz.self_of_nhds hd,hvz⟩

theorem cylinder_sub (h : p ∈ cylinder o R) : ‖p-o‖ ≤ R := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  exact ⟨h.1,by linarith [h.2.2]⟩

/-- Choose a common subdivision for all the endpoints of the cylinder.
The step radius need only be positive. It disappears from the estimates. -/
theorem Step.run (h : Step K H e A r W) (hr : 0 < r)
    (hs : Stays K o H A R) (ht : 0 ≤ o.2) (ho : o ∈ K) (hz : H o = 0)
    (he : ‖e‖ ≤ 1) (he' : e.2 = 0) (ha : 0 < A) (hR : 0 < R) :
    ∃ U : Profile, ContDiff ℝ ∞ U ∧ U o = 0 ∧ ∀ p ∈ cylinder o R,
      ‖U p‖ ≤ A * R ∧ lifted e U p ∈ K ∧ ∀ᶠ y in 𝓝 p, H (lifted e U y) = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R/r)
  have hN' : (0:ℝ) < N := (div_pos hR hr).trans hN
  let w (x : Point) := (N:ℝ)⁻¹ • (x-o)
  have hw : ContDiff ℝ ∞ w := contDiff_const.fun_smul (contDiff_id.sub contDiff_const)
  have h0 : w o = 0 := by simp [w]
  have hwN (p : Point) : (N:ℝ) • w p = p-o := smul_inv_smul₀ hN'.ne' _
  have hk (p : Point) (hp : p ∈ cylinder o R) : (N:ℝ)*‖w p‖ ≤ R := by
    simpa only [norm_smul,Real.norm_of_nonneg hN'.le] using
      (show ‖(N:ℝ) • w p‖ ≤ R by rw [hwN]; exact cylinder_sub hp)
  have hw' (p : Point) (hp : p ∈ cylinder o R) : 0 ≤ (w p).2 ∧ ‖w p‖ < r := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hN'.le) (sub_nonneg.mpr hp.2.1),?_⟩
    exact (mul_lt_mul_iff_right₀ hN').mp ((hk p hp).trans_lt ((div_lt_iff₀ hr).mp hN))
  obtain ⟨U,hU,hu,hp⟩ := h.iterate hs ht ho hz he he' ha hw h0 hw' N hk
  have heq : track o e w N U = lifted e U := by
    funext p
    rw [track,hwN,add_sub_cancel,lifted]
  rw [heq] at hp
  exact ⟨U,hU,hu,fun x hx => ⟨(hp x hx).1.trans (mul_le_mul_of_nonneg_left
    (hk x hx) ha.le),(hp x hx).2.2⟩⟩

/-- Choose the cylinder radius using the speed bound and the initial
transversality margin. The perturbed covector can lose at most d on e. -/
theorem choose_radius (hd : 0 < d) (ha : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ A*R ≤ 1 ∧ ∀ o : Point, 0 ≤ o.2 → mass o = 1 →
      (∀ p ∈ cylinder o R, ‖p‖ ≤ 5) ∧
      ∀ (H : Profile) (e : Point), ‖e‖ ≤ 1 → 2*d ≤ |fderiv ℝ H o e| →
        Stays (region H e d) o H A R := by
  obtain ⟨b,hb,h⟩ := near_unit
  let R := min (b/(1+A)) (min 1 d / A)
  have hr : 0 < R := by unfold R; positivity
  have hr₁ : (1+A)*R ≤ b := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have hr₂ : A*R ≤ min 1 d := (le_div_iff₀' ha).mp (min_le_right _ _)
  refine ⟨R,hr,hr₂.trans (min_le_left _ _), fun o ht hm => ⟨fun p hp => ?_,
    fun H e he hD y hy ho hz huv => ?_⟩⟩
  · apply annulus_norm (h o ht hm p (ht.trans hp.2.1) _)
    exact (cylinder_sub hp).trans ((le_mul_of_one_le_left hr.le
      (le_add_of_nonneg_right ha.le)).trans hr₁)
  · refine ⟨⟨h o ht hm y hy (ho.trans hr₁),hz⟩,?_⟩
    have hl : |fderiv ℝ H y e - fderiv ℝ H o e| ≤ d := by
      have hh := (fderiv ℝ H y - fderiv ℝ H o).le_opNorm e
      exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
        (huv.trans (hr₂.trans (min_le_right _ _))))
    rw [abs_sub_comm] at hl
    linarith [abs_sub_abs_le_abs_sub (fderiv ℝ H o e) (fderiv ℝ H y e)]

end Submission.Obl.Clifford__uniformDisplacementCharts
