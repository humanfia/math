import Mathlib
import ChallengeDeps
import Submission.Lib.BR3RateClosure
import Submission.Obl.br3_directional_bv_transverse_curve_traces
import Submission.Obl.br3_weak_contact_tangential_trace_identity
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection
import Submission.Obl.br3_distributional_flux_trace_jump
import Submission.Obl.br3_obstacle_plane_certificate_exclusion.Interfaces

open MeasureTheory Filter Set
open Submission.Obl.br3_obstacle_plane_certificate_exclusion

theorem Submission.br3_obstacle_plane_certificate_exclusion : ∀ γ β m:ℝ,0 < γ → γ < 1 → γ < β → 0 < m → ∀ (L:ℝ) (c:Fin 4 → ℝ) (W:Set (ℝ × ℝ)),L = 1+m → c = ![0,1,m,L] → W = {q|q.2 ∈ Set.Ioo (0:ℝ) 1} → ∀ (K:NNReal) (a:Fin 4 → (ℝ × ℝ) → ℝ) (D Φ:(ℝ × ℝ) → ℝ) (b S:ℝ → ℝ),(LipschitzWith K Φ ∧ LipschitzWith K b ∧ LipschitzWith K S ∧ (∀ j,Measurable (a j)) ∧ Measurable D ∧ (∃ M:ℝ,∀ q,(∀ j,0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,Φ q*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,Φ q*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ ((∀ q,0 ≤ φ q) → (∫ q,a 3 q*(fderiv ℝ φ q) (-L,1)) ≤ (∫ q,D q*(fderiv ℝ φ q) (1,0)))) ∧ (∀ Q:Set (ℝ × ℝ),IsCompact Q → Q ⊆ W → ∃ M:ℝ,∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q,|φ q| ≤ 1) → (∀ j,|(∫ q,a j q*(fderiv ℝ φ q) (-c j,1))| ≤ M) ∧ |(∫ q,D q*(fderiv ℝ φ q) (1,0))| ≤ M) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,0 ≤ b u ∧ b u+L*u ≤ L) ∧ (∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u ∧ -deriv b u ≤ L ∧ 0 < deriv S u ∧ deriv S u ≤ 1) ∧ (∀ q ∈ W,0 ≤ q.1 → q.1+L*q.2 ≤ L → 2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ Φ q) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,Φ (b u,u) = 2*b u+(1-γ)*m*u+2*S u-β*u) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1 → q.1+L*q.2 < L → ∀ x z s B F:ℝ,x = a 0 q → z = a 3 q → s = deriv S q.2 → B = (∑ j,a j q)-2 → F = (∑ j,c j*a j q)-m → (0 < x → z < 1 → 1+s ≤ F-L/2*B) ∧ (0 < x → 1+s ≤ F+L*(1-z)) ∧ (z < 1 → 1+s ≤ F-L*B+L*x) ∧ (0 < x → z < 1 → ∀ v:ℝ,0 ≤ v → v ≤ L/2 → 1+s ≤ F-v*B+(L-v)*(1-z))) ∧ (∀ l:ℝ,0 < l → l < min 1 m → ∀ u ∈ Set.Ioo (0:ℝ) 1,∃ e:ℝ,0 < e ∧ e < u ∧ ∀ᵐ h ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) e),γ*l*h ≤ ∫ i in Set.Icc (b u) (b u+l*h),a 0 (i,u-h))) → False := by
  intro γ β m hγ hγ1 hβ hm L c W hL hc hW K a D Φ b S h
  rcases h with ⟨hΦ, hb, hS, ha, hD, hbound, hweak, hBV, haperture,
    hspeed, hobstacle, hcontact, hgeneric, hwedge⟩
  obtain ⟨M, hbounds⟩ := hbound
  have htraces : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
      ∃ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ),
        CurveTraces c a D b u A d :=
    Submission.br3_directional_bv_transverse_curve_traces c W K a D b
      hW hb ha hD ⟨M, hbounds⟩ hBV
  have hweak2 : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ q, Φ q * (fderiv ℝ φ q) (1,0)) = -(∫ q, (∑ j, a j q) * φ q) ∧
      (∫ q, Φ q * (fderiv ℝ φ q) (0,1)) =
        -(∫ q, ((∑ j, c j * a j q) + D q) * φ q) := by
    intro φ hφ hcomp hsupp
    exact ⟨(hweak φ hφ hcomp hsupp).1, (hweak φ hφ hcomp hsupp).2.1⟩
  have hidentity := Submission.br3_weak_contact_tangential_trace_identity
    γ β m c W K a D Φ b S hW ⟨hΦ, hb, hS⟩ ha hD ⟨M, hbounds⟩ hweak2 hcontact
  have hgeneric' : ∀ᵐ q ∂volume.restrict W,
      0 < q.1 → q.1 + L*q.2 < L →
        RobustLaw L m c (deriv S q.2) (fun j => a j q) := by
    filter_upwards [hgeneric] with q hq hi hu
    refine ⟨(hbounds q).1, ?_⟩
    exact hq hi hu (a 0 q) (a 3 q) (deriv S q.2)
      ((∑ j, a j q)-2) ((∑ j, c j*a j q)-m) rfl rfl rfl rfl rfl
  have hselection := Submission.br3_obstacle_inward_rate_tuple_selection
    γ β m L c W K a D Φ b S hL hc hW hγ hm ⟨hΦ, hb, hS⟩ ha hD
      ⟨M, hbounds⟩ (fun φ hφ hcomp hsupp => (hweak φ hφ hcomp hsupp).1)
      haperture hobstacle hcontact hgeneric' hwedge
  have hgood := htraces.and (hidentity.and (hselection.and hspeed))
  obtain ⟨u, hu, ⟨A, d, ht⟩, hid, hsel, hp, hpL, hs, hs1⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      (by simp : volume (Ioo (0:ℝ) 1) ≠ 0) hgood
  obtain ⟨r, δ, hr, hminus, hplus, hzero⟩ := hsel A d ht hp hpL
  have hside (k : Fin 2) :
      (∑ j, (c j - (-deriv b u))*A k j) + d k =
        -2*(-deriv b u) + (1-γ)*m + 2*deriv S u - β := by
    convert hid A d ht k using 1
    ring
  have hscore (k : Fin 2) (v : Fin 4 → ℝ) (e : ℝ)
      (he : e = d k) (hv : ∀ j, c j ≠ -deriv b u → v j = A k j) :
      (∑ j, c j*v j)-m - (-deriv b u)*((∑ j, v j)-2) + e =
        2*deriv S u-β-γ*m :=
    contact_score_of_matching c v (A k) he hv (hside k)
  have hclosed (k : Fin 3) :
      0 ≤ r k 0 ∧ r k 3 ≤ 1 ∧ 0 ≤ δ k ∧
      (0 < r k 0 → r k 3 < 1 →
        1+deriv S u ≤ ((∑ j, c j*r k j)-m)-L/2*((∑ j, r k j)-2)) ∧
      (0 < r k 0 → r k 3 = 1 → 1+deriv S u ≤ (∑ j, c j*r k j)-m) ∧
      (r k 0 = 0 → r k 3 < 1 →
        1+deriv S u ≤ ((∑ j, c j*r k j)-m)-L*((∑ j, r k j)-2)) ∧
      (0 < r k 0 → r k 3 < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L/2 →
        1+deriv S u ≤ ((∑ j, c j*r k j)-m)-v*((∑ j, r k j)-2)
          +(L-v)*(1-r k 3)) := by
    rcases hr k with ⟨⟨hcoord, hmid, hleft, hright, hcap⟩, hδ⟩
    refine ⟨(hcoord 0).1, (hcoord 3).2, hδ, hmid, ?_, ?_, hcap⟩
    · intro hx hz
      simpa only [hz, sub_self, mul_zero, add_zero] using hleft hx
    · intro hx hz
      simpa only [hx, mul_zero, add_zero] using hright hz
  have hLpos : 0 < L := by linarith
  have hgap : 2*deriv S u-β-γ*m < 1+deriv S u := by
    have := mul_pos hγ hm
    linarith
  have hc3 : c 3 = L := by simp [hc]
  apply Submission.Lib.BR3RateClosure.finite_contact_closure
    L (deriv S u) (2*deriv S u-β-γ*m) (-deriv b u)
    (fun k => r k 0) (fun k => r k 3) δ
    (fun k => (∑ j, r k j)-2) (fun k => (∑ j, c j*r k j)-m)
    hLpos hp hpL hgap hclosed
  · intro hpos
    obtain ⟨hB, hx, he, hv⟩ := hminus hpos
    exact ⟨hB, lt_of_lt_of_le hγ hx, hscore 0 (r 0) (δ 0) he hv⟩
  · intro hlt
    obtain ⟨hB, he, hv⟩ := hplus hlt
    exact ⟨hB, hscore 1 (r 1) (δ 1) he hv⟩
  · intro hz
    obtain ⟨hx, he, hv⟩ := hzero hz
    obtain ⟨_, _, hv1⟩ := hplus (by rw [hz]; exact hLpos)
    have hne : c 3 ≠ -deriv b u := by rw [hc3, hz]; exact ne_of_gt hLpos
    exact ⟨lt_of_lt_of_le hγ hx, (hv 3 hne).trans (hv1 3 hne).symm,
      hscore 1 (r 2) (δ 2) he hv⟩
  · intro hpos hlt
    obtain ⟨_, _, he0, hv0⟩ := hminus hpos
    obtain ⟨_, he1, hv1⟩ := hplus hlt
    have hne : c 3 ≠ -deriv b u := by rw [hc3]; exact ne_of_gt hlt
    have hopen : IsOpen W := by
      rw [hW]
      exact isOpen_Ioo.preimage continuous_snd
    have hcenter : (b u,u) ∈ W := by simpa only [hW, mem_ofPred_eq] using hu
    have hfluxbound : ∃ N : ℝ, ∀ q, |a 3 q| ≤ N ∧ |D q| ≤ N := by
      refine ⟨max 1 M, fun q => ⟨?_, ?_⟩⟩
      · rw [abs_of_nonneg ((hbounds q).1 3).1]
        exact ((hbounds q).1 3).2.trans (le_max_left _ _)
      · rw [abs_of_nonneg (hbounds q).2.1]
        exact (hbounds q).2.2.trans (le_max_right _ _)
    have hj := Submission.br3_distributional_flux_trace_jump W (b u) u L (-deriv b u)
      (a 3) D (fun k => A k 3) d hopen hcenter (ha 3) hD hfluxbound
      (fun φ hφ hcomp hsupp => (hweak φ hφ hcomp hsupp).2.2)
      (fun k => ⟨(ht k).2 3 hne, (ht k).1⟩)
    calc
      (L-(-deriv b u))*(r 1 3-r 0 3) =
          (L-(-deriv b u))*(A 1 3-A 0 3) := by rw [hv1 3 hne, hv0 3 hne]
      _ ≤ d 0-d 1 := hj
      _ = δ 0-δ 1 := by rw [he0, he1]
