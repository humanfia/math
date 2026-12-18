import Submission.Lib.CliffordJets
import Submission.Obl.Clifford__radialParametrizations.Lift

/-! # Recovery of a weighted variation from its section, including boundary jets -/

open CliffordGaussianReturn (X dot)
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordPolynomial Submission.Lib.CliffordJets
open Submission.Obl.Clifford__radialParametrizations
open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.Clifford__gaussianJacobiLimit

variable {V : Profile}

theorem from_section (hV : Weighted V) {x : X} {s : ℝ} (hs : 0 ≤ s)
    (hn : (x,s) ≠ (0 : Point)) :
    V (x,s) = rho (x,s) * V (embed (point (x,s))) := by
  have hr := rhoPos hs hn
  have he : 1 - dot (point (x,s)) (point (x,s)) = (rho (x,s))⁻¹ ^ 2 * s := by
    have hsq : rho (x,s) ^ 2 = dot x x + s := Real.sq_sqrt (positive hs hn).le
    rw [normEq hs hn, inv_pow, hsq, sub_eq_iff_eq_add, ← mul_add, add_comm s,
      inv_mul_cancel₀ (positive hs hn).ne']
  unfold embed
  rw [he]
  change V (x,s) = rho (x,s) * V ((rho (x,s))⁻¹ • x, _)
  rw [hV x s hs _ (inv_pos.mpr hr), mul_inv_cancel_left₀ hr.ne']

theorem smooth_section (hV : Variation V) (a : ℝ) :
    ContDiff ℝ ∞ (fun y => a * V (embed y)) := by
  have he : ContDiff ℝ ∞ embed := contDiff_id.prodMk (contDiff_const.sub dotSmooth)
  refine contDiff_iff_contDiffAt.mpr fun y => contDiffAt_const.mul ?_
  exact (regular_near hV.1 (secPoint y)).self_of_nhds.comp (f := embed) y he.contDiffAt

/-- The punctured closed upper half-space is a set of unique differentiability,
so the lifted section values recover ambient derivatives even on the rim. -/
theorem variation_jets {m : ℕ} {T : ℕ → X → ℝ} {z : ℕ → X} {y : X} {a : ℝ}
    (hV : Variation V) (hy : y ∈ disk) (hz : Tendsto z atTop (𝓝 y))
    (h : JetTendsto m atTop T (fun w => a * V (embed w)) z y) :
    JetTendsto m atTop (fun i => lift (T i)) (a • V) (fun i => embed (z i)) (embed y) := by
  have hl := lift_jets hz h
  have ha : ContDiffAt ℝ ∞ (a • V) (embed y) :=
    (regular_near hV.1 (secPoint y)).self_of_nhds.const_smul a
  refine ⟨hl.smooth, ha, ?_⟩
  let S : Set Point := (univ ×ˢ Ici 0) ∩ {0}ᶜ
  have hu : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter isOpen_compl_singleton
  have hy0 : 0 ≤ 1 - dot y y := sub_nonneg.mpr hy
  have hm : embed y ∈ S := ⟨⟨mem_univ _, hy0⟩, secPoint y⟩
  have he : EqOn (lift (fun w => a * V (embed w))) (a • V) S := by
    rintro ⟨x,s⟩ ⟨⟨_,hs⟩,hn⟩
    change rho (x,s) * (a * V (embed (point (x,s)))) = a * V (x,s)
    rw [from_section hV.2.1 hs hn, mul_left_comm]
  intro j hj
  have hjet := iteratedFDerivWithin_congr (𝕜 := ℝ) he hm j
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hl.limit.of_le (by simp)) hm,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (ha.of_le (by simp)) hm] at hjet
  rw [← hjet]
  exact hl.jet j hj

theorem jacobi_smul (H : Profile) {p : Point} (hv : ContDiffAt ℝ ∞ V p) (a : ℝ) :
    jacobi H (a • V) p = a * jacobi H V p := by
  have hl : linear H (a • V) p = a * linear H V p := by
    change linear H (timed (fun _ => a) V) p = _
    simpa only [mul_zero, add_zero] using
      linear_timed H (φ := fun _ => a) hv contDiffAt_const (hasDerivAt_const _ a)
  rw [jacobi, jacobi, hl, Pi.smul_apply, smul_eq_mul]
  ring

end Submission.Obl.Clifford__gaussianJacobiLimit
