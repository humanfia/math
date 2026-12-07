import Submission.Obl.Piccirillo__existsZeroFraming.Quaternion
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Secants

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Set Filter Function Quaternion
open scoped Topology ContDiff Real

noncomputable section

/-- A smooth strip of values, periodic in the base angle. The first coordinate
runs from the tangent at zero to the antipodal chord at π. -/
structure Strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Plane → E) : Prop where
  smooth : ∀ s ∈ Icc 0 π, ∀ t, ContDiffAt ℝ ∞ F (s,t)
  periodic : ∀ s, Periodic (fun t => F (s,t)) period

theorem Strip.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → E}
    (h : Strip F) (s t : ℝ) : F (s,t+period) = F (s,t) := h.periodic s t

theorem meanVelocity_smooth (J : Knot) :
    ContDiff ℝ ∞ (fun p : Plane => meanVelocity J p.1 p.2) := by
  have hd := (contDiff_infty_iff_deriv.mp J.smooth).2
  exact (hd.comp (f := fun z : Plane × ℝ => z.1.1 + z.2*z.1.2) (by fun_prop)).parametric_intervalIntegral

theorem meanVelocity_per (J : Knot) (s : ℝ) : Periodic (fun t => meanVelocity J t s) period := by
  intro t
  unfold meanVelocity
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [add_right_comm]
  exact deriv_periodic J.periodic _

/-- Signed chord divided by its unsigned angular separation. -/
def chord (J : Knot) (e : ℝ) (p : Plane) : ℍ :=
  e • quatOf (meanVelocity J p.2 (e*p.1))

theorem chord_strip (J : Knot) (e : ℝ) : Strip (chord J e) := by
  refine ⟨fun s _ t => ?_, fun s t => ?_⟩
  · exact ((contDiff_const (c := e)).smul (quatOf.contDiff.comp
      ((meanVelocity_smooth J).comp (f := fun p : Plane => (p.2, e*p.1)) (by fun_prop)))).contDiffAt
  · change e • quatOf (meanVelocity J (t+period) (e*s)) = _
    exact congrArg (fun x => e • quatOf x) (meanVelocity_per J (e*s) t)

theorem chord_ne (J : Knot) {e : ℝ} (he : |e| = 1) {s : ℝ} (hs : s ∈ Icc 0 π) (t : ℝ) :
    chord J e (s,t) ≠ 0 := by
  have h : |e*s| ≤ period/2 := by rw [abs_mul, he, one_mul, abs_of_nonneg hs.1]; linarith [hs.2]
  exact smul_ne_zero (fun h0 => by simp [h0] at he) (quat_ne_zero (meanVelocity_ne_zero J _ _ h))

theorem chord_secant (J : Knot) (e s t : ℝ) :
    s • chord J e (s,t) = quatOf (J.curve (t+e*s) - J.curve t) := by
  rw [← meanVelocity_secant J t (e*s), map_smul, chord, smul_smul,mul_comm s e]

theorem chord_start (J : Knot) (e t : ℝ) :
    chord J e (0,t) = e • quatOf (deriv J.curve t) := by simp [chord,meanVelocity_zero]

theorem chord_finish (J : Knot) (t : ℝ) : chord J (-1) (π,t) = chord J 1 (π,t) := by
  apply smul_right_injective ℍ Real.pi_ne_zero
  change π • chord J (-1) (π,t) = π • chord J 1 (π,t)
  rw [chord_secant,chord_secant,one_mul, neg_one_mul]
  have eq := J.periodic (t + -π)
  rw [show t + -π + 2*π = t+π by ring] at eq
  rw [eq]

def secDir (J : Knot) (e : ℝ) (p : Plane) := unitQ (chord J e p)

theorem secDir_strip (J : Knot) {e : ℝ} (he : |e| = 1) : Strip (secDir J e) :=
  ⟨fun s hs t => (unitQ_smooth (chord_ne J he hs t)).comp _ ((chord_strip J e).smooth s hs t),
    fun s t => congrArg unitQ ((chord_strip J e).periodic s t)⟩

theorem secDir_pure (J : Knot) (e : ℝ) (p : Plane) : (secDir J e p).re = 0 := by
  change ‖_‖⁻¹ * (e * 0) = 0
  simp

theorem secDir_square (J : Knot) {e : ℝ} (he : |e| = 1) {s : ℝ} (hs : s ∈ Icc 0 π) (t : ℝ) :
    secDir J e (s,t) * secDir J e (s,t) = -1 :=
  unitQ_sq (by change e * 0 = 0; simp) (chord_ne J he hs t)

theorem secDir_opposite (J : Knot) (t : ℝ) :
    secDir J (-1) (0,t) = -secDir J 1 (0,t) := by simp [secDir,chord_start,unitQ]

theorem secDir_finish (J : Knot) (t : ℝ) :
    secDir J (-1) (π,t) = secDir J 1 (π,t) := congrArg unitQ (chord_finish J t)

set_option maxHeartbeats 600000 in
/-- Lift a smooth periodic family of paths of imaginary units, starting with
the identity over the common starting edge. -/
theorem strip_lift {V : Plane → ℍ} (hV : Strip V)
    (hsq : ∀ s ∈ Icc 0 π, ∀ t, V (s,t)*V (s,t) = -1) :
    ∃ Q : Plane → ℍ, Strip Q ∧ (∀ t, Q (π,t) = 1) ∧
      ∀ s ∈ Icc 0 π, ∀ t, Q (s,t) ≠ 0 ∧ Q (s,t)*V (π,t) = V (s,t)*Q (s,t) := by
  let K := Icc 0 π ×ˢ Icc 0 period
  let inc (p : ℝ × Plane) := rotor (V p.2) (V (p.2.1+p.1,p.2.2))
  have good : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K, inc (δ,z) ≠ 0 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have h₁ := (hV.smooth s hs t).continuousAt
    have ha : ContinuousAt (fun z : ℝ × Plane => V z.2) (0,(s,t)) := h₁.comp (f := fun z : ℝ × Plane => z.2) continuousAt_snd
    have hb : ContinuousAt (fun z : ℝ × Plane => V (z.2.1+z.1,z.2.2)) (0,(s,t)) :=
      (show ContinuousAt V (s+0,t) by simpa only [add_zero] using h₁).comp (f := fun z : ℝ × Plane => (z.2.1+z.1,z.2.2)) (by fun_prop)
    have hh : ContinuousAt inc (0,(s,t)) := by
      dsimp only [inc,rotor]; exact (continuousAt_const (y := (1/2:ℝ))).smul ((continuousAt_const (y := (1:ℍ))).sub (hb.mul ha))
    exact hh.eventually_ne (by simp [inc, rotor_self (hsq s hs t)])
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨n,hn⟩ := exists_nat_gt (π/δ)
  have hn0 : 0 < (n : ℝ) := (div_pos Real.pi_pos hδ).trans hn
  let a (i : ℕ) (s : ℝ) := π + (i : ℝ)/n*(s-π)
  have amem (i : ℕ) (hi : i ≤ n) {s : ℝ} (hs : s ∈ Icc 0 π) : a i s ∈ Icc 0 π := by
    have h : (i:ℝ)/n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hi)
    have h' : 0 ≤ (i:ℝ)/n := by positivity
    constructor <;> dsimp [a] <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.2),
      mul_nonpos_of_nonneg_of_nonpos h' (sub_nonpos.mpr hs.2), hs.1]
  have small (s : ℝ) (hs : s ∈ Icc 0 π) : (s-π)/n ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_nonpos (sub_nonpos.mpr hs.2),
      abs_of_pos hn0,div_lt_iff₀ hn0]
    linarith [(div_lt_iff₀ hδ).mp hn,hs.1]
  have stepNe (i : ℕ) (hi : i ≤ n) {s} (hs : s ∈ Icc 0 π) (t : ℝ) :
      rotor (V (a i s,t)) (V (a (i+1) s,t)) ≠ 0 := by
    obtain ⟨u,hu,eu⟩ := (show Periodic (fun t => rotor (V (a i s,t)) (V (a (i+1) s,t))) period from
      fun t => by dsimp only; rw [hV.shift, hV.shift]).exists_mem_Ico₀ period_pos t
    rw [eu]
    have hh := hball (small s hs) (a i s,u) ⟨amem i hi hs,Ico_subset_Icc_self hu⟩
    have eq : a (i+1) s = a i s + (s-π)/n := by simp [a,add_div]; ring
    simpa only [inc,eq] using hh
  let Q : ℕ → Plane → ℍ := Nat.rec (fun _ => 1)
    (fun i prev z => rotor (V (a i z.1,z.2)) (V (a (i+1) z.1,z.2)) * prev z)
  have data (i : ℕ) (hi : i ≤ n) : Strip (Q i) ∧ (∀ t, Q i (π,t) = 1) ∧
      ∀ s ∈ Icc 0 π, ∀ t, Q i (s,t) ≠ 0 ∧ Q i (s,t) * V (π,t) = V (a i s,t) * Q i (s,t) := by
    induction i with
    | zero => exact ⟨⟨fun _ _ _ => contDiffAt_const,fun _ _ => rfl⟩, fun _ => rfl,
        fun s _ t => ⟨one_ne_zero, by simp [Q,a]⟩⟩
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨hQ,hπ,hp⟩ := ih hi'
      have sm {s t} (hs : s ∈ Icc 0 π) (j : ℕ) (hj : j ≤ n) :
          ContDiffAt ℝ ∞ (fun z : Plane => V (a j z.1,z.2)) (s,t) :=
        (hV.smooth _ (amem j hj hs) t).comp (s,t) (f := fun z : Plane => (a j z.1,z.2)) (by dsimp [a]; fun_prop)
      refine ⟨⟨fun s hs t => ?_, fun s t => ?_⟩, ?_, ?_⟩
      · change ContDiffAt ℝ ∞ (fun z : Plane => ((1/2 : ℝ) • (1 - V (a (i+1) z.1,z.2)*V (a i z.1,z.2))) * Q i z) (s,t)
        exact ((contDiffAt_const (c := (1/2:ℝ))).smul ((contDiffAt_const (c := (1:ℍ))).sub
          ((sm (t := t) hs (i+1) hi).mul (sm hs i hi')))).mul (hQ.smooth s hs t)
      · change rotor (V (_,t+period)) (V (_,t+period)) * Q i (s,t+period) = _
        rw [hV.shift, hV.shift, hQ.shift]
      · intro t
        change rotor (V (a i π,t)) (V (a (i+1) π,t)) * Q i (π,t) = 1
        simp [a,hπ t,rotor_self (hsq π ⟨Real.pi_pos.le,le_rfl⟩ t)]
      · intro s hs t
        obtain ⟨hq,act⟩ := hp s hs t
        refine ⟨mul_ne_zero (stepNe i hi' hs t) hq, ?_⟩
        change (rotor _ _ * Q i (s,t)) * V (π,t) = _ * (rotor _ _ * Q i (s,t))
        rw [mul_assoc,act,← mul_assoc,rotor_intertwines (hsq _ (amem i hi' hs) t) (hsq _ (amem _ hi hs) t),
          mul_assoc]
  simpa only [a,div_self hn0.ne',one_mul,add_sub_cancel] using
    (show ∃ Q' : Plane → ℍ, Strip Q' ∧ (∀ t, Q' (π,t) = 1) ∧ ∀ s ∈ Icc 0 π, ∀ t,
      Q' (s,t) ≠ 0 ∧ Q' (s,t)*V (π,t) = V (a n s,t)*Q' (s,t) from ⟨Q n, data n le_rfl⟩)

end
end Submission.Obl.Piccirillo__existsZeroFraming
