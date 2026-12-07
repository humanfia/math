-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, MorseRadial.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseBall
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.PhysicalOrbits

/-! Radial contraction in ordinary Morse coordinates. It preserves every
sublevel at or above the central value and commutes with all isometric
symmetries fixing the center. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseRadial

open Set Topology Filter Metric
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

structure Motion (f : V → ℝ) (x : V) where
  radius : ℝ
  pos : 0 < radius
  move : C(unitInterval × ball x radius,V)
  start : ∀ y, move (0,y) = y.val
  finish : ∀ y, move (1,y) = x
  fixes : ∀ t y, fderiv ℝ f y.val = 0 → move (t,y) = y.val
  cap : ∀ t a, f x ≤ a → ∀ y, f y.val ≤ a → f (move (t,y)) ≤ a
  natural : ∀ U : V ≃ₗᵢ[ℝ] V, U x = x → (∀ y, f (U y) = f y) →
    ∀ t y y', y'.val = U y.val → move (t,y') = U (move (t,y))

theorem exists_motion (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (x : V) (hc : fderiv ℝ f x = 0)
    (hr : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) : Nonempty (Motion f x) := by
  obtain ⟨r,hr₀,O,hO,h₀,e,formula,zero,nat⟩ := MorseCongruence.morse_ball f hf x hc hr
  let z : ball (0:V) r := ⟨0,mem_ball_self hr₀⟩
  have ez : (e z).val = 0 := (zero z).mpr rfl
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h₀)
  let D := (Subtype.val : ball (0:V) r → V) '' ((fun u : ball (0:V) r => (e u).val) ⁻¹' ball 0 ρ)
  have openD : IsOpen D := isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_ball.preimage (continuous_subtype_val.comp e.continuous))
  have zeroD : (0:V) ∈ D := ⟨z,show (e z).val ∈ ball 0 ρ from ez.symm ▸ mem_ball_self hρ,rfl⟩
  have nb : ∀ᶠ y in 𝓝 x, y-x ∈ D := ((continuous_id.sub continuous_const).tendsto x).eventually
    (by change D ∈ 𝓝 (x-x); rw [sub_self]; exact openD.mem_nhds zeroD)
  obtain ⟨δ,hδ,domain⟩ := Metric.eventually_nhds_iff.mp (nb.and (AutonomousFiber.isolated_derivative f hf x hc hr))
  let A := ball x δ
  have sub (y : A) : y.val-x ∈ D := (domain y.property).1
  let src (y : A) : ball (0:V) r := ⟨y.val-x,by obtain ⟨u,_,h⟩ := sub y; exact h ▸ u.property⟩
  have small (y : A) : (e (src y)).val ∈ ball 0 ρ := by
    obtain ⟨u,hu,h⟩ := sub y
    exact (show u = src y from Subtype.ext h) ▸ hu
  let target (t : unitInterval) (y : A) : O := ⟨(1-(t:ℝ)) • (e (src y)).val,by
    apply hs
    have hh := small y
    rw [mem_ball_zero_iff] at hh ⊢
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])).trans_lt hh⟩
  let G : C(unitInterval × A,V) := {
    toFun q := x + (e.symm (target q.1 q.2)).val
    continuous_toFun := by
      have hsrc : Continuous src := (continuous_subtype_val.sub continuous_const).subtype_mk _
      have htar : Continuous (fun q : unitInterval × A => target q.1 q.2) := by
        apply Continuous.subtype_mk
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (e.continuous.comp (hsrc.comp continuous_snd)))
      exact continuous_const.add (continuous_subtype_val.comp (e.symm.continuous.comp htar)) }
  have ht (t : unitInterval) (y : A) : (e (e.symm (target t y))).val = (1-(t:ℝ)) • (e (src y)).val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨⟨δ,hδ,G,?_,?_,?_,?_,?_⟩⟩
  · intro y
    have h : target 0 y = e (src y) := Subtype.ext (by change (1-(0:ℝ)) • _ = _; simp)
    change x+(e.symm (target 0 y)).val = _
    rw [h,e.symm_apply_apply]; exact add_sub_cancel _ _
  · intro y
    have h : (e.symm (target 1 y)).val = 0 := (zero _).mp (by rw [ht]; simp)
    change x+_ = x
    rw [h,add_zero]
  · intro t y hcrit
    have he := (domain y.property).2 hcrit
    have hz : (e (src y)).val = 0 := (zero _).mpr (by simp [src,he])
    have h : (e.symm (target t y)).val = 0 := (zero _).mp (by rw [ht,hz,smul_zero])
    change x+_ = y.val
    rw [h,add_zero,he]
  · intro t a hca y hya
    let w := (e (src y)).val
    let B := fderiv ℝ (fderiv ℝ f) x
    have orig : f x + (1/2:ℝ)*B w w ≤ a := by
      rw [← show f (x+(src y).val) = f x + (1/2:ℝ)*B w w from formula (src y)]
      simpa [src] using hya
    change f (x+(e.symm (target t y)).val) ≤ a
    rw [formula,ht]
    simp only [map_smul,smul_apply,smul_eq_mul]
    change f x + (1/2:ℝ)*((1-(t:ℝ))*((1-(t:ℝ))*B w w)) ≤ a
    have hk : 0 ≤ (1-(t:ℝ))^2 := sq_nonneg _
    have hku : (1-(t:ℝ))^2 ≤ 1 := by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
    nlinarith [mul_nonneg hk (sub_nonneg.mpr orig),mul_nonneg (sub_nonneg.mpr hku) (sub_nonneg.mpr hca)]
  · intro U hU inv t y y' h
    have sc : (src y').val = U (src y).val := by change y'.val-x = U (y.val-x); rw [map_sub,hU,h]
    have hcoords := (nat U hU inv).2 (src y) (src y') sc
    let out := e.symm (target t y)
    let rot : ball (0:V) r := ⟨U out.val,by simpa only [mem_ball_zero_iff,U.norm_map] using out.property⟩
    have he : e rot = target t y' := by
      apply Subtype.ext
      rw [(nat U hU inv).2 out rot rfl,show (e out).val = _ from ht t y,map_smul]
      change _ = (1-(t:ℝ)) • (e (src y')).val
      rw [hcoords]
    have ep : e.symm (target t y') = rot := by rw [← he,e.symm_apply_apply]
    change x+(e.symm (target t y')).val = U (x+out.val)
    rw [ep,map_add,hU]

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseRadial
