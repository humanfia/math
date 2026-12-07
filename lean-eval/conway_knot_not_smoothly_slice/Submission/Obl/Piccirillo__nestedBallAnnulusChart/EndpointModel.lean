import ChallengeDeps
import Submission.Lib.TorusMotion.Bounded
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Periodic

noncomputable section

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

open Set Metric Filter Function Topology LeanEval.KnotTheory

/-- Put a prescribed compact part of three-space in the coordinate cube used
by the periodic extension. -/
private theorem compact_in_cube (K : Set R3) (hK : IsCompact K) :
    ∃ φ : R3 ≃ₜ E, MapsTo φ K smallCube := by
  let c : R3 ≃ₜ E := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  obtain ⟨B, hB, hb⟩ := (hK.image c.continuous).isBounded.subset_ball_lt 0 (0 : E)
  let d : E ≃ₜ E := {
    toFun := fun x i => (x i / B + 1) / 8
    invFun := fun y i => (8 * y i - 1) * B
    left_inv := fun x => by funext i; dsimp; field_simp; ring
    right_inv := fun y => by funext i; dsimp; field_simp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨c.trans d, fun x hx i => ?_⟩
  have hn := mem_ball_zero_iff.mp (hb (mem_image_of_mem c hx))
  have ha : |c x i| < B := (norm_le_pi_norm (c x) i).trans_lt hn
  obtain ⟨hl,hr⟩ := abs_lt.mp ha
  have h₁ : -1 < c x i / B := (lt_div_iff₀ hB).mpr (by linarith)
  have h₂ : c x i / B < 1 := (div_lt_iff₀ hB).mpr (by linarith)
  change 0 ≤ (c x i / B + 1) / 8 ∧ (c x i / B + 1) / 8 < 1/4
  constructor <;> linarith

/-- The time-relative ambient motion in cube coordinates has an inverse
throughout spacetime. -/
private def cubeMotion (H : TopAmbientIsotopy) (φ : R3 ≃ₜ E) (s : ℝ) : Q ≃ₜ Q where
  toFun p := (p.1, φ (H.H (s+p.1) (H.Hinv s (φ.symm p.2))))
  invFun p := (p.1, φ (H.H s (H.Hinv (s+p.1) (φ.symm p.2))))
  left_inv p := by simp [H.inv_left, H.inv_right]
  right_inv p := by simp [H.inv_left, H.inv_right]
  continuous_toFun := by
    have hc := H.continuous
    have hi := H.continuous_inv
    exact continuous_fst.prodMk (φ.continuous.comp (hc.comp
      ((continuous_const.add continuous_fst).prodMk (hi.comp
        (continuous_const.prodMk (φ.symm.continuous.comp continuous_snd))))))
  continuous_invFun := by
    have hc := H.continuous
    have hi := H.continuous_inv
    exact continuous_fst.prodMk (φ.continuous.comp (hc.comp
      (continuous_const.prodMk (hi.comp ((continuous_const.add continuous_fst).prodMk
        (φ.symm.continuous.comp continuous_snd))))))

/-- Periodic continuation of each increment in a single coordinate chart
along the compact track gives compactly supported endpoint agreement. -/
theorem compact_endpoint_model (H : TopAmbientIsotopy) {r R : ℝ}
    (htrack : ∀ t : unitInterval, H.H t '' closedBall 0 r ⊆ ball 0 R) :
    ∃ (F : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ EqOn F id Lᶜ ∧
      EqOn F (H.H 1) (closedBall 0 r) := by
  obtain ⟨φ, hφ⟩ := compact_in_cube (closedBall (0 : R3) R) (isCompact_closedBall _ _)
  let D := closedBall (0 : R3) r
  let A (t : unitInterval) (x : R3) := φ (H.H t x)
  have hAc (t : unitInterval) : Continuous (A t) :=
    φ.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hD (t : unitInterval) : IsCompact (A t '' D) := (isCompact_closedBall _ _).image (hAc t)
  have hlocal (s : unitInterval) : ∀ᶠ t in 𝓝 s, ∃ (f : E ≃ₜ E) (C : ℝ),
      (∀ y, ‖f y - y‖ ≤ C) ∧ EqOn (f ∘ A s) (A t) D := by
    let a := Family.ofHomeo (cubeMotion H φ s) (fun _ => rfl)
    have ha : a.Based := by
      intro x
      change (0, φ (H.H ((s : ℝ)+0) (H.Hinv s (φ.symm x)))) = _
      simp [H.inv_right]
    have hb : A s '' D ⊆ smallCube := by
      rintro _ ⟨x,hx,rfl⟩
      exact hφ (ball_subset_closedBall (htrack s (mem_image_of_mem _ hx)))
    have ht : Tendsto (fun t : unitInterval => (t : ℝ) - (s : ℝ)) (𝓝 s) (𝓝 0) := by
      simpa only [sub_self] using (continuous_subtype_val.continuousAt (x := s)).sub_const (s : ℝ)
    filter_upwards [ht.eventually (bounded_local_model a ha (hD s) hb)] with t hh
    obtain ⟨f, hbound, hf⟩ := hh
    refine ⟨f, 1, hbound, fun x hx => ?_⟩
    have heq := hf (A s x) (mem_image_of_mem _ hx)
    change f (A s x) = φ (H.H ((s : ℝ) + ((t : ℝ) - s)) (H.Hinv s (φ.symm (φ (H.H s x))))) at heq
    change f (A s x) = φ (H.H t x)
    simpa only [add_sub_cancel, φ.symm_apply_apply, H.inv_left] using heq
  obtain ⟨g, M, hM, hfix, hg⟩ := Lib.TorusMotion.localize_of_bounded_increments A D hlocal 0 1 (hD 0)
  refine ⟨(φ.trans g).trans φ.symm, φ.symm '' M, hM.image φ.symm.continuous, ?_, ?_⟩
  · intro x hx
    have hx' : φ x ∉ M := fun hm => hx ⟨_,hm,φ.symm_apply_apply x⟩
    change φ.symm (g (φ x)) = x
    rw [hfix hx']
    exact φ.symm_apply_apply x
  · intro x hx
    have heq := hg hx
    change g (φ (H.H ((0 : unitInterval) : ℝ) x)) = φ (H.H ((1 : unitInterval) : ℝ) x) at heq
    simp only [Icc.coe_zero, Icc.coe_one, H.start, id_eq] at heq
    exact φ.symm_apply_eq.mpr heq

end Submission.Obl.Piccirillo__nestedBallAnnulusChart
