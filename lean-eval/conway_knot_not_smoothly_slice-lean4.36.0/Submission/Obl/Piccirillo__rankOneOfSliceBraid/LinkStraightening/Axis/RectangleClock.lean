-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleClock.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleCrossing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Function LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

private theorem extend_diameter_clock (f : ℝ → ℝ) (cf : Continuous f)
    (fi : InjOn f (Icc (-1) 1)) (into : MapsTo f (Icc (-1) 1) (Icc (-1) 1))
    (left : f =ᶠ[𝓝 (-1)] id) (right : f =ᶠ[𝓝 1] id) :
    ∃ e : ℝ ≃ₜ ℝ, EqOn e f (Icc (-1) 1) ∧ EqOn e id (Icc (-1) 1)ᶜ ∧
      (⇑e =ᶠ[𝓝 (-1)] id) ∧ (⇑e =ᶠ[𝓝 1] id) := by
  let D := Icc (-1:ℝ) 1
  let F (t : ℝ) := if t ∈ D then f t else t
  have onD : EqOn F f D := fun _ ht => ite_eq_left ht
  have offD : EqOn F id Dᶜ := fun _ ht => ite_eq_right ht
  have cg : Continuous F := by
    apply Continuous.if _ cf continuous_id
    intro z hz
    change z ∈ frontier (Icc (-1:ℝ) 1) at hz
    rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)] at hz
    rcases hz with rfl | hz
    · exact left.self_of_nhds
    · exact hz ▸ right.self_of_nhds
  have inj : Injective F := by
    intro t s eq
    by_cases ht : t ∈ D <;> by_cases hs : s ∈ D
    · exact fi ht hs ((onD ht).symm.trans (eq.trans (onD hs)))
    · have val : f t = s := (onD ht).symm.trans (eq.trans (offD hs))
      exact False.elim (hs (val ▸ into ht))
    · have val : f s = t := (onD hs).symm.trans (eq.symm.trans (offD ht))
      exact False.elim (ht (val ▸ into hs))
    · exact (offD ht).symm.trans (eq.trans (offD hs))
  have outside (z : ℝ) (hz : 2 ≤ z) : F z = z := offD fun h => by linarith [h.2]
  have mono : StrictMono F := cg.strictMonoOn_of_inj_rigidity inj (by norm_num : (2:ℝ) < 3)
    (fun x hx y hy xy => by rw [outside x hx.1,outside y hy.1]; exact xy)
  have surj : Surjective F := cg.surjective
    (tendsto_id.congr' (by filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx using (outside x hx).symm))
    (tendsto_id.congr' (by filter_upwards [eventually_le_atBot (-2:ℝ)] with x hx
                           exact (offD (show x ∉ D from fun hit => by linarith [hit.1])).symm))
  have germ {z : ℝ} (atZ : f =ᶠ[𝓝 z] id) : F =ᶠ[𝓝 z] id := by
    filter_upwards [atZ] with t eq
    by_cases ht : t ∈ D
    · exact (onD ht).trans eq
    · exact offD ht
  exact ⟨(mono.orderIsoOfSurjective F surj).toHomeomorph,onD,offD,germ left,germ right⟩

/-- Give a setwise chart of the rectangle a prescribed continuous injective
clock on its marked diameter. Any existing full pole germs are retained. -/
theorem replace_rectangle_clock (Q : R3 ≃ₜ R3) (γ : ℝ → R3) (cγ : Continuous γ)
    (iγ : InjOn γ (Icc (-1) 1)) (into : MapsTo γ (Icc (-1) 1) (Q '' closedAxis))
    (left : γ =ᶠ[𝓝 (-1)] fun t => Q (axialPoint t))
    (right : γ =ᶠ[𝓝 1] fun t => Q (axialPoint t)) :
    ∃ E : R3 ≃ₜ R3, MapsTo E modelRectangle (Q '' modelRectangle) ∧
      (⇑E =ᶠ[𝓝 (axialPoint (-1))] Q) ∧ (⇑E =ᶠ[𝓝 (axialPoint 1)] Q) ∧
      EqOn (fun t : ℝ => E (axialPoint t)) γ (Icc (-1) 1) := by
  let f (t : ℝ) := Q.symm (γ t) 1
  have cf : Continuous f := (PiLp.continuous_apply 2 _ 1).comp (Q.symm.continuous.comp cγ)
  have spec {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : f t ∈ Icc (-1:ℝ) 1 ∧ Q (axialPoint (f t)) = γ t := by
    obtain ⟨z,⟨inside,u,rfl⟩,eq⟩ := into ht
    have fu : f t = u := by dsimp [f]; rw [← eq,Q.symm_apply_apply]; rfl
    rw [fu]
    exact ⟨abs_le.mp ((axial_norm _).symm ▸ mem_closedBall_zero_iff.mp inside),eq⟩
  have fi : InjOn f (Icc (-1:ℝ) 1) := by
    intro t ht s hs eq
    exact iγ ht hs ((spec ht).2.symm.trans ((congrArg (Q ∘ axialPoint) eq).trans (spec hs).2))
  have fg {z : ℝ} (near : γ =ᶠ[𝓝 z] fun t => Q (axialPoint t)) : f =ᶠ[𝓝 z] id := by
    filter_upwards [near] with t eq
    change Q.symm (γ t) 1 = t
    rw [eq,Q.symm_apply_apply]; rfl
  obtain ⟨e,onD,offD,el,er⟩ := extend_diameter_clock f cf fi (fun _ ht => (spec ht).1) (fg left) (fg right)
  let u := (frame.symm.trans ((Homeomorph.refl Plane).prodCongr e)).trans frame
  have unchanged {x : R3} (hx : e (x 1) = x 1) : u x = x := by
    ext i
    fin_cases i
    · rfl
    · exact hx
    · rfl
  have fixed {t : ℝ} (near : ⇑e =ᶠ[𝓝 t] id) : ⇑u =ᶠ[𝓝 (axialPoint t)] id := by
    have get : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 _ 1
    filter_upwards [get.continuousAt.preimage_mem_nhds (show ∀ᶠ s in 𝓝 (axialPoint t 1), e s = s from near)] with x eq
    exact unchanged eq
  refine ⟨u.trans Q,?_,(fixed el).fun_comp Q,(fixed er).fun_comp Q,fun t ht => ?_⟩
  · intro x hx
    refine ⟨u x,?_,rfl⟩
    by_cases hit : x 1 ∈ Icc (-1:ℝ) 1
    · have eh : e (x 1) ∈ Icc (-1:ℝ) 1 := (onD hit).symm ▸ (spec hit).1
      have sides : x 0 = 0 ∨ x 0 = 4 := by
        rcases hx.2 with a | b
        · exact a.1
        · exfalso
          have impossible := b.2
          rw [abs_of_nonneg (by linarith [hit.1] : 0 ≤ x 1 + 1)] at impossible
          linarith [hit.2]
      exact ⟨hx.1,Or.inl ⟨sides,abs_le.mpr ⟨by change -4 ≤ e (x 1)+1; linarith [eh.1],
        by change e (x 1)+1 ≤ 4; linarith [eh.2]⟩⟩⟩
    · exact (unchanged (offD hit)).symm ▸ hx
  · change Q (axialPoint (e t)) = γ t
    rw [onD ht]
    exact (spec ht).2

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
