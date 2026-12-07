import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At each positive height use a rescaled copy of the same change of coordinates. -/
def coneLift (f : V → V) (p : V × ℝ) : V :=
  if 0 < p.2 then p.2 • f (p.2⁻¹ • p.1) else p.1

theorem coneLift_cont {f : V → V} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x - x‖ ≤ C) : Continuous (coneLift f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine continuous_fst.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const ht] with p hp
    simp [coneLift, hp.not_gt]
  · have hdis (p : V × ℝ) : ‖coneLift f p - p.1‖ ≤ |p.2| * C := by
      unfold coneLift
      split_ifs with h
      · calc
          ‖p.2 • f (p.2⁻¹ • p.1) - p.1‖ =
              ‖p.2 • (f (p.2⁻¹ • p.1) - p.2⁻¹ • p.1)‖ := by
                rw [smul_sub, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
          _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs]; gcongr; apply hC
      · have hnonneg := (norm_nonneg (f p.1 - p.1)).trans (hC p.1)
        simpa using mul_nonneg (abs_nonneg p.2) hnonneg
    have hlim : Tendsto (fun p : V × ℝ => |p.2| * C) (𝓝 (x,0)) (𝓝 0) := by
      simpa [ContinuousAt] using
        (show Continuous (fun p : V × ℝ => |p.2| * C) by fun_prop).continuousAt (x := (x,0))
    have hd := (squeeze_zero_norm hdis hlim).add (continuous_fst.continuousAt (x := (x,(0:ℝ))))
    change Tendsto (coneLift f) _ (𝓝 (coneLift f (x,0)))
    rw [show coneLift f (x,0) = x by simp [coneLift]]
    simpa only [sub_add_cancel, zero_add] using hd
  · have hs : ContinuousAt (fun p : V × ℝ => p.2 • f (p.2⁻¹ • p.1)) (x,t) := by
      fun_prop (disch := exact ht.ne')
    refine hs.congr ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt ht] with p hp
    simp [coneLift, hp]

private theorem coneLift_cancel {f g : V → V} (h : Function.LeftInverse g f) (p : V × ℝ) :
    coneLift g (coneLift f p, p.2) = p.1 := by
  by_cases ht : 0 < p.2
  · simp [coneLift, ht, smul_smul, ht.ne', h _]
  · simp [coneLift,ht]

def coneHomeomorph (e : V ≃ₜ V) {C : ℝ} (hC : ∀ x, ‖e x - x‖ ≤ C) :
    V × ℝ ≃ₜ V × ℝ where
  toFun p := (coneLift e p, p.2)
  invFun p := (coneLift e.symm p, p.2)
  left_inv p := Prod.ext (coneLift_cancel e.left_inv p) rfl
  right_inv p := Prod.ext (coneLift_cancel e.right_inv p) rfl
  continuous_toFun := (coneLift_cont e.continuous hC).prodMk continuous_snd
  continuous_invFun := (coneLift_cont e.symm.continuous (C := C) (fun x => by
    simpa only [e.apply_symm_apply, norm_sub_rev (e.symm x)] using hC (e.symm x))).prodMk continuous_snd

def homogeneousFormula (A : V →ᵃ[ℝ] V) : V × ℝ →ₗ[ℝ] V :=
  A.linear.comp (LinearMap.fst ..) + (LinearMap.snd ℝ V ℝ).smulRight (A 0)

theorem coneLift_formulas {f : V → V} (hf : Formulas f) : Formulas (coneLift f) := by
  classical
  obtain ⟨F,hF⟩ := hf
  refine ⟨insert AffineMap.fst (F.image (fun A => (homogeneousFormula A).toAffineMap)), fun p => ?_⟩
  by_cases ht : 0 < p.2
  · obtain ⟨A,hA,hx⟩ := hF (p.2⁻¹ • p.1)
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA),?_⟩
    rw [coneLift, ite_eq_left ht, hx]
    have hh := congrFun A.decomp (p.2⁻¹ • p.1)
    change A _ = A.linear _ + A 0 at hh
    rw [hh, smul_add, map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rfl
  · exact ⟨_, Finset.mem_insert_self .., by simp [coneLift, ht]⟩

theorem coneHomeomorph_charts {e : V ≃ₜ V} (he : AffineCharts e) {C : ℝ}
    (hC : ∀ x, ‖e x - x‖ ≤ C) : AffineCharts (coneHomeomorph e hC) :=
  ⟨(coneLift_formulas he.forward).pair Formulas.id.snd,
    (coneLift_formulas he.backward).pair Formulas.id.snd⟩

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
