import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FrontierCylinder

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

/-- Two height charts agreeing on a horizontal plane paste to a single global
homeomorphism. Each direction uses only the affine formulas on the two sides. -/
theorem join_height_charts (z : R3 → ℝ) (hz : Continuous z) (A B : Space ≃ₜ R3)
    (hA : AffineCharts A) (hB : AffineCharts B)
    (az : ∀ p, z (A p) = p.2) (bz : ∀ p, z (B p) = p.2) (c : ℝ)
    (agree : ∀ w, A (w,c) = B (w,c)) :
    ∃ G : Space ≃ₜ R3, AffineCharts G ∧ (∀ p, z (G p) = p.2) ∧
      (∀ p : Space, p.2 ≤ c → G p = A p) ∧ ∀ p : Space, c ≤ p.2 → G p = B p := by
  classical
  let f (p : Space) := if p.2 ≤ c then A p else B p
  let g (y : R3) := if z y ≤ c then A.symm y else B.symm y
  have agree' (p : Space) (hp : p.2 = c) : A p = B p := by
    obtain ⟨w,t⟩ := p
    change t = c at hp
    subst t
    exact agree w
  have ia (y : R3) : (A.symm y).2 = z y := (az _).symm.trans (congrArg z (A.apply_symm_apply y))
  have ib (y : R3) : (B.symm y).2 = z y := (bz _).symm.trans (congrArg z (B.apply_symm_apply y))
  have inv (y : R3) (hy : z y = c) : A.symm y = B.symm y := by
    apply B.injective
    rw [← agree' _ ((ia y).trans hy),A.apply_symm_apply,B.apply_symm_apply]
  let G : Space ≃ₜ R3 := {
    toFun := f
    invFun := g
    left_inv := fun p => by by_cases h : p.2 ≤ c <;> simp only [f,g,az,bz,h,ite_true,ite_false,Homeomorph.symm_apply_apply]
    right_inv := fun y => by by_cases h : z y ≤ c <;> simp only [f,g,ia,ib,h,ite_true,ite_false,Homeomorph.apply_symm_apply]
    continuous_toFun := continuous_if_le continuous_snd continuous_const A.continuous.continuousOn B.continuous.continuousOn agree'
    continuous_invFun := continuous_if_le hz continuous_const A.symm.continuous.continuousOn B.symm.continuous.continuousOn inv }
  have fg : AffineCharts G := ⟨hA.forward.select hB.forward (fun p => by
      change (if p.2 ≤ c then A p else B p) = A p ∨ _
      by_cases h : p.2 ≤ c <;> simp [G,f,h]),
    hA.backward.select hB.backward (fun y => by
      change (if z y ≤ c then A.symm y else B.symm y) = A.symm y ∨ _
      by_cases h : z y ≤ c <;> simp [G,g,h])⟩
  refine ⟨G,fg,fun p => ?_,fun p hp => ite_eq_left hp,fun p hp => ?_⟩
  · change z (if p.2 ≤ c then A p else B p) = p.2
    split <;> first | exact az p | exact bz p
  · change (if p.2 ≤ c then A p else B p) = B p
    split
    · rename_i h
      exact agree' p (le_antisymm h hp)
    · rfl

/-- Join the two regular wings to the critical chart. The central chart is
unchanged throughout its interval. Each wing uses one fixed PL change of its
horizontal labels at all heights. -/
theorem three_height_charts (z : R3 → ℝ) (hz : Continuous z) (L M U : Space ≃ₜ R3)
    (hL : AffineCharts L) (hM : AffineCharts M) (hU : AffineCharts U)
    (lz : ∀ p, z (L p) = p.2) (mz : ∀ p, z (M p) = p.2) (uz : ∀ p, z (U p) = p.2)
    {l u : ℝ} (hlu : l ≤ u) :
    ∃ (G : Space ≃ₜ R3) (f k : ModelPlane ≃ₜ ModelPlane),
      AffineCharts G ∧ AffineCharts f ∧ AffineCharts k ∧ (∀ p, z (G p) = p.2) ∧
      (∀ w t, t ≤ l → G (w,t) = L (f w,t)) ∧
      (∀ w t, t ∈ Icc l u → G (w,t) = M (w,t)) ∧ ∀ w t, u ≤ t → G (w,t) = U (k w,t) := by
  have align (A : Space ≃ₜ R3) (hA : AffineCharts A) (az : ∀ p, z (A p) = p.2) (t : ℝ) :
      ∃ f : ModelPlane ≃ₜ ModelPlane, AffineCharts f ∧ ∀ w, A (f w,t) = M (w,t) := by
    have leaf (p : Space) : ((M.trans A.symm) p).2 = p.2 :=
      (az (A.symm (M p))).symm.trans ((congrArg z (A.apply_symm_apply _)).trans (mz p))
    obtain ⟨f,hf,h⟩ := planar_restriction (M.trans A.symm) (hM.trans hA.symm) leaf t
    exact ⟨f,hf,fun w => (congrArg A (h w).symm).trans (A.apply_symm_apply _)⟩
  obtain ⟨f,hf,fl⟩ := align L hL lz l
  obtain ⟨k,hk,ku⟩ := align U hU uz u
  let L' := (f.prodCongr (Homeomorph.refl ℝ)).trans L
  let U' := (k.prodCongr (Homeomorph.refl ℝ)).trans U
  obtain ⟨A,hA,az,low,mid⟩ := join_height_charts z hz L' M (hf.prodId.trans hL) hM (fun p => lz _) mz l fl
  obtain ⟨G,hG,gz,bottom,top⟩ := join_height_charts z hz A U' hA (hk.prodId.trans hU) az
    (fun p => uz _) u (fun w => (mid (w,u) hlu).trans (ku w).symm)
  exact ⟨G,f,k,hG,hf,hk,gz,fun w t ht => (bottom (w,t) (ht.trans hlu)).trans (low (w,t) ht),
    fun w t ht => (bottom (w,t) ht.2).trans (mid (w,t) ht.1),fun w t ht => top (w,t) ht⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
