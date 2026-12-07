-- Adapted from o004 x0003, 7507224.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.SmallFiberMoves

open LeanEval.KnotTheory Function Set Filter Metric Complex
open scoped Topology NNReal Real

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

private abbrev angleEquiv : AddCircle (1:ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def pageAngle (t : ℝ) : Circle := angleEquiv (t : AddCircle (1:ℝ))

theorem pageAngle_val (t : ℝ) : (pageAngle t : ℂ) = phase t := by
  rw [pageAngle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,phase_exp]

theorem quotient_angle : IsOpenQuotientMap pageAngle :=
  angleEquiv.isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk

private theorem descend_pages (v : ℝ → ℂ → ℂ) (hp : Periodic v 1)
    (cv : Continuous (fun p : ℝ × ℂ => v p.1 p.2)) :
    ∃ u : Circle → ℂ → ℂ, Continuous (fun p : Circle × ℂ => u p.1 p.2) ∧
      ∀ t, u (pageAngle t) = v t := by
  let u (z : Circle) := hp.lift (angleEquiv.symm z)
  have eval (t : ℝ) : u (pageAngle t) = v t := by
    change hp.lift (angleEquiv.symm (angleEquiv (t : AddCircle (1:ℝ)))) = v t
    rw [angleEquiv.symm_apply_apply]
    rfl
  refine ⟨u,?_,eval⟩
  apply (quotient_angle.prodMap (IsOpenQuotientMap.id (X := ℂ))).continuous_comp_iff.mp
  simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,eval] using cv

private theorem ambient_from_page_displacements (u : Circle → ℂ → ℂ)
    (cu : Continuous (fun p : Circle × ℂ => u p.1 p.2))
    (hl : ∀ z, LipschitzWith (1/2 : ℝ≥0) (u z))
    (fix : ∀ z w, 3/2 ≤ ‖w‖ → u z w = 0) :
    ∃ Φ : TopAmbientIsotopy, ∀ (z : Circle) w, 0 < 2+w.re →
      Φ.H 1 (tubePoint z w) = tubePoint z (w+u z w) := by
  let c (s : ℝ) := max 0 (min s 1)
  have cc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have c0 (s : ℝ) : 0 ≤ c s := le_max_left _ _
  have c1 (s : ℝ) : c s ≤ 1 := max_le zero_le_one (min_le_right _ _)
  let V (p : ℝ × Circle) (w : ℂ) := c p.1 • u p.2 w
  have cv : Continuous (fun p : (ℝ × Circle) × ℂ => V p.1 p.2) :=
    (cc.comp (continuous_fst.comp continuous_fst)).smul
      (cu.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have lv (p : ℝ × Circle) : LipschitzWith (1/2 : ℝ≥0) (V p) := by
    apply LipschitzWith.of_dist_le_mul
    intro w x
    dsimp only [V]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (c0 _)]
    exact (mul_le_of_le_one_left dist_nonneg (c1 _)).trans ((hl _).dist_le_mul w x)
  obtain ⟨g,cg,left,right⟩ := PageMoves.inverse_family V cv lv
  let F (s : ℝ) (z : Circle) (w : ℂ) := w + V (s,z) w
  have pack : Continuous (fun p : ℝ × Circle × ℂ => ((p.1,p.2.1),p.2.2)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have cf : Continuous (fun p : ℝ × Circle × ℂ => F p.1 p.2.1 p.2.2) :=
    (continuous_snd.comp continuous_snd).add (cv.comp pack)
  obtain ⟨Φ,hΦ⟩ := ambient_of_pages F (fun s z => g (s,z)) cf (cg.comp pack)
    (fun s z => left (s,z)) (fun s z => right (s,z))
    (fun s z w h => by simp [F,V,fix z w h]) (fun z w => by simp [F,V,c])
  exact ⟨Φ,fun z w hw => by simpa [F,V,c] using hΦ 1 z w hw⟩

/-- Match two nearby closed configurations by a page-preserving ambient endpoint.
The labels may return permuted after a turn. Their common permutation makes the
sum of local disk translations well defined on every base angle. -/
theorem ambient_of_close_page_strands {ι : Type*} [Fintype ι] (a b : ℝ → ι → ℂ)
    (ca : ∀ i, Continuous (fun t => a t i)) (cb : ∀ i, Continuous (fun t => b t i))
    (e : Equiv.Perm ι) (sa : ∀ t i, a (t+1) i = a t (e i)) (sb : ∀ t i, b (t+1) i = b t (e i))
    (ha : ∀ t i, ‖a t i‖ ≤ 1) {r : ℝ} (rp : 0 < r) (rb : r ≤ 1/2)
    (sep : ∀ t, Pairwise (fun i j => r ≤ dist (a t i) (a t j)))
    (small : ∀ t, ∑ i, ‖r⁻¹ • (b t i-a t i)‖ ≤ 1/2) :
    ∃ Φ : TopAmbientIsotopy, ∀ t i, Φ.H 1 (tubePoint (phase t) (a t i)) =
      tubePoint (phase t) (b t i) := by
  let v (t : ℝ) := PageMoves.displacement r (a t) (b t)
  have vp : Periodic v 1 := by
    intro t
    exact (congrArg₂ (PageMoves.displacement r) (funext (sa t)) (funext (sb t))).trans
      (PageMoves.displacement_reindex r (a t) (b t) e)
  obtain ⟨u,cu,eval⟩ := descend_pages v vp (PageMoves.continuous_displacement r a b ca cb)
  have lip (z : Circle) : LipschitzWith (1/2:ℝ≥0) (u z) := by
    obtain ⟨t,rfl⟩ := quotient_angle.surjective z
    rw [eval]
    exact PageMoves.displacement_lip _ _ (small t)
  have fix (z : Circle) (w : ℂ) (hw : 3/2 ≤ ‖w‖) : u z w = 0 := by
    obtain ⟨t,rfl⟩ := quotient_angle.surjective z
    rw [eval]
    exact PageMoves.displacement_support r rb _ _ (ha t) hw
  obtain ⟨Φ,hΦ⟩ := ambient_from_page_displacements u cu lip fix
  refine ⟨Φ,fun t i => ?_⟩
  have hangle : 0 < 2+(a t i).re := by
    have h := (neg_le_abs (a t i).re).trans ((abs_re_le_norm _).trans (ha t i))
    linarith
  have he := hΦ (pageAngle t) (a t i) hangle
  rw [pageAngle_val,eval,show v t (a t i) = b t i-a t i from
    PageMoves.displacement_center rp _ _ (sep t) i,add_sub_cancel] at he
  exact he

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
