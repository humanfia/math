import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompactInverseGerms

open Set Function Filter Metric Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Near a compact regular set, translate a list of defining coordinates
by a prescribed short vector. The variation is smooth, vanishes at zero
offset everywhere, and has compact spatial support in the prescribed open
set. An arbitrary smooth field of transverse frames may be used. -/
theorem compact_submersion_shift {p : E → V} (sp : ContDiff ℝ ∞ p)
    {B : E → V →L[ℝ] E} (sB : ContDiff ℝ ∞ B) {K W : Set E}
    (ck : IsCompact K) (ow : IsOpen W) (kw : K ⊆ W)
    (regular : ∀ x ∈ K, Injective ((fderiv ℝ p x) ∘ B x)) :
    ∃ P : V × E → E, ContDiff ℝ ∞ P ∧ (∀ x, P (0,x) = x) ∧
      (∃ C : Set E, IsCompact C ∧ C ⊆ W ∧ ∀ t x, x ∉ C → P (t,x) = x) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:V),x), p (P z) = p z.2 + z.1 := by
  let m (z : V × E) := z.2+B z.2 z.1
  let F (z : V × E) := (p (m z)-p z.2,z.2)
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add ((sB.comp contDiff_snd).clm_apply contDiff_fst)
  have sf : ContDiff ℝ ∞ F := ((sp.comp sm).sub (sp.comp contDiff_snd)).prodMk contDiff_snd
  have m0 (x : E) : m (0,x) = x := by simp [m]
  have f0 (x : E) : F (0,x) = (0,x) := by simp [F,m0]
  let S := ({0} : Set V) ×ˢ K
  have fixed : EqOn F id S := fun ⟨t,x⟩ ⟨ht,_⟩ => (show t = 0 from ht) ▸ f0 x
  have ds (x : E) (w : V × E) : fderiv ℝ m (0,x) w = w.2+B x w.1 := by
    have dm := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:V),x))).add
      (((sB.differentiable (by simp) x).hasFDerivAt.comp ((0:V),x) hasFDerivAt_snd).clm_apply hasFDerivAt_fst)
    have deriv : fderiv ℝ m (0,x) = _ := dm.fderiv
    rw [deriv]
    simp [comp_apply]
  have dF (x : E) (w : V × E) : fderiv ℝ F (0,x) w = (fderiv ℝ p x (B x w.1),w.2) := by
    have dm := (sp.differentiable (by simp) (m (0,x))).hasFDerivAt.comp ((0:V),x)
      (sm.differentiable (by simp) (0,x)).hasFDerivAt
    have db := (sp.differentiable (by simp) x).hasFDerivAt.comp ((0:V),x)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:V),x)))
    have der : fderiv ℝ F (0,x) = _ := ((dm.sub db).prodMk hasFDerivAt_snd).fderiv
    rw [der]
    simp [ds,m0]
  have reg : ∀ z ∈ S, Injective (fderiv ℝ F z) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    intro u w e
    rw [dF,dF] at e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext (regular x hx h₁) h₂
  obtain ⟨G,sG,ident⟩ := compact_smooth_inverse_germs sf (isCompact_singleton.prod ck)
    (fun _ hx _ hy eq => (fixed hx).symm.trans (eq.trans (fixed hy))) reg
  let d (z : V × E) := m (G z)-z.2
  obtain ⟨A,cA,kA,aW⟩ := exists_compact_between ck ow kw
  obtain ⟨C,cC,aC,cw⟩ := exists_compact_between cA ow aW
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior cA.isClosed aC
  let P (z : V × E) := z.2+β z.2 • (d z-d (0,z.2))
  have sd : ContDiff ℝ ∞ d := (sm.comp sG).sub contDiff_snd
  have sP : ContDiff ℝ ∞ P :=
    contDiff_snd.add ((sβ.comp contDiff_snd).smul (sd.sub (sd.comp (contDiff_const.prodMk contDiff_snd))))
  refine ⟨P,sP,fun x => by simp [P],⟨C,cC,cw,fun t x hx => ?_⟩,fun x hx => ?_⟩
  · have zero : β x = 0 := notMem_support.mp (supp ▸ fun h => hx (interior_subset h))
    simp [P,zero]
  · have ax : ((0:V),x) ∈ S := ⟨rfl,hx⟩
    obtain ⟨left,right⟩ := ident (0,x) ax
    rw [f0] at right
    have base : ∀ᶠ y in 𝓝 x, d (0,y) = 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt left] with y h
      change G (F (0,y)) = (0,y) at h
      simp only [d,f0] at h ⊢
      rw [h,m0,sub_self]
    have germ (z : V × E) (h : F (G z) = z) : p (m (G z)) = p z.2+z.1 := by
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (@Prod.snd V E) h
      change (G z).2 = z.2 at h₂
      change p (m (G z)) - p (G z).2 = z.1 at h₁
      rw [h₂] at h₁
      exact ((sub_eq_iff_eq_add.mp h₁).trans (add_comm ..))
    have βone : β =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [isOpen_interior.mem_nhds (kA hx)] with y hy
      exact (one y).mp (interior_subset hy)
    filter_upwards [right,continuous_snd.continuousAt base,continuous_snd.continuousAt βone] with z h h₀ hβ
    change d (0,z.2) = 0 at h₀
    change β z.2 = 1 at hβ
    have eq : P z = m (G z) := by
      change z.2 + β z.2 • (d z - d (0,z.2)) = _
      rw [h₀,hβ,sub_zero,one_smul]
      change z.2 + (m (G z)-z.2) = _
      abel
    exact (congrArg p eq).trans (germ z h)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
