import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialCommutator

open Set Function Filter Topology Metric LeanEval.KnotTheory
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

/-- A compactly supported realization of a germ at the origin that fixes a
chosen linear subspace pointwise. -/
def CompactModel (V : Submodule ℝ R3) (g : R3 ≃ₜ R3) : Prop :=
  ∃ (P : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ EqOn P id Kᶜ ∧ EqOn P id V ∧ ⇑P =ᶠ[𝓝 0] g

namespace CompactModel
variable {V : Submodule ℝ R3} {g h : R3 ≃ₜ R3}

theorem congr (hg : CompactModel V g) (eq : ⇑g =ᶠ[𝓝 0] h) : CompactModel V h := by
  obtain ⟨P,K,cK,off,fix,n⟩ := hg
  exact ⟨P,K,cK,off,fix,n.trans eq⟩

theorem trans (hg : CompactModel V g) (hh : CompactModel V h) : CompactModel V (g.trans h) := by
  obtain ⟨P,K,cK,off,fix,n⟩ := hg
  obtain ⟨Q,L,cL,ff,fx,m⟩ := hh
  refine ⟨P.trans Q,K ∪ L,cK.union cL,?_,?_,?_⟩
  · intro x hx
    exact (congrArg Q (off (fun hk => hx (Or.inl hk)))).trans (ff (fun hl => hx (Or.inr hl)))
  · intro x hx
    exact (congrArg Q (fix hx)).trans (fx hx)
  · have pt : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [show P 0 = 0 from fix V.zero_mem] using P.continuous.tendsto 0
    filter_upwards [n,m.comp_tendsto pt] with x px qx using qx.trans (congrArg h px)

theorem symm (hg : CompactModel V g) : CompactModel V g.symm := by
  obtain ⟨P,K,cK,off,fix,n⟩ := hg
  have p0 : P.symm 0 = 0 := P.symm_apply_eq.mpr (fix V.zero_mem).symm
  have pt : Tendsto P.symm (𝓝 0) (𝓝 0) := by simpa only [p0] using P.symm.continuous.tendsto 0
  refine ⟨P.symm,K,cK,fun x hx => P.symm_apply_eq.mpr (off hx).symm,
    fun x hx => P.symm_apply_eq.mpr (fix hx).symm,?_⟩
  filter_upwards [n.comp_tendsto pt] with x hx
  apply g.injective
  exact hx.symm.trans ((P.apply_symm_apply x).trans (g.apply_symm_apply x).symm)

theorem shrink (hg : CompactModel V g) (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x)
    {r : ℝ} (hr : 0 < r) : ∃ (P : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ ball 0 r ∧
      EqOn P id Dᶜ ∧ EqOn P id V ∧ ⇑P =ᶠ[𝓝 0] g := by
  obtain ⟨P,K,cK,off,fix,n⟩ := hg
  exact shrink_realization V g hom P cK off fix n hr

end CompactModel
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
