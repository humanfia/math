import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Extend a smooth motion on a compact parametrized set inside any prescribed
open neighborhood of its track. The source may have smaller dimension. -/
theorem move_compact {K : Set V} (hc : IsCompact K) {O : Set E} (ho : IsOpen O)
    (H : ℝ → V → E) (hs : ContDiff ℝ ∞ (uncurry H))
    (hO : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) K O)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) K)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Injective (fderiv ℝ (H t) x)) :
    ∃ e : E ≃ₘ[ℝ] E, EqOn e id Oᶜ ∧ ∀ x ∈ K, e (H 0 x) = H 1 x := by
  let P (t s : ℝ) := ∃ e : E ≃ₘ[ℝ] E, EqOn e id Oᶜ ∧ ∀ x ∈ K, e (H t x) = H s x
  have tr (t s v : ℝ) (h : P t s) (h' : P s v) : P t v := by
    obtain ⟨e,ef,et⟩ := h
    obtain ⟨f,ff,ft⟩ := h'
    exact ⟨e.trans f,fun x hx => (congrArg f (ef hx)).trans (ff hx),
      fun x hx => (congrArg f (et x hx)).trans (ft x hx)⟩
  have sy (t s : ℝ) (h : P t s) : P s t := by
    obtain ⟨e,ef,et⟩ := h
    exact ⟨e.symm,fun x hx => e.toEquiv.symm_apply_eq.mpr (ef hx).symm,
      fun x hx => e.toEquiv.symm_apply_eq.mpr (et x hx).symm⟩
  apply isPreconnected_Icc.induction₂ P _ (fun t s v _ _ _ => tr t s v) (fun t s _ _ => sy t s)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  have st : ContDiff ℝ ∞ (H t) := hs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨L,sL,lH⟩ := Lib.MarkedSuperlevels.compact_left_inverse st hc (hi t ht) (hr t ht)
  have ct := hc.image st.continuous
  obtain ⟨B,cB,inB,BO⟩ := exists_compact_between ct ho (image_subset_iff.mpr (hO t ht))
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior ct.isClosed inB
  let m (p : ℝ × E) := p.2 + β p.2 • (H p.1 (L p.2) - H t (L p.2))
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add ((sβ.comp contDiff_snd).smul
    ((hs.comp (contDiff_fst.prodMk (sL.comp contDiff_snd))).sub (st.comp (sL.comp contDiff_snd))))
  have out (s : ℝ) (x : E) (hx : x ∉ B) : m (s,x) = x := by
    have hb : β x = 0 := notMem_support.mp (supp ▸ fun h => hx (interior_subset h))
    simp [m,hb]
  filter_upwards [(Lib.MarkedSuperlevels.eventually_diffeomorph sm
    (a₀ := t) (fun x => by simp [m]) cB out).filter_mono nhdsWithin_le_nhds] with s he
  obtain ⟨e,he⟩ := he
  refine ⟨e,fun x hx => (he x).trans (out s x (fun h => hx (BO h))),?_⟩
  intro x hx
  rw [he]
  simp only [m, (one _).mp (mem_image_of_mem _ hx), lH hx, one_smul, add_sub_cancel]

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
