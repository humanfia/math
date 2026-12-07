import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Input

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change LeanEval.KnotTheory

private def restrictTo (b : Change R3) (V : Set R3) : Change R3 := by
  classical exact ⟨fun n => V.piecewise (b.f n) id,fun n => V.piecewise (b.g n) id⟩

private theorem restrict_in {b : Change R3} {V : Set R3} {x} (h : V ∈ 𝓝 x) :
    Same (restrictTo b V) b x := by
  classical
  have hh : ∀ᶠ p in near x, p.2 ∈ V := tendsto_snd.eventually h
  exact ⟨hh.mono fun p hp => piecewise_eq_of_mem _ _ _ hp,
    hh.mono fun p hp => piecewise_eq_of_mem _ _ _ hp⟩

private theorem restrict_out {b : Change R3} {V : Set R3} {x} (h : Vᶜ ∈ 𝓝 x) :
    Same (restrictTo b V) refl x := by
  classical
  have hh : ∀ᶠ p in near x, p.2 ∉ V := tendsto_snd.eventually h
  exact ⟨hh.mono fun p hp => piecewise_eq_of_notMem _ _ _ hp,
    hh.mono fun p hp => piecewise_eq_of_notMem _ _ _ hp⟩

private theorem restrict_fixed {b : Change R3} {x} (h : Same b refl x) (V : Set R3) :
    Same (restrictTo b V) refl x := by
  classical
  constructor
  · filter_upwards [h.1] with p he
    by_cases hh : p.2 ∈ V <;> simp [restrictTo,piecewise,hh,he,Change.refl]
  · filter_upwards [h.2] with p he
    by_cases hh : p.2 ∈ V <;> simp [restrictTo,piecewise,hh,he,Change.refl]

theorem supported_extension {a : Change R3} {K O D U : Set R3} (hK : IsCompact K) (ho : IsOpen O)
    (hko : K ⊆ O) (hr : ∀ x ∈ O, a.At x x) (hD : IsCompact D) (hu : IsOpen U) (hdu : D ⊆ U)
    (hext : Dᶜ ⊆ O) (hf : ∀ x ∉ D, a.Same refl x) : Extends a K U := by
  classical
  obtain ⟨r,hpos,hU⟩ := hD.exists_cthickening_subset_open hu hdu
  let V := thickening r D
  have oV : IsOpen V := isOpen_thickening
  let L := cthickening r D
  have lc : IsCompact L := hD.cthickening
  have dv : D ⊆ V := self_subset_thickening hpos _
  have vL : V ⊆ L := thickening_subset_cthickening _ _
  have bL : frontier V ⊆ L := frontier_subset_closure.trans (closure_minimal vL lc.isClosed)
  have bD {x} (hx : x ∈ frontier V) : x ∉ D :=
    fun xd => hx.2 (oV.interior_eq.symm ▸ dv xd)
  obtain ⟨b,_,_,_,br,_,ba⟩ := compact_extension_three a (hK.union (lc.of_isClosed_subset isClosed_frontier bL))
    ho (union_subset hko (fun _ hx => hext (bD hx))) hr
  refine ⟨restrictTo b V,L,lc,hU,?_,?_,?_⟩
  · intro x
    by_cases hv : x ∈ V
    · exact (br x).congr (restrict_in (oV.mem_nhds hv))
    by_cases hcl : x ∈ closure V
    · have hd : x ∈ frontier V := ⟨hcl, fun h => hv (interior_subset h)⟩
      exact (refl_at x).congr (restrict_fixed ((ba x (Or.inr hd)).trans (hf x (bD hd))) _)
    · exact (refl_at x).congr (restrict_out (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
        (compl_subset_compl.mpr subset_closure)))
  · intro n x hx
    have xv : x ∉ V := fun h => hx (vL h)
    simp [restrictTo,piecewise,xv]
  · intro x hx
    by_cases hv : x ∈ V
    · exact (restrict_in (oV.mem_nhds hv)).trans (ba x (Or.inl hx))
    · have h := hf x (fun xd => hv (dv xd))
      exact (restrict_fixed ((ba x (Or.inl hx)).trans h) V).trans h.symm

/-- A fixed compact support permits all local inverse identities to be read
at the same sequence index. -/
theorem eventually_realized {a : Change R3} {K U : Set R3} (hc : IsCompact K) (H : Extends a K U) :
    ∀ᶠ n in atTop, ∃ (u : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ U ∧
      EqOn u id Lᶜ ∧ EqOn u (a.f n) K := by
  obtain ⟨b,L,hL,hu,hr,hf,ha⟩ := H
  let P (n : ℕ) (x : R3) := ContinuousAt (b.f n) x ∧ ContinuousAt (b.g n) x ∧
    b.g n (b.f n x) = x ∧ b.f n (b.g n x) = x
  have goodIn := near_compact (P := P) hL (fun x _ => (hr x).toCont.and
    ((hr x).invCont.and ((hr x).leftInv.and (hr x).rightInv)))
  filter_upwards [goodIn,near_compact (P := fun n x => b.f n x = a.f n x) hc
    (fun x hx => (ha x hx).1)] with n hn hk
  have every (x : R3) : P n x := by
    by_cases hx : x ∈ L
    · exact hn x hx
    have h : ∀ᶠ y in 𝓝 x, y ∉ L := hL.isClosed.isOpen_compl.mem_nhds hx
    have f : b.f n =ᶠ[𝓝 x] id := h.mono fun y hy => (hf n y hy).1
    have g : b.g n =ᶠ[𝓝 x] id := h.mono fun y hy => (hf n y hy).2
    exact ⟨continuousAt_id.congr f.symm,continuousAt_id.congr g.symm,
      by simp [f.eq_of_nhds,g.eq_of_nhds],by simp [f.eq_of_nhds,g.eq_of_nhds]⟩
  exact ⟨⟨⟨b.f n,b.g n,fun x => (every x).2.2.1,fun x => (every x).2.2.2⟩,
      continuous_iff_continuousAt.mpr (fun x => (every x).1),
      continuous_iff_continuousAt.mpr (fun x => (every x).2.1)⟩,
    L,hL,hu,fun x hx => (hf n x hx).1,fun x hx => hk x hx⟩

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
