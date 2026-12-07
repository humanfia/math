import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.MixedComponents

open Set

namespace Submission.Obl.root_characteristic_loop_common_access

/-- A component of `Ω \ F` whose closure stays in the open set `Ω` is a component of `Fᶜ`. -/
lemma connectedComponentIn_eq_of_closure_subset {Ω F : Set ℂ} (hΩ : IsOpen Ω) (hF : IsClosed F)
    {x : ℂ} (hx : x ∈ Ω \ F) (hcl : closure (connectedComponentIn (Ω \ F) x) ⊆ Ω) :
    connectedComponentIn (Ω \ F) x = connectedComponentIn Fᶜ x := by
  set W := connectedComponentIn (Ω \ F) x
  have hO : IsOpen (Ω \ F) := hΩ.sdiff hF
  have hWo : IsOpen W := hO.connectedComponentIn
  apply Subset.antisymm (connectedComponentIn_mono x (fun y (hy : y ∈ Ω \ F) => hy.2))
  have hxF : x ∈ Fᶜ := hx.2
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo
    ⟨x, mem_connectedComponentIn hxF, mem_connectedComponentIn hx⟩ ?_
  rintro y ⟨hyW, hyF⟩
  have hyO : y ∈ Ω \ F := ⟨hcl hyW, (connectedComponentIn_subset _ _ hyF : y ∈ Fᶜ)⟩
  obtain ⟨v, hvY, hvW⟩ := mem_closure_iff.mp hyW _ hO.connectedComponentIn
    (mem_connectedComponentIn hyO)
  have h1 : connectedComponentIn (Ω \ F) y = connectedComponentIn (Ω \ F) v :=
    connectedComponentIn_eq hvY
  have h2 : connectedComponentIn (Ω \ F) x = connectedComponentIn (Ω \ F) v :=
    connectedComponentIn_eq hvW
  rw [h2, ← h1]
  exact mem_connectedComponentIn hyO

/-- **Common closure point from a crossing path.** Let `E = C₁ ∪ C₂`, with every point of `E`
in an unbounded connected subset of `E`. If a path in the open set `Ω` runs from
`closure C₁` to `closure C₂` and every mixed component of `Ω \ closure E` (its closure meets
both closures) met by the path is bounded with closure inside `Ω`, then the closures of `C₁`
and `C₂` meet. -/
theorem closure_inter_nonempty_of_path {E C₁ C₂ Ω : Set ℂ}
    (hunb : ∀ e ∈ E, ∃ L ⊆ E, IsPreconnected L ∧ e ∈ L ∧ ¬ Bornology.IsBounded L)
    (hEC : E = C₁ ∪ C₂) (hΩ : IsOpen Ω) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) (h0 : γ 0 ∈ closure C₁) (h1 : γ 1 ∈ closure C₂)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ closure E →
      (closure (connectedComponentIn (Ω \ closure E) (γ t)) ∩ closure C₁).Nonempty →
      (closure (connectedComponentIn (Ω \ closure E) (γ t)) ∩ closure C₂).Nonempty →
      closure (connectedComponentIn (Ω \ closure E) (γ t)) ⊆ Ω ∧
        Bornology.IsBounded (connectedComponentIn (Ω \ closure E) (γ t))) :
    (closure C₁ ∩ closure C₂).Nonempty := by
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  set D₁ := closure C₁ with hD₁
  set D₂ := closure C₂ with hD₂
  have hD : Disjoint D₁ D₂ := Set.disjoint_iff_inter_eq_empty.mpr hdisj
  have hcE : closure E = D₁ ∪ D₂ := by rw [hEC, closure_union]
  set T₁ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' D₁ with hT₁
  have hT₁c : IsClosed T₁ := isClosed_Icc.inter (isClosed_closure.preimage hγ)
  have hT₁b : BddAbove T₁ := ⟨1, fun t ht => ht.1.2⟩
  have hT₁n : T₁.Nonempty := ⟨0, ⟨left_mem_Icc.mpr zero_le_one, h0⟩⟩
  set s₁ := sSup T₁ with hs₁def
  have hs₁ : s₁ ∈ T₁ := hT₁c.csSup_mem hT₁n hT₁b
  set T₂ := Icc s₁ 1 ∩ γ ⁻¹' D₂ with hT₂
  have hT₂c : IsClosed T₂ := isClosed_Icc.inter (isClosed_closure.preimage hγ)
  have hT₂b : BddBelow T₂ := ⟨s₁, fun t ht => ht.1.1⟩
  have hT₂n : T₂.Nonempty := ⟨1, ⟨⟨hs₁.1.2, le_rfl⟩, h1⟩⟩
  set s₂ := sInf T₂ with hs₂def
  have hs₂ : s₂ ∈ T₂ := hT₂c.csInf_mem hT₂n hT₂b
  have hlt : s₁ < s₂ := by
    rcases hs₂.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have : γ s₁ ∈ D₂ := h ▸ hs₂.2
      exact Set.disjoint_left.mp hD hs₁.2 this
  have hs₁0 : 0 ≤ s₁ := hs₁.1.1
  have hs₂1 : s₂ ≤ 1 := hs₂.1.2
  have hmid : ∀ t ∈ Ioo s₁ s₂, γ t ∉ closure E := by
    intro t ht
    rw [hcE]
    rintro (h | h)
    · have hmem : t ∈ T₁ := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩
      exact absurd (le_csSup hT₁b hmem) (not_le.mpr ht.1)
    · have hmem : t ∈ T₂ := ⟨⟨ht.1.le, by linarith [ht.2]⟩, h⟩
      exact absurd (csInf_le hT₂b hmem) (not_le.mpr ht.2)
  have hIcc : ∀ t ∈ Ioo s₁ s₂, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set t₀ := (s₁ + s₂) / 2 with ht₀
  have ht₀m : t₀ ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  set W := connectedComponentIn (Ω \ closure E) (γ t₀) with hWdef
  have hsub : ∀ t ∈ Ioo s₁ s₂, γ t ∈ Ω \ closure E := fun t ht =>
    ⟨hγΩ t (hIcc t ht), hmid t ht⟩
  have hγW : γ '' Ioo s₁ s₂ ⊆ W :=
    (isPreconnected_Ioo.image γ hγ.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem γ ht₀m) (by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht)
  have hcl₁ : γ s₁ ∈ closure W := by
    have hlim : Filter.Tendsto γ (nhdsWithin s₁ (Ioi s₁)) (nhds (γ s₁)) :=
      (hγ.tendsto s₁).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
    exact hγW (mem_image_of_mem γ ht)
  have hcl₂ : γ s₂ ∈ closure W := by
    have hlim : Filter.Tendsto γ (nhdsWithin s₂ (Iio s₂)) (nhds (γ s₂)) :=
      (hγ.tendsto s₂).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    exact hγW (mem_image_of_mem γ ht)
  obtain ⟨hWΩ, hWb⟩ := hbdd t₀ (hIcc t₀ ht₀m) (hmid t₀ ht₀m) ⟨γ s₁, hcl₁, hs₁.2⟩
    ⟨γ s₂, hcl₂, hs₂.2⟩
  have hWcomp := connectedComponentIn_eq_of_closure_subset hΩ isClosed_closure (hsub t₀ ht₀m) hWΩ
  have hfr := isPreconnected_frontier_of_bounded_component hunb hWcomp (hWcomp ▸ hWb)
  have hWo : IsOpen W := (hΩ.sdiff isClosed_closure).connectedComponentIn
  have hWE : ∀ y ∈ W, y ∉ closure E := fun y hy => (connectedComponentIn_subset _ _ hy).2
  have hfrE : frontier W ⊆ D₁ ∪ D₂ := by
    intro y hy
    rw [← hcE]
    have hy' : y ∈ frontier (connectedComponentIn (closure E)ᶜ (γ t₀)) := by
      rw [← hWcomp]; exact hy
    have := frontier_connectedComponentIn_disjoint isClosed_closure.isOpen_compl hy'
    simpa using this
  have hf₁ : γ s₁ ∈ frontier W := by
    rw [hWo.frontier_eq]
    exact ⟨hcl₁, fun h => hWE _ h (hcE ▸ Or.inl hs₁.2)⟩
  have hf₂ : γ s₂ ∈ frontier W := by
    rw [hWo.frontier_eq]
    exact ⟨hcl₂, fun h => hWE _ h (hcE ▸ Or.inr hs₂.2)⟩
  obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.mp hfr D₁ D₂ isClosed_closure
    isClosed_closure hfrE ⟨γ s₁, hf₁, hs₁.2⟩ ⟨γ s₂, hf₂, hs₂.2⟩
  exact Set.disjoint_left.mp hD hy₁ hy₂

end Submission.Obl.root_characteristic_loop_common_access
