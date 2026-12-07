import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Accumulation

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- The nonempty connected components of an open subset of the plane, indexed
by the sets themselves rather than by a noncanonical choice of base points. -/
def openComponentFamily (Ω : Set ℂ) : Set (Set ℂ) :=
  {V | ∃ v ∈ Ω, V = connectedComponentIn Ω v}

lemma openComponentFamily_pairwiseDisjoint (Ω : Set ℂ) :
    (openComponentFamily Ω).PairwiseDisjoint id := by
  intro V hV W hW hne
  obtain ⟨v, hv, rfl⟩ := hV
  obtain ⟨w, hw, rfl⟩ := hW
  apply Set.disjoint_left.mpr
  intro x hxv hxw
  exact hne ((connectedComponentIn_eq hxv).trans (connectedComponentIn_eq hxw).symm)

lemma openComponentFamily_countable {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    (openComponentFamily Ω).Countable := by
  apply (openComponentFamily_pairwiseDisjoint Ω).countable_of_isOpen
  · rintro V ⟨v, hv, rfl⟩
    exact hΩ.connectedComponentIn
  · rintro V ⟨v, hv, rfl⟩
    exact ⟨v, mem_connectedComponentIn hv⟩

/-- All of the real-parameter topology needed for the equator accumulation
statement. The two geometric inputs are disjoint component closures and
exclusion of an entire left ray from a single component closure. -/
theorem component_free_accumulation_of_disjoint_closures
    {Ω : Set ℂ} {γ : ℝ → ℂ} {A : ℝ} (hΩ : IsOpen Ω)
    (hγ : ContinuousOn γ (Iio A))
    (hdis : ∀ v ∈ Ω, ∀ w ∈ Ω, connectedComponentIn Ω v ≠ connectedComponentIn Ω w →
      Disjoint (closure (connectedComponentIn Ω v)) (closure (connectedComponentIn Ω w)))
    (htail : ∀ v ∈ Ω, ∀ B < A, ¬ MapsTo γ (Iio B) (closure (connectedComponentIn Ω v))) :
    ∀ X : ℝ, ∃ b < X, ∃ᶠ x in 𝓝[≠] b,
      x < A ∧ ∀ v ∈ Ω, γ x ∉ closure (connectedComponentIn Ω v) := by
  classical
  intro X
  let B := min X A - 1
  have hBX : B < X := by dsimp [B]; linarith [min_le_left X A]
  have hBA : B < A := by dsimp [B]; linarith [min_le_right X A]
  let I := openComponentFamily Ω
  let : Countable I := (openComponentFamily_countable hΩ).to_subtype
  let C : I → Set ℝ := fun V => Iic B ∩ γ ⁻¹' closure V.val
  have hγB : ContinuousOn γ (Iic B) := hγ.mono (fun x hx => hx.trans_lt hBA)
  have hCc (V : I) : IsClosed (C V) :=
    hγB.preimage_isClosed_of_isClosed isClosed_Iic isClosed_closure
  have hCd : Pairwise (Disjoint on C) := by
    intro V W hVW
    obtain ⟨v, hv, hV⟩ := V.property
    obtain ⟨w, hw, hW⟩ := W.property
    have hne : connectedComponentIn Ω v ≠ connectedComponentIn Ω w := by
      intro h
      apply hVW
      exact Subtype.ext (hV.trans (h.trans hW.symm))
    apply Set.disjoint_left.mpr
    intro x hxV hxW
    apply Set.disjoint_left.mp (hdis v hv w hw hne)
    · simpa only [← hV, Set.mem_preimage] using hxV.2
    · simpa only [← hW, Set.mem_preimage] using hxW.2
  have hCno (V : I) : ¬ Iio B ⊆ C V := by
    intro h
    obtain ⟨v, hv, hV⟩ := V.property
    apply htail v hv B hBA
    intro x hx
    simpa only [← hV, Set.mem_preimage] using (h hx).2
  obtain ⟨b, hbB, hf⟩ := exists_accumulation_outside_closed_family hCc hCd hCno
  refine ⟨b, hbB.trans hBX, hf.mono ?_⟩
  rintro x ⟨hxB, hx⟩
  refine ⟨hxB.trans hBA, ?_⟩
  intro v hv hmem
  let V : I := ⟨connectedComponentIn Ω v, v, hv, rfl⟩
  exact hx V ⟨hxB.le, hmem⟩

end Submission.Obl.equator_fatou_free_points_accumulate
