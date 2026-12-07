import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Repelling

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Metric Function

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- A closed part of the coordinate half-plane compactifies by adding its
common image limit at infinity. -/
lemma isCompact_insert_repelling_image {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ} {S : Set ℂ}
    (hc : ContinuousOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hS : IsClosed S) (hSH : S ⊆ {ξ : ℂ | ξ.re < -R}) :
    IsCompact (insert z (Ψ '' S)) := by
  have hsub : Tendsto (Subtype.val : S → ℂ) (cocompact S)
      (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) := by
    apply tendsto_inf.mpr
    refine ⟨hS.isClosedEmbedding_subtypeVal.tendsto_cocompact, ?_⟩
    exact tendsto_principal.mpr (Eventually.of_forall fun ξ => hSH ξ.property)
  have hlim := ht.comp hsub
  simpa only [Function.comp_def, ← image_eq_range] using
    hlim.isCompact_insert_range_of_cocompact ((hc.mono hSH).domRestrict)

lemma repelling_deep_halfplane {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ} {V : Set ℂ}
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hV : V ∈ 𝓝 z) :
    ∃ L : ℝ, L < -R ∧ ∀ ξ : ℂ, ξ.re ≤ L → Ψ ξ ∈ V := by
  have hev := ht hV
  rw [mem_map, mem_inf_principal] at hev
  obtain ⟨K, hKc, hK⟩ := mem_cocompact.mp hev
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  refine ⟨min (-R - 1) (-M - 1), by linarith [min_le_left (-R - 1) (-M - 1)], ?_⟩
  intro ξ hξ
  have hξR : ξ.re < -R := by linarith [min_le_left (-R - 1) (-M - 1)]
  apply hK _ hξR
  intro hξK
  have hnorm := hM ξ hξK
  have hre : -ξ.re ≤ ‖ξ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm ξ)
  linarith [min_le_right (-R - 1) (-M - 1)]

def quadrant (x : ℝ) : Set ℂ := {ξ | ξ.re < x ∧ 0 < ξ.im}
def closedQuadrant (x : ℝ) : Set ℂ := {ξ | ξ.re ≤ x ∧ 0 ≤ ξ.im}
def horizontalArm (Ψ : ℂ → ℂ) (z : ℂ) (x : ℝ) : Set ℂ :=
  insert z (Ψ '' {ξ | ξ.re ≤ x ∧ ξ.im = 0})
def verticalArm (Ψ : ℂ → ℂ) (z : ℂ) (x : ℝ) : Set ℂ :=
  insert z (Ψ '' {ξ | ξ.re = x ∧ 0 ≤ ξ.im})

lemma quadrant_isOpen (x : ℝ) : IsOpen (quadrant x) := by
  have h := (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ => x)).inter
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im)
  exact h

lemma closedQuadrant_isClosed (x : ℝ) : IsClosed (closedQuadrant x) :=
  (isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

lemma quadrant_image_geometry {Ψ : ℂ → ℂ} {R x : ℝ} {z : ℂ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hx : x < -R) :
    IsOpen (Ψ '' quadrant x) ∧ Bornology.IsBounded (Ψ '' quadrant x) ∧
      frontier (Ψ '' quadrant x) ⊆ horizontalArm Ψ z x ∪ verticalArm Ψ z x ∧
      (∀ η : ℂ, η.re < -R → η.im < 0 → Ψ η ∉ closure (Ψ '' quadrant x)) := by
  have hSH : closedQuadrant x ⊆ {ξ : ℂ | ξ.re < -R} := fun ξ hξ => hξ.1.trans_lt hx
  have hQS : quadrant x ⊆ closedQuadrant x := fun ξ hξ => ⟨hξ.1.le, hξ.2.le⟩
  have hcomp := isCompact_insert_repelling_image hd.continuousOn ht
    (closedQuadrant_isClosed x) hSH
  have hcl : closure (Ψ '' quadrant x) ⊆ insert z (Ψ '' closedQuadrant x) :=
    closure_minimal ((image_mono hQS).trans (subset_insert _ _)) hcomp.isClosed
  have ho : IsOpen (Ψ '' quadrant x) :=
    gate_transit_phase_real.halfplane_open hd hi (quadrant x) (hQS.trans hSH)
      (quadrant_isOpen x)
  refine ⟨ho, hcomp.isBounded.subset ((image_mono hQS).trans (subset_insert _ _)), ?_, ?_⟩
  · intro w hw
    rcases hcl hw.1 with rfl | ⟨ξ, hξ, rfl⟩
    · exact Or.inl (mem_insert _ _)
    have hnot : ξ ∉ quadrant x := by
      intro hq
      apply hw.2
      rw [ho.interior_eq]
      exact mem_image_of_mem Ψ hq
    by_cases hre : ξ.re = x
    · exact Or.inr (Or.inr ⟨ξ, ⟨hre, hξ.2⟩, rfl⟩)
    · have him : ξ.im = 0 := by
        by_contra him
        apply hnot
        exact ⟨lt_of_le_of_ne hξ.1 hre, lt_of_le_of_ne hξ.2 (Ne.symm him)⟩
      exact Or.inl (Or.inr ⟨ξ, ⟨hξ.1, him⟩, rfl⟩)
  · intro η hη him hclosure
    rcases hcl hclosure with hz | ⟨ξ, hξ, heq⟩
    · exact repelling_ne_limit hd hi ht hη hz
    · have he := hi (hSH hξ) hη heq
      have hnonneg := hξ.2
      rw [he] at hnonneg
      exact (not_lt_of_ge hnonneg) him

lemma isCompact_horizontalArm {Ψ : ℂ → ℂ} {R x : ℝ} {z : ℂ}
    (hc : ContinuousOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hx : x < -R) : IsCompact (horizontalArm Ψ z x) :=
  isCompact_insert_repelling_image hc ht
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_eq Complex.continuous_im continuous_const))
    (fun _ hξ => hξ.1.trans_lt hx)

lemma isCompact_verticalArm {Ψ : ℂ → ℂ} {R x : ℝ} {z : ℂ}
    (hc : ContinuousOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hx : x < -R) : IsCompact (verticalArm Ψ z x) :=
  isCompact_insert_repelling_image hc ht
    ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im))
    (fun ξ hξ => by
      have h1 : ξ.re = x := hξ.1
      show ξ.re < -R
      rw [h1]; exact hx)

lemma arms_inter_subset {Ψ : ℂ → ℂ} {R x : ℝ} {z : ℂ}
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R}) (hx : x < -R) :
    horizontalArm Ψ z x ∩ verticalArm Ψ z x ⊆ {z, Ψ (x : ℂ)} := by
  rintro w ⟨hwA, hwB⟩
  rcases hwA with rfl | ⟨ξ, hξ, rfl⟩
  · exact Or.inl rfl
  rcases hwB with hz | ⟨η, hη, heq⟩
  · exact Or.inl hz
  have hηH : η.re < -R := hη.1 ▸ hx
  have hξη : ξ = η := hi (hξ.1.trans_lt hx) hηH heq.symm
  have he : ξ = (x : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using (congrArg Complex.re hξη).trans hη.1
    · simpa only [Complex.ofReal_im] using hξ.2
  exact Or.inr (by rw [he]; rfl)

end Submission.Obl.parabolic_point_separates_basin_from_equator
