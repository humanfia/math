import Submission.Obl.br3_bourgain_subset_projection.FloorBins

namespace Submission.Obl.br3_bourgain_subset_projection

attribute [local instance] Classical.propDecidable
open Counting SP

/-- Robust balanced Cartesian expansion, expressed using finite real sets and floor bins. -/
theorem balanced_graph_expansion (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ δ α C : ℝ, 0 < δ → δ ≤ D → 0 ≤ α → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          (∀ T ∈ ({A, B} : Finset (Finset ℝ)), ∀ x r : ℝ, δ ≤ r →
            ((T.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ b * T.card) →
          (∀ x r : ℝ, δ ≤ r →
            ((S.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ β * S.card) →
          (∀ T ∈ ({A, B} : Finset (Finset ℝ)), ∀ a ∈ T, ∀ a' ∈ T,
            a ≠ a' → δ ≤ dist a a') →
          (A.card : ℝ) ≤ δ ^ (-α - η) → (B.card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - α) ≤ (A.card : ℝ) → δ ^ (η - α) ≤ (B.card : ℝ) →
          ∃ t ∈ S, ∀ G : Finset (ℝ × ℝ), G ⊆ A.product B →
            δ ^ η * A.card * B.card ≤ (G.card : ℝ) →
            δ ^ (-η) * A.card ≤ ((G.image (fun p => ⌊(p.1 + t * p.2) / δ⌋)).card : ℝ) := by
  classical
  obtain ⟨η, D, hη, hD, hD1, hexp⟩ := uniform_weak_coordinate_expansion ε b β hε hb hβ
  refine ⟨η, D, hη, hD, hD1, ?_⟩
  intro δ α C hδ hδD hα hαmax hC hCb A B S hA hB hS hSunit hABF hSF hABsep hAc hBc hAlo hBlo
  have hAF : RealFiniteFrostman δ C b A := hABF A (by simp)
  have hBF : RealFiniteFrostman δ C b B := hABF B (by simp)
  have hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a' := hABsep A (by simp)
  have hBsep : ∀ a ∈ B, ∀ a' ∈ B, a ≠ a' → δ ≤ dist a a' := hABsep B (by simp)
  obtain ⟨t, ht, hgood⟩ := hexp δ b β α C hδ hδD le_rfl le_rfl hα hαmax hC hCb
    A B S hA hB hS hSunit hAF hBF hSF hAsep hBsep hAc hBc hAlo hBlo
  refine ⟨t, ht, ?_⟩
  intro G hGsub hGcard
  let R (a : A) (b : B) : Prop := ((a : ℝ), (b : ℝ)) ∈ G
  let H : Finset (A × B) := Finset.univ.filter (fun p => R p.1 p.2)
  let f (p : A × B) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hpq)
    · exact Subtype.ext (congrArg Prod.snd hpq)
  have himage : H.image f = G := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      have hab := Finset.mem_product.mp (hGsub hp)
      exact Finset.mem_image.mpr
        ⟨(⟨p.1, hab.1⟩, ⟨p.2, hab.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have hHcard : H.card = G.card := by
    rw [← himage, Finset.card_image_of_injective H hinj]
  have hHlarge : δ ^ η * (A.card : ℝ) * (B.card : ℝ) ≤ (H.card : ℝ) := by
    rwa [hHcard]
  have hcover := hgood R (by
    convert hHlarge using 1 <;> congr 2 <;> ext p <;> simp [H])
  have hbins := coverLower_le_floor_bins H (fun p : A × B => (p.1 : ℝ) + t * (p.2 : ℝ)) hδ (by
    convert hcover using 1 <;> congr 1 <;> ext p <;> simp [H])
  have hbinimage : H.image (fun p : A × B => ⌊((p.1 : ℝ) + t * (p.2 : ℝ)) / δ⌋) =
      G.image (fun p => ⌊(p.1 + t * p.2) / δ⌋) := by
    rw [← himage, Finset.image_image]
    rfl
  rwa [hbinimage] at hbins

end Submission.Obl.br3_bourgain_subset_projection
