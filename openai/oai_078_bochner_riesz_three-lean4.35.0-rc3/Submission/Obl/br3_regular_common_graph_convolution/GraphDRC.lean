import Submission.Obl.br3_regular_common_graph_convolution.TupleDRC

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- Tuple choice for graphs, with the base slope included in the common intersection. -/
theorem graph_tuple_drc (A B C : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (H : ℝ → Finset (ℝ × ℝ)) (θ ρ : ℝ) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    (K t : ℕ)
    (hH : ∀ c ∈ C, H c ⊆ A.product B)
    (hdense : ∀ c ∈ C, θ*A.card*B.card ≤ ((H c).card : ℝ)) :
    ∃ C' ⊆ C, θ^t*C.card-(C.card : ℝ)^(K+1)*ρ^t ≤ C'.card ∧
      ∀ c₀ ∈ C', ∀ c : Fin K → ℝ, (∀ i, c i ∈ C') →
        ∃ G : Finset (ℝ × ℝ), G ⊆ A.product B ∧
          ρ*A.card*B.card ≤ (G.card : ℝ) ∧ G ⊆ H c₀ ∧ ∀ i, G ⊆ H (c i) := by
  classical
  let Ω := ↥(A.product B)
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  letI : Nonempty Ω := ⟨⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩⟩
  let J (c : ℝ) : Finset Ω := Finset.univ.filter (fun p => p.val ∈ H c)
  have hcardΩ : (Fintype.card Ω : ℝ) = A.card*(B.card : ℝ) := by
    simp [Ω]
  have hmap (c : ℝ) (hc : c ∈ C) : (J c).image (fun p => p.val) = H c := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2
    · intro hp
      exact mem_image.mpr ⟨⟨p,hH c hc hp⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have hcardJ (c : ℝ) (hc : c ∈ C) : (J c).card = (H c).card := by
    rw [← hmap c hc]
    exact (card_image_of_injective _ Subtype.val_injective).symm
  obtain ⟨C',hC'C,hsize,hall⟩ := tuple_drc C J θ ρ hθ hρ (K+1) t (Nat.succ_pos _)
    (fun c hc => by rw [hcardΩ,hcardJ c hc]; simpa only [mul_assoc] using hdense c hc)
  refine ⟨C',hC'C,hsize,?_⟩
  intro c₀ hc₀ c hc
  let v : Fin (K+1) → ℝ := Fin.cons c₀ c
  have hv : ∀ i, v i ∈ C' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc₀
    · exact hc j
  let E := tupleInter J v
  let G := E.image (fun p => p.val)
  have hGAB : G ⊆ A.product B := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact q.property
  have hGcard : G.card = E.card := card_image_of_injective _ Subtype.val_injective
  have hGsub (i : Fin (K+1)) : G ⊆ H (v i) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hmem : q ∈ J (v i) := (mem_filter.mp hq).2 i
    exact (mem_filter.mp hmem).2
  refine ⟨G,hGAB,?_,?_,?_⟩
  · rw [hGcard]
    simpa only [hcardΩ,mul_assoc] using hall v hv
  · exact hGsub 0
  · intro i
    exact hGsub i.succ

end Submission.Obl.br3_regular_common_graph_convolution
