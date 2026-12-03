/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/Cone.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib

/-!
# The homotopy cofiber of a quasi-isomorphism is acyclic

For `φ : F ⟶ G` a morphism of `ℕ`-indexed chain complexes in an abelian category, if `φ`
induces isomorphisms in homology in every degree, then `homotopyCofiber φ` (the mapping
cone) is exact in every degree. The proof is a computation "up to refinements"
(elementwise reasoning in abelian categories), using Mathlib's characterizations
`HomologicalComplex.mono_homologyMap_iff_up_to_refinements` and
`HomologicalComplex.epi_homologyMap_iff_up_to_refinements`.
-/

open CategoryTheory Limits HomologicalComplex

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

variable {C : Type*} [Category* C] [Abelian C] {F G : ChainComplex C ℕ} (φ : F ⟶ G)

lemma down_rel_succ (k : ℕ) : (ComplexShape.down ℕ).Rel (k + 1) k := rfl

lemma homotopyCofiber_id_X_succ (j : ℕ) :
    𝟙 ((homotopyCofiber φ).X (j + 1)) =
      homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j) ≫ homotopyCofiber.inlX φ j (j + 1) (down_rel_succ j) +
        homotopyCofiber.sndX φ (j + 1) ≫ homotopyCofiber.inrX φ (j + 1) := by
  apply homotopyCofiber.ext_to_X φ (j + 1) j (down_rel_succ j)
  · simp
  · simp

lemma homotopyCofiber_exactAt_succ (j : ℕ) (h₁ : Mono (homologyMap φ j))
    (h₂ : Epi (homologyMap φ (j + 1))) :
    (homotopyCofiber φ).ExactAt (j + 1) := by
  rw [(homotopyCofiber φ).exactAt_iff_exact_up_to_refinements (j + 2) (j + 1) j (by simp)
    (by simp)]
  intro A x₂ hx₂
  have hfg : (x₂ ≫ homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j)) ≫ φ.f j +
      (x₂ ≫ homotopyCofiber.sndX φ (j + 1)) ≫ G.d (j + 1) j = 0 := by
    have := congrArg (· ≫ homotopyCofiber.sndX φ j) hx₂
    simp only [Category.assoc, zero_comp] at this
    have e := homotopyCofiber.d_sndX φ (j + 1) j (down_rel_succ j)
    simp only [homotopyCofiber_d] at this
    rw [e, Preadditive.comp_add] at this
    simpa using this
  have hfcyc : (x₂ ≫ homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j)) ≫ F.d j (j - 1) = 0 := by
    rcases j with _ | j
    · simp
    · have := congrArg (· ≫ homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j)) hx₂
      simp only [Category.assoc, zero_comp] at this
      have e := homotopyCofiber.d_fstX φ (j + 2) (j + 1) j (down_rel_succ (j + 1)) (down_rel_succ j)
      simp only [homotopyCofiber_d] at this
      rw [e] at this
      simpa using this
  rw [mono_homologyMap_iff_up_to_refinements φ (j + 1) j (j - 1) (by simp)
    (by rcases j with _ | j <;> simp)] at h₁
  obtain ⟨A₁, π₁, hπ₁, f₁, hf₁⟩ := h₁ _ hfcyc (-(x₂ ≫ homotopyCofiber.sndX φ (j + 1))) (by
    rw [Preadditive.neg_comp, ← add_eq_zero_iff_eq_neg]; exact hfg)
  rw [epi_homologyMap_iff_up_to_refinements φ (j + 2) (j + 1) j (by simp) (by simp)] at h₂
  have hcyc : (π₁ ≫ x₂ ≫ homotopyCofiber.sndX φ (j + 1) + f₁ ≫ φ.f (j + 1)) ≫
      G.d (j + 1) j = 0 := by
    have e := φ.comm (j + 1) j
    simp only [Preadditive.add_comp, Category.assoc, e]
    rw [← Category.assoc f₁, ← hf₁]
    simp only [Category.assoc, ← Preadditive.comp_add]
    have h' : x₂ ≫ (homotopyCofiber.sndX φ (j + 1) ≫ G.d (j + 1) j +
        homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j) ≫ φ.f j) = 0 := by
      rw [Preadditive.comp_add, add_comm]
      simpa using hfg
    rw [h', comp_zero]
  obtain ⟨A₂, π₂, hπ₂, x, hx, y, hxy⟩ := h₂ _ hcyc
  refine ⟨A₂, π₂ ≫ π₁, epi_comp _ _,
    (x - π₂ ≫ f₁) ≫ homotopyCofiber.inlX φ (j + 1) (j + 2) (down_rel_succ (j + 1)) +
      y ≫ homotopyCofiber.inrX φ (j + 2), ?_⟩
  have e1 := homotopyCofiber.inlX_d φ (j + 2) (j + 1) j (down_rel_succ (j + 1)) (down_rel_succ j)
  have e2 := homotopyCofiber.inrX_d φ (j + 2) (j + 1)
  have e3 := homotopyCofiber_id_X_succ φ j
  simp only [homotopyCofiber_d] at e1 e2 ⊢
  -- auxiliary equalities in right-associated form
  set inl := homotopyCofiber.inlX φ j (j + 1) (down_rel_succ j)
  set inr := homotopyCofiber.inrX φ (j + 1)
  set fst := homotopyCofiber.fstX φ (j + 1) j (down_rel_succ j)
  set snd := homotopyCofiber.sndX φ (j + 1)
  have hx' : x ≫ F.d (j + 1) j ≫ inl = 0 := by rw [← Category.assoc, hx, zero_comp]
  have hf₁' : f₁ ≫ F.d (j + 1) j ≫ inl = π₁ ≫ x₂ ≫ fst ≫ inl := by
    rw [← Category.assoc, ← hf₁]; simp
  have hxy' : x ≫ φ.f (j + 1) ≫ inr = π₂ ≫ π₁ ≫ x₂ ≫ snd ≫ inr +
      π₂ ≫ f₁ ≫ φ.f (j + 1) ≫ inr - y ≫ G.d (j + 2) (j + 1) ≫ inr := by
    have := congrArg (· ≫ inr) hxy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at this
    rw [eq_sub_iff_add_eq, ← this]
  have hx₂' : π₂ ≫ π₁ ≫ x₂ = π₂ ≫ π₁ ≫ x₂ ≫ fst ≫ inl + π₂ ≫ π₁ ≫ x₂ ≫ snd ≫ inr := by
    conv_lhs => rw [← Category.comp_id x₂, e3]
    simp only [Preadditive.comp_add]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, e1, e2,
    Preadditive.comp_add, Preadditive.comp_neg]
  rw [hx', hf₁', hxy', hx₂']
  abel

lemma homotopyCofiber_exactAt_zero_of_epi (h : Epi (homologyMap φ 0)) :
    (homotopyCofiber φ).ExactAt 0 := by
  have h0 : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
    simp [ChainComplex.next_nat_zero]
  rw [(homotopyCofiber φ).exactAt_iff_exact_up_to_refinements 1 0 0 (by simp)
    (ChainComplex.next_nat_zero)]
  intro A x₂ _
  rw [epi_homologyMap_iff_up_to_refinements φ 1 0 0 (by simp) ChainComplex.next_nat_zero] at h
  obtain ⟨A', π, hπ, x, hx, y, hxy⟩ :=
    h (x₂ ≫ homotopyCofiber.sndX φ 0) (by simp)
  refine ⟨A', π, hπ, x ≫ homotopyCofiber.inlX φ 0 1 (down_rel_succ 0) +
    y ≫ homotopyCofiber.inrX φ 1, ?_⟩
  have e1 : homotopyCofiber.inlX φ 0 1 (down_rel_succ 0) ≫ (homotopyCofiber φ).d 1 0 =
      φ.f 0 ≫ homotopyCofiber.inrX φ 0 := homotopyCofiber.inlX_d' φ 1 0 (down_rel_succ 0) h0
  have e2 : homotopyCofiber.sndX φ 0 ≫ homotopyCofiber.inrX φ 0 = 𝟙 _ :=
    homotopyCofiber.sndX_inrX φ 0 h0
  have e3 : homotopyCofiber.inrX φ 1 ≫ (homotopyCofiber φ).d 1 0 =
      G.d 1 0 ≫ homotopyCofiber.inrX φ 0 := homotopyCofiber.inrX_d φ 1 0
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, e1, e3, ← Category.assoc,
    ← Category.assoc y, ← Preadditive.add_comp, ← hxy, Category.assoc, Category.assoc, e2]
  simp

theorem homotopyCofiber_exactAt_of_isIso_homologyMap
    (hφ : ∀ j, IsIso (homologyMap φ j)) (i : ℕ) : (homotopyCofiber φ).ExactAt i := by
  rcases i with _ | j
  · exact homotopyCofiber_exactAt_zero_of_epi φ inferInstance
  · exact homotopyCofiber_exactAt_succ φ j inferInstance inferInstance

end Submission.Obl.hs304_relative_dress_lower_e2_rows
