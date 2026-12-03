-- Adapted from this LOT tree, o173, session x0598, commit 73bbfb73,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/GroupedLists.lean (namespace renamed).

import Submission.Lib.K4OriginalLists

namespace Submission.Obl.k4_clean_cover_graph_atlas

open MeasureTheory Set Finset
open Submission.Lib.K4OriginalLists

variable {G X : Type*} [Fintype G] [MeasurableSpace X]
  {β : G → Type*} [∀ g, Fintype (β g)]

noncomputable def compatibleGroups (S : G → Set X) (x : X) : Finset G := by
  classical
  exact univ.filter fun g => x ∈ S g

/-- Local lists are combined only for groups compatible with the original observation. -/
noncomputable def groupedLists (S : G → Set X) (L : (g : G) → X → Finset (β g))
    (x : X) : Finset (Σ g, β g) := by
  classical
  exact (compatibleGroups S x).sigma (fun g => L g x)

theorem mem_groupedLists (S : G → Set X) (L : (g : G) → X → Finset (β g))
    (x : X) (g : G) (b : β g) :
    Sigma.mk g b ∈ groupedLists S L x ↔ x ∈ S g ∧ b ∈ L g x := by
  classical
  simp [groupedLists, compatibleGroups]

/-- Global lists remain measurable even when many chart groups share an observation. -/
theorem measurable_groupedLists (S : G → Set X) (hS : ∀ g, MeasurableSet (S g))
    (L : (g : G) → X → Finset (β g)) (hL : ∀ g, MeasurableLists (L g)) :
    MeasurableLists (groupedLists S L) := by
  intro ⟨g, b⟩
  convert (hS g).inter (hL g b) using 1
  ext x
  exact mem_groupedLists S L x g b

/-- List cardinality depends on the number of compatible groups at the observation,
not on the total number of groups in the atlas. -/
theorem card_groupedLists (S : G → Set X) (L : (g : G) → X → Finset (β g))
    (C D : ℕ) (hC : ∀ g x, (L g x).card ≤ C)
    (hD : ∀ x, (compatibleGroups S x).card ≤ D) (x : X) :
    (groupedLists S L x).card ≤ C * D := by
  classical
  rw [groupedLists, card_sigma]
  calc
    _ ≤ ∑ _g ∈ compatibleGroups S x, C := sum_le_sum fun g _ => hC g x
    _ = C * (compatibleGroups S x).card := by simp [Nat.mul_comm]
    _ ≤ C * D := Nat.mul_le_mul_left C (hD x)

/-- A component supported on its compatible observation group keeps all local
list success when those local lists are combined. -/
theorem groupedLists_success_mass {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (O : Z → X) (S : G → Set X)
    (L : (g : G) → X → Finset (β g))
    (g : G) (b : β g) (hsupport : μ (O ⁻¹' S g)ᶜ = 0) :
    μ {z | Sigma.mk g b ∈ groupedLists S L (O z)} = μ {z | b ∈ L g (O z)} := by
  have hae : ∀ᵐ z ∂μ, O z ∈ S g := by
    rw [ae_iff]
    exact hsupport
  apply measure_congr
  filter_upwards [hae] with z hz
  simp only [mem_setOf_eq, mem_groupedLists, hz, true_and]

end Submission.Obl.k4_clean_cover_graph_atlas
