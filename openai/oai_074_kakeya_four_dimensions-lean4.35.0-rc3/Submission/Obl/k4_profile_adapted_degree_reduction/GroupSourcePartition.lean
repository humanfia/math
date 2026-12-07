import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources
import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePartition

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialGroupSources

noncomputable section

/-- The original weighted group mass. -/
def AtlasData.groupMass {W C : ℕ} (d : AtlasData W C) (G : Finset ℤ)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (γ : Fin C → Fin W) (U : (Fin d.C₂ × G) → Set Ev) : ENNReal :=
  ∑ a, ENNReal.ofReal (ω (γ (d.Χ a.1))) * originalLaw ν E (γ (d.Χ a.1)) (U a)

/-- Forgetting the group label retains its actual source union. -/
def AtlasData.groupUnion {W C : ℕ} (d : AtlasData W C) (G : Finset ℤ)
    (U : (Fin d.C₂ × G) → Set Ev) (a : Fin d.C₂) : Set Ev :=
  ⋃ g : G, U (a, g)

variable {W C : ℕ} (d : AtlasData W C) (G : Finset ℤ)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (γ : Fin C → Fin W) (U : (Fin d.C₂ × G) → Set Ev)

/-- Group unions are measurable, with no measurability assumption on a
projection of a selected source onto line space. -/
theorem AtlasData.groupUnion_measurable (hU : ∀ a, MeasurableSet (U a)) (b : Fin d.C₂) :
    MeasurableSet (d.groupUnion G U b) := MeasurableSet.iUnion (fun g => hU (b, g))

/-- A measurable partition of group states preserves the full original mass. -/
theorem AtlasData.groupMass_partition (cut : (Fin d.C₂ × G) → Set Ev)
    (hcut : ∀ a, MeasurableSet (cut a)) :
    d.groupMass G ω ν E γ (fun a => U a ∩ cut a) +
      d.groupMass G ω ν E γ (fun a => U a \ cut a) = d.groupMass G ω ν E γ U := by
  unfold AtlasData.groupMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_add, measure_inter_add_sdiff _ (hcut a)]

/-- One side of the group-state partition carries at least half the original
retained mass. -/
theorem AtlasData.groupMass_half (cut : (Fin d.C₂ × G) → Set Ev)
    (hcut : ∀ a, MeasurableSet (cut a)) {density : ℝ} (hδ : 0 ≤ density)
    (hfloor : ENNReal.ofReal density ≤ d.groupMass G ω ν E γ U) :
    ENNReal.ofReal (density/2) ≤ d.groupMass G ω ν E γ (fun a => U a ∩ cut a) ∨
    ENNReal.ofReal (density/2) ≤ d.groupMass G ω ν E γ (fun a => U a \ cut a) := by
  have he := d.groupMass_partition G ω ν E γ U cut hcut
  by_cases hn : ENNReal.ofReal (density/2) ≤ d.groupMass G ω ν E γ (fun a => U a ∩ cut a)
  · exact Or.inl hn
  · right
    by_contra hb
    have hlt := ENNReal.add_lt_add (lt_of_not_ge hn) (lt_of_not_ge hb)
    have hhalf : ENNReal.ofReal (density/2) + ENNReal.ofReal (density/2) = ENNReal.ofReal density := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [he, hhalf] at hlt
    exact (not_lt_of_ge hfloor) hlt

/-- A per-group retained fraction is paid only once in the weighted family. -/
theorem AtlasData.groupMass_retained_fraction (V : (Fin d.C₂ × G) → Set Ev) (share : ENNReal)
    (hmass : ∀ a, share * originalLaw ν E (γ (d.Χ a.1)) (U a) ≤
      originalLaw ν E (γ (d.Χ a.1)) (V a)) :
    share * d.groupMass G ω ν E γ U ≤ d.groupMass G ω ν E γ V := by
  unfold AtlasData.groupMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simpa only [mul_left_comm share] using mul_le_mul' (le_refl (ENNReal.ofReal (ω (γ (d.Χ a.1))))) (hmass a)

variable {Nk L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Different genuine intercept groups of one original atlas label are
literally disjoint. Forgetting their labels therefore loses no original mass. -/
theorem AtlasData.groupUnion_mass
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (keep : Fin d.C₂ → Prop)
    (width : ℝ) (G : Finset ℤ) (U : (Fin d.C₂ × G) → Set Ev)
    (hUm : ∀ a, MeasurableSet (U a))
    (hUS : ∀ a, U a ⊆ d.groupSource T j R γ hj keep H width G a) :
    d.sourceMass ω ν E γ (d.groupUnion G U) = d.groupMass G ω ν E γ U := by
  classical
  unfold AtlasData.sourceMass AtlasData.groupMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Prod.fst]
  rw [← Finset.mul_sum]
  congr 1
  rw [AtlasData.groupUnion, measure_iUnion, tsum_fintype]
  · intro g g' hne
    apply Set.disjoint_left.mpr
    intro p hp hp'
    have hg := (hUS (a, g) hp).2.2
    have hg' := (hUS (a, g') hp').2.2
    exact hne (Subtype.ext (hg.symm.trans hg'))
  · intro g
    exact hUm (a, g)

/-- Every union point retains its actual original selected atlas source. -/
theorem AtlasData.groupUnion_subset_selected
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (keep : Fin d.C₂ → Prop)
    (width : ℝ) (G : Finset ℤ) (U : (Fin d.C₂ × G) → Set Ev)
    (hUS : ∀ a, U a ⊆ d.groupSource T j R γ hj keep H width G a) (a : Fin d.C₂) :
    d.groupUnion G U a ⊆ d.selectedEvents keep γ H a := by
  intro p hp
  obtain ⟨g, hg⟩ := mem_iUnion.mp hp
  exact (hUS (a, g) hg).1

end
end Submission.Obl.k4_profile_adapted_degree_reduction
