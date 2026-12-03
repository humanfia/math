/- Adapted from: here:o267
   session x0945, FiniteInterceptFamily.lean,
   commit4d554c75, built on499d1f20 and7ad65833. -/
import Submission.Lib.K4PotentialGroupSources.OriginalInterceptGroups

namespace Submission.Lib.K4PotentialGroupSources.OriginalInterceptGroups

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- Every actual finite chart family has one finite common intercept
catalogue, with no quantitative claim about its size. -/
theorem exists_common_catalogue {α : Type*} [Fintype α]
    {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {Eworld : Fin W → Set Event}
    (p : α → Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (hp : ∀ a, (p a).Valid N M D κ depth B Eworld)
    (P : α → MvPolynomial (Fin 3) ℝ) (width : α → ℝ)
    (hwidth : ∀ a, 0 < width a) :
    ∃ G : Finset ℤ, ∀ a x, x ∈ (p a).incidences → code (p a) (P a) (width a) x ∈ G := by
  classical
  choose G hG using fun a =>
    OwnInterceptMenus.finite_group_range_of_valid (p a) (hp a) (P a) (hwidth a)
  refine ⟨Finset.univ.biUnion G, ?_⟩
  intro a x hx
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
    hG a x.1 (((hp a).2.2.2.2.2.2.2.2.2.2.1 x hx).2.1)⟩

theorem restricted_source_mass_partition {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) (U : Set Event) (hU : MeasurableSet U)
    (hp : MeasurableSet p.incidences) (G : Finset ℤ)
    (hG : ∀ x ∈ p.incidences, code p P width x ∈ G) (μ : Measure Event) :
    (∑ g ∈ G, μ (U ∩ source p P width g)) = μ (U ∩ p.incidences) := by
  let pU : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T := {p with incidences := U ∩ p.incidences}
  have hh := source_mass_partition pU P width (hU.inter hp) G
    (fun x hx => hG x hx.2) μ
  have hcode : code pU P width = code p P width := rfl
  simp only [source, hcode] at hh
  simpa only [pU, source, inter_assoc] using hh

/-- The canonical product index is injective as a parent/group key. -/
theorem canonical_key_injective {α : Type*} (G : Finset ℤ) :
    Function.Injective (fun i : α × G => (i.1, (i.2 : ℤ))) := by
  intro i j hij
  exact Prod.ext (congrArg (fun k : α × ℤ => k.1) hij)
    (Subtype.ext (congrArg (fun k : α × ℤ => k.2) hij))

/-- The canonical finite group family preserves the entire weighted
original source mass, even though the common catalogue may be very large. -/
theorem canonical_family_mass {α : Type*} [Fintype α] {W T : ℕ}
    (p : α → Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T) (P : α → MvPolynomial (Fin 3) ℝ)
    (width : α → ℝ) (U : α → Set Event) (hU : ∀ a, MeasurableSet (U a))
    (hp : ∀ a, MeasurableSet (p a).incidences) (G : Finset ℤ)
    (hG : ∀ a x, x ∈ (p a).incidences → code (p a) (P a) (width a) x ∈ G)
    (μ : Fin W → Measure Event) (weight : Fin W → ENNReal) :
    (∑ i : α × G, weight (p i.1).world * μ (p i.1).world
      (familySource p P width U Prod.fst (fun i : α × G => (i.2 : ℤ)) i)) =
    ∑ a, weight (p a).world * μ (p a).world (U a ∩ (p a).incidences) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [familySource, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort G (fun g => μ (p a).world
    (U a ∩ source (p a) (P a) (width a) g)),
    restricted_source_mass_partition (p a) (P a) (width a)
      (U a) (hU a) (hp a) G (hG a)]

end

end Submission.Lib.K4PotentialGroupSources.OriginalInterceptGroups
