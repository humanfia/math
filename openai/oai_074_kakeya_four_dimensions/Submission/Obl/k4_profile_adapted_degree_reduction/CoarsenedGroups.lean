import Submission.Obl.k4_profile_adapted_degree_reduction.JointInterceptLists
import Submission.Obl.k4_finite_positive_mixed_cover_realization.CodedFamilies

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoarsenedGroups

open Set MeasureTheory
open Submission.Obl.k4_finite_positive_mixed_cover_realization

noncomputable section

open Classical in
def catalogue (G : Finset ℤ) (n : ℕ) : Finset ℤ := G.image (fun g => g/(n : ℤ))

def key (G : Finset ℤ) (n : ℕ) (g : G) : catalogue G n :=
  ⟨g.val/(n : ℤ),Finset.mem_image_of_mem _ g.property⟩

def source {Ω : Type*} (G : Finset ℤ) (n : ℕ) (V : G → Set Ω) (c : catalogue G n) : Set Ω :=
  codedUnion (key G n) V c

theorem measurable_source {Ω : Type*} [MeasurableSpace Ω]
    (G : Finset ℤ) (n : ℕ) (V : G → Set Ω) (hV : ∀ g, MeasurableSet (V g)) (c : catalogue G n) :
    MeasurableSet (source G n V c) := codedUnion_measurable _ _ hV c

theorem mass_partition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Finset ℤ) (n : ℕ) (V : G → Set Ω)
    (hV : ∀ g, MeasurableSet (V g)) (hdisjoint : Pairwise (fun g g' => Disjoint (V g) (V g'))) :
    (∑ c : catalogue G n, μ (source G n V c)) = ∑ g : G, μ (V g) := by
  simpa only [source,one_mul] using codedUnion_weighted_mass (fun _ => μ) (fun _ => 1) (key G n) V hV
    (fun g g' hne _ => hdisjoint hne)

/-- The same original law gives the exact mass of each whole coarse
union, with no normalization by a surviving-group probability. -/
theorem source_mass_formula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Finset ℤ) (n : ℕ) (V : G → Set Ω)
    (hV : ∀ g, MeasurableSet (V g)) (hdisjoint : Pairwise (fun g g' => Disjoint (V g) (V g')))
    (c : catalogue G n) :
    μ (source G n V c) = ∑ g : G, if key G n g = c then μ (V g) else 0 := by
  classical
  have hh := codedUnion_weighted_mass (fun _ => μ) (fun b => if b = c then 1 else 0)
    (key G n) V hV (fun g g' hne _ => hdisjoint hne)
  simpa only [source,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh

theorem source_inter {Ω : Type*} (G : Finset ℤ) (n : ℕ) (V : G → Set Ω)
    (c : catalogue G n) (P : Set Ω) :
    source G n V c ∩ P = source G n (fun g => V g ∩ P) c := by
  ext p
  constructor
  · rintro ⟨⟨g,hg,hp⟩,hP⟩
    exact ⟨g,hg,hp,hP⟩
  · rintro ⟨g,hg,hp,hP⟩
    exact ⟨⟨g,hg,hp⟩,hP⟩

/-- Cell strip caps survive merging WHOLE original fine groups. This is
an exact union of disjoint original restrictions, with no new deletion. -/
theorem cap_under_coarsening {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Finset ℤ) (n : ℕ) (V : G → Set Ω)
    (hV : ∀ g, MeasurableSet (V g)) (hdisjoint : Pairwise (fun g g' => Disjoint (V g) (V g')))
    (P Q : Set Ω) (hP : MeasurableSet P) (hQ : MeasurableSet Q) (θ : ENNReal)
    (hcap : ∀ g, μ (V g ∩ Q) ≤ θ*μ (V g ∩ P)) (c : catalogue G n) :
    μ (source G n V c ∩ Q) ≤ θ*μ (source G n V c ∩ P) := by
  classical
  rw [source_inter,source_inter,
    source_mass_formula μ G n _ (fun g => (hV g).inter hQ)
      (fun g g' hne => (hdisjoint hne).mono inter_subset_left inter_subset_left),
    source_mass_formula μ G n _ (fun g => (hV g).inter hP)
      (fun g g' hne => (hdisjoint hne).mono inter_subset_left inter_subset_left),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  split_ifs
  · exact hcap g
  · simp

/-- The union keeps its ORIGINAL line prior and the same duration
floor. Neither the fine-group count nor its mass enters the constant. -/
theorem prior_efficiency {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (ν : Measure Λ) (G : Finset ℤ) (n : ℕ)
    (V : G → Set Ω) (A : G → Set Λ)
    (hV : ∀ g, MeasurableSet (V g)) (hA : ∀ g, MeasurableSet (A g))
    (hVdis : Pairwise (fun g g' => Disjoint (V g) (V g')))
    (hAdis : Pairwise (fun g g' => Disjoint (A g) (A g')))
    (eff C : ENNReal) (hfloor : ∀ g, eff*ν (A g) ≤ C*μ (V g)) (c : catalogue G n) :
    eff*ν (source G n A c) ≤ C*μ (source G n V c) := by
  classical
  rw [source_mass_formula ν G n A hA hAdis,source_mass_formula μ G n V hV hVdis,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  split_ifs
  · exact hfloor g
  · simp

/-- A positive coarse source contains one positive WHOLE efficient fine
source. Its mass-free MK cell floor is therefore still available. -/
theorem positive_fine_member {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Finset ℤ) (n : ℕ) (V : G → Set Ω) (c : catalogue G n)
    (hpos : μ (source G n V c) ≠ 0) :
    ∃ g : G, key G n g = c ∧ μ (V g) ≠ 0 := by
  classical
  by_contra! hn
  have hnull (g : G) : μ (if key G n g = c then V g else ∅) = 0 := by
    split_ifs with h
    · exact hn g h
    · exact measure_empty
  have hsub : source G n V c ⊆ ⋃ g : G, if key G n g = c then V g else ∅ := by
    rintro p ⟨g,hg,hp⟩
    exact mem_iUnion.mpr ⟨g,by simpa only [ite_eq_left hg] using hp⟩
  exact hpos (measure_mono_null hsub (measure_iUnion_null hnull))

/-- Coarsening is an exact whole-group assignment, so no source or
velocity breadth is lost at a coarse boundary. -/
theorem original_intercept_code {Ω : Type*} (G : Finset ℤ) (n : ℕ)
    (V : G → Set Ω) (intercept : Ω → ℝ) (fineWidth : ℝ)
    (hcode : ∀ g p, p ∈ V g → (⌊intercept p/fineWidth⌋ : ℤ) = g.val)
    (c : catalogue G n) (p : Ω) (hp : p ∈ source G n V c) :
    (⌊intercept p/(fineWidth*(n : ℝ))⌋ : ℤ) = c.val := by
  obtain ⟨g,hgc,hp⟩ := hp
  rw [original_group_coarsening,hcode g p hp]
  exact congrArg Subtype.val hgc

end
end Submission.Obl.k4_profile_adapted_degree_reduction.CoarsenedGroups
