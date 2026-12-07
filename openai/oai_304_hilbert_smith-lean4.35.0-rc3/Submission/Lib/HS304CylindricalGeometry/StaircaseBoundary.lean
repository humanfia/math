-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.StaircaseBand

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace StaircaseBand

variable {n : ℕ}

theorem complex_mono {K L : PreAbstractSimplicialComplex (Fin n)} (hKL : K ≤ L)
    (A : Finset (Fin n)) : complex K A ≤ complex L A := by
  intro s hs
  exact ⟨hs.1, hKL hs.2.1, hs.2.2⟩

/-- Restricting the base complex restricts the entire staircase model, so a
single model is compatible with every base subcomplex at once. -/
theorem mem_restricted_complex (K L : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) (w : realization (complex L A)) :
    (base L A w).val ∈ realization K ↔ w.val ∈ realization (complex K A) := by
  change (w.val.map Prod.fst).weights.support ∈ K.faces ↔ _
  rw [← support_image_fst]
  exact ⟨fun h => ⟨w.property.1, h, w.property.2.2⟩, fun h => h.2.1⟩

/-- The full subcomplex on inactive labels is precisely the collapse locus. -/
def zeroHeightComplex (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : PreAbstractSimplicialComplex (Fin n) where
  faces := {s | s ∈ K.faces ∧ Disjoint s A}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1, ?_⟩
    intro t hts ht
    exact ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, hs.2.mono_left hts⟩

theorem zero_height_realization (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) :
    {w : StdSimplex ℝ (Fin n) | w ∈ realization K ∧ height A w = 0} =
      realization (zeroHeightComplex K A) := by
  ext w
  change (w ∈ realization K ∧ (∑ i ∈ A, w.weights i) = 0) ↔
    w ∈ realization K ∧ Disjoint w.weights.support A
  refine and_congr_right fun _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.weights_nonneg i),
    Finset.disjoint_left]
  constructor
  · intro h i hi hiA
    exact (Finsupp.mem_support_iff.mp hi) (h i hiA)
  · intro h i hiA
    by_contra hi
    exact h (Finsupp.mem_support_iff.mpr hi) hiA

def lowerLabel (i : Fin n) : Fin n × Bool := (i, false)

def upperLabel (A : Finset (Fin n)) (i : Fin n) : Fin n × Bool :=
  (i, decide (i ∈ A))

theorem lowerLabel_injective : Function.Injective (lowerLabel (n := n)) :=
  fun _ _ h => congrArg Prod.fst h

theorem upperLabel_injective (A : Finset (Fin n)) : Function.Injective (upperLabel A) :=
  fun _ _ h => congrArg Prod.fst h

theorem map_lower_weights_false (x : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (x.map lowerLabel).weights (i, false) = x.weights i := by
  exact Finsupp.mapDomain_apply_of_injective lowerLabel_injective x.weights i

theorem map_lower_weights_true (x : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (x.map lowerLabel).weights (i, true) = 0 := by
  rw [StdSimplex.weights_map]
  apply Finsupp.mapDomain_of_notMem_range
  simp [lowerLabel]

theorem map_upper_weights_true (A : Finset (Fin n))
    (x : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (x.map (upperLabel A)).weights (i, true) = if i ∈ A then x.weights i else 0 := by
  classical
  by_cases hi : i ∈ A
  · simp only [hi, ite_true]
    have heq : (i, true) = upperLabel A i := by simp [upperLabel, hi]
    rw [heq, StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective (upperLabel_injective A) x.weights i
  · simp only [hi, ite_false, StdSimplex.weights_map]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    have hji : j = i := congrArg Prod.fst hj
    subst j
    simp [upperLabel, hi] at hj

theorem map_upper_weights_false (A : Finset (Fin n))
    (x : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (x.map (upperLabel A)).weights (i, false) = if i ∈ A then 0 else x.weights i := by
  classical
  by_cases hi : i ∈ A
  · simp only [hi, ite_true, StdSimplex.weights_map]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    have hji : j = i := congrArg Prod.fst hj
    subst j
    simp [upperLabel, hi] at hj
  · simp only [hi, ite_false]
    have heq : (i, false) = upperLabel A i := by simp [upperLabel, hi]
    rw [heq, StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective (upperLabel_injective A) x.weights i

theorem lower_faces (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    ∀ s ∈ K.faces, s.image lowerLabel ∈ (complex K A).faces := by
  classical
  intro s hs
  refine ⟨(K.isRelLowerSet_faces hs).1.image _, ?_, ?_, ?_⟩
  · simpa [Finset.image_image, lowerLabel, Function.comp_def] using hs
  · intro i hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    exact Bool.noConfusion (congrArg Prod.snd heq)
  · intro i j hi hil hju
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hju
    exact Bool.noConfusion (congrArg Prod.snd heq)

theorem upper_faces (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    ∀ s ∈ K.faces, s.image (upperLabel A) ∈ (complex K A).faces := by
  classical
  intro s hs
  refine ⟨(K.isRelLowerSet_faces hs).1.image _, ?_, ?_, ?_⟩
  · simpa [Finset.image_image, upperLabel, Function.comp_def] using hs
  · intro i hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    have hji : j = i := congrArg Prod.fst heq
    subst j
    by_contra hiA
    simp [upperLabel, hiA] at heq
  · intro i j hi hil hju
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hil
    have hki : k = i := congrArg Prod.fst heq
    subst k
    have hh : (true : Bool) = false := by simpa [upperLabel, hi] using congrArg Prod.snd heq
    exact Bool.noConfusion hh

/-- The zero-height boundary is the lower copy of the base complex. -/
theorem lower_boundary (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    {w : StdSimplex ℝ (Fin n × Bool) |
      w ∈ realization (complex K A) ∧ upper w = 0} = realization (K.map lowerLabel) := by
  classical
  ext w
  constructor
  · rintro ⟨hw, ht⟩
    have hup (i : Fin n) : w.weights (i, true) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => w.weights_nonneg (j, true))).mp ht
        i (Finset.mem_univ i)
    have heq : (w.map Prod.fst).map lowerLabel = w := by
      apply StdSimplex.ext
      ext ⟨i, b⟩
      cases b with
      | false => rw [map_lower_weights_false, map_fst_weights, hup, add_zero]
      | true => rw [map_lower_weights_true, hup]
    rw [← heq]
    apply map_mem_realization_any lowerLabel K (K.map lowerLabel)
      (fun s hs => ⟨s, hs, rfl⟩)
    exact map_mem_realization_any Prod.fst (complex K A) K (fun _ hs => hs.2.1) hw
  · intro hw
    have hc : w ∈ realization (complex K A) := by
      obtain ⟨s, hs, hsw⟩ := hw
      change w.weights.support ∈ (complex K A).faces
      rw [← hsw]
      exact lower_faces K A s hs
    refine ⟨hc, ?_⟩
    unfold upper
    apply Finset.sum_eq_zero
    intro i hi
    by_contra h
    have hh : (i, true) ∈ w.weights.support := Finsupp.mem_support_iff.mpr h
    obtain ⟨s, hs, hsw⟩ := hw
    rw [← hsw] at hh
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hh
    exact Bool.noConfusion (congrArg Prod.snd heq)

/-- The top boundary is the copy of the base which chooses the upper vertex
at active labels and the lower vertex at inactive labels. -/
theorem upper_boundary (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    {w : StdSimplex ℝ (Fin n × Bool) |
      w ∈ realization (complex K A) ∧ upper w = height A (w.map Prod.fst)} =
      realization (K.map (upperLabel A)) := by
  classical
  ext w
  constructor
  · rintro ⟨hw, ht⟩
    have hwinact (i : Fin n) (hi : i ∉ A) : w.weights (i, true) = 0 :=
      upper_inactive K A ⟨w, hw⟩ i hi
    have hsum : (∑ i : Fin n, w.weights (i, true)) =
        ∑ i ∈ A, w.weights (i, true) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => hwinact i hi)
    have hlowsum : (∑ i ∈ A, w.weights (i, false)) = 0 := by
      have hh : (∑ i ∈ A, w.weights (i, true)) =
          ∑ i ∈ A, (w.weights (i, false) + w.weights (i, true)) := by
        rw [← hsum]
        simpa only [upper, height, map_fst_weights] using ht
      rw [Finset.sum_add_distrib] at hh
      linarith
    have hlow (i : Fin n) (hi : i ∈ A) : w.weights (i, false) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => w.weights_nonneg (j, false))).mp
        hlowsum i hi
    have heq : (w.map Prod.fst).map (upperLabel A) = w := by
      apply StdSimplex.ext
      ext ⟨i, b⟩
      cases b <;> by_cases hi : i ∈ A
      · simp only [map_upper_weights_false, hi, ite_true, hlow i hi]
      · simp only [map_upper_weights_false, hi, ite_false, map_fst_weights, hwinact i hi, add_zero]
      · simp only [map_upper_weights_true, hi, ite_true, map_fst_weights, hlow i hi, zero_add]
      · simp only [map_upper_weights_true, hi, ite_false, hwinact i hi]
    rw [← heq]
    apply map_mem_realization_any (upperLabel A) K (K.map (upperLabel A))
      (fun s hs => ⟨s, hs, rfl⟩)
    exact map_mem_realization_any Prod.fst (complex K A) K (fun _ hs => hs.2.1) hw
  · intro hw
    have hc : w ∈ realization (complex K A) := by
      obtain ⟨s, hs, hsw⟩ := hw
      change w.weights.support ∈ (complex K A).faces
      rw [← hsw]
      exact upper_faces K A s hs
    refine ⟨hc, ?_⟩
    have hzero (i : Fin n) (hi : i ∈ A) : w.weights (i, false) = 0 := by
      by_contra h
      obtain ⟨s, hs, hsw⟩ := hw
      have hh : (i, false) ∈ w.weights.support := Finsupp.mem_support_iff.mpr h
      rw [← hsw] at hh
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hh
      have hji : j = i := congrArg Prod.fst heq
      subst j
      simp [upperLabel, hi] at heq
    unfold upper height
    have hsum : (∑ i : Fin n, w.weights (i, true)) =
        ∑ i ∈ A, w.weights (i, true) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ A)
        (fun i _ hi => upper_inactive K A ⟨w, hc⟩ i hi)
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_fst_weights, hzero i hi, zero_add]

end StaircaseBand

end

end Submission.Lib.HS304CylindricalGeometry
