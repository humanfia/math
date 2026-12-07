-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.CoefficientModels
import Submission.Lib.HS304CylindricalGeometry.OrderedSplits

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace StaircaseBand

variable {n : ℕ}

/-- A staircase prism, with the upper vertex collapsed onto the lower vertex
at every inactive base label. -/
def complex (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    PreAbstractSimplicialComplex (Fin n × Bool) where
  faces := {s | s.Nonempty ∧ s.image Prod.fst ∈ K.faces ∧
    (∀ i, (i, true) ∈ s → i ∈ A) ∧
    ∀ i j, i ∈ A → (i, false) ∈ s → (j, true) ∈ s → i ≤ j}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨hs, hK, hA, hord⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    refine ⟨ht, (K.isRelLowerSet_faces hK).2 (Finset.image_subset_image hts) (ht.image _),
      fun i hi => hA i (hts hi), ?_⟩
    intro i j hi hil hju
    exact hord i j hi (hts hil) (hts hju)

/-- The ordinary coordinate projection adds the lower and upper weights. -/
theorem map_fst_weights (w : StdSimplex ℝ (Fin n × Bool)) (i : Fin n) :
    (w.map Prod.fst).weights i = w.weights (i, false) + w.weights (i, true) := by
  rw [map_weights]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.sum_add_distrib, add_comm]

theorem support_image_fst (w : StdSimplex ℝ (Fin n × Bool)) :
    w.weights.support.image Prod.fst = (w.map Prod.fst).weights.support := by
  exact (map_support Prod.fst w).symm

def base (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    C(realization (complex K A), realization K) where
  toFun w := ⟨w.val.map Prod.fst,
    map_mem_realization_any Prod.fst (complex K A) K (fun _ hs => hs.2.1) w.property⟩
  continuous_toFun :=
    ((StdSimplex.continuous_map ℝ Prod.fst).comp continuous_subtype_val).subtype_mk _

def height (A : Finset (Fin n)) (w : StdSimplex ℝ (Fin n)) : ℝ :=
  ∑ i ∈ A, w.weights i

def upper (w : StdSimplex ℝ (Fin n × Bool)) : ℝ :=
  ∑ i : Fin n, w.weights (i, true)

def capacity (A : Finset (Fin n)) (w : StdSimplex ℝ (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ A then w.weights i else 0

theorem capacity_nonneg (A : Finset (Fin n)) (w : StdSimplex ℝ (Fin n))
    (i : Fin n) : 0 ≤ capacity A w i := by
  unfold capacity
  split_ifs
  · exact w.weights_nonneg i
  · exact le_rfl

theorem capacity_le_weights (A : Finset (Fin n)) (w : StdSimplex ℝ (Fin n))
    (i : Fin n) : capacity A w i ≤ w.weights i := by
  unfold capacity
  split_ifs
  · exact le_rfl
  · exact w.weights_nonneg i

theorem sum_capacity (A : Finset (Fin n)) (w : StdSimplex ℝ (Fin n)) :
    (∑ i, capacity A w i) = height A w := by
  classical
  simp [capacity, height]

theorem continuous_height (A : Finset (Fin n)) : Continuous (height A) := by
  unfold height
  fun_prop

theorem continuous_upper : Continuous (upper (n := n)) := by
  unfold upper
  fun_prop

abbrev band (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :=
  {p : realization K × ℝ // 0 ≤ p.2 ∧ p.2 ≤ height A p.1.val}

theorem upper_inactive (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) (w : realization (complex K A))
    (i : Fin n) (hi : i ∉ A) : w.val.weights (i, true) = 0 := by
  by_contra h
  exact hi (w.property.2.2.1 i (Finsupp.mem_support_iff.mpr h))

def toBand (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    C(realization (complex K A), band K A) where
  toFun w := ⟨(base K A w, upper w.val), by
      change 0 ≤ ∑ i : Fin n, w.val.weights (i, true)
      exact Finset.sum_nonneg (fun i _ => w.val.weights_nonneg (i, true)), by
      change (∑ i : Fin n, w.val.weights (i, true)) ≤
        ∑ i ∈ A, (w.val.map Prod.fst).weights i
      have hs : (∑ i : Fin n, w.val.weights (i, true)) =
          ∑ i ∈ A, w.val.weights (i, true) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ A)
        intro i _ hi
        exact upper_inactive K A w i hi
      rw [hs]
      apply Finset.sum_le_sum
      intro i hi
      rw [map_fst_weights]
      linarith [w.val.weights_nonneg (i, false)]⟩
  continuous_toFun :=
    ((base K A).continuous.prodMk
      (continuous_upper.comp continuous_subtype_val)).subtype_mk _

theorem upper_capacity_bounds (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) (w : realization (complex K A)) (i : Fin n) :
    0 ≤ w.val.weights (i, true) ∧
      w.val.weights (i, true) ≤ capacity A (base K A w).val i := by
  classical
  refine ⟨w.val.weights_nonneg _, ?_⟩
  by_cases hi : i ∈ A
  · simp only [capacity, hi, ite_true]
    change w.val.weights (i, true) ≤ (w.val.map Prod.fst).weights i
    rw [map_fst_weights]
    linarith [w.val.weights_nonneg (i, false)]
  · simp [capacity, hi, upper_inactive K A w i hi]

theorem upper_ordered (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) (w : realization (complex K A))
    (i j : Fin n) (hij : i < j) (hi : w.val.weights (i, true) ≠ 0) :
    w.val.weights (j, true) = capacity A (base K A w).val j := by
  classical
  by_cases hj : j ∈ A
  · have hl : w.val.weights (j, false) = 0 := by
      by_contra h
      exact (not_le_of_gt hij) (w.property.2.2.2 j i hj
        (Finsupp.mem_support_iff.mpr h) (Finsupp.mem_support_iff.mpr hi))
    simp only [capacity, hj, ite_true]
    change w.val.weights (j, true) = (w.val.map Prod.fst).weights j
    rw [map_fst_weights, hl, zero_add]
  · simp [capacity, hj, upper_inactive K A w j hj]

theorem toBand_injective (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : Function.Injective (toBand K A) := by
  intro x y h
  have hbase : (x.val.map Prod.fst) = (y.val.map Prod.fst) :=
    congrArg (fun z : band K A => z.val.1.val) h
  have hsum : (∑ i : Fin n, x.val.weights (i, true)) =
      ∑ i : Fin n, y.val.weights (i, true) :=
    congrArg (fun z : band K A => z.val.2) h
  have hcap : capacity A (base K A x).val = capacity A (base K A y).val :=
    congrArg (capacity A) hbase
  have hyb := upper_capacity_bounds K A y
  have hyo := upper_ordered K A y
  rw [← hcap] at hyb hyo
  have hup := ordered_capacity_split_unique (capacity A (base K A x).val)
    (fun i => x.val.weights (i, true)) (fun i => y.val.weights (i, true))
    (upper_capacity_bounds K A x) hyb (upper_ordered K A x) hyo hsum
  apply Subtype.ext
  apply StdSimplex.ext
  ext ⟨i, b⟩
  cases b with
  | false =>
      have hi := congrArg (fun z : StdSimplex ℝ (Fin n) => z.weights i) hbase
      rw [map_fst_weights, map_fst_weights] at hi
      have hu := congrFun hup i
      linarith
  | true => exact congrFun hup i

theorem toBand_surjective (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : Function.Surjective (toBand K A) := by
  classical
  intro p
  let x : StdSimplex ℝ (Fin n) := p.val.1.val
  let t : ℝ := p.val.2
  let a : Fin n → ℝ := capacity A x
  obtain ⟨u, hu, hsum, hord⟩ := exists_ordered_capacity_split n a
    (capacity_nonneg A x) t p.property.1 (by
      rw [sum_capacity]
      exact p.property.2)
  have hu_le (i : Fin n) : u i ≤ x.weights i :=
    (hu i).2.trans (capacity_le_weights A x i)
  let w : StdSimplex ℝ (Fin n × Bool) :=
    { weights := Finsupp.equivFunOnFinite.symm
        (fun z => if z.2 then u z.1 else x.weights z.1 - u z.1)
      nonneg z := by
        rcases z with ⟨i, b⟩
        cases b with
        | false => exact sub_nonneg.mpr (hu_le i)
        | true => exact (hu i).1
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_prod_type,
          Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
        convert x.total_of_fintype using 1
        apply Finset.sum_congr rfl
        intro i hi
        ring }
  have hwfalse (i : Fin n) : w.weights (i, false) = x.weights i - u i := rfl
  have hwtrue (i : Fin n) : w.weights (i, true) = u i := rfl
  have hwbase : w.map Prod.fst = x := by
    apply StdSimplex.ext
    ext i
    rw [map_fst_weights, hwfalse, hwtrue]
    ring
  have hwinactive (i : Fin n) (hi : i ∉ A) : u i = 0 := by
    have hh := (hu i).2
    simp only [a, capacity, hi, ite_false] at hh
    exact le_antisymm hh (hu i).1
  have hwface : w ∈ realization (complex K A) := by
    refine ⟨w.support_weights_nonempty, ?_, ?_, ?_⟩
    · rw [support_image_fst, hwbase]
      exact p.val.1.property
    · intro i hi
      by_contra hiA
      have hh := Finsupp.mem_support_iff.mp hi
      exact hh ((hwtrue i).trans (hwinactive i hiA))
    · intro i j hiA hil hju
      by_contra hij
      have hji : j < i := lt_of_not_ge hij
      have huj : u j ≠ 0 := by
        simpa only [hwtrue] using Finsupp.mem_support_iff.mp hju
      have hui : u i = x.weights i := by
        simpa only [a, capacity, hiA, ite_true] using hord j i hji huj
      have hlow := Finsupp.mem_support_iff.mp hil
      exact hlow (by rw [hwfalse, hui, sub_self])
  refine ⟨⟨w, hwface⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact hwbase
  · change (∑ i : Fin n, w.weights (i, true)) = t
    simpa only [hwtrue] using hsum

/-- The finite staircase complex realizes the entire closed band, including
all zero-height fibres. Its first coordinate is the original base point. -/
def homeomorph (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) :
    realization (complex K A) ≃ₜ band K A := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  have : CompactSpace (realization (complex K A)) :=
    compactSpace_coefficient_realization _ (Set.toFinite _)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (toBand K A)
      ⟨toBand_injective K A, toBand_surjective K A⟩) (toBand K A).continuous

theorem homeomorph_base (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) (w : realization (complex K A)) :
    (homeomorph K A w).val.1 = base K A w := rfl

theorem exists_band_coefficient_model (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (band K A ≃ₜ realization L) := by
  obtain ⟨m, L, ⟨e⟩⟩ := exists_finite_coefficient_model (complex K A) (Set.toFinite _)
  exact ⟨m, L, ⟨(homeomorph K A).symm.trans e⟩⟩

end StaircaseBand

end

end Submission.Lib.HS304CylindricalGeometry
