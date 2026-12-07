import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Shortlex
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NoncommRing
import Submission.AssociativeDerivation

namespace Submission.UniversalEnvelopingPBW

universe u


variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev U (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

/-- Weakly increasing words indexing the ordered monomials in a PBW basis. -/
def OrderedWord (ι : Type*) [LinearOrder ι] :=
  { word : List ι // word.Pairwise (· ≤ ·) }

private def singletonOrderedWord {ι : Type*} [LinearOrder ι] (i : ι) : OrderedWord ι :=
  ⟨[i], by simp⟩

/-- The enveloping-algebra monomial associated to a word in a basis of the Lie algebra. -/
noncomputable def pbwMonomial {ι : Type*} (b : Module.Basis ι K L)
    (word : List ι) : U K L :=
  (word.map fun i ↦ UniversalEnvelopingAlgebra.ι K (b i)).prod

/-- The data supplied by the ordered-monomial form of the PBW theorem. -/
structure OrderedPBWBasis (ι : Type*) [LinearOrder ι] (b : Module.Basis ι K L) where
  basis : Module.Basis (OrderedWord ι) K (U K L)
  basis_apply (word : OrderedWord ι) : basis word = pbwMonomial b word.1

/-- The span of the weakly increasing PBW monomials. -/
noncomputable def orderedPBWMonomialSpan {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K L) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : OrderedWord ι ↦ pbwMonomial b word.1)

/-- Package ordered PBW monomials as a basis once independence and spanning are established. -/
noncomputable def orderedPBWBasisOfLinearIndependentOfSpan {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K L)
    (hli : LinearIndependent K (fun word : OrderedWord ι ↦ pbwMonomial b word.1))
    (hspan : Submodule.span K
      (Set.range fun word : OrderedWord ι ↦ pbwMonomial b word.1) = ⊤) :
    OrderedPBWBasis ι b where
  basis := Module.Basis.mk hli hspan.ge
  basis_apply word := by
    exact congrFun (Module.Basis.coe_mk hli hspan.ge) word

private noncomputable def degreeOneCoeff {ι : Type*} [LinearOrder ι]
    {b : Module.Basis ι K L}
    (pbw : OrderedPBWBasis ι b) (i : ι) : U K L →ₗ[K] K :=
  (Finsupp.lapply (singletonOrderedWord i) :
    (OrderedWord ι →₀ K) →ₗ[K] K).comp pbw.basis.repr.toLinearMap

private theorem degreeOneCoeff_ι {ι : Type*} [LinearOrder ι] {b : Module.Basis ι K L}
    (pbw : OrderedPBWBasis ι b) (i : ι) (x : L) :
    degreeOneCoeff pbw i (UniversalEnvelopingAlgebra.ι K x) = b.repr x i := by
  let lhs : L →ₗ[K] K :=
    (degreeOneCoeff pbw i).comp (UniversalEnvelopingAlgebra.ι K).toLinearMap
  let rhs : L →ₗ[K] K :=
    (Finsupp.lapply i : (ι →₀ K) →ₗ[K] K).comp b.repr.toLinearMap
  have h : lhs = rhs := by
    apply b.ext
    intro j
    change degreeOneCoeff pbw i (UniversalEnvelopingAlgebra.ι K (b j)) = b.repr (b j) i
    rw [show UniversalEnvelopingAlgebra.ι K (b j) =
        pbw.basis (singletonOrderedWord j) by
      rw [pbw.basis_apply]
      simp [pbwMonomial, singletonOrderedWord]]
    by_cases hji : j = i
    · subst j
      change
        (pbw.basis.repr (pbw.basis (singletonOrderedWord i))) (singletonOrderedWord i) =
          (b.repr (b i)) i
      simp only [Module.Basis.repr_self, Finsupp.single_eq_same]
    · have hword : singletonOrderedWord j ≠ singletonOrderedWord i := by
        intro h
        apply hji
        simpa [singletonOrderedWord] using congrArg Subtype.val h
      simp only [degreeOneCoeff, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, Finsupp.lapply_apply, Module.Basis.repr_self]
      rw [Finsupp.single_eq_of_ne' hword, Finsupp.single_eq_of_ne' hji]
  exact LinearMap.congr_fun h x

/-- An ordered PBW basis implies injectivity of the canonical map into the enveloping algebra. -/
theorem canonicalMap_injective_of_orderedPBWBasis {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K L) (pbw : OrderedPBWBasis ι b) :
    Function.Injective (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ U K L) := by
  intro x y hxy
  apply b.repr.injective
  ext i
  have h := congrArg (degreeOneCoeff pbw i) hxy
  simpa only [degreeOneCoeff_ι] using h

/-- Words of length at most `bound`, represented with their length in the type. -/
def BoundedWord (ι : Type*) (bound : ℕ) :=
  Σ length : Fin (bound + 1), Fin length.1 → ι

noncomputable instance {ι : Type*} [Fintype ι] (bound : ℕ) :
    Fintype (BoundedWord ι bound) :=
  by
    unfold BoundedWord
    exact Fintype.ofFinite _

/-- The list represented by a bounded word. -/
def BoundedWord.toList {ι : Type*} {bound : ℕ} (word : BoundedWord ι bound) : List ι :=
  List.ofFn word.2

@[simp]
theorem BoundedWord.length_toList {ι : Type*} {bound : ℕ} (word : BoundedWord ι bound) :
    word.toList.length = word.1.1 := by
  simp [BoundedWord.toList]

/-- Weight of a word relative to weights on basis indices. -/
def wordWeight {ι : Type*} (weight : ι → ℕ) (word : List ι) : ℕ :=
  (word.map weight).sum

/-- Weight of an ordered PBW word. -/
def pbwWeight {ι : Type*} [LinearOrder ι] (weight : ι → ℕ) (word : OrderedWord ι) : ℕ :=
  wordWeight weight word.1

/-- Bounded ordered words satisfying a flag-weight bound. -/
def BoundedWeightedOrderedWord (ι : Type*) [LinearOrder ι]
    (weight : ι → ℕ) (bound : ℕ) :=
  { word : BoundedWord ι bound //
    wordWeight weight word.toList ≤ bound ∧ word.toList.Pairwise (· ≤ ·) }

noncomputable instance {ι : Type*} [Fintype ι] [LinearOrder ι]
    (weight : ι → ℕ) (bound : ℕ) :
    Fintype (BoundedWeightedOrderedWord ι weight bound) :=
  by
    unfold BoundedWeightedOrderedWord
    exact Fintype.ofFinite _

/-- Forget the bounds on a bounded weighted ordered word. -/
def BoundedWeightedOrderedWord.toOrderedWord {ι : Type*} [LinearOrder ι]
    {weight : ι → ℕ} {bound : ℕ} (word : BoundedWeightedOrderedWord ι weight bound) :
    OrderedWord ι :=
  ⟨word.1.toList, word.2.2⟩

/-- The finite-dimensional span of bounded weighted ordered PBW monomials. -/
noncomputable def boundedWeightedPBWSpan {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : BoundedWeightedOrderedWord ι weight bound ↦
    pbwMonomial b word.toOrderedWord.1)

instance {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) :
    FiniteDimensional K (boundedWeightedPBWSpan b weight bound) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- The span of ordered PBW monomials whose flag weight lies above a bound. -/
noncomputable def weightedPBWTail {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : { word : OrderedWord ι // bound < pbwWeight weight word } ↦
    pbwMonomial b word.1.1)

/-- Brackets do not lower the additive flag weight of basis monomials. -/
def BracketWeightCompatible {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) : Prop :=
  ∀ i j k, b.repr ⁅b i, b j⁆ k ≠ 0 → weight i + weight j ≤ weight k

/-- The span of all basis words, without imposing an ordering condition. -/
noncomputable def allPBWMonomialSpan {ι : Type*} (b : Module.Basis ι K L) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : List ι ↦ pbwMonomial b word)

private theorem enveloping_induction {C : U K L → Prop}
    (halgebraMap : ∀ c, C (algebraMap K (U K L) c))
    (hiota : ∀ x, C (UniversalEnvelopingAlgebra.ι K x))
    (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b))
    (a : U K L) : C a := by
  have hsurjective : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K L) := by
    exact RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K L)
  rcases hsurjective a with ⟨t, rfl⟩
  induction t using TensorAlgebra.induction with
  | algebraMap c => simpa using halgebraMap c
  | ι x =>
      change C (UniversalEnvelopingAlgebra.ι K x)
      exact hiota x
  | mul a b ha hb => simpa using hmul _ _ ha hb
  | add a b ha hb => simpa using hadd _ _ ha hb

@[simp]
theorem pbwMonomial_append {ι : Type*} (b : Module.Basis ι K L)
    (left right : List ι) :
    pbwMonomial b (left ++ right) = pbwMonomial b left * pbwMonomial b right := by
  simp [pbwMonomial]

private theorem allPBWMonomialSpan_mul_mem {ι : Type*} (b : Module.Basis ι K L)
    {a c : U K L} (ha : a ∈ allPBWMonomialSpan b) (hc : c ∈ allPBWMonomialSpan b) :
    a * c ∈ allPBWMonomialSpan b := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨left, rfl⟩
      induction hc using Submodule.span_induction with
      | mem c hc =>
          rcases hc with ⟨right, rfl⟩
          rw [← pbwMonomial_append]
          exact Submodule.subset_span (Set.mem_range_self _)
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using (allPBWMonomialSpan b).add_mem hx hy
      | smul r x _ hx =>
          simpa [mul_smul_comm] using (allPBWMonomialSpan b).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using (allPBWMonomialSpan b).add_mem hx hy
  | smul r x _ hx =>
      simpa [smul_mul_assoc] using (allPBWMonomialSpan b).smul_mem r hx

/-- Arbitrary basis words span the universal enveloping algebra. -/
theorem allPBWMonomialSpan_eq_top {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) : allPBWMonomialSpan b = ⊤ := by
  apply top_unique
  intro a _
  apply enveloping_induction
  · intro c
    rw [← mul_one (algebraMap K (U K L) c), ← Algebra.smul_def]
    simpa [pbwMonomial] using (allPBWMonomialSpan b).smul_mem c
      (Submodule.subset_span (show (1 : U K L) ∈ Set.range fun word : List ι ↦
        pbwMonomial b word from ⟨[], by simp [pbwMonomial]⟩))
  · intro x
    rw [← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact (allPBWMonomialSpan b).smul_mem _
      (Submodule.subset_span ⟨[i], by simp [pbwMonomial]⟩)
  · intro x y hx hy
    exact allPBWMonomialSpan_mul_mem b hx hy
  · intro x y hx hy
    exact (allPBWMonomialSpan b).add_mem hx hy

private theorem exists_adjacent_inversion_of_not_pairwise {ι : Type*} [LinearOrder ι]
    {word : List ι} (hword : ¬ word.Pairwise (· ≤ ·)) :
    ∃ (pre : List ι) (i j : ι) (suffix : List ι),
      word = pre ++ i :: j :: suffix ∧ j < i := by
  induction word with
  | nil => simp at hword
  | cons i word ih =>
      cases word with
      | nil => simp at hword
      | cons j suffix =>
          by_cases hij : i ≤ j
          · have htail : ¬ (j :: suffix).Pairwise (· ≤ ·) := by
              intro h
              apply hword
              exact List.pairwise_cons_cons_iff_of_trans.mpr ⟨hij, h⟩
            obtain ⟨pre, x, y, rest, heq, hyx⟩ := ih htail
            exact ⟨i :: pre, x, y, rest, by simp [heq], hyx⟩
          · exact ⟨[], i, j, suffix, rfl, lt_of_not_ge hij⟩

private theorem pbwMonomial_inversion_eq {ι : Type*} (b : Module.Basis ι K L)
    (pre suffix : List ι) (i j : ι) :
    pbwMonomial b (pre ++ i :: j :: suffix) =
      pbwMonomial b (pre ++ j :: i :: suffix) +
        pbwMonomial b pre * UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ *
          pbwMonomial b suffix := by
  have hcomm :
      UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) =
        UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) +
          UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ := by
    have h := LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) (b i) (b j)
    change UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ =
      UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
        UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) at h
    noncomm_ring [h]
  simp only [pbwMonomial, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc (UniversalEnvelopingAlgebra.ι K (b i))
    (UniversalEnvelopingAlgebra.ι K (b j))]
  rw [hcomm]
  noncomm_ring

/-- Weakly increasing PBW monomials span the enveloping algebra. -/
theorem orderedPBWMonomialSpan_eq_top {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) : orderedPBWMonomialSpan b = ⊤ := by
  have hmonomial : ∀ word : List ι, pbwMonomial b word ∈ orderedPBWMonomialSpan b := by
    intro word
    induction word using
        (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop))).induction with
    | h word ih =>
        by_cases hordered : word.Pairwise (· ≤ ·)
        · exact Submodule.subset_span ⟨⟨word, hordered⟩, rfl⟩
        · obtain ⟨pre, i, j, suffix, rfl, hji⟩ :=
            exists_adjacent_inversion_of_not_pairwise hordered
          rw [pbwMonomial_inversion_eq]
          apply (orderedPBWMonomialSpan b).add_mem
          · apply ih
            apply List.Shortlex.of_lex
            · simp
            · exact List.Lex.append_left (· < ·) (List.Lex.rel hji) pre
          · rw [← b.sum_repr ⁅b i, b j⁆, map_sum]
            simp only [map_smul]
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Submodule.sum_mem
            intro k _
            have hk : pbwMonomial b (pre ++ k :: suffix) ∈ orderedPBWMonomialSpan b := by
              apply ih
              apply List.Shortlex.of_length_lt
              simp
            simpa [pbwMonomial, List.map_append, mul_assoc] using
              (orderedPBWMonomialSpan b).smul_mem (b.repr ⁅b i, b j⁆ k) hk
  apply top_unique
  rw [← allPBWMonomialSpan_eq_top b]
  apply Submodule.span_le.mpr
  rintro _ ⟨word, rfl⟩
  exact hmonomial word

private abbrev OrderedPolynomial (K ι : Type*) [Field K] [LinearOrder ι] :=
  OrderedWord ι →₀ K

private def insertOrderedWord {ι : Type*} [LinearOrder ι] (i : ι)
    (word : OrderedWord ι) : OrderedWord ι :=
  ⟨word.1.orderedInsert (· ≤ ·) i, word.2.orderedInsert i word.1⟩

private theorem orderedInsert_eq_cons_of_forall_le {ι : Type*} [LinearOrder ι]
    (i : ι) (word : List ι) (hfront : ∀ j ∈ word, i ≤ j) :
    word.orderedInsert (· ≤ ·) i = i :: word := by
  cases word with
  | nil => simp
  | cons j rest =>
      exact List.orderedInsert_cons_of_le (· ≤ ·) rest (hfront j (by simp))

private def tailOrderedWord {ι : Type*} [LinearOrder ι] (word : OrderedWord ι) :
    OrderedWord ι :=
  ⟨word.1.tail, word.2.tail⟩

private noncomputable def orderedPolynomialMap {ι : Type*} [LinearOrder ι]
    (f : OrderedWord ι → OrderedPolynomial K ι) :
    OrderedPolynomial K ι →ₗ[K] OrderedPolynomial K ι :=
  Finsupp.linearCombination K f

private noncomputable def pbwActionFuel {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) : ℕ → ι → OrderedWord ι → OrderedPolynomial K ι
  | 0, i, word =>
      if word.1 = [] then Finsupp.single (insertOrderedWord i word) 1 else 0
  | n + 1, i, word =>
      match _hword : word.1 with
      | [] => Finsupp.single (insertOrderedWord i word) 1
      | j :: _ =>
          if _hij : i ≤ j then
            Finsupp.single (insertOrderedWord i word) 1
          else
            let rest := tailOrderedWord word
            let actionRest := pbwActionFuel b n i rest
            let leadingRest := Finsupp.single (insertOrderedWord i rest) 1
            Finsupp.single (insertOrderedWord i word) 1 +
              orderedPolynomialMap (pbwActionFuel b n j) (actionRest - leadingRest) +
              ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k rest

private theorem pbwActionFuel_zero_nil {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (i : ι) (hordered : ([] : List ι).Pairwise (· ≤ ·)) :
    pbwActionFuel b 0 i ⟨[], hordered⟩ =
      Finsupp.single (insertOrderedWord i ⟨[], hordered⟩) 1 := by
  simp [pbwActionFuel]

private theorem pbwActionFuel_succ_nil {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (n : ℕ) (i : ι)
    (hordered : ([] : List ι).Pairwise (· ≤ ·)) :
    pbwActionFuel b (n + 1) i ⟨[], hordered⟩ =
      Finsupp.single (insertOrderedWord i ⟨[], hordered⟩) 1 := by
  simp [pbwActionFuel]

private theorem pbwActionFuel_succ_cons_of_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (n : ℕ) (i j : ι) (rest : List ι)
    (hordered : (j :: rest).Pairwise (· ≤ ·)) (hij : i ≤ j) :
    pbwActionFuel b (n + 1) i ⟨j :: rest, hordered⟩ =
      Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 := by
  simp [pbwActionFuel, hij]

private theorem pbwActionFuel_succ_cons_of_not_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (n : ℕ) (i j : ι) (rest : List ι)
    (hordered : (j :: rest).Pairwise (· ≤ ·)) (hij : ¬i ≤ j) :
    pbwActionFuel b (n + 1) i ⟨j :: rest, hordered⟩ =
      Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 +
        orderedPolynomialMap (pbwActionFuel b n j)
          (pbwActionFuel b n i ⟨rest, hordered.tail⟩ -
            Finsupp.single (insertOrderedWord i ⟨rest, hordered.tail⟩) 1) +
        ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k ⟨rest, hordered.tail⟩ := by
  simp [pbwActionFuel, hij, tailOrderedWord]

private noncomputable def pbwActionMonomial {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (i : ι) (word : OrderedWord ι) : OrderedPolynomial K ι :=
  pbwActionFuel b word.1.length i word

private noncomputable def pbwGeneratorAction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (i : ι) :
    Module.End K (OrderedPolynomial K ι) :=
  orderedPolynomialMap (pbwActionMonomial b i)

private noncomputable def orderedPolynomialDegreeLE {ι : Type*} [LinearOrder ι] (n : ℕ) :
    Submodule K (OrderedPolynomial K ι) :=
  Submodule.span K (Set.range fun word : {word : OrderedWord ι // word.1.length ≤ n} ↦
    Finsupp.single word.1 1)

private theorem orderedPolynomial_single_mem_degreeLE {ι : Type*} [LinearOrder ι]
    (n : ℕ) (word : OrderedWord ι) (hword : word.1.length ≤ n) :
    Finsupp.single word 1 ∈ orderedPolynomialDegreeLE (K := K) n :=
  Submodule.subset_span ⟨⟨word, hword⟩, rfl⟩

private theorem orderedPolynomialDegreeLE_mono {ι : Type*} [LinearOrder ι]
    {m n : ℕ} (hmn : m ≤ n) :
    orderedPolynomialDegreeLE (K := K) (ι := ι) m ≤
      orderedPolynomialDegreeLE (K := K) (ι := ι) n := by
  apply Submodule.span_mono
  rintro _ ⟨⟨word, hword⟩, rfl⟩
  exact ⟨⟨word, hword.trans hmn⟩, rfl⟩

private theorem orderedPolynomialMap_mem_degreeLE {ι : Type*} [LinearOrder ι]
    (f : OrderedWord ι → OrderedPolynomial K ι) {m n : ℕ}
    (hf : ∀ word : OrderedWord ι, word.1.length ≤ m →
      f word ∈ orderedPolynomialDegreeLE (K := K) n)
    {p : OrderedPolynomial K ι} (hp : p ∈ orderedPolynomialDegreeLE (K := K) m) :
    orderedPolynomialMap f p ∈ orderedPolynomialDegreeLE (K := K) n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨⟨word, hword⟩, rfl⟩ := hp
      simpa [orderedPolynomialMap] using hf word hword
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

private theorem orderedPolynomialMap_congr_on_degreeLE {ι : Type*} [LinearOrder ι]
    (f g : OrderedWord ι → OrderedPolynomial K ι) {n : ℕ}
    (hfg : ∀ word : OrderedWord ι, word.1.length ≤ n → f word = g word)
    {p : OrderedPolynomial K ι} (hp : p ∈ orderedPolynomialDegreeLE (K := K) n) :
    orderedPolynomialMap f p = orderedPolynomialMap g p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨⟨word, hword⟩, rfl⟩ := hp
      simp [orderedPolynomialMap, hfg word hword]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem pbwActionFuel_map_mem_degreeLE {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ)
    (hleading : ∀ (i : ι) (word : OrderedWord ι), word.1.length ≤ fuel →
      pbwActionFuel b fuel i word - Finsupp.single (insertOrderedWord i word) 1 ∈
        orderedPolynomialDegreeLE (K := K) word.1.length)
    (i : ι) {m : ℕ} (hm : m ≤ fuel) {p : OrderedPolynomial K ι}
    (hp : p ∈ orderedPolynomialDegreeLE (K := K) m) :
    orderedPolynomialMap (pbwActionFuel b fuel i) p ∈
      orderedPolynomialDegreeLE (K := K) (m + 1) := by
  apply orderedPolynomialMap_mem_degreeLE (m := m)
  · intro word hword
    rw [← sub_add_cancel (pbwActionFuel b fuel i word)
      (Finsupp.single (insertOrderedWord i word) 1)]
    apply Submodule.add_mem
    · exact orderedPolynomialDegreeLE_mono
        (Nat.le_succ_of_le hword) (hleading i word (hword.trans hm))
    · apply orderedPolynomial_single_mem_degreeLE
      simpa [insertOrderedWord, List.orderedInsert_length] using Nat.succ_le_succ hword
  · exact hp

private theorem pbwActionFuel_leading_and_stable {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (n : ℕ) :
    (∀ (i : ι) (word : OrderedWord ι), word.1.length ≤ n →
      pbwActionFuel b n i word - Finsupp.single (insertOrderedWord i word) 1 ∈
        orderedPolynomialDegreeLE (K := K) word.1.length) ∧
    (∀ (i : ι) (word : OrderedWord ι), word.1.length ≤ n →
      pbwActionFuel b (n + 1) i word = pbwActionFuel b n i word) := by
  induction n with
  | zero =>
      constructor
      · rintro i ⟨word, hordered⟩ hword
        cases word with
        | nil => rw [pbwActionFuel_zero_nil]; simp
        | cons j rest => simp at hword
      · rintro i ⟨word, hordered⟩ hword
        cases word with
        | nil => rw [pbwActionFuel_succ_nil, pbwActionFuel_zero_nil]
        | cons j rest => simp at hword
  | succ n ih =>
      rcases ih with ⟨hleading, hstable⟩
      constructor
      · rintro i ⟨word, hordered⟩ hword
        cases word with
        | nil => rw [pbwActionFuel_succ_nil]; simp
        | cons j rest =>
            have hrest : rest.length ≤ n := by simpa using hword
            by_cases hij : i ≤ j
            · rw [pbwActionFuel_succ_cons_of_le b n i j rest hordered hij]
              simp
            · let restWord : OrderedWord ι := ⟨rest, hordered.tail⟩
              let error := pbwActionFuel b n i restWord -
                Finsupp.single (insertOrderedWord i restWord) 1
              have herror : error ∈ orderedPolynomialDegreeLE (K := K) rest.length := by
                exact hleading i restWord hrest
              have hmap : orderedPolynomialMap (pbwActionFuel b n j) error ∈
                  orderedPolynomialDegreeLE (K := K) (rest.length + 1) :=
                pbwActionFuel_map_mem_degreeLE b n hleading j hrest herror
              have hbracket : (∑ k, (b.repr ⁅b i, b j⁆ k) •
                    pbwActionFuel b n k restWord) ∈
                  orderedPolynomialDegreeLE (K := K) (rest.length + 1) := by
                apply Submodule.sum_mem
                intro k _
                apply Submodule.smul_mem
                have hsingle : Finsupp.single restWord 1 ∈
                    orderedPolynomialDegreeLE (K := K) rest.length :=
                  orderedPolynomial_single_mem_degreeLE _ _ le_rfl
                simpa [orderedPolynomialMap] using
                  pbwActionFuel_map_mem_degreeLE b n hleading k hrest hsingle
              rw [pbwActionFuel_succ_cons_of_not_le b n i j rest hordered hij]
              change (Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 +
                orderedPolynomialMap (pbwActionFuel b n j) error +
                ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k restWord) -
                  Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 ∈ _
              have heq : (Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 +
                    orderedPolynomialMap (pbwActionFuel b n j) error +
                    ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k restWord) -
                  Finsupp.single (insertOrderedWord i ⟨j :: rest, hordered⟩) 1 =
                    orderedPolynomialMap (pbwActionFuel b n j) error +
                      ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k restWord := by
                abel
              rw [heq]
              exact Submodule.add_mem _ hmap hbracket
      · rintro i ⟨word, hordered⟩ hword
        cases word with
        | nil => rw [pbwActionFuel_succ_nil, pbwActionFuel_succ_nil]
        | cons j rest =>
            have hrest : rest.length ≤ n := by simpa using hword
            by_cases hij : i ≤ j
            · rw [pbwActionFuel_succ_cons_of_le b (n + 1) i j rest hordered hij,
                pbwActionFuel_succ_cons_of_le b n i j rest hordered hij]
            · let restWord : OrderedWord ι := ⟨rest, hordered.tail⟩
              have haction : pbwActionFuel b (n + 1) i restWord =
                  pbwActionFuel b n i restWord := hstable i restWord hrest
              have herror : pbwActionFuel b n i restWord -
                    Finsupp.single (insertOrderedWord i restWord) 1 ∈
                  orderedPolynomialDegreeLE (K := K) rest.length :=
                hleading i restWord hrest
              have hmap := orderedPolynomialMap_congr_on_degreeLE
                (pbwActionFuel b (n + 1) j) (pbwActionFuel b n j)
                (fun word hword => hstable j word (hword.trans hrest)) herror
              have hbracket : (∑ k, (b.repr ⁅b i, b j⁆ k) •
                    pbwActionFuel b (n + 1) k restWord) =
                  ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b n k restWord := by
                apply Finset.sum_congr rfl
                intro k _
                rw [hstable k restWord hrest]
              rw [pbwActionFuel_succ_cons_of_not_le b (n + 1) i j rest hordered hij,
                pbwActionFuel_succ_cons_of_not_le b n i j rest hordered hij]
              change _ + orderedPolynomialMap (pbwActionFuel b (n + 1) j)
                (pbwActionFuel b (n + 1) i restWord - _) + _ =
                _ + orderedPolynomialMap (pbwActionFuel b n j)
                  (pbwActionFuel b n i restWord - _) + _
              rw [haction, hmap, hbracket]

private noncomputable def pbwActionAt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) :
    L →ₗ[K] Module.End K (OrderedPolynomial K ι) :=
  b.constr K fun i => orderedPolynomialMap (pbwActionFuel b fuel i)

@[simp]
private theorem pbwActionAt_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (i : ι) :
    pbwActionAt b fuel (b i) = orderedPolynomialMap (pbwActionFuel b fuel i) := by
  simp [pbwActionAt]

private theorem pbwActionAt_mem_degreeLE {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (x : L) {m : ℕ} (hm : m ≤ fuel)
    {p : OrderedPolynomial K ι} (hp : p ∈ orderedPolynomialDegreeLE (K := K) m) :
    pbwActionAt b fuel x p ∈ orderedPolynomialDegreeLE (K := K) (m + 1) := by
  rw [← b.sum_repr x, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [pbwActionAt_basis]
  exact pbwActionFuel_map_mem_degreeLE b fuel
    (pbwActionFuel_leading_and_stable b fuel).1 i hm hp

private theorem pbwActionAt_stable {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (x : L) {p : OrderedPolynomial K ι}
    (hp : p ∈ orderedPolynomialDegreeLE (K := K) fuel) :
    pbwActionAt b (fuel + 1) x p = pbwActionAt b fuel x p := by
  rw [← b.sum_repr x, map_sum, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [pbwActionAt_basis, pbwActionAt_basis]
  exact orderedPolynomialMap_congr_on_degreeLE _ _
    (fun word hword => (pbwActionFuel_leading_and_stable b fuel).2 i word hword) hp

private theorem pbwActionAt_basis_single {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (i : ι) (word : OrderedWord ι) :
    pbwActionAt b fuel (b i) (Finsupp.single word 1) = pbwActionFuel b fuel i word := by
  rw [pbwActionAt_basis]
  simp [orderedPolynomialMap]

private theorem pbwActionAt_single {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (x : L) (word : OrderedWord ι) :
    pbwActionAt b fuel x (Finsupp.single word 1) =
      ∑ i, (b.repr x i) • pbwActionFuel b fuel i word := by
  rw [pbwActionAt, Module.Basis.constr_apply_fintype]
  simp only [Module.Basis.equivFun_apply]
  simp [orderedPolynomialMap]

private theorem pbwActionFuel_eq_leading_of_insert_front {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ) (i : ι)
    (word : OrderedWord ι) (hfront : (i :: word.1).Pairwise (· ≤ ·))
    (hword : word.1.length ≤ fuel) :
    pbwActionFuel b fuel i word = Finsupp.single (insertOrderedWord i word) 1 := by
  rcases word with ⟨word, hordered⟩
  cases word with
  | nil =>
      cases fuel with
      | zero => exact pbwActionFuel_zero_nil b i hordered
      | succ n => exact pbwActionFuel_succ_nil b n i hordered
  | cons j rest =>
      cases fuel with
      | zero => simp at hword
      | succ n =>
          have hij : i ≤ j := (List.pairwise_cons.mp hfront).1 j (by simp)
          exact pbwActionFuel_succ_cons_of_le b n i j rest hordered hij

private theorem pbwActionAt_easy_commutator {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (fuel : ℕ) (i j : ι) (hji : j < i)
    (word : OrderedWord ι) (hjword : (j :: word.1).Pairwise (· ≤ ·))
    (hword : word.1.length + 1 ≤ fuel) :
    pbwActionAt b (fuel + 1) (b i)
        (pbwActionAt b fuel (b j) (Finsupp.single word 1)) =
      pbwActionAt b (fuel + 1) (b j)
          (pbwActionAt b fuel (b i) (Finsupp.single word 1)) +
        pbwActionAt b fuel ⁅b i, b j⁆ (Finsupp.single word 1) := by
  have hjle : ¬i ≤ j := not_le.mpr hji
  have hword_le : word.1.length ≤ fuel := by omega
  have hjlead := pbwActionFuel_eq_leading_of_insert_front b fuel j word hjword hword_le
  rw [pbwActionAt_basis_single, hjlead]
  let consWord : OrderedWord ι := ⟨j :: word.1, hjword⟩
  have hinsertj : insertOrderedWord j word = consWord := by
    apply Subtype.ext
    exact orderedInsert_eq_cons_of_forall_le j word.1 (List.pairwise_cons.mp hjword).1
  have hjinsert : (j :: (insertOrderedWord i word).1).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, (insertOrderedWord i word).2⟩
    intro k hk
    change k ∈ word.1.orderedInsert (· ≤ ·) i at hk
    rw [List.mem_orderedInsert] at hk
    exact hk.elim (fun hki => hki ▸ hji.le) ((List.pairwise_cons.mp hjword).1 k)
  have hinsertji : insertOrderedWord j (insertOrderedWord i word) =
      insertOrderedWord i consWord := by
    apply Subtype.ext
    change (word.1.orderedInsert (· ≤ ·) i).orderedInsert (· ≤ ·) j =
      (j :: word.1).orderedInsert (· ≤ ·) i
    rw [orderedInsert_eq_cons_of_forall_le j
      (word.1.orderedInsert (· ≤ ·) i) (by
        intro k hk
        rw [List.mem_orderedInsert] at hk
        exact hk.elim (fun hki => hki ▸ hji.le) ((List.pairwise_cons.mp hjword).1 k)),
      List.orderedInsert_of_not_le (· ≤ ·) word.1 hjle]
  have hjlead_insert := pbwActionFuel_eq_leading_of_insert_front b fuel j
    (insertOrderedWord i word) hjinsert (by simpa [insertOrderedWord,
      List.orderedInsert_length] using hword)
  have hactionj :
      pbwActionAt b fuel (b j) (pbwActionFuel b fuel i word) =
        Finsupp.single (insertOrderedWord i consWord) 1 +
          orderedPolynomialMap (pbwActionFuel b fuel j)
            (pbwActionFuel b fuel i word -
              Finsupp.single (insertOrderedWord i word) 1) := by
    rw [pbwActionAt_basis]
    conv_lhs =>
      rw [show pbwActionFuel b fuel i word =
          Finsupp.single (insertOrderedWord i word) 1 +
            (pbwActionFuel b fuel i word -
              Finsupp.single (insertOrderedWord i word) 1) by abel]
    rw [map_add]
    simp only [orderedPolynomialMap, Finsupp.linearCombination_single,
      one_smul, hjlead_insert, hinsertji]
  rw [hinsertj, pbwActionAt_basis_single,
    pbwActionFuel_succ_cons_of_not_le b fuel i j word.1 hjword hjle]
  rw [pbwActionAt_stable b fuel (b j)]
  · rw [pbwActionAt_basis_single]
    rw [hactionj, pbwActionAt_single]
    abel
  · apply orderedPolynomialDegreeLE_mono hword
    exact pbwActionAt_mem_degreeLE b fuel (b i) (m := word.1.length) hword_le
      (orderedPolynomial_single_mem_degreeLE word.1.length word le_rfl)

private noncomputable def pbwCommutatorDefect {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ)
    (p : OrderedPolynomial K ι) : L →ₗ[K] L →ₗ[K] OrderedPolynomial K ι where
  toFun x :=
    { toFun := fun y =>
        pbwActionAt b (fuel + 1) x (pbwActionAt b fuel y p) -
          pbwActionAt b (fuel + 1) y (pbwActionAt b fuel x p) -
            pbwActionAt b fuel ⁅x, y⁆ p
      map_add' := by
        intro y z
        simp only [map_add, LinearMap.add_apply, lie_add]
        abel
      map_smul' := by
        intro c y
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, lie_smul, smul_sub] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change pbwActionAt b (fuel + 1) (x + y) (pbwActionAt b fuel z p) -
          pbwActionAt b (fuel + 1) z (pbwActionAt b fuel (x + y) p) -
            pbwActionAt b fuel ⁅x + y, z⁆ p =
      (pbwActionAt b (fuel + 1) x (pbwActionAt b fuel z p) -
          pbwActionAt b (fuel + 1) z (pbwActionAt b fuel x p) -
            pbwActionAt b fuel ⁅x, z⁆ p) +
        (pbwActionAt b (fuel + 1) y (pbwActionAt b fuel z p) -
          pbwActionAt b (fuel + 1) z (pbwActionAt b fuel y p) -
            pbwActionAt b fuel ⁅y, z⁆ p)
    simp only [map_add, LinearMap.add_apply, add_lie]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change pbwActionAt b (fuel + 1) (c • x) (pbwActionAt b fuel y p) -
          pbwActionAt b (fuel + 1) y (pbwActionAt b fuel (c • x) p) -
            pbwActionAt b fuel ⁅c • x, y⁆ p =
      c • (pbwActionAt b (fuel + 1) x (pbwActionAt b fuel y p) -
        pbwActionAt b (fuel + 1) y (pbwActionAt b fuel x p) -
          pbwActionAt b fuel ⁅x, y⁆ p)
    simp only [map_smul, LinearMap.smul_apply, smul_lie]
    module

private theorem pbwActionAt_commutator_of_basis {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ)
    (p : OrderedPolynomial K ι)
    (hbasis : ∀ i j,
      pbwActionAt b (fuel + 1) (b i) (pbwActionAt b fuel (b j) p) =
        pbwActionAt b (fuel + 1) (b j) (pbwActionAt b fuel (b i) p) +
          pbwActionAt b fuel ⁅b i, b j⁆ p)
    (x y : L) :
    pbwActionAt b (fuel + 1) x (pbwActionAt b fuel y p) =
      pbwActionAt b (fuel + 1) y (pbwActionAt b fuel x p) +
        pbwActionAt b fuel ⁅x, y⁆ p := by
  have hzero : pbwCommutatorDefect b fuel p = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change pbwActionAt b (fuel + 1) (b i) (pbwActionAt b fuel (b j) p) -
        pbwActionAt b (fuel + 1) (b j) (pbwActionAt b fuel (b i) p) -
          pbwActionAt b fuel ⁅b i, b j⁆ p = 0
    rw [hbasis i j]
    abel
  have hxy : pbwCommutatorDefect b fuel p x y = 0 := by
    rw [hzero]
    rfl
  change pbwActionAt b (fuel + 1) x (pbwActionAt b fuel y p) -
      pbwActionAt b (fuel + 1) y (pbwActionAt b fuel x p) -
        pbwActionAt b fuel ⁅x, y⁆ p = 0 at hxy
  rw [← sub_eq_zero]
  abel_nf at hxy ⊢
  exact hxy

private theorem pbwActionAt_basis_cons_expansion {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ) (i j : ι)
    (rest : List ι) (hordered : (j :: rest).Pairwise (· ≤ ·)) (hij : ¬i ≤ j) :
    pbwActionAt b (fuel + 1) (b i)
        (Finsupp.single (⟨j :: rest, hordered⟩ : OrderedWord ι) 1) =
      Finsupp.single (insertOrderedWord i (⟨j :: rest, hordered⟩ : OrderedWord ι)) 1 +
        pbwActionAt b fuel (b j)
          (pbwActionAt b fuel (b i)
              (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1) -
            Finsupp.single
              (insertOrderedWord i (⟨rest, hordered.tail⟩ : OrderedWord ι)) 1) +
        pbwActionAt b fuel ⁅b i, b j⁆
          (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1) := by
  let headWord : OrderedWord ι := ⟨j :: rest, hordered⟩
  let restWord : OrderedWord ι := ⟨rest, hordered.tail⟩
  change pbwActionAt b (fuel + 1) (b i) (Finsupp.single headWord 1) =
    Finsupp.single (insertOrderedWord i headWord) 1 +
      pbwActionAt b fuel (b j)
        (pbwActionAt b fuel (b i) (Finsupp.single restWord 1) -
          Finsupp.single (insertOrderedWord i restWord) 1) +
      pbwActionAt b fuel ⁅b i, b j⁆ (Finsupp.single restWord 1)
  rw [pbwActionAt_basis_single]
  have hFuel := pbwActionFuel_succ_cons_of_not_le b fuel i j rest hordered hij
  change pbwActionFuel b (fuel + 1) i headWord = _
  rw [show pbwActionFuel b (fuel + 1) i headWord =
      Finsupp.single (insertOrderedWord i headWord) 1 +
        orderedPolynomialMap (pbwActionFuel b fuel j)
          (pbwActionFuel b fuel i restWord -
            Finsupp.single (insertOrderedWord i restWord) 1) +
        ∑ k, (b.repr ⁅b i, b j⁆ k) • pbwActionFuel b fuel k restWord by
      exact hFuel]
  simp only [pbwActionAt_basis_single]
  rw [pbwActionAt_basis,
    pbwActionAt_single b fuel ⁅b i, b j⁆ restWord]

private theorem pbwActionAt_hard_expansion {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (n : ℕ)
    (ih : ∀ {p : OrderedPolynomial K ι},
      p ∈ orderedPolynomialDegreeLE (K := K) n → ∀ x y : L,
        pbwActionAt b (n + 2) x (pbwActionAt b (n + 1) y p) =
          pbwActionAt b (n + 2) y (pbwActionAt b (n + 1) x p) +
            pbwActionAt b (n + 1) ⁅x, y⁆ p)
    (i j k : ι) (hki : k < i) (hkj : k < j) (rest : List ι)
    (hordered : (k :: rest).Pairwise (· ≤ ·)) (hrest : rest.length ≤ n) :
    pbwActionAt b (n + 3) (b i)
        (pbwActionAt b (n + 2) (b j)
          (Finsupp.single (⟨k :: rest, hordered⟩ : OrderedWord ι) 1)) =
      pbwActionAt b (n + 2) (b k)
          (pbwActionAt b (n + 2) (b i)
            (pbwActionAt b (n + 1) (b j)
              (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1))) +
        pbwActionAt b (n + 2) ⁅b i, b k⁆
          (pbwActionAt b (n + 1) (b j)
            (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1)) +
        pbwActionAt b (n + 2) ⁅b j, b k⁆
          (pbwActionAt b (n + 1) (b i)
            (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1)) +
        pbwActionAt b (n + 1) ⁅b i, ⁅b j, b k⁆⁆
          (Finsupp.single (⟨rest, hordered.tail⟩ : OrderedWord ι) 1) := by
  let restWord : OrderedWord ι := ⟨rest, hordered.tail⟩
  let word : OrderedWord ι := ⟨k :: rest, hordered⟩
  let leadJ : OrderedWord ι := insertOrderedWord j restWord
  let errorJ : OrderedPolynomial K ι :=
    pbwActionAt b (n + 1) (b j) (Finsupp.single restWord 1) -
      Finsupp.single leadJ 1
  have hrest_n1 : rest.length ≤ n + 1 := hrest.trans (Nat.le_succ n)
  have herrorJ : errorJ ∈ orderedPolynomialDegreeLE (K := K) n := by
    apply orderedPolynomialDegreeLE_mono hrest
    dsimp [errorJ]
    rw [pbwActionAt_basis_single]
    simpa [leadJ] using
      (pbwActionFuel_leading_and_stable b (n + 1)).1 j restWord hrest_n1
  have hkLeadJ : (k :: leadJ.1).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, leadJ.2⟩
    intro x hx
    change x ∈ rest.orderedInsert (· ≤ ·) j at hx
    rw [List.mem_orderedInsert] at hx
    exact hx.elim (fun hxj => hxj ▸ hkj.le) ((List.pairwise_cons.mp hordered).1 x)
  have hinsertKJ : insertOrderedWord k leadJ = insertOrderedWord j word := by
    apply Subtype.ext
    change (rest.orderedInsert (· ≤ ·) j).orderedInsert (· ≤ ·) k =
      (k :: rest).orderedInsert (· ≤ ·) j
    rw [orderedInsert_eq_cons_of_forall_le k (rest.orderedInsert (· ≤ ·) j) (by
      intro x hx
      rw [List.mem_orderedInsert] at hx
      exact hx.elim (fun hxj => hxj ▸ hkj.le) ((List.pairwise_cons.mp hordered).1 x)),
      List.orderedInsert_of_not_le (· ≤ ·) rest (not_le.mpr hkj)]
  have hleadJ_length : leadJ.1.length = rest.length + 1 := by
    change (rest.orderedInsert (· ≤ ·) j).length = rest.length + 1
    exact List.orderedInsert_length (· ≤ ·) rest j
  have hleadK : pbwActionAt b (n + 2) (b k) (Finsupp.single leadJ 1) =
      Finsupp.single (insertOrderedWord j word) 1 := by
    rw [pbwActionAt_basis_single,
      pbwActionFuel_eq_leading_of_insert_front b (n + 2) k leadJ hkLeadJ]
    · rw [hinsertKJ]
    · omega
  have hleadJ_mem : Finsupp.single leadJ 1 ∈
      orderedPolynomialDegreeLE (K := K) (n + 1) := by
    apply orderedPolynomial_single_mem_degreeLE
    omega
  have hactionILead_mem : pbwActionAt b (n + 2) (b i) (Finsupp.single leadJ 1) ∈
      orderedPolynomialDegreeLE (K := K) (n + 2) :=
    pbwActionAt_mem_degreeLE b (n + 2) (b i) (Nat.le_succ (n + 1)) hleadJ_mem
  have htermLead : pbwActionAt b (n + 3) (b i)
        (Finsupp.single (insertOrderedWord j word) 1) =
      pbwActionAt b (n + 2) (b k)
          (pbwActionAt b (n + 2) (b i) (Finsupp.single leadJ 1)) +
        pbwActionAt b (n + 2) ⁅b i, b k⁆ (Finsupp.single leadJ 1) := by
    have heasy := pbwActionAt_easy_commutator b (n + 2) i k hki leadJ hkLeadJ (by
      omega)
    rw [hleadK] at heasy
    rw [pbwActionAt_stable b (n + 2) (b k) hactionILead_mem] at heasy
    exact heasy
  have hactionKError_mem : pbwActionAt b (n + 1) (b k) errorJ ∈
      orderedPolynomialDegreeLE (K := K) (n + 1) :=
    pbwActionAt_mem_degreeLE b (n + 1) (b k) (m := n) (Nat.le_succ n) herrorJ
  have htermError : pbwActionAt b (n + 3) (b i)
        (pbwActionAt b (n + 1) (b k) errorJ) =
      pbwActionAt b (n + 2) (b k) (pbwActionAt b (n + 1) (b i) errorJ) +
        pbwActionAt b (n + 1) ⁅b i, b k⁆ errorJ := by
    rw [pbwActionAt_stable b (n + 2) (b i)
      (orderedPolynomialDegreeLE_mono (Nat.le_succ (n + 1)) hactionKError_mem)]
    exact ih herrorJ (b i) (b k)
  have hrestMem : Finsupp.single restWord 1 ∈
      orderedPolynomialDegreeLE (K := K) n := by
    exact orderedPolynomial_single_mem_degreeLE n restWord hrest
  have hbracketRest_mem : pbwActionAt b (n + 1) ⁅b j, b k⁆
      (Finsupp.single restWord 1) ∈ orderedPolynomialDegreeLE (K := K) (n + 1) :=
    pbwActionAt_mem_degreeLE b (n + 1) ⁅b j, b k⁆
      (m := n) (Nat.le_succ n) hrestMem
  have htermBracket : pbwActionAt b (n + 3) (b i)
        (pbwActionAt b (n + 1) ⁅b j, b k⁆ (Finsupp.single restWord 1)) =
      pbwActionAt b (n + 2) ⁅b j, b k⁆
          (pbwActionAt b (n + 1) (b i) (Finsupp.single restWord 1)) +
        pbwActionAt b (n + 1) ⁅b i, ⁅b j, b k⁆⁆
          (Finsupp.single restWord 1) := by
    rw [pbwActionAt_stable b (n + 2) (b i)
      (orderedPolynomialDegreeLE_mono (Nat.le_succ (n + 1)) hbracketRest_mem)]
    exact ih hrestMem (b i) ⁅b j, b k⁆
  have hcombineI :
      pbwActionAt b (n + 2) (b i) (Finsupp.single leadJ 1) +
          pbwActionAt b (n + 1) (b i) errorJ =
        pbwActionAt b (n + 2) (b i)
          (pbwActionAt b (n + 1) (b j) (Finsupp.single restWord 1)) := by
    rw [← pbwActionAt_stable b (n + 1) (b i)
      (orderedPolynomialDegreeLE_mono (Nat.le_succ n) herrorJ), ← map_add]
    congr 1
    simp [errorJ]
  have hcombineBracket :
      pbwActionAt b (n + 2) ⁅b i, b k⁆ (Finsupp.single leadJ 1) +
          pbwActionAt b (n + 1) ⁅b i, b k⁆ errorJ =
        pbwActionAt b (n + 2) ⁅b i, b k⁆
          (pbwActionAt b (n + 1) (b j) (Finsupp.single restWord 1)) := by
    rw [← pbwActionAt_stable b (n + 1) ⁅b i, b k⁆
      (orderedPolynomialDegreeLE_mono (Nat.le_succ n) herrorJ), ← map_add]
    congr 1
    simp [errorJ]
  have hraw := pbwActionAt_basis_cons_expansion b (n + 1) j k rest hordered
    (not_le.mpr hkj)
  change pbwActionAt b (n + 2) (b j) (Finsupp.single word 1) = _ at hraw
  change pbwActionAt b (n + 3) (b i)
      (pbwActionAt b (n + 2) (b j) (Finsupp.single word 1)) = _
  rw [hraw, map_add, map_add]
  change pbwActionAt b (n + 3) (b i)
        (Finsupp.single (insertOrderedWord j word) 1) +
      pbwActionAt b (n + 3) (b i) (pbwActionAt b (n + 1) (b k) errorJ) +
      pbwActionAt b (n + 3) (b i)
        (pbwActionAt b (n + 1) ⁅b j, b k⁆ (Finsupp.single restWord 1)) = _
  rw [htermLead, htermError, htermBracket]
  have hcombineK :
      pbwActionAt b (n + 2) (b k)
          (pbwActionAt b (n + 2) (b i) (Finsupp.single leadJ 1)) +
        pbwActionAt b (n + 2) (b k) (pbwActionAt b (n + 1) (b i) errorJ) =
      pbwActionAt b (n + 2) (b k)
        (pbwActionAt b (n + 2) (b i)
          (pbwActionAt b (n + 1) (b j) (Finsupp.single restWord 1))) := by
    rw [← map_add, hcombineI]
  calc
    _ = (pbwActionAt b (n + 2) (b k)
          (pbwActionAt b (n + 2) (b i) (Finsupp.single leadJ 1)) +
        pbwActionAt b (n + 2) (b k)
          (pbwActionAt b (n + 1) (b i) errorJ)) +
      (pbwActionAt b (n + 2) ⁅b i, b k⁆ (Finsupp.single leadJ 1) +
        pbwActionAt b (n + 1) ⁅b i, b k⁆ errorJ) +
      pbwActionAt b (n + 2) ⁅b j, b k⁆
        (pbwActionAt b (n + 1) (b i) (Finsupp.single restWord 1)) +
      pbwActionAt b (n + 1) ⁅b i, ⁅b j, b k⁆⁆
        (Finsupp.single restWord 1) := by abel
    _ = _ := by rw [hcombineK, hcombineBracket]

private theorem pbwActionAt_hard_commutator {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (n : ℕ)
    (ih : ∀ {p : OrderedPolynomial K ι},
      p ∈ orderedPolynomialDegreeLE (K := K) n → ∀ x y : L,
        pbwActionAt b (n + 2) x (pbwActionAt b (n + 1) y p) =
          pbwActionAt b (n + 2) y (pbwActionAt b (n + 1) x p) +
            pbwActionAt b (n + 1) ⁅x, y⁆ p)
    (i j k : ι) (hki : k < i) (hkj : k < j) (rest : List ι)
    (hordered : (k :: rest).Pairwise (· ≤ ·)) (hrest : rest.length ≤ n) :
    pbwActionAt b (n + 3) (b i)
        (pbwActionAt b (n + 2) (b j)
          (Finsupp.single (⟨k :: rest, hordered⟩ : OrderedWord ι) 1)) =
      pbwActionAt b (n + 3) (b j)
          (pbwActionAt b (n + 2) (b i)
            (Finsupp.single (⟨k :: rest, hordered⟩ : OrderedWord ι) 1)) +
        pbwActionAt b (n + 2) ⁅b i, b j⁆
          (Finsupp.single (⟨k :: rest, hordered⟩ : OrderedWord ι) 1) := by
  let restWord : OrderedWord ι := ⟨rest, hordered.tail⟩
  let word : OrderedWord ι := ⟨k :: rest, hordered⟩
  have hrestMem : Finsupp.single restWord 1 ∈
      orderedPolynomialDegreeLE (K := K) n :=
    orderedPolynomial_single_mem_degreeLE n restWord hrest
  have htail := ih hrestMem (b i) (b j)
  have htailK := congrArg (pbwActionAt b (n + 2) (b k)) htail
  simp only [map_add] at htailK
  have hkrest : (k :: restWord.1).Pairwise (· ≤ ·) := by
    simpa [restWord] using hordered
  have hinsertK : insertOrderedWord k restWord = word := by
    apply Subtype.ext
    change rest.orderedInsert (· ≤ ·) k = k :: rest
    exact orderedInsert_eq_cons_of_forall_le k rest (List.pairwise_cons.mp hordered).1
  have hleadK : pbwActionAt b (n + 1) (b k) (Finsupp.single restWord 1) =
      Finsupp.single word 1 := by
    rw [pbwActionAt_basis_single,
      pbwActionFuel_eq_leading_of_insert_front b (n + 1) k restWord hkrest]
    · rw [hinsertK]
    · exact hrest.trans (Nat.le_succ n)
  have hbracketWord := ih hrestMem ⁅b i, b j⁆ (b k)
  rw [hleadK] at hbracketWord
  have hjacobi : ⁅b i, ⁅b j, b k⁆⁆ =
      ⁅b j, ⁅b i, b k⁆⁆ + ⁅⁅b i, b j⁆, b k⁆ := by
    rw [lie_lie]
    abel
  have hactionJacobi :
      pbwActionAt b (n + 1) ⁅b i, ⁅b j, b k⁆⁆ (Finsupp.single restWord 1) =
        pbwActionAt b (n + 1) ⁅b j, ⁅b i, b k⁆⁆ (Finsupp.single restWord 1) +
          pbwActionAt b (n + 1) ⁅⁅b i, b j⁆, b k⁆
            (Finsupp.single restWord 1) := by
    rw [hjacobi, map_add, LinearMap.add_apply]
  rw [pbwActionAt_hard_expansion b n ih i j k hki hkj rest hordered hrest,
    pbwActionAt_hard_expansion b n ih j i k hkj hki rest hordered hrest,
    htailK, hbracketWord, hactionJacobi]
  abel

private theorem pbwActionAt_commutator_degreeLE {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (n : ℕ)
    {p : OrderedPolynomial K ι} (hp : p ∈ orderedPolynomialDegreeLE (K := K) n)
    (x y : L) :
    pbwActionAt b (n + 2) x (pbwActionAt b (n + 1) y p) =
      pbwActionAt b (n + 2) y (pbwActionAt b (n + 1) x p) +
        pbwActionAt b (n + 1) ⁅x, y⁆ p := by
  induction n generalizing p x y with
  | zero =>
      induction hp using Submodule.span_induction with
      | mem p hp =>
          obtain ⟨⟨word, hword⟩, rfl⟩ := hp
          have hnil : word.1 = [] :=
            List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hword)
          apply pbwActionAt_commutator_of_basis b 1 (Finsupp.single word 1)
          intro i j
          by_cases hij : i = j
          · subst j
            simp
          · rcases lt_or_gt_of_ne hij with hij | hji
            · have hfront : (i :: word.1).Pairwise (· ≤ ·) := by simp [hnil]
              have hrev := pbwActionAt_easy_commutator b 1 j i hij word hfront (by
                simp [hnil])
              rw [← lie_skew] at hrev
              simp only [map_neg, LinearMap.neg_apply] at hrev
              norm_num at hrev ⊢
              rw [hrev]
              abel
            · have hfront : (j :: word.1).Pairwise (· ≤ ·) := by simp [hnil]
              exact pbwActionAt_easy_commutator b 1 i j hji word hfront (by simp [hnil])
      | zero => simp
      | add p q _ _ hp hq =>
          simp only [map_add]
          rw [hp, hq]
          abel
      | smul c p _ hp =>
          simp only [map_smul]
          rw [hp]
          module
  | succ n ih =>
      induction hp using Submodule.span_induction with
      | mem p hp =>
          obtain ⟨⟨word, hword⟩, rfl⟩ := hp
          apply pbwActionAt_commutator_of_basis b (n + 2) (Finsupp.single word 1)
          intro i j
          by_cases hij : i = j
          · subst j
            simp
          · rcases lt_or_gt_of_ne hij with hij | hji
            · have horderedPair :
                  pbwActionAt b (n + 3) (b j)
                      (pbwActionAt b (n + 2) (b i) (Finsupp.single word 1)) =
                    pbwActionAt b (n + 3) (b i)
                        (pbwActionAt b (n + 2) (b j) (Finsupp.single word 1)) +
                      pbwActionAt b (n + 2) ⁅b j, b i⁆
                        (Finsupp.single word 1) := by
                by_cases hfront : (i :: word.1).Pairwise (· ≤ ·)
                · exact pbwActionAt_easy_commutator b (n + 2) j i hij word hfront (by
                    omega)
                · rcases word with ⟨word, hordered⟩
                  cases word with
                  | nil => simp at hfront
                  | cons k rest =>
                    have hki : k < i := by
                      apply lt_of_not_ge
                      intro hik
                      apply hfront
                      exact List.Pairwise.cons_cons_of_trans hik hordered
                    have hkj : k < j := hki.trans hij
                    have hrest : rest.length ≤ n := by simp at hword; omega
                    exact pbwActionAt_hard_commutator b n ih j i k hkj hki rest
                      hordered hrest
              rw [← lie_skew] at horderedPair
              simp only [map_neg, LinearMap.neg_apply] at horderedPair
              simp only [Nat.add_assoc] at horderedPair ⊢
              rw [horderedPair]
              abel
            · by_cases hfront : (j :: word.1).Pairwise (· ≤ ·)
              · exact pbwActionAt_easy_commutator b (n + 2) i j hji word hfront (by
                  omega)
              · rcases word with ⟨word, hordered⟩
                cases word with
                | nil => simp at hfront
                | cons k rest =>
                  have hkj : k < j := by
                    apply lt_of_not_ge
                    intro hjk
                    apply hfront
                    exact List.Pairwise.cons_cons_of_trans hjk hordered
                  have hki : k < i := hkj.trans hji
                  have hrest : rest.length ≤ n := by simp at hword; omega
                  exact pbwActionAt_hard_commutator b n ih i j k hki hkj rest
                    hordered hrest
      | zero => simp
      | add p q _ _ hp hq =>
          simp only [map_add]
          rw [hp, hq]
          abel
      | smul c p _ hp =>
          simp only [map_smul]
          rw [hp]
          module

private theorem pbwActionFuel_eq_monomial_of_length_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ) (i : ι)
    (word : OrderedWord ι) (hword : word.1.length ≤ fuel) :
    pbwActionFuel b fuel i word = pbwActionMonomial b i word := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hword
  induction d with
  | zero => simp [pbwActionMonomial]
  | succ d ih =>
      rw [show word.1.length + (d + 1) = (word.1.length + d) + 1 by omega]
      rw [(pbwActionFuel_leading_and_stable b (word.1.length + d)).2 i word (by
        omega)]
      exact ih (by omega)

private noncomputable def pbwAction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) : L →ₗ[K] Module.End K (OrderedPolynomial K ι) :=
  b.constr K (pbwGeneratorAction b)

@[simp]
private theorem pbwAction_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (i : ι) :
    pbwAction b (b i) = pbwGeneratorAction b i := by
  simp [pbwAction]

private theorem pbwAction_eq_at_on_degreeLE {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (fuel : ℕ) (x : L)
    {p : OrderedPolynomial K ι} (hp : p ∈ orderedPolynomialDegreeLE (K := K) fuel) :
    pbwAction b x p = pbwActionAt b fuel x p := by
  rw [← b.sum_repr x, map_sum, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [pbwAction_basis, pbwActionAt_basis]
  exact orderedPolynomialMap_congr_on_degreeLE _ _
    (fun word hword => (pbwActionFuel_eq_monomial_of_length_le b fuel i word hword).symm) hp

private theorem exists_orderedPolynomialDegreeLE {ι : Type*} [LinearOrder ι]
    (p : OrderedPolynomial K ι) :
    ∃ n, p ∈ orderedPolynomialDegreeLE (K := K) n := by
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add p q hp hq =>
      obtain ⟨m, hm⟩ := hp
      obtain ⟨n, hn⟩ := hq
      refine ⟨max m n, Submodule.add_mem _ ?_ ?_⟩
      · exact orderedPolynomialDegreeLE_mono (le_max_left m n) hm
      · exact orderedPolynomialDegreeLE_mono (le_max_right m n) hn
  | single word c =>
      refine ⟨word.1.length, ?_⟩
      by_cases hc : c = 0
      · simp [hc]
      · simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
          (orderedPolynomialDegreeLE (K := K) word.1.length).smul_mem c
            (orderedPolynomial_single_mem_degreeLE word.1.length word le_rfl)

private theorem pbwAction_map_lie {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (x y : L) :
    pbwAction b ⁅x, y⁆ = ⁅pbwAction b x, pbwAction b y⁆ := by
  apply LinearMap.ext
  intro p
  change pbwAction b ⁅x, y⁆ p =
    pbwAction b x (pbwAction b y p) - pbwAction b y (pbwAction b x p)
  obtain ⟨n, hp⟩ := exists_orderedPolynomialDegreeLE p
  have hp₁ : p ∈ orderedPolynomialDegreeLE (K := K) (n + 1) :=
    orderedPolynomialDegreeLE_mono (Nat.le_succ n) hp
  have hxy : pbwActionAt b (n + 2) x (pbwActionAt b (n + 1) y p) =
      pbwActionAt b (n + 2) y (pbwActionAt b (n + 1) x p) +
        pbwActionAt b (n + 1) ⁅x, y⁆ p :=
    pbwActionAt_commutator_degreeLE b n hp x y
  have hx : pbwActionAt b (n + 1) x p ∈
      orderedPolynomialDegreeLE (K := K) (n + 1) :=
    pbwActionAt_mem_degreeLE b (n + 1) x (Nat.le_succ n) hp
  have hy : pbwActionAt b (n + 1) y p ∈
      orderedPolynomialDegreeLE (K := K) (n + 1) :=
    pbwActionAt_mem_degreeLE b (n + 1) y (Nat.le_succ n) hp
  rw [pbwAction_eq_at_on_degreeLE b (n + 1) ⁅x, y⁆ hp₁,
    show pbwAction b x p = pbwActionAt b (n + 1) x p from
      pbwAction_eq_at_on_degreeLE b (n + 1) x hp₁,
    show pbwAction b y p = pbwActionAt b (n + 1) y p from
      pbwAction_eq_at_on_degreeLE b (n + 1) y hp₁,
    show pbwAction b x (pbwActionAt b (n + 1) y p) =
        pbwActionAt b (n + 2) x (pbwActionAt b (n + 1) y p) from
      pbwAction_eq_at_on_degreeLE b (n + 2) x
        (orderedPolynomialDegreeLE_mono (Nat.le_succ (n + 1)) hy),
    show pbwAction b y (pbwActionAt b (n + 1) x p) =
        pbwActionAt b (n + 2) y (pbwActionAt b (n + 1) x p) from
      pbwAction_eq_at_on_degreeLE b (n + 2) y
        (orderedPolynomialDegreeLE_mono (Nat.le_succ (n + 1)) hx)]
  rw [hxy]
  abel

private noncomputable def pbwLieAction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) :
    L →ₗ⁅K⁆ Module.End K (OrderedPolynomial K ι) where
  toLinearMap := pbwAction b
  map_lie' := fun {x y} => pbwAction_map_lie b x y

private theorem pbwAction_basis_ordered_single {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (i : ι) (word : OrderedWord ι)
    (hfront : (i :: word.1).Pairwise (· ≤ ·)) :
    pbwAction b (b i) (Finsupp.single word 1) =
      Finsupp.single (⟨i :: word.1, hfront⟩ : OrderedWord ι) 1 := by
  rw [pbwAction_basis]
  change orderedPolynomialMap (pbwActionMonomial b i) (Finsupp.single word 1) = _
  rw [show orderedPolynomialMap (pbwActionMonomial b i) (Finsupp.single word 1) =
      pbwActionMonomial b i word by simp [orderedPolynomialMap]]
  rw [pbwActionMonomial,
    pbwActionFuel_eq_leading_of_insert_front b word.1.length i word hfront le_rfl]
  congr 2
  apply Subtype.ext
  exact orderedInsert_eq_cons_of_forall_le i word.1 (List.pairwise_cons.mp hfront).1

private noncomputable def pbwAlgebraAction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) :
    U K L →ₐ[K] Module.End K (OrderedPolynomial K ι) :=
  UniversalEnvelopingAlgebra.lift K (pbwLieAction b)

@[simp]
private theorem pbwAlgebraAction_ι {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (x : L) :
    pbwAlgebraAction b (UniversalEnvelopingAlgebra.ι K x) = pbwAction b x := by
  rw [pbwAlgebraAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem pbwAlgebraAction_orderedList {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (word : List ι)
    (hordered : word.Pairwise (· ≤ ·)) :
    pbwAlgebraAction b (pbwMonomial b word)
        (Finsupp.single (⟨[], by simp⟩ : OrderedWord ι) 1) =
      Finsupp.single (⟨word, hordered⟩ : OrderedWord ι) 1 := by
  induction word with
  | nil =>
      simp [pbwMonomial, pbwAlgebraAction]
      congr
  | cons i rest ih =>
      rw [show pbwMonomial b (i :: rest) =
          UniversalEnvelopingAlgebra.ι K (b i) * pbwMonomial b rest by
        simp [pbwMonomial], map_mul, Module.End.mul_apply, pbwAlgebraAction_ι,
        ih hordered.tail]
      exact pbwAction_basis_ordered_single b i ⟨rest, hordered.tail⟩ hordered

private noncomputable def pbwVacuumEvaluation {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) :
    U K L →ₗ[K] OrderedPolynomial K ι where
  toFun a := pbwAlgebraAction b a (Finsupp.single (⟨[], by simp⟩ : OrderedWord ι) 1)
  map_add' a c := by simp
  map_smul' r a := by simp

@[simp]
private theorem pbwVacuumEvaluation_pbwMonomial {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (word : OrderedWord ι) :
    pbwVacuumEvaluation b (pbwMonomial b word.1) = Finsupp.single word 1 := by
  rcases word with ⟨word, hordered⟩
  exact pbwAlgebraAction_orderedList b word hordered

/-- Ordered PBW monomials are linearly independent without any external hypothesis. -/
theorem orderedPBWMonomial_linearIndependent {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) :
    LinearIndependent K (fun word : OrderedWord ι ↦ pbwMonomial b word.1) := by
  apply LinearIndependent.of_comp (pbwVacuumEvaluation b)
  have hcomp : (pbwVacuumEvaluation b : U K L → OrderedPolynomial K ι) ∘
      (fun word : OrderedWord ι ↦ pbwMonomial b word.1) =
        fun word : OrderedWord ι ↦ Finsupp.single word 1 := by
    funext word
    exact pbwVacuumEvaluation_pbwMonomial b word
  rw [hcomp]
  exact Finsupp.linearIndependent_single_one K (OrderedWord ι)

/-- The unconditional ordered PBW basis attached to a finite ordered basis of the Lie algebra. -/
noncomputable def orderedPBWBasis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) : OrderedPBWBasis ι b :=
  orderedPBWBasisOfLinearIndependentOfSpan b
    (orderedPBWMonomial_linearIndependent b) (orderedPBWMonomialSpan_eq_top b)

/-- The canonical map into the universal enveloping algebra is injective. -/
theorem canonicalMap_injective {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) :
    Function.Injective (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ U K L) :=
  canonicalMap_injective_of_orderedPBWBasis b (orderedPBWBasis b)

/-- The span of ordered PBW basis vectors whose weight is at most `bound`. -/
noncomputable def orderedPBWLowSpan {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word :
    {word : OrderedWord ι // pbwWeight weight word ≤ bound} ↦ pbwMonomial b word.1.1)

/-- The span of ordered PBW basis vectors whose weight is greater than `bound`. -/
noncomputable def orderedPBWHighSpan {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word :
    {word : OrderedWord ι // bound < pbwWeight weight word} ↦ pbwMonomial b word.1.1)

/-- The earlier ordered tail is exactly the high-weight PBW support subspace. -/
theorem weightedPBWTail_eq_orderedPBWHighSpan {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    weightedPBWTail b weight bound = orderedPBWHighSpan b weight bound := by
  rfl

/-- Low- and high-weight ordered PBW supports give an exact direct decomposition. -/
theorem orderedPBWLowSpan_isCompl_orderedPBWHighSpan {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    IsCompl (orderedPBWLowSpan b weight bound) (orderedPBWHighSpan b weight bound) := by
  let lowWords : Set (OrderedWord ι) := {word | pbwWeight weight word ≤ bound}
  let highWords : Set (OrderedWord ι) := {word | bound < pbwWeight weight word}
  have hlow : Set.range (fun word : lowWords ↦ pbwMonomial b word.1.1) =
      (fun word : OrderedWord ι ↦ pbwMonomial b word.1) '' lowWords := by
    ext a
    constructor
    · rintro ⟨word, rfl⟩
      exact ⟨word.1, word.2, rfl⟩
    · rintro ⟨word, hword, rfl⟩
      exact ⟨⟨word, hword⟩, rfl⟩
  have hhigh : Set.range (fun word : highWords ↦ pbwMonomial b word.1.1) =
      (fun word : OrderedWord ι ↦ pbwMonomial b word.1) '' highWords := by
    ext a
    constructor
    · rintro ⟨word, rfl⟩
      exact ⟨word.1, word.2, rfl⟩
    · rintro ⟨word, hword, rfl⟩
      exact ⟨⟨word, hword⟩, rfl⟩
  unfold orderedPBWLowSpan orderedPBWHighSpan
  change IsCompl
    (Submodule.span K (Set.range fun word : lowWords ↦ pbwMonomial b word.1.1))
    (Submodule.span K (Set.range fun word : highWords ↦ pbwMonomial b word.1.1))
  rw [hlow, hhigh]
  apply (orderedPBWMonomial_linearIndependent b).isCompl_span_image
    (orderedPBWMonomialSpan_eq_top b)
  have hcomp : highWords = lowWordsᶜ := by
    ext word
    simp only [highWords, lowWords, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [hcomp]
  exact isCompl_compl

/-- The ordered low and high supports have trivial intersection. -/
theorem orderedPBWLowSpan_inf_orderedPBWHighSpan {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    orderedPBWLowSpan b weight bound ⊓ orderedPBWHighSpan b weight bound = ⊥ :=
  (orderedPBWLowSpan_isCompl_orderedPBWHighSpan b weight bound).inf_eq_bot

/-- Every enveloping-algebra element splits into low and high ordered PBW support. -/
theorem orderedPBWLowSpan_sup_orderedPBWHighSpan {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    orderedPBWLowSpan b weight bound ⊔ orderedPBWHighSpan b weight bound = ⊤ :=
  (orderedPBWLowSpan_isCompl_orderedPBWHighSpan b weight bound).sup_eq_top

/-- Modding out by high ordered support leaves exactly the low-support subspace. -/
noncomputable def orderedPBWHighQuotientEquivLow {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    (U K L ⧸ orderedPBWHighSpan b weight bound) ≃ₗ[K]
      orderedPBWLowSpan b weight bound :=
  (orderedPBWHighSpan b weight bound).quotientEquivOfIsCompl
    (orderedPBWLowSpan b weight bound)
    (orderedPBWLowSpan_isCompl_orderedPBWHighSpan b weight bound).symm

private theorem orderedPBWLowMonomial_linearIndependent {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    LinearIndependent K (fun word :
      {word : OrderedWord ι // pbwWeight weight word ≤ bound} ↦
        pbwMonomial b word.1.1) := by
  change LinearIndependent K
    ((fun word : OrderedWord ι ↦ pbwMonomial b word.1) ∘ Subtype.val)
  exact (orderedPBWMonomial_linearIndependent b).comp Subtype.val Subtype.val_injective

/-- Ordered monomials below the weight bound form a basis of the low-support subspace. -/
noncomputable def orderedPBWLowBasis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    Module.Basis {word : OrderedWord ι // pbwWeight weight word ≤ bound} K
      (orderedPBWLowSpan b weight bound) :=
  Module.Basis.span (orderedPBWLowMonomial_linearIndependent b weight bound)

/-- The high-support quotient has the ordered monomials below the bound as a basis. -/
noncomputable def orderedPBWHighQuotientBasis {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ) :
    Module.Basis {word : OrderedWord ι // pbwWeight weight word ≤ bound} K
      (U K L ⧸ orderedPBWHighSpan b weight bound) :=
  (orderedPBWLowBasis b weight bound).map
    (orderedPBWHighQuotientEquivLow b weight bound).symm

@[simp]
theorem orderedPBWHighQuotientBasis_apply {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ)
    (word : {word : OrderedWord ι // pbwWeight weight word ≤ bound}) :
    orderedPBWHighQuotientBasis b weight bound word =
      Submodule.Quotient.mk (pbwMonomial b word.1.1) := by
  rw [orderedPBWHighQuotientBasis, Module.Basis.map_apply]
  change (orderedPBWHighQuotientEquivLow b weight bound).symm.toLinearMap
      (orderedPBWLowBasis b weight bound word) =
    Submodule.Quotient.mk (pbwMonomial b (word.1 : OrderedWord ι).1)
  rw [show (orderedPBWHighQuotientEquivLow b weight bound).symm.toLinearMap =
      (orderedPBWHighSpan b weight bound).mkQ.comp
        (orderedPBWLowSpan b weight bound).subtype from
    Submodule.toLinearMap_symm_quotientEquivOfIsCompl
      (orderedPBWLowSpan_isCompl_orderedPBWHighSpan b weight bound).symm]
  change Submodule.Quotient.mk
      (((orderedPBWLowBasis b weight bound) word : orderedPBWLowSpan b weight bound) :
        U K L) = Submodule.Quotient.mk (pbwMonomial b (word.1 : OrderedWord ι).1)
  apply congrArg Submodule.Quotient.mk
  exact congrArg Subtype.val (Module.Basis.span_apply
    (orderedPBWLowMonomial_linearIndependent b weight bound) word)

/-- The canonical quotient map kills exactly the ordered high-support subspace. -/
theorem orderedPBWHighSpan_mkQ_eq_zero_iff {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ)
    (a : U K L) :
    (orderedPBWHighSpan b weight bound).mkQ a = 0 ↔
      a ∈ orderedPBWHighSpan b weight bound := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Unordered basis words whose weight is at most a fixed bound. -/
def BoundedWeightedWord (ι : Type*) (weight : ι → ℕ) (bound : ℕ) :=
  { word : BoundedWord ι bound // wordWeight weight word.toList ≤ bound }

noncomputable instance {ι : Type*} [Fintype ι] (weight : ι → ℕ) (bound : ℕ) :
    Fintype (BoundedWeightedWord ι weight bound) := by
  unfold BoundedWeightedWord
  exact Fintype.ofFinite _

/-- The finite-dimensional span of all bounded-weight basis words. -/
noncomputable def boundedWeightedWordSpan {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : BoundedWeightedWord ι weight bound ↦
    pbwMonomial b word.1.toList)

instance {ι : Type*} [Fintype ι] (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) :
    FiniteDimensional K (boundedWeightedWordSpan b weight bound) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- The span of arbitrary basis words whose weight is at least `minimum`. -/
noncomputable def weightedWordGE {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) (minimum : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word : { word : List ι // minimum ≤ wordWeight weight word } ↦
    pbwMonomial b word.1)

/-- The unordered weighted tail above a bound. -/
noncomputable def weightedWordTail {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) (bound : ℕ) : Submodule K (U K L) :=
  weightedWordGE b weight (bound + 1)

private theorem length_le_wordWeight {ι : Type*} (weight : ι → ℕ)
    (hpositive : ∀ i, 1 ≤ weight i) (word : List ι) :
    word.length ≤ wordWeight weight word := by
  induction word with
  | nil => simp [wordWeight]
  | cons i word ih =>
      change word.length + 1 ≤ weight i + wordWeight weight word
      have hi := hpositive i
      omega

private def listToBoundedWord {ι : Type*} {bound : ℕ} (word : List ι)
    (hlength : word.length ≤ bound) : BoundedWord ι bound :=
  ⟨⟨word.length, Nat.lt_succ_iff.mpr hlength⟩, word.get⟩

@[simp]
private theorem listToBoundedWord_toList {ι : Type*} {bound : ℕ} (word : List ι)
    (hlength : word.length ≤ bound) :
    (listToBoundedWord word hlength).toList = word := by
  simp [listToBoundedWord, BoundedWord.toList]

/-- Every word is either in the bounded span or in the weighted tail. -/
theorem boundedWeightedWordSpan_sup_tail_eq_top {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (hpositive : ∀ i, 1 ≤ weight i)
    (bound : ℕ) :
    boundedWeightedWordSpan b weight bound ⊔ weightedWordTail b weight bound = ⊤ := by
  rw [← allPBWMonomialSpan_eq_top b]
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_mono
      rintro _ ⟨word, rfl⟩
      exact ⟨word.1.toList, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨word, rfl⟩
      exact ⟨word.1, rfl⟩
  · apply Submodule.span_le.mpr
    rintro a ⟨word, rfl⟩
    by_cases hweight : wordWeight weight word ≤ bound
    · apply Submodule.mem_sup_left
      let boundedWord := listToBoundedWord word
        ((length_le_wordWeight weight hpositive word).trans hweight)
      exact Submodule.subset_span ⟨⟨boundedWord, by simpa [boundedWord]⟩, by simp [boundedWord]⟩
    · apply Submodule.mem_sup_right
      exact Submodule.subset_span ⟨⟨word, by omega⟩, rfl⟩

/-- The unordered weighted tail has finite codimension when every generator has positive weight. -/
theorem weightedWordTail_quotient_finiteDimensional {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (hpositive : ∀ i, 1 ≤ weight i)
    (bound : ℕ) :
    FiniteDimensional K (U K L ⧸ weightedWordTail b weight bound) := by
  let quotientMap : boundedWeightedWordSpan b weight bound →ₗ[K]
      U K L ⧸ weightedWordTail b weight bound :=
    (weightedWordTail b weight bound).mkQ.comp (boundedWeightedWordSpan b weight bound).subtype
  apply FiniteDimensional.of_surjective quotientMap
  intro q
  rcases (weightedWordTail b weight bound).mkQ_surjective q with ⟨a, rfl⟩
  have ha : a ∈ boundedWeightedWordSpan b weight bound ⊔ weightedWordTail b weight bound := by
    rw [boundedWeightedWordSpan_sup_tail_eq_top b weight hpositive bound]
    trivial
  rw [Submodule.mem_sup] at ha
  rcases ha with ⟨low, hlow, high, hhigh, rfl⟩
  refine ⟨⟨low, hlow⟩, ?_⟩
  simp [quotientMap, hhigh]

private def generatorWithDerivation (D : LieDerivation K L L) :
    L →ₗ⁅K⁆ TrivSqZeroExt (U K L) (U K L) where
  toLinearMap :=
    { toFun := fun x ↦ (UniversalEnvelopingAlgebra.ι K x,
        UniversalEnvelopingAlgebra.ι K (D x))
      map_add' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change UniversalEnvelopingAlgebra.ι K (x + y) =
            UniversalEnvelopingAlgebra.ι K x + UniversalEnvelopingAlgebra.ι K y
          exact map_add _ x y
        · change UniversalEnvelopingAlgebra.ι K (D (x + y)) =
            UniversalEnvelopingAlgebra.ι K (D x) + UniversalEnvelopingAlgebra.ι K (D y)
          rw [map_add, map_add]
      map_smul' := by
        intro c x
        apply TrivSqZeroExt.ext
        · change UniversalEnvelopingAlgebra.ι K (c • x) =
            c • UniversalEnvelopingAlgebra.ι K x
          exact map_smul _ c x
        · change UniversalEnvelopingAlgebra.ι K (D (c • x)) =
            c • UniversalEnvelopingAlgebra.ι K (D x)
          rw [map_smul, map_smul] }
  map_lie' := by
    intro x y
    apply TrivSqZeroExt.ext
    · change UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ =
          ⁅UniversalEnvelopingAlgebra.ι K x, UniversalEnvelopingAlgebra.ι K y⁆
      exact LieHom.map_lie _ x y
    · simp only [TrivSqZeroExt.snd_mk, LieDerivation.apply_lie_eq_add, map_add,
        LieHom.map_lie, LieRing.of_associative_ring_bracket, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mk]
      change
        UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K (D y) -
              UniversalEnvelopingAlgebra.ι K (D y) * UniversalEnvelopingAlgebra.ι K x +
            (UniversalEnvelopingAlgebra.ι K (D x) * UniversalEnvelopingAlgebra.ι K y -
              UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K (D x)) =
          UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K (D y) +
              UniversalEnvelopingAlgebra.ι K (D x) * UniversalEnvelopingAlgebra.ι K y -
            (UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K (D x) +
              UniversalEnvelopingAlgebra.ι K (D y) * UniversalEnvelopingAlgebra.ι K x)
      abel

private def derivationLiftAlgHom (D : LieDerivation K L L) :
    U K L →ₐ[K] TrivSqZeroExt (U K L) (U K L) :=
  UniversalEnvelopingAlgebra.lift K (generatorWithDerivation D)

private theorem derivationLiftAlgHom_fst (D : LieDerivation K L L) (a : U K L) :
    (derivationLiftAlgHom D a).fst = a := by
  have h :
      (TrivSqZeroExt.fstHom K (U K L) (U K L)).comp (derivationLiftAlgHom D) =
        AlgHom.id K (U K L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [derivationLiftAlgHom, generatorWithDerivation]
    rfl
  exact DFunLike.congr_fun h a

/-- A Lie derivation extends to a linear endomorphism of the universal enveloping algebra. -/
def envelopingDerivation (D : LieDerivation K L L) : U K L →ₗ[K] U K L :=
  ((TrivSqZeroExt.sndHom (U K L) (U K L)).restrictScalars K).comp
    (derivationLiftAlgHom D).toLinearMap

/-- The extended derivation agrees with the given Lie derivation on the canonical generators. -/
@[simp]
theorem envelopingDerivation_ι (D : LieDerivation K L L) (x : L) :
    envelopingDerivation D (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x) := by
  simp [envelopingDerivation, derivationLiftAlgHom, generatorWithDerivation]
  rfl

/-- The extension of a Lie derivation satisfies the associative Leibniz rule. -/
theorem envelopingDerivation_mul (D : LieDerivation K L L) (a b : U K L) :
    envelopingDerivation D (a * b) =
      envelopingDerivation D a * b + a * envelopingDerivation D b := by
  change (derivationLiftAlgHom D (a * b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, derivationLiftAlgHom_fst,
    derivationLiftAlgHom_fst]
  simp [envelopingDerivation, add_comm]

private theorem leibnizMap_one_eq_zero (δ : U K L →ₗ[K] U K L)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) : δ 1 = 0 := by
  have h := hmul 1 1
  have h' := congrArg (fun z ↦ z - δ 1) h
  simpa using h'.symm

private def leibnizLiftAlgHom (δ : U K L →ₗ[K] U K L)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) :
    U K L →ₐ[K] TrivSqZeroExt (U K L) (U K L) where
  toFun a := (a, δ a)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [leibnizMap_one_eq_zero δ hmul]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change δ (a * b) = a * δ b + δ a * b
      rw [hmul]
      ac_rfl
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact δ.map_add a b
  commutes' c := by
    apply TrivSqZeroExt.ext
    · rfl
    · simp only [TrivSqZeroExt.snd_mk, TrivSqZeroExt.algebraMap_eq_inl',
        TrivSqZeroExt.snd_inl]
      calc
        δ (algebraMap K (U K L) c) = δ (c • (1 : U K L)) := by
          congr 1
          rw [Algebra.smul_def, mul_one]
        _ = c • δ 1 := δ.map_smul c 1
        _ = 0 := by rw [leibnizMap_one_eq_zero δ hmul, smul_zero]

private theorem envelopingDerivation_unique (D : LieDerivation K L L)
    (δ : U K L →ₗ[K] U K L)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hι : ∀ x, δ (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x)) :
    δ = envelopingDerivation D := by
  have hLift : leibnizLiftAlgHom δ hmul = derivationLiftAlgHom D := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    · simp [leibnizLiftAlgHom, derivationLiftAlgHom, generatorWithDerivation]
      rfl
    · simp [leibnizLiftAlgHom, derivationLiftAlgHom, generatorWithDerivation]
      exact hι x
  apply LinearMap.ext
  intro a
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hLift a)

/-- Extension of Lie derivations to the enveloping algebra is linear in the derivation. -/
def envelopingDerivationLinear :
    LieDerivation K L L →ₗ[K] Module.End K (U K L) where
  toFun := envelopingDerivation
  map_add' D E := by
    symm
    apply envelopingDerivation_unique (D + E)
    · intro a b
      simp only [LinearMap.add_apply, envelopingDerivation_mul]
      noncomm_ring
    · intro x
      change envelopingDerivation D (UniversalEnvelopingAlgebra.ι K x) +
        envelopingDerivation E (UniversalEnvelopingAlgebra.ι K x) =
          UniversalEnvelopingAlgebra.ι K (D x + E x)
      rw [envelopingDerivation_ι, envelopingDerivation_ι, map_add]
  map_smul' c D := by
    symm
    apply envelopingDerivation_unique (c • D)
    · intro a b
      simp only [LinearMap.smul_apply, envelopingDerivation_mul, smul_add,
        smul_mul_assoc, mul_smul_comm]
    · intro x
      change c • envelopingDerivation D (UniversalEnvelopingAlgebra.ι K x) =
        UniversalEnvelopingAlgebra.ι K (c • D x)
      rw [envelopingDerivation_ι, map_smul]

private theorem envelopingDerivation_commutator (D E : LieDerivation K L L) :
    ⁅envelopingDerivation D, envelopingDerivation E⁆ = envelopingDerivation ⁅D, E⁆ := by
  apply envelopingDerivation_unique ⁅D, E⁆
  · intro a b
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      LinearMap.sub_apply, LinearMap.comp_apply, envelopingDerivation_mul, map_add]
    noncomm_ring
  · intro x
    change
      envelopingDerivation D (envelopingDerivation E (UniversalEnvelopingAlgebra.ι K x)) -
          envelopingDerivation E (envelopingDerivation D (UniversalEnvelopingAlgebra.ι K x)) =
        UniversalEnvelopingAlgebra.ι K (D (E x) - E (D x))
    rw [envelopingDerivation_ι, envelopingDerivation_ι,
      envelopingDerivation_ι, envelopingDerivation_ι, map_sub]

/-- Lie derivations act on the universal enveloping algebra by extended derivations. -/
def envelopingDerivationLieHom :
    LieDerivation K L L →ₗ⁅K⁆ Module.End K (U K L) where
  toLinearMap := envelopingDerivationLinear
  map_lie' := by
    intro D E
    exact (envelopingDerivation_commutator D E).symm

/-- The enveloping derivation action, retaining the associative Leibniz law. -/
def envelopingAssociativeDerivationLieHom :
    LieDerivation K L L →ₗ⁅K⁆ Submission.AssociativeDerivation K (U K L) where
  toLinearMap :=
    { toFun := fun D ↦ ⟨envelopingDerivation D, envelopingDerivation_mul D⟩
      map_add' := by
        intro D E
        apply Subtype.ext
        exact envelopingDerivationLieHom.map_add D E
      map_smul' := by
        intro c D
        apply Subtype.ext
        exact envelopingDerivationLieHom.map_smul c D }
  map_lie' := by
    intro D E
    apply Subtype.ext
    exact envelopingDerivationLieHom.map_lie D E

private def envelopingDerivationPreservingLieHom
    (J : Submodule K (U K L))
    (hstable : ∀ D, Submission.AssociativeDerivation.Stable J
      (envelopingAssociativeDerivationLieHom D)) :
    LieDerivation K L L →ₗ⁅K⁆ Submission.AssociativeDerivation.preserving J where
  toLinearMap :=
    { toFun := fun D ↦ ⟨envelopingAssociativeDerivationLieHom D, hstable D⟩
      map_add' := by
        intro D E
        apply Subtype.ext
        exact envelopingAssociativeDerivationLieHom.map_add D E
      map_smul' := by
        intro c D
        apply Subtype.ext
        exact envelopingAssociativeDerivationLieHom.map_smul c D }
  map_lie' := by
    intro D E
    apply Subtype.ext
    exact envelopingAssociativeDerivationLieHom.map_lie D E

/-- A family of enveloping derivations preserving `J` descends to a Lie action on `U/J`. -/
def descendedEnvelopingDerivationLieHom
    (J : Submodule K (U K L))
    (hstable : ∀ D, Submission.AssociativeDerivation.Stable J
      (envelopingAssociativeDerivationLieHom D)) :
    LieDerivation K L L →ₗ⁅K⁆ Module.End K (U K L ⧸ J) :=
  (Submission.AssociativeDerivation.descendedLieHom J).comp
    (envelopingDerivationPreservingLieHom J hstable)

@[simp]
theorem descendedEnvelopingDerivationLieHom_mk_ι
    (J : Submodule K (U K L))
    (hstable : ∀ D, Submission.AssociativeDerivation.Stable J
      (envelopingAssociativeDerivationLieHom D))
    (D : LieDerivation K L L) (x : L) :
    descendedEnvelopingDerivationLieHom J hstable D
        (Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K x)) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K (D x)) := by
  change Submodule.Quotient.mk
    (envelopingDerivation D (UniversalEnvelopingAlgebra.ι K x)) = _
  rw [envelopingDerivation_ι]

/-- Descended enveloping derivations retain commutator compatibility. -/
theorem descendedEnvelopingDerivationLieHom_commutator
    (J : Submodule K (U K L))
    (hstable : ∀ D, Submission.AssociativeDerivation.Stable J
      (envelopingAssociativeDerivationLieHom D))
    (D E : LieDerivation K L L) :
    ⁅descendedEnvelopingDerivationLieHom J hstable D,
        descendedEnvelopingDerivationLieHom J hstable E⁆ =
      descendedEnvelopingDerivationLieHom J hstable ⁅D, E⁆ :=
  (descendedEnvelopingDerivationLieHom J hstable).map_lie D E |>.symm

@[simp]
theorem wordWeight_append {ι : Type*} (weight : ι → ℕ) (left right : List ι) :
    wordWeight weight (left ++ right) = wordWeight weight left + wordWeight weight right := by
  simp [wordWeight]

/-- A basis monomial belongs to the filtration at its own weight. -/
theorem pbwMonomial_mem_weightedWordGE {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) (word : List ι) :
    pbwMonomial b word ∈ weightedWordGE b weight (wordWeight weight word) :=
  Submodule.subset_span ⟨⟨word, le_rfl⟩, rfl⟩

/-- Increasing the required word weight shrinks the unordered filtration. -/
theorem weightedWordGE_antitone {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) : Antitone (weightedWordGE b weight) := by
  intro low high hle
  apply Submodule.span_mono
  rintro _ ⟨⟨word, hword⟩, rfl⟩
  exact ⟨⟨word, hle.trans hword⟩, rfl⟩

/-- Multiplication adds lower bounds in the unordered word filtration. -/
theorem weightedWordGE_mul_mem {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) {leftWeight rightWeight : ℕ} {a c : U K L}
    (ha : a ∈ weightedWordGE b weight leftWeight)
    (hc : c ∈ weightedWordGE b weight rightWeight) :
    a * c ∈ weightedWordGE b weight (leftWeight + rightWeight) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨⟨left, hleft⟩, rfl⟩
      induction hc using Submodule.span_induction with
      | mem c hc =>
          rcases hc with ⟨⟨right, hright⟩, rfl⟩
          rw [← pbwMonomial_append]
          apply Submodule.subset_span
          exact ⟨⟨left ++ right, by simp only [wordWeight_append]; omega⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
          simpa [mul_add] using (weightedWordGE b weight (leftWeight + rightWeight)).add_mem hx hy
      | smul r x _ hx =>
          simpa [mul_smul_comm] using
            (weightedWordGE b weight (leftWeight + rightWeight)).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy =>
      simpa [add_mul] using (weightedWordGE b weight (leftWeight + rightWeight)).add_mem hx hy
  | smul r x _ hx =>
      simpa [smul_mul_assoc] using
        (weightedWordGE b weight (leftWeight + rightWeight)).smul_mem r hx

@[simp]
theorem weightedWordGE_zero_eq_top {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) : weightedWordGE b weight 0 = ⊤ := by
  rw [← allPBWMonomialSpan_eq_top b]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨word, rfl⟩
    exact ⟨word.1, rfl⟩
  · apply Submodule.span_mono
    rintro _ ⟨word, rfl⟩
    exact ⟨⟨word, Nat.zero_le _⟩, rfl⟩

/-- The unordered weighted tail is stable under multiplication on the left. -/
theorem weightedWordTail_mul_left {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ)
    (a c : U K L) (hc : c ∈ weightedWordTail b weight bound) :
    a * c ∈ weightedWordTail b weight bound := by
  have ha : a ∈ weightedWordGE b weight 0 := by
    rw [weightedWordGE_zero_eq_top]
    trivial
  simpa [weightedWordTail] using weightedWordGE_mul_mem b weight ha hc

/-- The unordered weighted tail is stable under multiplication on the right. -/
theorem weightedWordTail_mul_right {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (bound : ℕ)
    (a c : U K L) (ha : a ∈ weightedWordTail b weight bound) :
    a * c ∈ weightedWordTail b weight bound := by
  have hc : c ∈ weightedWordGE b weight 0 := by
    rw [weightedWordGE_zero_eq_top]
    trivial
  simpa [weightedWordTail] using weightedWordGE_mul_mem b weight ha hc

/-- Every canonical generator has uniform word weight one. -/
theorem iota_mem_weightedWordGE_one {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (x : L) :
    UniversalEnvelopingAlgebra.ι K x ∈ weightedWordGE b (fun _ => 1) 1 := by
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply (weightedWordGE b (fun _ => 1) 1).smul_mem
  simpa [pbwMonomial, wordWeight] using
    (pbwMonomial_mem_weightedWordGE b (fun _ => 1) [i])

/-- Taking powers multiplies a lower word-weight bound. -/
theorem weightedWordGE_pow_mem {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) {minimum : ℕ}
    {a : U K L} (ha : a ∈ weightedWordGE b weight minimum) (power : ℕ) :
    a ^ power ∈ weightedWordGE b weight (power * minimum) := by
  induction power with
  | zero =>
      simp only [pow_zero, Nat.zero_mul]
      rw [weightedWordGE_zero_eq_top]
      trivial
  | succ power ih =>
      rw [pow_succ, Nat.succ_mul]
      exact weightedWordGE_mul_mem b weight ih ha

/-- A fixed power of every canonical generator belongs to a uniform word tail. -/
theorem iota_pow_mem_weightedWordTail {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (bound : ℕ) (x : L) :
    (UniversalEnvelopingAlgebra.ι K x) ^ (bound + 1) ∈
      weightedWordTail b (fun _ => 1) bound := by
  simpa [weightedWordTail] using
    (weightedWordGE_pow_mem b (fun _ => 1) (iota_mem_weightedWordGE_one b x) (bound + 1))

/-- A derivation does not lower weight when this holds on basis generators. -/
def DerivationWeightCompatible {ι : Type*} (b : Module.Basis ι K L)
    (weight : ι → ℕ) (D : LieDerivation K L L) : Prop :=
  ∀ i j, b.repr (D (b i)) j ≠ 0 → weight i ≤ weight j

private theorem envelopingDerivation_basis_mem_weightedWordGE {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (D : LieDerivation K L L)
    (hD : DerivationWeightCompatible b weight D) (i : ι) :
    envelopingDerivation D (UniversalEnvelopingAlgebra.ι K (b i)) ∈
      weightedWordGE b weight (weight i) := by
  rw [envelopingDerivation_ι, ← b.sum_repr (D (b i)), map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  by_cases hcoeff : b.repr (D (b i)) j = 0
  · simp [hcoeff]
  · apply (weightedWordGE b weight (weight i)).smul_mem
    apply Submodule.subset_span
    exact ⟨⟨[j], by simpa [wordWeight] using hD i j hcoeff⟩, by simp [pbwMonomial]⟩

/-- The extended derivation of a monomial lies in filtration degree at least its input degree. -/
theorem envelopingDerivation_pbwMonomial_mem {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (D : LieDerivation K L L)
    (hD : DerivationWeightCompatible b weight D) (word : List ι) :
    envelopingDerivation D (pbwMonomial b word) ∈
      weightedWordGE b weight (wordWeight weight word) := by
  induction word with
  | nil =>
      simp only [pbwMonomial, List.map_nil, List.prod_nil]
      rw [leibnizMap_one_eq_zero (envelopingDerivation D) (envelopingDerivation_mul D)]
      exact Submodule.zero_mem _
  | cons i word ih =>
      rw [show pbwMonomial b (i :: word) =
          UniversalEnvelopingAlgebra.ι K (b i) * pbwMonomial b word by
        simp [pbwMonomial], envelopingDerivation_mul]
      change _ ∈ weightedWordGE b weight (weight i + wordWeight weight word)
      apply (weightedWordGE b weight (weight i + wordWeight weight word)).add_mem
      · exact weightedWordGE_mul_mem b weight
          (envelopingDerivation_basis_mem_weightedWordGE b weight D hD i)
          (pbwMonomial_mem_weightedWordGE b weight word)
      · exact weightedWordGE_mul_mem b weight
          (by simpa [pbwMonomial, wordWeight] using
            (pbwMonomial_mem_weightedWordGE b weight [i])) ih

/-- Extended derivations compatible with generator weights preserve every weighted tail. -/
theorem envelopingDerivation_weightedWordTail_mem {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (weight : ι → ℕ) (D : LieDerivation K L L)
    (hD : DerivationWeightCompatible b weight D) (bound : ℕ) {a : U K L}
    (ha : a ∈ weightedWordTail b weight bound) :
    envelopingDerivation D a ∈ weightedWordTail b weight bound := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨⟨word, hword⟩, rfl⟩
      apply Submodule.span_mono (s := Set.range fun tailWord :
        { tailWord : List ι // wordWeight weight word ≤ wordWeight weight tailWord } ↦
          pbwMonomial b tailWord.1)
      · rintro _ ⟨tailWord, rfl⟩
        exact ⟨⟨tailWord.1, hword.trans tailWord.2⟩, rfl⟩
      · exact envelopingDerivation_pbwMonomial_mem b weight D hD word
  | zero => simp
  | add x y _ _ hx hy => simpa using (weightedWordTail b weight bound).add_mem hx hy
  | smul r x _ hx => simpa using (weightedWordTail b weight bound).smul_mem r hx

/-- A generator obtained by repeatedly applying a derivation to a basis vector. -/
noncomputable def iteratedDerivationGenerator {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ) (index : ι × Fin exponent) : L :=
  (D.toLinearMap ^ index.2.1) (b index.1)

/-- The weight of a word in iterated derivation generators. -/
def iteratedDerivationWordWeight {ι : Type*} {exponent : ℕ}
    (word : List (ι × Fin exponent)) : ℕ :=
  wordWeight (fun index ↦ index.2.1 + 1) word

/-- The enveloping-algebra monomial attached to iterated derivation generators. -/
noncomputable def iteratedDerivationMonomial {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ)
    (word : List (ι × Fin exponent)) : U K L :=
  (word.map fun index ↦ UniversalEnvelopingAlgebra.ι K
    (iteratedDerivationGenerator b D exponent index)).prod

/-- The filtration spanned by words of at least a given iterated-derivation weight. -/
noncomputable def iteratedDerivationWordGE {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent minimum : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word :
    { word : List (ι × Fin exponent) // minimum ≤ iteratedDerivationWordWeight word } ↦
      iteratedDerivationMonomial b D exponent word.1)

@[simp]
theorem iteratedDerivationMonomial_append {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ)
    (left right : List (ι × Fin exponent)) :
    iteratedDerivationMonomial b D exponent (left ++ right) =
      iteratedDerivationMonomial b D exponent left *
        iteratedDerivationMonomial b D exponent right := by
  simp [iteratedDerivationMonomial]

@[simp]
theorem iteratedDerivationWordWeight_append {ι : Type*} {exponent : ℕ}
    (left right : List (ι × Fin exponent)) :
    iteratedDerivationWordWeight (left ++ right) =
      iteratedDerivationWordWeight left + iteratedDerivationWordWeight right := by
  simp [iteratedDerivationWordWeight, wordWeight_append]

/-- An iterated-derivation monomial belongs to the filtration at its own weight. -/
theorem iteratedDerivationMonomial_mem {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ) (word : List (ι × Fin exponent)) :
    iteratedDerivationMonomial b D exponent word ∈
      iteratedDerivationWordGE b D exponent (iteratedDerivationWordWeight word) :=
  Submodule.subset_span ⟨⟨word, le_rfl⟩, rfl⟩

/-- Increasing the required iterated-derivation weight shrinks the filtration. -/
theorem iteratedDerivationWordGE_antitone {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ) :
    Antitone (iteratedDerivationWordGE b D exponent) := by
  intro low high hle
  apply Submodule.span_mono
  rintro _ ⟨⟨word, hword⟩, rfl⟩
  exact ⟨⟨word, hle.trans hword⟩, rfl⟩

/-- Multiplication adds lower bounds in the iterated-derivation filtration. -/
theorem iteratedDerivationWordGE_mul_mem {ι : Type*} (b : Module.Basis ι K L)
    (D : LieDerivation K L L) (exponent : ℕ) {leftWeight rightWeight : ℕ}
    {a c : U K L} (ha : a ∈ iteratedDerivationWordGE b D exponent leftWeight)
    (hc : c ∈ iteratedDerivationWordGE b D exponent rightWeight) :
    a * c ∈ iteratedDerivationWordGE b D exponent (leftWeight + rightWeight) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨⟨left, hleft⟩, rfl⟩
      induction hc using Submodule.span_induction with
      | mem c hc =>
          rcases hc with ⟨⟨right, hright⟩, rfl⟩
          rw [← iteratedDerivationMonomial_append]
          apply Submodule.subset_span
          exact ⟨⟨left ++ right, by simp only [iteratedDerivationWordWeight_append]; omega⟩,
            rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
          simpa [mul_add] using
            (iteratedDerivationWordGE b D exponent
              (leftWeight + rightWeight)).add_mem hx hy
      | smul r x _ hx =>
          simpa [mul_smul_comm] using
            (iteratedDerivationWordGE b D exponent
              (leftWeight + rightWeight)).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy =>
      simpa [add_mul] using
        (iteratedDerivationWordGE b D exponent
          (leftWeight + rightWeight)).add_mem hx hy
  | smul r x _ hx =>
      simpa [smul_mul_assoc] using
        (iteratedDerivationWordGE b D exponent
          (leftWeight + rightWeight)).smul_mem r hx

/-- Ordinary basis words embed into the iterated-derivation filtration through zeroth iterates. -/
theorem weightedWordGE_le_iteratedDerivationWordGE {ι : Type*}
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent minimum : ℕ}
    (hpositive : 0 < exponent) :
    weightedWordGE b (fun _ ↦ 1) minimum ≤
      iteratedDerivationWordGE b D exponent minimum := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨word, hword⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨word.map (fun i ↦ (i, ⟨0, hpositive⟩)), ?_⟩, ?_⟩
  · have hweight :
        iteratedDerivationWordWeight
            (word.map (fun i ↦ (i, ⟨0, hpositive⟩))) =
          wordWeight (fun _ : ι ↦ 1) word := by
      clear hword
      induction word with
      | nil => simp [iteratedDerivationWordWeight, wordWeight]
      | cons i word ih =>
          simp only [List.map_cons]
          change 1 + iteratedDerivationWordWeight
              (word.map (fun j ↦ (j, ⟨0, hpositive⟩))) =
            1 + wordWeight (fun _ : ι ↦ 1) word
          rw [ih]
    rwa [hweight]
  · change iteratedDerivationMonomial b D exponent
        (word.map (fun i ↦ (i, ⟨0, hpositive⟩))) = pbwMonomial b word
    clear hword
    induction word with
    | nil => simp [iteratedDerivationMonomial, pbwMonomial]
    | cons i word ih =>
        simp only [List.map_cons]
        change UniversalEnvelopingAlgebra.ι K
              ((D.toLinearMap ^ (0 : ℕ)) (b i)) *
              iteratedDerivationMonomial b D exponent
                (word.map (fun j ↦ (j, ⟨0, hpositive⟩))) =
            UniversalEnvelopingAlgebra.ι K (b i) * pbwMonomial b word
        rw [pow_zero]
        change UniversalEnvelopingAlgebra.ι K (b i) *
              iteratedDerivationMonomial b D exponent
                (word.map (fun j ↦ (j, ⟨0, hpositive⟩))) =
            UniversalEnvelopingAlgebra.ι K (b i) * pbwMonomial b word
        rw [ih]

/-- Every element belongs to filtration degree zero when the exponent is positive. -/
theorem iteratedDerivationWordGE_zero_eq_top {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent : ℕ}
    (hpositive : 0 < exponent) : iteratedDerivationWordGE b D exponent 0 = ⊤ := by
  apply top_unique
  rw [← weightedWordGE_zero_eq_top b (fun _ : ι ↦ 1)]
  exact weightedWordGE_le_iteratedDerivationWordGE b D hpositive

/-- A derivation raises the iterated-derivation weight of a generator. -/
private theorem envelopingDerivation_iteratedGenerator_mem {ι : Type*}
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent : ℕ}
    (hpower : D.toLinearMap ^ exponent = 0) (index : ι × Fin exponent) :
    envelopingDerivation D (UniversalEnvelopingAlgebra.ι K
      (iteratedDerivationGenerator b D exponent index)) ∈
      iteratedDerivationWordGE b D exponent (index.2.1 + 2) := by
  by_cases hnext : index.2.1 + 1 < exponent
  · let nextIndex : ι × Fin exponent := ⟨index.1, ⟨index.2.1 + 1, hnext⟩⟩
    have hgenerator :
        D (iteratedDerivationGenerator b D exponent index) =
          iteratedDerivationGenerator b D exponent nextIndex := by
      simp only [iteratedDerivationGenerator, nextIndex]
      rw [pow_succ', Module.End.mul_apply]
      rfl
    rw [envelopingDerivation_ι, hgenerator]
    simpa [iteratedDerivationWordWeight, wordWeight, nextIndex,
      iteratedDerivationMonomial] using
        (iteratedDerivationMonomial_mem b D exponent [nextIndex])
  · have hlast : index.2.1 + 1 = exponent := by omega
    have hzero : D (iteratedDerivationGenerator b D exponent index) = 0 := by
      calc
        D (iteratedDerivationGenerator b D exponent index) =
            (D.toLinearMap ^ (index.2.1 + 1)) (b index.1) := by
              simp only [iteratedDerivationGenerator]
              rw [pow_succ', Module.End.mul_apply]
              rfl
        _ = 0 := by rw [hlast, hpower, LinearMap.zero_apply]
    rw [envelopingDerivation_ι, hzero, map_zero]
    exact Submodule.zero_mem _

/-- Extending a nilpotent derivation raises the weight of every monomial. -/
theorem envelopingDerivation_iteratedDerivationMonomial_mem {ι : Type*}
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent : ℕ}
    (hpower : D.toLinearMap ^ exponent = 0) (word : List (ι × Fin exponent)) :
    envelopingDerivation D (iteratedDerivationMonomial b D exponent word) ∈
      iteratedDerivationWordGE b D exponent
        (iteratedDerivationWordWeight word + 1) := by
  induction word with
  | nil =>
      simp only [iteratedDerivationMonomial, List.map_nil, List.prod_nil]
      rw [leibnizMap_one_eq_zero (envelopingDerivation D) (envelopingDerivation_mul D)]
      exact Submodule.zero_mem _
  | cons index word ih =>
      rw [show iteratedDerivationMonomial b D exponent (index :: word) =
          UniversalEnvelopingAlgebra.ι K
              (iteratedDerivationGenerator b D exponent index) *
            iteratedDerivationMonomial b D exponent word by
        simp [iteratedDerivationMonomial], envelopingDerivation_mul]
      change _ ∈ iteratedDerivationWordGE b D exponent
        ((index.2.1 + 1) + iteratedDerivationWordWeight word + 1)
      apply (iteratedDerivationWordGE b D exponent _).add_mem
      · have hterm := iteratedDerivationWordGE_mul_mem b D exponent
          (envelopingDerivation_iteratedGenerator_mem b D hpower index)
          (iteratedDerivationMonomial_mem b D exponent word)
        have heq : index.2.1 + 2 + iteratedDerivationWordWeight word =
            (index.2.1 + 1) + iteratedDerivationWordWeight word + 1 := by omega
        rwa [heq] at hterm
      · have hterm := iteratedDerivationWordGE_mul_mem b D exponent
          (iteratedDerivationMonomial_mem b D exponent [index]) ih
        have heq : iteratedDerivationWordWeight ([index] : List (ι × Fin exponent)) +
              (iteratedDerivationWordWeight word + 1) =
            (index.2.1 + 1) + iteratedDerivationWordWeight word + 1 := by
          simp [iteratedDerivationWordWeight, wordWeight]
          omega
        rw [← heq]
        simpa [iteratedDerivationMonomial] using hterm

/-- Extending a nilpotent derivation raises the whole filtration by one. -/
theorem envelopingDerivation_iteratedDerivationWordGE_mem {ι : Type*}
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent minimum : ℕ}
    (hpower : D.toLinearMap ^ exponent = 0) {a : U K L}
    (ha : a ∈ iteratedDerivationWordGE b D exponent minimum) :
    envelopingDerivation D a ∈
      iteratedDerivationWordGE b D exponent (minimum + 1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨⟨word, hword⟩, rfl⟩
      exact (iteratedDerivationWordGE_antitone b D exponent
        (Nat.add_le_add_right hword 1))
          (envelopingDerivation_iteratedDerivationMonomial_mem b D hpower word)
  | zero => simp
  | add x y _ _ hx hy =>
      simpa using (iteratedDerivationWordGE b D exponent (minimum + 1)).add_mem hx hy
  | smul r x _ hx =>
      simpa using (iteratedDerivationWordGE b D exponent (minimum + 1)).smul_mem r hx

/-- Left multiplication plus a nilpotent extended derivation raises the filtration by one. -/
theorem affineEnvelopingOperator_mem_succ {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (D : LieDerivation K L L) {exponent minimum : ℕ}
    (hpositive : 0 < exponent) (hpower : D.toLinearMap ^ exponent = 0) (x : L) {a : U K L}
    (ha : a ∈ iteratedDerivationWordGE b D exponent minimum) :
    UniversalEnvelopingAlgebra.ι K x * a + envelopingDerivation D a ∈
      iteratedDerivationWordGE b D exponent (minimum + 1) := by
  apply (iteratedDerivationWordGE b D exponent (minimum + 1)).add_mem
  · simpa [Nat.add_comm] using iteratedDerivationWordGE_mul_mem b D exponent
      (weightedWordGE_le_iteratedDerivationWordGE b D hpositive
        (iota_mem_weightedWordGE_one b x)) ha
  · exact envelopingDerivation_iteratedDerivationWordGE_mem b D hpower ha

private theorem iteratedDerivationWordWeight_le_mul_length {ι : Type*}
    {exponent : ℕ} (word : List (ι × Fin exponent)) :
    iteratedDerivationWordWeight word ≤ exponent * word.length := by
  induction word with
  | nil => simp [iteratedDerivationWordWeight, wordWeight]
  | cons index word ih =>
      change index.2.1 + 1 + iteratedDerivationWordWeight word ≤
        exponent * (word.length + 1)
      have hindex : index.2.1 + 1 ≤ exponent := index.2.2
      simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hindex ih

private theorem iteratedDerivationMonomial_mem_wordLength {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (D : LieDerivation K L L) (exponent : ℕ)
    (word : List (ι × Fin exponent)) :
    iteratedDerivationMonomial b D exponent word ∈
      weightedWordGE b (fun _ ↦ 1) word.length := by
  induction word with
  | nil =>
      simp [iteratedDerivationMonomial, weightedWordGE_zero_eq_top]
  | cons index word ih =>
      rw [show iteratedDerivationMonomial b D exponent (index :: word) =
          UniversalEnvelopingAlgebra.ι K
              (iteratedDerivationGenerator b D exponent index) *
            iteratedDerivationMonomial b D exponent word by
        simp [iteratedDerivationMonomial]]
      simpa [Nat.add_comm] using weightedWordGE_mul_mem b (fun _ ↦ 1)
        (iota_mem_weightedWordGE_one b
          (iteratedDerivationGenerator b D exponent index)) ih

/-- Above the product of the derivation exponent and word bound, the iterated-derivation
filtration lies in the ordinary uniform word tail. -/
theorem iteratedDerivationWordGE_le_weightedWordTail {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (D : LieDerivation K L L) (exponent bound : ℕ) :
    iteratedDerivationWordGE b D exponent (exponent * bound + 1) ≤
      weightedWordTail b (fun _ ↦ 1) bound := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨word, hword⟩, rfl⟩
  have hlength : bound < word.length := by
    have hweight := iteratedDerivationWordWeight_le_mul_length word
    by_contra hnot
    have hmul : exponent * word.length ≤ exponent * bound :=
      Nat.mul_le_mul_left exponent (Nat.le_of_not_gt hnot)
    omega
  exact weightedWordGE_antitone b (fun _ ↦ 1) (Nat.succ_le_iff.mpr hlength)
    (iteratedDerivationMonomial_mem_wordLength b D exponent word)

end Submission.UniversalEnvelopingPBW
