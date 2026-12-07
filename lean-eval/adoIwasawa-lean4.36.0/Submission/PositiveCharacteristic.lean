import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.LinearAlgebra.Dimension.Finite
import Submission.AssociativeDerivation
import Submission.UniversalEnvelopingPBW

namespace Submission.PositiveCharacteristic

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev U (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

section LinearizedRelation

variable [FiniteDimensional K L]

/-- A monic relation among the strictly positive `p`-powers of an endomorphism. -/
structure LinearizedRelation (p : ℕ) (T : Module.End K L) where
  degree : ℕ
  coeff : Fin degree → K
  relation : T ^ (p ^ (degree + 1)) =
    ∑ j : Fin degree, coeff j • T ^ (p ^ (j.1 + 1))

private theorem finsupp_sum_eq_sum_range_to_max {p : ℕ} (T : Module.End K L)
    (relation : ℕ →₀ K) (hrelation : relation ≠ 0) :
    let degree := relation.support.max' (Finsupp.support_nonempty_iff.mpr hrelation)
    relation.sum (fun n c ↦ c • T ^ (p ^ (n + 1))) =
      ∑ n ∈ Finset.range (degree + 1), relation n • T ^ (p ^ (n + 1)) := by
  classical
  dsimp
  rw [Finsupp.sum]
  apply Finset.sum_subset
  · intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_iff.mpr
      (Finset.le_max' relation.support n hn)
  · intro n _ hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_smul]

/-- Every endomorphism of a finite-dimensional space satisfies a monic linearized relation
whose exponents are `p, p², ...`. -/
noncomputable def existsLinearizedRelation (p : ℕ) (T : Module.End K L) :
    LinearizedRelation p T := by
  let powers : ℕ → Module.End K L := fun n ↦ T ^ (p ^ (n + 1))
  have hdependent : ¬LinearIndependent K powers :=
    Module.Finite.not_linearIndependent_of_infinite powers
  let existence := not_linearIndependent_iff_finsupp.mp hdependent
  let relation := Classical.choose existence
  have relation_spec := Classical.choose_spec existence
  have hsum : relation.sum (fun n c ↦ c • powers n) = 0 := relation_spec.1
  have hrelation : relation ≠ 0 := relation_spec.2
  have hsupport : relation.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr hrelation
  let degree := relation.support.max' hsupport
  have hdegreeMem : degree ∈ relation.support := Finset.max'_mem relation.support hsupport
  have hleading : relation degree ≠ 0 := Finsupp.mem_support_iff.mp hdegreeMem
  have hsumRange :
      ∑ n ∈ Finset.range (degree + 1), relation n • T ^ (p ^ (n + 1)) = 0 := by
    rw [← finsupp_sum_eq_sum_range_to_max T relation hrelation]
    exact hsum
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hsumRange
  refine
    { degree := degree
      coeff := fun j ↦ -(relation degree)⁻¹ * relation j.1
      relation := ?_ }
  have hlead : relation degree • T ^ (p ^ (degree + 1)) =
      -∑ j : Fin degree, relation j.1 • T ^ (p ^ (j.1 + 1)) := by
    exact eq_neg_of_add_eq_zero_right hsumRange
  calc
    T ^ (p ^ (degree + 1)) =
        (relation degree)⁻¹ • (relation degree • T ^ (p ^ (degree + 1))) := by
          rw [smul_smul, inv_mul_cancel₀ hleading, one_smul]
    _ = (relation degree)⁻¹ •
        (-∑ j : Fin degree, relation j.1 • T ^ (p ^ (j.1 + 1))) := by rw [hlead]
    _ = ∑ j : Fin degree,
        (-(relation degree)⁻¹ * relation j.1) • T ^ (p ^ (j.1 + 1)) := by
          simp [Finset.smul_sum, smul_smul]

end LinearizedRelation

section CommutatorPowers

variable {A : Type u} [Ring A] [Algebra K A]

private def leftMulEnd (a : A) : Module.End K A where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' := by
    intro c x
    exact Algebra.mul_smul_comm c a x

private def rightMulEnd (a : A) : Module.End K A where
  toFun x := x * a
  map_add' := fun x y ↦ add_mul x y a
  map_smul' := by
    intro c x
    exact Algebra.smul_mul_assoc c x a

private theorem leftMulEnd_commute_rightMulEnd (a : A) :
    Commute (leftMulEnd (K := K) a) (rightMulEnd (K := K) a) := by
  show leftMulEnd (K := K) a * rightMulEnd (K := K) a =
    rightMulEnd (K := K) a * leftMulEnd (K := K) a
  ext x
  simp [leftMulEnd, rightMulEnd, mul_assoc]

private theorem leftMulEnd_pow (a : A) (n : ℕ) :
    leftMulEnd (K := K) a ^ n = leftMulEnd (K := K) (a ^ n) := by
  induction n with
  | zero =>
      ext x
      simp [leftMulEnd]
  | succ n ih =>
      rw [pow_succ, ih]
      ext x
      change a ^ n * (a * x) = a ^ (n + 1) * x
      rw [pow_succ, mul_assoc]

private theorem rightMulEnd_pow (a : A) (n : ℕ) :
    rightMulEnd (K := K) a ^ n = rightMulEnd (K := K) (a ^ n) := by
  induction n with
  | zero =>
      ext x
      simp [rightMulEnd]
  | succ n ih =>
      rw [pow_succ, ih]
      ext x
      simp [rightMulEnd, pow_succ', mul_assoc]

private theorem ad_eq_leftMulEnd_sub_rightMulEnd (a : A) :
    LieAlgebra.ad K A a = leftMulEnd (K := K) a - rightMulEnd (K := K) a := by
  ext x
  rfl

/-- In characteristic `p`, the `p^n`th iterate of an inner derivation is inner by the
`p^n`th power. -/
theorem ad_pow_primePower {p : ℕ} [Fact p.Prime] [CharP K p]
    (a : A) (n : ℕ) :
    (LieAlgebra.ad K A a) ^ (p ^ n) = LieAlgebra.ad K A (a ^ (p ^ n)) := by
  by_cases hA : Subsingleton A
  · letI := hA
    exact Subsingleton.elim _ _
  letI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  letI : CharP (Module.End K A) p :=
    Module.charP_end ⟨1, by simp⟩
  rw [ad_eq_leftMulEnd_sub_rightMulEnd]
  rw [sub_pow_char_pow_of_commute p n (leftMulEnd_commute_rightMulEnd (K := K) a)]
  rw [leftMulEnd_pow, rightMulEnd_pow, ← ad_eq_leftMulEnd_sub_rightMulEnd]

private theorem ad_iota_pow_apply {x y : L} (n : ℕ) :
    ((LieAlgebra.ad K (U K L) (UniversalEnvelopingAlgebra.ι K x)) ^ n)
        (UniversalEnvelopingAlgebra.ι K y) =
      UniversalEnvelopingAlgebra.ι K (((LieAlgebra.ad K L x) ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      rw [ih]
      exact (LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) x
        (((LieAlgebra.ad K L x) ^ n) y)).symm

/-- The commutator with a `p`-power in the enveloping algebra is the corresponding
`p`-power of the adjoint operator. -/
theorem lie_iota_primePower {p : ℕ} [Fact p.Prime] [CharP K p]
    (x y : L) (n : ℕ) :
    ⁅(UniversalEnvelopingAlgebra.ι K x) ^ (p ^ n),
        UniversalEnvelopingAlgebra.ι K y⁆ =
      UniversalEnvelopingAlgebra.ι K (((LieAlgebra.ad K L x) ^ (p ^ n)) y) := by
  rw [← ad_iota_pow_apply (K := K) (x := x) (y := y) (p ^ n)]
  rw [ad_pow_primePower (K := K) (UniversalEnvelopingAlgebra.ι K x) n]
  rfl

end CommutatorPowers

section CentralRelations

variable [FiniteDimensional K L]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable {ι : Type*}

/-- The enveloping-algebra element attached to a linearized adjoint relation. -/
noncomputable def relationElement (x : L)
    (relation : LinearizedRelation p (LieAlgebra.ad K L x)) : U K L :=
  (UniversalEnvelopingAlgebra.ι K x) ^ (p ^ (relation.degree + 1)) -
    ∑ j : Fin relation.degree,
      relation.coeff j •
        (UniversalEnvelopingAlgebra.ι K x) ^ (p ^ (j.1 + 1))

/-- A relation element commutes with every canonical Lie generator. -/
theorem relationElement_lie_iota (x y : L)
    (relation : LinearizedRelation p (LieAlgebra.ad K L x)) :
    ⁅relationElement x relation, UniversalEnvelopingAlgebra.ι K y⁆ = 0 := by
  have hrelation := LinearMap.congr_fun relation.relation y
  have hrelation' :
      ((LieAlgebra.ad K L x) ^ (p ^ (relation.degree + 1))) y =
        ∑ j : Fin relation.degree,
          relation.coeff j • ((LieAlgebra.ad K L x) ^ (p ^ (j.1 + 1))) y := by
    simpa using hrelation
  have hmapped := congrArg (UniversalEnvelopingAlgebra.ι K) hrelation'
  rw [relationElement, sub_lie, lie_iota_primePower, sub_eq_zero]
  simp_rw [sum_lie, smul_lie, lie_iota_primePower]
  simpa only [map_sum, map_smul] using hmapped

private theorem relationElement_lie_pbwMonomial {ι : Type*}
    (b : Module.Basis ι K L) (x : L)
    (relation : LinearizedRelation p (LieAlgebra.ad K L x)) (word : List ι) :
    ⁅relationElement x relation,
        UniversalEnvelopingPBW.pbwMonomial b word⁆ = 0 := by
  induction word with
  | nil => simp [UniversalEnvelopingPBW.pbwMonomial,
      LieRing.of_associative_ring_bracket]
  | cons i word ih =>
      rw [show UniversalEnvelopingPBW.pbwMonomial b (i :: word) =
          UniversalEnvelopingAlgebra.ι K (b i) *
            UniversalEnvelopingPBW.pbwMonomial b word by
        simp [UniversalEnvelopingPBW.pbwMonomial]]
      have hgen := relationElement_lie_iota (p := p) x (b i) relation
      simp only [LieRing.of_associative_ring_bracket] at hgen ih
      change relationElement x relation *
          (UniversalEnvelopingAlgebra.ι K (b i) *
            UniversalEnvelopingPBW.pbwMonomial b word) -
        (UniversalEnvelopingAlgebra.ι K (b i) *
            UniversalEnvelopingPBW.pbwMonomial b word) *
          relationElement x relation = 0
      have hgen' := sub_eq_zero.mp hgen
      have ih' := sub_eq_zero.mp ih
      calc
        relationElement x relation *
              (UniversalEnvelopingAlgebra.ι K (b i) *
                UniversalEnvelopingPBW.pbwMonomial b word) -
            (UniversalEnvelopingAlgebra.ι K (b i) *
                UniversalEnvelopingPBW.pbwMonomial b word) *
              relationElement x relation =
            (relationElement x relation * UniversalEnvelopingAlgebra.ι K (b i)) *
                UniversalEnvelopingPBW.pbwMonomial b word -
              UniversalEnvelopingAlgebra.ι K (b i) *
                (UniversalEnvelopingPBW.pbwMonomial b word * relationElement x relation) := by
                  rw [mul_assoc, mul_assoc]
        _ = (UniversalEnvelopingAlgebra.ι K (b i) * relationElement x relation) *
                UniversalEnvelopingPBW.pbwMonomial b word -
              UniversalEnvelopingAlgebra.ι K (b i) *
                (relationElement x relation * UniversalEnvelopingPBW.pbwMonomial b word) := by
                  rw [hgen', ih']
        _ = 0 := by rw [mul_assoc, sub_self]

/-- A relation element is central in the enveloping algebra. -/
theorem relationElement_lie [Fintype ι] (b : Module.Basis ι K L) (x : L)
    (relation : LinearizedRelation p (LieAlgebra.ad K L x)) (a : U K L) :
    ⁅relationElement x relation, a⁆ = 0 := by
  have ha : a ∈ UniversalEnvelopingPBW.allPBWMonomialSpan b := by
    rw [UniversalEnvelopingPBW.allPBWMonomialSpan_eq_top]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨word, rfl⟩
      exact relationElement_lie_pbwMonomial b x relation word
  | zero => simp
  | add a c _ _ ha hc => simpa [lie_add, ha, hc]
  | smul c a _ ha => simpa [lie_smul, ha]

/-- Relation elements commute multiplicatively with every enveloping-algebra element. -/
theorem relationElement_commute [Fintype ι] (b : Module.Basis ι K L) (x : L)
    (relation : LinearizedRelation p (LieAlgebra.ad K L x)) (a : U K L) :
    Commute (relationElement x relation) a := by
  rw [commute_iff_lie_eq]
  exact relationElement_lie b x relation a

/-- The canonical linearized relation attached to a basis vector. -/
noncomputable def basisRelation (b : Module.Basis ι K L) (i : ι) :
    LinearizedRelation p (LieAlgebra.ad K L (b i)) :=
  existsLinearizedRelation p (LieAlgebra.ad K L (b i))

/-- The leading exponent of a basis relation. -/
noncomputable def basisRelationExponent (b : Module.Basis ι K L) (i : ι) : ℕ :=
  p ^ ((basisRelation (p := p) b i).degree + 1)

theorem two_le_basisRelationExponent (b : Module.Basis ι K L) (i : ι) :
    2 ≤ basisRelationExponent (p := p) b i := by
  unfold basisRelationExponent
  exact (Fact.out : Nat.Prime p).two_le.trans
    (Nat.le_pow (Nat.succ_pos _))

/-- The central relation element attached to a basis vector. -/
noncomputable def basisRelationElement (b : Module.Basis ι K L) (i : ι) : U K L :=
  relationElement (b i) (basisRelation (p := p) b i)

theorem basisRelationElement_commute [Fintype ι]
    (b : Module.Basis ι K L) (i : ι) (a : U K L) :
    Commute (basisRelationElement (p := p) b i) a :=
  relationElement_commute b (b i) (basisRelation (p := p) b i) a

end CentralRelations

section RelationIdeal

variable [FiniteDimensional K L]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Ordered PBW monomials of a prescribed minimum length, all of whose indices lie above
a fixed index.  This auxiliary span records enough ordering information to prepend a basis
generator without invoking PBW commutator reductions. -/
noncomputable def orderedPBWFromSpan (b : Module.Basis ι K L) (minimum : ι)
    (minimumLength : ℕ) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun word :
    {word : UniversalEnvelopingPBW.OrderedWord ι //
      minimumLength ≤ word.1.length ∧ ∀ j ∈ word.1, minimum ≤ j} ↦
        UniversalEnvelopingPBW.pbwMonomial b word.1.1)

private theorem wordWeight_one_eq_length (word : List ι) :
    UniversalEnvelopingPBW.wordWeight (fun _ : ι ↦ 1) word = word.length := by
  simp [UniversalEnvelopingPBW.wordWeight]

private theorem pbwMonomial_replicate (b : Module.Basis ι K L) (i : ι) (n : ℕ) :
    UniversalEnvelopingPBW.pbwMonomial b (List.replicate n i) =
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ n := by
  simp [UniversalEnvelopingPBW.pbwMonomial]

private theorem pbwMonomial_append (b : Module.Basis ι K L)
    (left right : List ι) :
    UniversalEnvelopingPBW.pbwMonomial b (left ++ right) =
      UniversalEnvelopingPBW.pbwMonomial b left *
        UniversalEnvelopingPBW.pbwMonomial b right := by
  simp [UniversalEnvelopingPBW.pbwMonomial]

private theorem relationElement_mul_pbwMonomial_mem_from
    (b : Module.Basis ι K L) (minimum i : ι) (hminimum : minimum ≤ i)
    (word : UniversalEnvelopingPBW.OrderedWord ι)
    (hiword : ∀ j ∈ word.1, i ≤ j)
    (relation : LinearizedRelation p (LieAlgebra.ad K L (b i))) :
    relationElement (b i) relation * UniversalEnvelopingPBW.pbwMonomial b word.1 ∈
      orderedPBWFromSpan b minimum p := by
  let target := orderedPBWFromSpan b minimum p
  have power_mem (exponent : ℕ) (hexponent : p ≤ exponent) :
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ exponent *
          UniversalEnvelopingPBW.pbwMonomial b word.1 ∈ target := by
    rw [← pbwMonomial_replicate b i exponent, ← pbwMonomial_append]
    apply Submodule.subset_span
    let combined : UniversalEnvelopingPBW.OrderedWord ι :=
      ⟨List.replicate exponent i ++ word.1, by
        rw [List.pairwise_append]
        refine ⟨by simp, word.2, ?_⟩
        intro left hleft right hright
        have hleftEq : left = i := List.eq_of_mem_replicate hleft
        subst left
        exact hiword right hright⟩
    refine ⟨⟨combined, ?_, ?_⟩, rfl⟩
    · simp [combined]
      omega
    · intro j hj
      rw [show combined.1 = List.replicate exponent i ++ word.1 by rfl,
        List.mem_append] at hj
      rcases hj with hj | hj
      · simpa using hminimum.trans_eq (List.eq_of_mem_replicate hj).symm
      · exact hminimum.trans (hiword j hj)
  rw [relationElement]
  rw [sub_mul, Finset.sum_mul]
  apply target.sub_mem
  · apply power_mem
    exact Nat.le_pow (Nat.succ_pos _)
  · apply target.sum_mem
    intro j _
    rw [smul_mul_assoc]
    exact target.smul_mem _ (power_mem _ (Nat.le_pow (Nat.succ_pos _)))

private theorem iota_mul_orderedPBWFromSpan
    (b : Module.Basis ι K L) (minimum head : ι) (hminimum : minimum ≤ head)
    (minimumLength : ℕ) {a : U K L}
    (ha : a ∈ orderedPBWFromSpan b head minimumLength) :
    UniversalEnvelopingAlgebra.ι K (b head) * a ∈
      orderedPBWFromSpan b minimum minimumLength := by
  rw [orderedPBWFromSpan] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨word, rfl⟩
      change UniversalEnvelopingAlgebra.ι K (b head) *
          UniversalEnvelopingPBW.pbwMonomial b word.1.1 ∈ _
      rw [show UniversalEnvelopingAlgebra.ι K (b head) =
          UniversalEnvelopingPBW.pbwMonomial b [head] by
        simp [UniversalEnvelopingPBW.pbwMonomial],
        ← pbwMonomial_append]
      apply Submodule.subset_span
      let prefixed : UniversalEnvelopingPBW.OrderedWord ι :=
        ⟨head :: word.1.1, by
          rw [List.pairwise_cons]
          exact ⟨word.2.2, word.1.2⟩⟩
      refine ⟨⟨prefixed, ?_, ?_⟩, by simp [prefixed]⟩
      · exact word.2.1.trans (Nat.le_succ _)
      · intro j hj
        rw [show prefixed.1 = head :: word.1.1 by rfl, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact hminimum
        · exact hminimum.trans (word.2.2 j hj)
  | zero => simp
  | add a c _ _ ha hc => simpa [mul_add] using Submodule.add_mem _ ha hc
  | smul c a _ ha => simpa [mul_smul_comm] using Submodule.smul_mem _ c ha

private theorem pbwMonomial_mul_relationElement_mem_from
    (b : Module.Basis ι K L) (minimum i : ι) (hminimum : minimum ≤ i)
    (word : List ι) (hordered : word.Pairwise (· ≤ ·))
    (hword : ∀ j ∈ word, minimum ≤ j)
    (relation : LinearizedRelation p (LieAlgebra.ad K L (b i))) :
    UniversalEnvelopingPBW.pbwMonomial b word * relationElement (b i) relation ∈
      orderedPBWFromSpan b minimum p := by
  cases word with
  | nil =>
      simpa [UniversalEnvelopingPBW.pbwMonomial] using
        relationElement_mul_pbwMonomial_mem_from b minimum i hminimum
          ⟨[], by simp⟩ (by simp) relation
  | cons head tail =>
      have htailOrdered : tail.Pairwise (· ≤ ·) := hordered.tail
      have hminimumHead : minimum ≤ head := hword head (by simp)
      by_cases hihead : i < head
      · rw [← (relationElement_commute b (b i) relation
          (UniversalEnvelopingPBW.pbwMonomial b (head :: tail))).eq]
        apply relationElement_mul_pbwMonomial_mem_from b minimum i hminimum
          ⟨head :: tail, hordered⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hihead.le
        · exact hihead.le.trans ((List.pairwise_cons.mp hordered).1 j hj)
      · have hheadI : head ≤ i := le_of_not_gt hihead
        rw [show UniversalEnvelopingPBW.pbwMonomial b (head :: tail) =
            UniversalEnvelopingAlgebra.ι K (b head) *
              UniversalEnvelopingPBW.pbwMonomial b tail by
          simp [UniversalEnvelopingPBW.pbwMonomial], mul_assoc]
        apply iota_mul_orderedPBWFromSpan b minimum head hminimumHead p
        apply pbwMonomial_mul_relationElement_mem_from b head i hheadI
          tail htailOrdered
        intro j hj
        exact (List.pairwise_cons.mp hordered).1 j hj
termination_by word.length
decreasing_by simp_all

private theorem orderedPBWFromSpan_le_high
    (b : Module.Basis ι K L) (minimum : ι) (minimumLength : ℕ)
    (hlength : 2 ≤ minimumLength) :
    orderedPBWFromSpan b minimum minimumLength ≤
      UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1 := by
  rw [orderedPBWFromSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨word, rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨word.1, ?_⟩, rfl⟩
  rw [UniversalEnvelopingPBW.pbwWeight, wordWeight_one_eq_length]
  exact lt_of_lt_of_le (by omega) word.2.1

private theorem pbwMonomial_mul_basisRelationElement_mem_high
    (b : Module.Basis ι K L) (i : ι)
    (word : UniversalEnvelopingPBW.OrderedWord ι) :
    UniversalEnvelopingPBW.pbwMonomial b word.1 *
        basisRelationElement (p := p) b i ∈
      UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1 := by
  rcases word with ⟨word, hordered⟩
  cases word with
  | nil =>
    apply orderedPBWFromSpan_le_high b i p (Fact.out : Nat.Prime p).two_le
    simpa [UniversalEnvelopingPBW.pbwMonomial, basisRelationElement] using
      relationElement_mul_pbwMonomial_mem_from b i i le_rfl
        ⟨[], by simp⟩ (by simp) (basisRelation (p := p) b i)
  | cons head tail =>
    let minimum : ι := min head i
    apply orderedPBWFromSpan_le_high b minimum p (Fact.out : Nat.Prime p).two_le
    apply pbwMonomial_mul_relationElement_mem_from b minimum i (min_le_right _ _)
      (head :: tail) hordered (relation := basisRelation (p := p) b i)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_left head i).trans
          ((List.pairwise_cons.mp hordered).1 j hj)

/-- The left ideal generated by the central basis relations. -/
noncomputable def relationIdeal (b : Module.Basis ι K L) : Submodule K (U K L) :=
  Submodule.span K (Set.range fun generator : U K L × ι ↦
    generator.1 * basisRelationElement (p := p) b generator.2)

theorem relationIdeal_isLeftIdeal (b : Module.Basis ι K L) :
    AssociativeDerivation.IsLeftIdeal (relationIdeal (p := p) b) := by
  intro a x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨c, i⟩, rfl⟩
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨⟨a * c, i⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using
      (relationIdeal (p := p) b).add_mem hx hy
  | smul c x _ hx => simpa [mul_smul_comm] using
      (relationIdeal (p := p) b).smul_mem c hx

/-- Centrality of the generators also makes the relation submodule a right ideal. -/
theorem relationIdeal_isRightIdeal (b : Module.Basis ι K L) :
    AssociativeDerivation.IsRightIdeal (relationIdeal (p := p) b) := by
  intro x hx a
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨c, i⟩, rfl⟩
      rw [mul_assoc, (basisRelationElement_commute b i a).eq, ← mul_assoc]
      exact Submodule.subset_span ⟨⟨c * a, i⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using
      (relationIdeal (p := p) b).add_mem hx hy
  | smul c x _ hx => simpa [smul_mul_assoc] using
      (relationIdeal (p := p) b).smul_mem c hx

theorem relationIdeal_le_orderedPBWHighSpan (b : Module.Basis ι K L) :
    relationIdeal (p := p) b ≤
      UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, i⟩, rfl⟩
  have ha : a ∈ UniversalEnvelopingPBW.orderedPBWMonomialSpan b := by
    rw [UniversalEnvelopingPBW.orderedPBWMonomialSpan_eq_top]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨word, rfl⟩
      exact pbwMonomial_mul_basisRelationElement_mem_high b i word
  | zero => simp
  | add a c _ _ ha hc => simpa [add_mul] using
      (UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1).add_mem ha hc
  | smul c a _ ha => simpa [smul_mul_assoc] using
      (UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1).smul_mem c ha

/-- Insert a block of equal indices into an ordered word. -/
def insertPower (i : ι) (exponent : ℕ) (word : List ι) : List ι :=
  (List.replicate exponent i).merge word (· ≤ ·)

private theorem insertPower_pairwise (i : ι) (exponent : ℕ)
    {word : List ι} (hword : word.Pairwise (· ≤ ·)) :
    (insertPower i exponent word).Pairwise (· ≤ ·) :=
  (by simp : (List.replicate exponent i).Pairwise (· ≤ ·)).merge hword

@[simp]
private theorem insertPower_length (i : ι) (exponent : ℕ) (word : List ι) :
    (insertPower i exponent word).length = exponent + word.length := by
  unfold insertPower
  rw [List.length_merge, List.length_replicate]

private theorem insertPower_eq_replicate_append_of_le_all (i : ι) (exponent : ℕ)
    (word : List ι) (hiword : ∀ j ∈ word, i ≤ j) :
    insertPower i exponent word = List.replicate exponent i ++ word := by
  induction exponent with
  | zero => simp [insertPower]
  | succ exponent ih =>
      cases word with
      | nil => simp [insertPower]
      | cons head tail =>
          have hihead : i ≤ head := hiword head (by simp)
          unfold insertPower
          rw [List.replicate_succ]
          rw [List.cons_merge_cons_pos (fun x y : ι => decide (x ≤ y)) _ _
            (by simpa using hihead)]
          change i :: insertPower i exponent (head :: tail) =
            i :: (List.replicate exponent i ++ head :: tail)
          rw [ih]

private theorem insertPower_cons_of_not_le (i head : ι) (exponent : ℕ)
    (hexponent : 0 < exponent) (hihead : ¬i ≤ head) (tail : List ι) :
    insertPower i exponent (head :: tail) = head :: insertPower i exponent tail := by
  cases exponent with
  | zero => omega
  | succ exponent => simp [insertPower, List.replicate_succ, hihead]

/-- Multiplication by a central relation is its ordered PBW insertion formula. -/
private theorem pbwMonomial_mul_relationElement_eq
    (b : Module.Basis ι K L) (i : ι) (word : List ι)
    (hword : word.Pairwise (· ≤ ·))
    (relation : LinearizedRelation p (LieAlgebra.ad K L (b i))) :
    UniversalEnvelopingPBW.pbwMonomial b word * relationElement (b i) relation =
      UniversalEnvelopingPBW.pbwMonomial b
          (insertPower i (p ^ (relation.degree + 1)) word) -
        ∑ j : Fin relation.degree, relation.coeff j •
          UniversalEnvelopingPBW.pbwMonomial b
            (insertPower i (p ^ (j.1 + 1)) word) := by
  cases word with
  | nil =>
      simp [relationElement, insertPower,
        UniversalEnvelopingPBW.pbwMonomial]
  | cons head tail =>
      by_cases hihead : i ≤ head
      · have hiall : ∀ j ∈ head :: tail, i ≤ j := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hihead
          · exact hihead.trans ((List.pairwise_cons.mp hword).1 j hj)
        rw [← (relationElement_commute b (b i) relation
          (UniversalEnvelopingPBW.pbwMonomial b (head :: tail))).eq]
        rw [relationElement, sub_mul, Finset.sum_mul]
        rw [insertPower_eq_replicate_append_of_le_all i _ _ hiall,
          pbwMonomial_append, pbwMonomial_replicate]
        apply congrArg₂ (· - ·) rfl
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_mul_assoc,
          insertPower_eq_replicate_append_of_le_all i _ _ hiall,
          pbwMonomial_append, pbwMonomial_replicate]
      · have htail := (List.pairwise_cons.mp hword).2
        rw [show UniversalEnvelopingPBW.pbwMonomial b (head :: tail) =
            UniversalEnvelopingAlgebra.ι K (b head) *
              UniversalEnvelopingPBW.pbwMonomial b tail by
          simp [UniversalEnvelopingPBW.pbwMonomial], mul_assoc,
          pbwMonomial_mul_relationElement_eq b i tail htail relation]
        rw [insertPower_cons_of_not_le i head _
            (pow_pos (Fact.out : Nat.Prime p).pos _) hihead,
          show UniversalEnvelopingPBW.pbwMonomial b
              (head :: insertPower i (p ^ (relation.degree + 1)) tail) =
            UniversalEnvelopingAlgebra.ι K (b head) *
              UniversalEnvelopingPBW.pbwMonomial b
                (insertPower i (p ^ (relation.degree + 1)) tail) by
            simp [UniversalEnvelopingPBW.pbwMonomial]]
        rw [mul_sub, Finset.mul_sum]
        apply congrArg₂ (· - ·) rfl
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_smul_comm]
        rw [insertPower_cons_of_not_le i head _
            (pow_pos (Fact.out : Nat.Prime p).pos _) hihead]
        simp [UniversalEnvelopingPBW.pbwMonomial]
termination_by word.length
decreasing_by simp_all

/-- A uniform total-length bound for normal PBW monomials. -/
noncomputable def relationBound (b : Module.Basis ι K L) : ℕ :=
  ∑ i : ι, (basisRelationExponent (p := p) b i - 1)

private theorem sum_count_eq_length (word : List ι) :
    (∑ i : ι, word.count i) = word.length := by
  rw [← word.sum_toFinset_count_eq_length]
  symm
  apply Finset.sum_subset (Finset.subset_univ word.toFinset)
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem]
  simpa using hi

private theorem exists_relationExponent_le_count (b : Module.Basis ι K L)
    (word : List ι) (hword : relationBound (p := p) b < word.length) :
    ∃ i : ι, basisRelationExponent (p := p) b i ≤ word.count i := by
  by_contra h
  push Not at h
  have hle : ∀ i : ι,
      word.count i ≤ basisRelationExponent (p := p) b i - 1 := by
    intro i
    exact Nat.le_sub_one_of_lt (h i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [sum_count_eq_length] at hsum
  exact (not_lt_of_ge hsum) (by simpa [relationBound] using hword)

private theorem pbwMonomial_mem_boundedSpan (b : Module.Basis ι K L)
    (word : UniversalEnvelopingPBW.OrderedWord ι) (bound : ℕ)
    (hbound : word.1.length ≤ bound) :
    UniversalEnvelopingPBW.pbwMonomial b word.1 ∈
      UniversalEnvelopingPBW.boundedWeightedPBWSpan b (fun _ ↦ 1) bound := by
  let boundedWord : UniversalEnvelopingPBW.BoundedWord ι bound :=
    ⟨⟨word.1.length, Nat.lt_succ_iff.mpr hbound⟩, word.1.get⟩
  have hboundedList : boundedWord.toList = word.1 := by
    simp [boundedWord, UniversalEnvelopingPBW.BoundedWord.toList]
  let boundedOrdered :
      UniversalEnvelopingPBW.BoundedWeightedOrderedWord ι (fun _ ↦ 1) bound :=
    ⟨boundedWord, by
      constructor
      · rw [hboundedList, wordWeight_one_eq_length]
        exact hbound
      · simpa [hboundedList] using word.2⟩
  apply Submodule.subset_span
  exact ⟨boundedOrdered, by
    simp [boundedOrdered, UniversalEnvelopingPBW.BoundedWeightedOrderedWord.toOrderedWord,
      hboundedList]⟩

private theorem relationGenerator_mem_ideal (b : Module.Basis ι K L)
    (a : U K L) (i : ι) :
    a * basisRelationElement (p := p) b i ∈ relationIdeal (p := p) b :=
  Submodule.subset_span ⟨⟨a, i⟩, rfl⟩

/-- Every ordered PBW monomial is congruent modulo the relation ideal to an element of the
finite-dimensional bounded PBW span. -/
private theorem exists_bounded_representative (b : Module.Basis ι K L)
    (word : UniversalEnvelopingPBW.OrderedWord ι) :
    ∃ low : U K L,
      low ∈ UniversalEnvelopingPBW.boundedWeightedPBWSpan b (fun _ ↦ 1)
        (relationBound (p := p) b) ∧
      Submodule.Quotient.mk low =
        (Submodule.Quotient.mk
          (p := relationIdeal (p := p) b)
          (UniversalEnvelopingPBW.pbwMonomial b word.1)) := by
  by_cases hlength : word.1.length ≤ relationBound (p := p) b
  · exact ⟨UniversalEnvelopingPBW.pbwMonomial b word.1,
      pbwMonomial_mem_boundedSpan b word _ hlength, rfl⟩
  · have hlong : relationBound (p := p) b < word.1.length := by omega
    obtain ⟨i, hi⟩ := exists_relationExponent_le_count b word.1 hlong
    let exponent := basisRelationExponent (p := p) b i
    have hsub : (List.replicate exponent i).Sublist word.1 :=
      List.replicate_sublist_iff.mpr hi
    obtain ⟨rest, hperm⟩ := hsub.exists_perm_append
    let sortedRest := rest.mergeSort (· ≤ ·)
    have hsortedRest : sortedRest.Pairwise (· ≤ ·) :=
      List.pairwise_mergeSort' (· ≤ ·) rest
    have hinsertPerm : List.Perm (insertPower i exponent sortedRest) word.1 := by
      exact (List.merge_perm_append (fun x y : ι => decide (x ≤ y))).trans
        (((List.Perm.refl (List.replicate exponent i)).append
          (List.mergeSort_perm rest (fun x y : ι => decide (x ≤ y)))).trans hperm.symm)
    have hinsert : insertPower i exponent sortedRest = word.1 :=
      List.Perm.eq_of_pairwise'
        (insertPower_pairwise i exponent hsortedRest) word.2 hinsertPerm
    let relation := basisRelation (p := p) b i
    have hexponent : exponent = p ^ (relation.degree + 1) := rfl
    have hgenerator := relationGenerator_mem_ideal b
      (UniversalEnvelopingPBW.pbwMonomial b sortedRest) i
    have hproduct := pbwMonomial_mul_relationElement_eq b i sortedRest
      hsortedRest relation
    have hdiff :
        UniversalEnvelopingPBW.pbwMonomial b word.1 -
            ∑ j : Fin relation.degree, relation.coeff j •
              UniversalEnvelopingPBW.pbwMonomial b
                (insertPower i (p ^ (j.1 + 1)) sortedRest) ∈
          relationIdeal (p := p) b := by
      rw [← hinsert, hexponent, ← hproduct]
      exact hgenerator
    have hquotient :
            Submodule.Quotient.mk
                (p := relationIdeal (p := p) b)
                (UniversalEnvelopingPBW.pbwMonomial b word.1) =
              Submodule.Quotient.mk
                (∑ j : Fin relation.degree, relation.coeff j •
                  UniversalEnvelopingPBW.pbwMonomial b
                    (insertPower i (p ^ (j.1 + 1)) sortedRest)) :=
      (Submodule.Quotient.eq _).mpr hdiff
    have hlower (j : Fin relation.degree) :
            (insertPower i (p ^ (j.1 + 1)) sortedRest).length < word.1.length := by
      rw [insertPower_length]
      have hjpow : p ^ (j.1 + 1) < exponent := by
        rw [hexponent]
        exact Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt (by omega)
      have hlengthPerm := hperm.length_eq
      simp only [List.length_append, List.length_replicate] at hlengthPerm
      have hsortedLength : sortedRest.length = rest.length :=
        (List.mergeSort_perm rest (fun x y : ι => decide (x ≤ y))).length_eq
      omega
    choose low hlow hloweq using fun j : Fin relation.degree ↦
      exists_bounded_representative b
        ⟨insertPower i (p ^ (j.1 + 1)) sortedRest,
          insertPower_pairwise i _ hsortedRest⟩
    refine ⟨∑ j : Fin relation.degree, relation.coeff j • low j,
      ?_, ?_⟩
    · exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hlow j)
    · change (relationIdeal (p := p) b).mkQ
          (∑ j : Fin relation.degree, relation.coeff j • low j) = _
      rw [map_sum]
      simp_rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, hloweq]
      calc
        ∑ j : Fin relation.degree, relation.coeff j •
            Submodule.Quotient.mk
              (p := relationIdeal (p := p) b)
              (UniversalEnvelopingPBW.pbwMonomial b
                (insertPower i (p ^ (j.1 + 1)) sortedRest)) =
            (relationIdeal (p := p) b).mkQ
              (∑ j : Fin relation.degree, relation.coeff j •
                UniversalEnvelopingPBW.pbwMonomial b
                  (insertPower i (p ^ (j.1 + 1)) sortedRest)) := by
              rw [map_sum]
              simp_rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
        _ = _ := by
          change Submodule.Quotient.mk
              (∑ j : Fin relation.degree, relation.coeff j •
                UniversalEnvelopingPBW.pbwMonomial b
                  (insertPower i (p ^ (j.1 + 1)) sortedRest)) = _
          exact hquotient.symm
termination_by word.1.length
decreasing_by
  all_goals exact hlower j

/-- The PBW relation quotient is finite-dimensional. -/
theorem relationIdeal_quotient_finiteDimensional (b : Module.Basis ι K L) :
    FiniteDimensional K (U K L ⧸ relationIdeal (p := p) b) := by
  let quotientMap :
      UniversalEnvelopingPBW.boundedWeightedPBWSpan b (fun _ ↦ 1)
          (relationBound (p := p) b) →ₗ[K]
        U K L ⧸ relationIdeal (p := p) b :=
    (relationIdeal (p := p) b).mkQ.comp
      (UniversalEnvelopingPBW.boundedWeightedPBWSpan b (fun _ ↦ 1)
        (relationBound (p := p) b)).subtype
  apply FiniteDimensional.of_surjective quotientMap
  intro q
  rcases (relationIdeal (p := p) b).mkQ_surjective q with ⟨a, rfl⟩
  have ha : a ∈ UniversalEnvelopingPBW.orderedPBWMonomialSpan b := by
    rw [UniversalEnvelopingPBW.orderedPBWMonomialSpan_eq_top]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨word, rfl⟩
      obtain ⟨low, hlow, hquot⟩ := exists_bounded_representative b word
      exact ⟨⟨low, hlow⟩, hquot⟩
  | zero => exact ⟨0, by simp [quotientMap]⟩
  | add a c _ _ ha hc =>
      rcases ha with ⟨a, ha⟩
      rcases hc with ⟨c, hc⟩
      exact ⟨a + c, by simpa [map_add] using congrArg₂ (· + ·) ha hc⟩
  | smul c a _ ha =>
      rcases ha with ⟨a, ha⟩
      exact ⟨c • a, by simpa using congrArg (c • ·) ha⟩

private theorem iota_mem_orderedPBWLowSpan_one (b : Module.Basis ι K L) (x : L) :
    UniversalEnvelopingAlgebra.ι K x ∈
      UniversalEnvelopingPBW.orderedPBWLowSpan b (fun _ ↦ 1) 1 := by
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨⟨[i], by simp⟩, ?_⟩, ?_⟩
  · simp [UniversalEnvelopingPBW.pbwWeight, UniversalEnvelopingPBW.wordWeight]
  · simp [UniversalEnvelopingPBW.pbwMonomial]

/-- The quotient map remains injective on the canonical copy of the Lie algebra. -/
theorem relationIdeal_quotientIota_injective (b : Module.Basis ι K L) :
    Function.Injective (fun x : L ↦
      Submodule.Quotient.mk
        (p := relationIdeal (p := p) b)
        (UniversalEnvelopingAlgebra.ι K x)) := by
  intro x y hxy
  have hrelation :
      UniversalEnvelopingAlgebra.ι K x - UniversalEnvelopingAlgebra.ι K y ∈
        relationIdeal (p := p) b :=
    (Submodule.Quotient.eq _).mp hxy
  have hcanonical : UniversalEnvelopingAlgebra.ι K (x - y) ∈
      relationIdeal (p := p) b := by
    simpa using hrelation
  have hlow : UniversalEnvelopingAlgebra.ι K (x - y) ∈
      UniversalEnvelopingPBW.orderedPBWLowSpan b (fun _ ↦ 1) 1 :=
    iota_mem_orderedPBWLowSpan_one b (x - y)
  have hhigh : UniversalEnvelopingAlgebra.ι K (x - y) ∈
      UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1 :=
    relationIdeal_le_orderedPBWHighSpan b hcanonical
  have hintersection : UniversalEnvelopingAlgebra.ι K (x - y) ∈
      UniversalEnvelopingPBW.orderedPBWLowSpan b (fun _ ↦ 1) 1 ⊓
        UniversalEnvelopingPBW.orderedPBWHighSpan b (fun _ ↦ 1) 1 :=
    ⟨hlow, hhigh⟩
  rw [UniversalEnvelopingPBW.orderedPBWLowSpan_inf_orderedPBWHighSpan] at hintersection
  have hiota : UniversalEnvelopingAlgebra.ι K (x - y) = 0 := by
    simpa using hintersection
  have hsub : x - y = 0 := by
    apply UniversalEnvelopingPBW.canonicalMap_injective b
    simpa using hiota
  exact sub_eq_zero.mp hsub

/-- The finite PBW quotient, with its left regular action, is a faithful representation. -/
theorem exists_faithfulRepresentation {prime : ℕ} [Fact (Nat.Prime prime)]
    [CharP K prime] (b : Module.Basis ι K L) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ := by
  let J := relationIdeal (p := prime) b
  let hJ : AssociativeDerivation.IsLeftIdeal J := relationIdeal_isLeftIdeal b
  let ρ : L →ₗ⁅K⁆ Module.End K (U K L ⧸ J) :=
    (AssociativeDerivation.quotientLeftAction J hJ).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι K)
  letI : FiniteDimensional K (U K L ⧸ J) :=
    relationIdeal_quotient_finiteDimensional b
  refine ⟨U K L ⧸ J, inferInstance, inferInstance, inferInstance, ρ, ?_⟩
  intro x y hxy
  apply relationIdeal_quotientIota_injective b
  have happly := LinearMap.congr_fun hxy
    (Submodule.Quotient.mk (p := J) (1 : U K L))
  change AssociativeDerivation.quotientLeftMul J hJ
      (UniversalEnvelopingAlgebra.ι K x) (Submodule.Quotient.mk 1) =
    AssociativeDerivation.quotientLeftMul J hJ
      (UniversalEnvelopingAlgebra.ι K y) (Submodule.Quotient.mk 1) at happly
  simpa only [AssociativeDerivation.quotientLeftMul_mk, mul_one] using happly

end RelationIdeal

/-- A finite-dimensional Lie algebra in prime characteristic has a faithful
finite-dimensional representation. -/
theorem adoPositiveCharacteristic [FiniteDimensional K L]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ := by
  classical
  exact exists_faithfulRepresentation (prime := p) (Module.finBasis K L)

end Submission.PositiveCharacteristic
