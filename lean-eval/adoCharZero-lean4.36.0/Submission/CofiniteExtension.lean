import Submission.Helpers
import Submission.Nilrepresentation
import Submission.Nilradical
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Count
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Charpoly.Basic

noncomputable section

namespace Submission.CofiniteExtension

universe u

variable {K I Z W : Type u} [Field K]
variable [LieRing I] [LieAlgebra K I]
variable [LieRing Z] [LieAlgebra K Z]
variable [AddCommGroup W] [Module K W]

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev U (K I : Type u) [Field K] [LieRing I] [LieAlgebra K I] :=
  UniversalEnvelopingAlgebra K I

/-- Evaluation of an enveloping-algebra action at a chosen cyclic vector. -/
def cyclicEvaluation (action : U K I →ₐ[K] Module.End K W) (cyclicVector : W) :
    U K I →ₗ[K] W where
  toFun a := action a cyclicVector
  map_add' a b := by simp
  map_smul' c a := by simp

@[simp]
theorem cyclicEvaluation_apply (action : U K I →ₐ[K] Module.End K W)
    (cyclicVector : W) (a : U K I) :
    cyclicEvaluation action cyclicVector a = action a cyclicVector :=
  rfl

/-- The kernel of cyclic evaluation is stable under multiplication on the left. -/
theorem cyclicEvaluation_ker_mul_left (action : U K I →ₐ[K] Module.End K W)
    (cyclicVector : W) (a b : U K I)
    (hb : b ∈ LinearMap.ker (cyclicEvaluation action cyclicVector)) :
    a * b ∈ LinearMap.ker (cyclicEvaluation action cyclicVector) := by
  rw [LinearMap.mem_ker] at hb ⊢
  change action b cyclicVector = 0 at hb
  simp only [cyclicEvaluation_apply, map_mul, Module.End.mul_apply, hb, map_zero]

/--
Auxiliary data for a concrete finite-dimensional cyclic enveloping module.
This packages the center initialization; the corrected successor theorem uses
stable cofinite ideals and kernel control rather than embeddings of this data.
-/
structure CyclicQuotientData
    (centerMap : Z →ₗ⁅K⁆ I) (action : U K I →ₐ[K] Module.End K W)
    (cyclicVector : W) where
  finiteDimensional : FiniteDimensional K W
  evaluationSurjective : Function.Surjective (cyclicEvaluation action cyclicVector)
  annihilator : Submodule K (U K I)
  annihilator_eq_ker :
    annihilator = LinearMap.ker (cyclicEvaluation action cyclicVector)
  annihilator_mul_left :
    ∀ a b : U K I, b ∈ annihilator → a * b ∈ annihilator
  basisIndex : Type
  basisIndexFintype : Fintype basisIndex
  basis : Module.Basis basisIndex K I
  weight : basisIndex → ℕ
  weightPositive : ∀ i, 1 ≤ weight i
  weightBound : ℕ
  weightedTail_le_annihilator :
    UniversalEnvelopingPBW.weightedWordTail basis weight weightBound ≤ annihilator
  centerSeparated :
    ∀ z : Z, UniversalEnvelopingAlgebra.ι K (centerMap z) ∈ annihilator → z = 0

namespace CyclicQuotientData

variable {centerMap : Z →ₗ⁅K⁆ I} {action : U K I →ₐ[K] Module.End K W}
variable {cyclicVector : W}

/-- Cyclicity identifies the quotient by the evaluation kernel with the module. -/
noncomputable def quotientEquiv
    (data : CyclicQuotientData centerMap action cyclicVector) :
    (U K I ⧸ data.annihilator) ≃ₗ[K] W := by
  rw [data.annihilator_eq_ker]
  exact (cyclicEvaluation action cyclicVector).quotKerEquivOfSurjective
    data.evaluationSurjective

/-- The annihilator quotient is finite-dimensional. -/
theorem annihilatorQuotientFinite
    (data : CyclicQuotientData centerMap action cyclicVector) :
    FiniteDimensional K (U K I ⧸ data.annihilator) := by
  letI := data.finiteDimensional
  exact data.quotientEquiv.symm.finiteDimensional

/-- The concrete weighted tail stored by the cyclic-stage invariant. -/
def weightedTail (data : CyclicQuotientData centerMap action cyclicVector) :
    Submodule K (U K I) :=
  UniversalEnvelopingPBW.weightedWordTail data.basis data.weight data.weightBound

/-- The stored weighted tail has finite codimension. -/
theorem weightedTailQuotientFinite
    (data : CyclicQuotientData centerMap action cyclicVector) :
    FiniteDimensional K (U K I ⧸ data.weightedTail) := by
  letI := data.basisIndexFintype
  exact UniversalEnvelopingPBW.weightedWordTail_quotient_finiteDimensional
    data.basis data.weight data.weightPositive data.weightBound

/-- The stored weighted tail is a left ideal in the sense needed by the cyclic quotient. -/
theorem weightedTail_mul_left
    (data : CyclicQuotientData centerMap action cyclicVector)
    (a c : U K I) (hc : c ∈ data.weightedTail) : a * c ∈ data.weightedTail := by
  letI := data.basisIndexFintype
  exact UniversalEnvelopingPBW.weightedWordTail_mul_left
    data.basis data.weight data.weightBound a c hc

/-- Every generator-weight-compatible derivation preserves the stored weighted tail. -/
theorem weightedTail_derivation_mem
    (data : CyclicQuotientData centerMap action cyclicVector)
    (D : LieDerivation K I I)
    (hD : UniversalEnvelopingPBW.DerivationWeightCompatible data.basis data.weight D)
    {a : U K I} (ha : a ∈ data.weightedTail) :
    UniversalEnvelopingPBW.envelopingDerivation D a ∈ data.weightedTail := by
  letI := data.basisIndexFintype
  exact UniversalEnvelopingPBW.envelopingDerivation_weightedWordTail_mem
    data.basis data.weight D hD data.weightBound ha

end CyclicQuotientData

section EnvelopingMap

variable {I' : Type u} [LieRing I'] [LieAlgebra K I']

/-- The enveloping-algebra map induced by a Lie homomorphism. -/
def envelopingMap (inclusion : I →ₗ⁅K⁆ I') : U K I →ₐ[K] U K I' :=
  UniversalEnvelopingAlgebra.lift K
    ((UniversalEnvelopingAlgebra.ι K : I' →ₗ⁅K⁆ U K I').comp inclusion)

@[simp]
theorem envelopingMap_ι (inclusion : I →ₗ⁅K⁆ I') (x : I) :
    envelopingMap inclusion (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (inclusion x) := by
  simp [envelopingMap]

end EnvelopingMap

section CenterInitialization

variable {L : Type u} [LieRing L] [LieAlgebra K L]

private abbrev Center (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] :=
  LieAlgebra.center K L

private abbrev CenterModule (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] :=
  K × Center K L

/-- The center nilrepresentation extended to its universal enveloping algebra. -/
def centerEnvelopingAction :
    U K (Center K L) →ₐ[K] Module.End K (CenterModule K L) :=
  UniversalEnvelopingAlgebra.lift K Submission.Helpers.centerNilrep

variable [FiniteDimensional K L]

private noncomputable def centerBasis :
    Module.Basis (Fin (Module.finrank K (Center K L))) K (Center K L) :=
  Module.finBasis K (Center K L)

omit [FiniteDimensional K L] in
private theorem centerWordWeight_eq_length
    (word : List (Fin (Module.finrank K (Center K L)))) :
    UniversalEnvelopingPBW.wordWeight (fun _ ↦ 1) word = word.length := by
  simp [UniversalEnvelopingPBW.wordWeight]

private theorem centerAction_pbwMonomial_eq_zero
    (word : List (Fin (Module.finrank K (Center K L)))) (hlength : 2 ≤ word.length) :
    centerEnvelopingAction (K := K) (L := L)
      (UniversalEnvelopingPBW.pbwMonomial (centerBasis (K := K) (L := L)) word) = 0 := by
  rcases word with _ | ⟨i, word⟩
  · simp at hlength
  rcases word with _ | ⟨j, word⟩
  · simp at hlength
  simp only [UniversalEnvelopingPBW.pbwMonomial, List.map_cons, List.prod_cons, map_mul,
    centerEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  rw [← mul_assoc, Submission.Helpers.centerNilrep_mul, zero_mul]

private theorem centerWeightedTail_le_kernel :
    UniversalEnvelopingPBW.weightedWordTail (centerBasis (K := K) (L := L))
        (fun _ ↦ 1) 1 ≤
      LinearMap.ker (cyclicEvaluation (centerEnvelopingAction (K := K) (L := L))
        ((1, 0) : CenterModule K L)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨word, hweight⟩, rfl⟩
  change centerEnvelopingAction (K := K) (L := L)
    (UniversalEnvelopingPBW.pbwMonomial (centerBasis (K := K) (L := L)) word)
      ((1, 0) : CenterModule K L) = 0
  rw [centerAction_pbwMonomial_eq_zero word (by simpa [centerWordWeight_eq_length] using hweight)]
  rfl

omit [FiniteDimensional K L] in
/-- The vector `(1, 0)` is cyclic for the extended center nilrepresentation. -/
theorem centerEvaluation_surjective : Function.Surjective
    (cyclicEvaluation (centerEnvelopingAction (K := K) (L := L))
      ((1, 0) : CenterModule K L)) := by
  rintro ⟨a, z⟩
  refine ⟨algebraMap K (U K (Center K L)) a + UniversalEnvelopingAlgebra.ι K z, ?_⟩
  ext
  · simp [cyclicEvaluation, centerEnvelopingAction]
  · simp [cyclicEvaluation, centerEnvelopingAction]

omit [FiniteDimensional K L] in
/-- The original center is separated by the cyclic evaluation kernel. -/
theorem centerEvaluation_separated (z : Center K L)
    (hz : UniversalEnvelopingAlgebra.ι K z ∈ LinearMap.ker
      (cyclicEvaluation (centerEnvelopingAction (K := K) (L := L))
        ((1, 0) : CenterModule K L))) :
    z = 0 := by
  rw [LinearMap.mem_ker] at hz
  simpa [cyclicEvaluation, centerEnvelopingAction] using congrArg Prod.snd hz

/-- Initial cyclic quotient data supplied by the faithful center nilrepresentation. -/
noncomputable def centerCyclicQuotientData :
    CyclicQuotientData (LieHom.id : Center K L →ₗ⁅K⁆ Center K L)
      (centerEnvelopingAction (K := K) (L := L))
      ((1, 0) : CenterModule K L) where
  finiteDimensional := inferInstance
  evaluationSurjective := centerEvaluation_surjective
  annihilator := LinearMap.ker
    (cyclicEvaluation (centerEnvelopingAction (K := K) (L := L))
      ((1, 0) : CenterModule K L))
  annihilator_eq_ker := rfl
  annihilator_mul_left := cyclicEvaluation_ker_mul_left _ _
  basisIndex := Fin (Module.finrank K (Center K L))
  basisIndexFintype := inferInstance
  basis := centerBasis (K := K) (L := L)
  weight := fun _ ↦ 1
  weightPositive := by simp
  weightBound := 1
  weightedTail_le_annihilator := centerWeightedTail_le_kernel
  centerSeparated := centerEvaluation_separated

end CenterInitialization

section StablePower

variable {S V : Type u} [LieRing S] [LieAlgebra K S]
variable [AddCommGroup V] [Module K V]

private abbrev US (K S : Type u) [Field K] [LieRing S] [LieAlgebra K S] :=
  UniversalEnvelopingAlgebra K S

private theorem enveloping_induction {C : US K S → Prop}
    (halgebraMap : ∀ c, C (algebraMap K (US K S) c))
    (hiota : ∀ x, C (UniversalEnvelopingAlgebra.ι K x))
    (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b))
    (a : US K S) : C a := by
  have hsurjective : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K S) := by
    exact RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K S)
  rcases hsurjective a with ⟨t, rfl⟩
  induction t using TensorAlgebra.induction with
  | algebraMap c => simpa using halgebraMap c
  | ι x =>
      change C (UniversalEnvelopingAlgebra.ι K x)
      exact hiota x
  | mul a b ha hb => simpa using hmul _ _ ha hb
  | add a b ha hb => simpa using hadd _ _ ha hb

private theorem pairwise_eq_replicate_count_append_of_forall_le
    {ι : Type*} [LinearOrder ι] (i : ι) :
    ∀ (word : List ι), word.Pairwise (· ≤ ·) →
      (∀ x ∈ word, i ≤ x) →
      ∃ suffix, word = List.replicate (word.count i) i ++ suffix := by
  intro word
  induction word with
  | nil =>
      intro _ _
      exact ⟨[], rfl⟩
  | cons a tail ih =>
      intro hordered hall
      by_cases hai : a = i
      · subst a
        obtain ⟨suffix, hsuffix⟩ := ih hordered.tail (fun x hx ↦ hall x (by simp [hx]))
        refine ⟨suffix, ?_⟩
        simp only [List.count_cons_self, List.replicate_succ]
        exact congrArg (List.cons i) hsuffix
      · have hia : i < a := lt_of_le_of_ne (hall a (by simp)) (Ne.symm hai)
        have hnot : i ∉ a :: tail := by
          intro hi
          rcases List.mem_cons.mp hi with hi | hi
          · exact hai hi.symm
          · exact (not_le_of_gt hia) ((List.pairwise_cons.mp hordered).1 i hi)
        refine ⟨a :: tail, ?_⟩
        rw [List.count_eq_zero.mpr hnot]
        rfl

private theorem pairwise_exists_replicate_count_infix
    {ι : Type*} [LinearOrder ι] (i : ι) :
    ∀ (word : List ι), word.Pairwise (· ≤ ·) →
      ∃ pre suffix,
        word = pre ++ List.replicate (word.count i) i ++ suffix := by
  intro word
  induction word with
  | nil =>
      intro _
      exact ⟨[], [], rfl⟩
  | cons a tail ih =>
      intro hordered
      by_cases hai : a < i
      · obtain ⟨pre, suffix, htail⟩ := ih hordered.tail
        refine ⟨a :: pre, suffix, ?_⟩
        rw [List.count_cons_of_ne (ne_of_lt hai)]
        change a :: tail = a :: (pre ++ List.replicate (tail.count i) i ++ suffix)
        exact congrArg (List.cons a) htail
      · have hia : i ≤ a := le_of_not_gt hai
        have hall : ∀ x ∈ a :: tail, i ≤ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hia
          · exact hia.trans ((List.pairwise_cons.mp hordered).1 x hx)
        obtain ⟨suffix, hsuffix⟩ :=
          pairwise_eq_replicate_count_append_of_forall_le i (a :: tail) hordered hall
        exact ⟨[], suffix, by simpa using hsuffix⟩

private theorem pairwise_exists_replicate_infix_of_le_count
    {ι : Type*} [LinearOrder ι] (i : ι) (word : List ι)
    (hordered : word.Pairwise (· ≤ ·)) {n : ℕ} (hn : n ≤ word.count i) :
    ∃ pre suffix, word = pre ++ List.replicate n i ++ suffix := by
  obtain ⟨pre, suffix, hword⟩ :=
    pairwise_exists_replicate_count_infix i word hordered
  have hcount : word.count i = n + (word.count i - n) := by omega
  refine ⟨pre, List.replicate (word.count i - n) i ++ suffix, ?_⟩
  calc
    word = pre ++ List.replicate (word.count i) i ++ suffix := hword
    _ = pre ++ List.replicate (n + (word.count i - n)) i ++ suffix :=
      congrArg (fun count ↦ pre ++ List.replicate count i ++ suffix) hcount
    _ = pre ++ List.replicate n i ++
        (List.replicate (word.count i - n) i ++ suffix) := by
      simp only [List.replicate_add, List.append_assoc]

private theorem pbwMonomial_replicate {ι : Type*} (b : Module.Basis ι K S)
    (i : ι) (n : ℕ) :
    UniversalEnvelopingPBW.pbwMonomial b (List.replicate n i) =
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ n := by
  simp [UniversalEnvelopingPBW.pbwMonomial]

private theorem pbwMonomial_mem_boundedSpan_of_length_le {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K S) (bound : ℕ) (word : List ι)
    (hword : word.length ≤ bound) :
    UniversalEnvelopingPBW.pbwMonomial b word ∈
      UniversalEnvelopingPBW.boundedWeightedWordSpan b (fun _ ↦ 1) bound := by
  let boundedWord : UniversalEnvelopingPBW.BoundedWord ι bound :=
    ⟨⟨word.length, Nat.lt_succ_iff.mpr hword⟩, word.get⟩
  apply Submodule.subset_span
  refine ⟨⟨boundedWord, ?_⟩, ?_⟩
  · simp [UniversalEnvelopingPBW.wordWeight, boundedWord,
      UniversalEnvelopingPBW.BoundedWord.toList, hword]
  · simp [boundedWord, UniversalEnvelopingPBW.BoundedWord.toList]

/-- The left ideal generated by canonical images of the local nilradical. -/
def nilradicalIdeal : Ideal (US K S) :=
  Ideal.span (Set.range fun x : Submission.Nilradical.nilradical K S ↦
    UniversalEnvelopingAlgebra.ι K (x : S))

theorem iota_mem_nilradicalIdeal (x : Submission.Nilradical.nilradical K S) :
    UniversalEnvelopingAlgebra.ι K (x : S) ∈ nilradicalIdeal (K := K) (S := S) :=
  Ideal.subset_span (Set.mem_range_self x)

private theorem nilradicalIdeal_mul_iota {a : US K S}
    (ha : a ∈ nilradicalIdeal (K := K) (S := S)) (x : S) :
    a * UniversalEnvelopingAlgebra.ι K x ∈ nilradicalIdeal (K := K) (S := S) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨n, rfl⟩
      have hn : ⁅(n : S), x⁆ ∈ Submission.Nilradical.nilradical K S :=
        lie_mem_left K S (Submission.Nilradical.nilradical K S) (n : S) x n.2
      have hcomm := (UniversalEnvelopingAlgebra.ι K : S →ₗ⁅K⁆ US K S).map_lie (n : S) x
      have hreorder :
          UniversalEnvelopingAlgebra.ι K (n : S) * UniversalEnvelopingAlgebra.ι K x =
            UniversalEnvelopingAlgebra.ι K ⁅(n : S), x⁆ +
              UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K (n : S) := by
        rw [← sub_eq_iff_eq_add]
        simp [LieRing.of_associative_ring_bracket] at hcomm ⊢
      rw [hreorder]
      exact (nilradicalIdeal (K := K) (S := S)).add_mem
        (iota_mem_nilradicalIdeal (K := K) ⟨⁅(n : S), x⁆, hn⟩)
        ((nilradicalIdeal (K := K) (S := S)).mul_mem_left
          (UniversalEnvelopingAlgebra.ι K x) (iota_mem_nilradicalIdeal (K := K) n))
  | zero => simp
  | add a b _ _ ha hb => simpa [add_mul] using
      (nilradicalIdeal (K := K) (S := S)).add_mem ha hb
  | smul r a _ ha =>
      simpa [smul_eq_mul, mul_assoc] using
        (nilradicalIdeal (K := K) (S := S)).mul_mem_left r ha

private theorem nilradicalIdeal_mul_right (b : US K S) : ∀ {a : US K S},
    a ∈ nilradicalIdeal (K := K) (S := S) →
      a * b ∈ nilradicalIdeal (K := K) (S := S) := by
  induction b using enveloping_induction with
  | halgebraMap c =>
      intro a ha
      rw [show a * algebraMap K (US K S) c = algebraMap K (US K S) c * a by
        exact (Algebra.commutes c a).symm]
      exact (nilradicalIdeal (K := K) (S := S)).mul_mem_left _ ha
  | hiota x =>
      intro a ha
      exact nilradicalIdeal_mul_iota ha x
  | hmul b c hb hc =>
      intro a ha
      rw [← mul_assoc]
      exact hc (hb ha)
  | hadd b c hb hc =>
      intro a ha
      rw [mul_add]
      exact (nilradicalIdeal (K := K) (S := S)).add_mem (hb ha) (hc ha)

instance (priority := low) nilradicalIdeal_isTwoSided :
    (nilradicalIdeal (K := K) (S := S)).IsTwoSided where
  mul_mem_of_left b ha := nilradicalIdeal_mul_right b ha

/-- The kernel ideal of the enveloping action attached to a representation. -/
noncomputable def actionKernelIdeal (σ : S →ₗ⁅K⁆ Module.End K V) : Ideal (US K S) :=
  RingHom.ker (Submission.Nilrepresentation.envelopingAction σ).toRingHom

noncomputable instance (priority := low) actionKernelIdeal_isTwoSided
    (σ : S →ₗ⁅K⁆ Module.End K V) : (actionKernelIdeal σ).IsTwoSided := by
  unfold actionKernelIdeal
  infer_instance

private theorem envelopingAction_lcs_mem
    [LieRingModule S V] [LieModule K S V]
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : LieModule.toEnd K S V = σ)
    (N : LieIdeal K S) (stage : ℕ) (a : US K S) :
    ∀ {v : V}, v ∈ N.lcs V stage →
      Submission.Nilrepresentation.envelopingAction σ a v ∈ N.lcs V stage := by
  induction a using enveloping_induction with
  | halgebraMap c =>
      intro v hv
      simpa using (N.lcs V stage).smul_mem c hv
  | hiota x =>
      intro v hv
      simpa [Submission.Nilrepresentation.envelopingAction, ← hσ] using
        (N.lcs V stage).lie_mem (x := x) hv
  | hmul a b ha hb =>
      intro v hv
      simpa only [map_mul, Module.End.mul_apply] using ha (hb hv)
  | hadd a b ha hb =>
      intro v hv
      rw [map_add, LinearMap.add_apply]
      change _ ∈ (N.lcs V stage).toSubmodule
      exact (N.lcs V stage).add_mem (ha hv) (hb hv)

private theorem nilradicalIdeal_action_lcs_succ
    [LieRingModule S V] [LieModule K S V]
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : LieModule.toEnd K S V = σ)
    (stage : ℕ) {q : US K S} (hq : q ∈ nilradicalIdeal (K := K) (S := S))
    {v : V} (hv : v ∈ (Submission.Nilradical.nilradical K S).lcs V stage) :
    Submission.Nilrepresentation.envelopingAction σ q v ∈
      (Submission.Nilradical.nilradical K S).lcs V (stage + 1) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
      rcases hq with ⟨n, rfl⟩
      rw [LieIdeal.lcs_succ]
      simpa [Submission.Nilrepresentation.envelopingAction, ← hσ] using
        LieSubmodule.lie_mem_lie n.2 hv
  | zero => simp
  | add a b _ _ ha hb =>
      rw [map_add, LinearMap.add_apply]
      change _ ∈ ((Submission.Nilradical.nilradical K S).lcs V (stage + 1)).toSubmodule
      exact ((Submission.Nilradical.nilradical K S).lcs V (stage + 1)).add_mem ha hb
  | smul a q _ hq =>
      rw [smul_eq_mul, map_mul, Module.End.mul_apply]
      exact envelopingAction_lcs_mem σ hσ _ (stage + 1) a hq

private theorem nilradicalIdeal_pow_action_lcs_add
    [LieRingModule S V] [LieModule K S V]
    (σ : S →ₗ⁅K⁆ Module.End K V) (hσ : LieModule.toEnd K S V = σ)
    (power stage : ℕ) {q : US K S}
    (hq : q ∈ nilradicalIdeal (K := K) (S := S) ^ power)
    {v : V} (hv : v ∈ (Submission.Nilradical.nilradical K S).lcs V stage) :
    Submission.Nilrepresentation.envelopingAction σ q v ∈
      (Submission.Nilradical.nilradical K S).lcs V (stage + power) := by
  induction power generalizing stage q v with
  | zero =>
      simpa using envelopingAction_lcs_mem σ hσ _ stage q hv
  | succ power ih =>
      rw [Submodule.pow_succ] at hq
      refine Submodule.mul_induction_on hq ?_ ?_
      · intro a ha b hb
        rw [map_mul, Module.End.mul_apply]
        have hb' := nilradicalIdeal_action_lcs_succ σ hσ stage hb hv
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (stage + 1) ha hb'
      · intro a b ha hb
        rw [map_add, LinearMap.add_apply]
        change _ ∈
          ((Submission.Nilradical.nilradical K S).lcs V (stage + (power + 1))).toSubmodule
        exact ((Submission.Nilradical.nilradical K S).lcs V
          (stage + (power + 1))).add_mem ha hb

/-- The base ideal generated by the action kernel and the local nilradical. -/
noncomputable def stableBaseIdeal (σ : S →ₗ⁅K⁆ Module.End K V) : Ideal (US K S) :=
  actionKernelIdeal σ ⊔ nilradicalIdeal (K := K) (S := S)

noncomputable instance (priority := low) stableBaseIdeal_isTwoSided
    (σ : S →ₗ⁅K⁆ Module.End K V) : (stableBaseIdeal σ).IsTwoSided := by
  unfold stableBaseIdeal
  exact AssociativeDerivation.idealSupIsTwoSided
    (actionKernelIdeal σ) (nilradicalIdeal (K := K) (S := S))

/-- If the local nilradical acts as a nilrepresentation, some power of the base ideal is
contained in the kernel of the enveloping action. -/
theorem exists_stableBaseIdeal_pow_le_actionKernel [FiniteDimensional K V]
    (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσnil : Submission.Nilrepresentation.IsNilrepresentation
      (σ.comp (Submission.Nilradical.nilradical K S).incl)) :
    ∃ power : ℕ, stableBaseIdeal σ ^ power ≤ actionKernelIdeal σ := by
  let N := Submission.Nilradical.nilradical K S
  let ρN : N →ₗ⁅K⁆ Module.End K V := σ.comp N.incl
  letI : LieRingModule S V := LieRingModule.compLieHom V σ
  letI : LieModule K S V := LieModule.compLieHom V σ
  letI : LieRingModule N V := LieRingModule.compLieHom V ρN
  letI : LieModule K N V := LieModule.compLieHom V ρN
  have hρN : Submission.Nilrepresentation.IsNilrepresentation ρN := by
    simpa [N, ρN] using hσnil
  letI : LieModule.IsNilpotent N V :=
    Submission.Nilrepresentation.lieModule_isNilpotent ρN hρN
  obtain ⟨power, hpower⟩ := LieModule.IsNilpotent.nilpotent K N V
  have hσ : LieModule.toEnd K S V = σ := by
    ext x v
    rfl
  have hnilradicalPower : nilradicalIdeal (K := K) (S := S) ^ power ≤
      actionKernelIdeal σ := by
    intro q hq
    change Submission.Nilrepresentation.envelopingAction σ q = 0
    apply LinearMap.ext
    intro v
    have hv : v ∈ N.lcs V 0 := by simp
    have hqv := nilradicalIdeal_pow_action_lcs_add σ hσ power 0 hq hv
    have hqv' : Submission.Nilrepresentation.envelopingAction σ q v ∈
        LieModule.lowerCentralSeries K N V power := by
      have hqvN : Submission.Nilrepresentation.envelopingAction σ q v ∈
          (N.lcs V power).toSubmodule := by
        simpa [N] using hqv
      have hlcs : (N.lcs V power).toSubmodule =
          (LieModule.lowerCentralSeries K N V power).toSubmodule :=
        N.coe_lcs_eq V power
      change Submission.Nilrepresentation.envelopingAction σ q v ∈
        (LieModule.lowerCentralSeries K N V power).toSubmodule
      exact hlcs ▸ hqvN
    rw [hpower] at hqv'
    exact hqv'
  refine ⟨power, ?_⟩
  unfold stableBaseIdeal
  exact (AssociativeDerivation.idealSup_pow_le_sup_pow
    (actionKernelIdeal σ) (nilradicalIdeal (K := K) (S := S)) power).trans
      (sup_le le_rfl hnilradicalPower)
private theorem generatorPolynomial_mem_stableBaseIdeal_pow [FiniteDimensional K V]
    (σ : S →ₗ⁅K⁆ Module.End K V) (power : ℕ) {ι : Type*}
    (b : Module.Basis ι K S) (i : ι) :
    let generator := UniversalEnvelopingAlgebra.ι K (b i)
    let basePolynomial := (σ (b i)).charpoly * Polynomial.X
    let evalAt := Polynomial.eval₂RingHom'
      (algebraMap K (UniversalEnvelopingAlgebra K S)) generator
      (fun c ↦ Algebra.commutes c generator)
    evalAt (basePolynomial ^ power) ∈ stableBaseIdeal σ ^ power := by
  dsimp only
  let generator := UniversalEnvelopingAlgebra.ι K (b i)
  let evalAt := Polynomial.eval₂RingHom'
    (algebraMap K (UniversalEnvelopingAlgebra K S)) generator
    (fun c ↦ Algebra.commutes c generator)
  have hcharKernel : evalAt (σ (b i)).charpoly ∈ actionKernelIdeal σ := by
    change (Submission.Nilrepresentation.envelopingAction σ).toRingHom
      (evalAt (σ (b i)).charpoly) = 0
    rw [show evalAt (σ (b i)).charpoly =
        Polynomial.eval₂ (algebraMap K (UniversalEnvelopingAlgebra K S)) generator
          (σ (b i)).charpoly by rfl]
    rw [Polynomial.hom_eval₂]
    simpa [Polynomial.aeval_def, Submission.Nilrepresentation.envelopingAction, generator] using
      LinearMap.aeval_self_charpoly (σ (b i))
  have hbase : evalAt ((σ (b i)).charpoly * Polynomial.X) ∈ stableBaseIdeal σ := by
    rw [map_mul]
    rw [show evalAt Polynomial.X = generator by exact Polynomial.eval₂_X _ _]
    exact Submodule.mem_sup_left
      ((actionKernelIdeal σ).mul_mem_right generator hcharKernel)
  rw [map_pow]
  exact Ideal.pow_mem_pow hbase power

theorem stableBaseIdeal_pow_quotient_finiteDimensional [FiniteDimensional K S]
    [FiniteDimensional K V] (σ : S →ₗ⁅K⁆ Module.End K V) (power : ℕ) :
    FiniteDimensional K
      (UniversalEnvelopingAlgebra K S ⧸
        AssociativeDerivation.idealSubmodule (K := K) (stableBaseIdeal σ ^ power)) := by
  by_cases hpower : power = 0
  · subst power
    have htop : stableBaseIdeal σ ^ 0 =
        (⊤ : Ideal (UniversalEnvelopingAlgebra K S)) := by
      rw [Submodule.pow_zero]
      exact Ideal.one_eq_top
    rw [htop]
    let quotientMap : K →ₗ[K]
        (UniversalEnvelopingAlgebra K S ⧸
          AssociativeDerivation.idealSubmodule (K := K)
            (⊤ : Ideal (UniversalEnvelopingAlgebra K S))) := 0
    apply FiniteDimensional.of_surjective quotientMap
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      refine ⟨0, ?_⟩
      change Submodule.Quotient.mk (0 : UniversalEnvelopingAlgebra K S) =
        Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      trivial
  · let b : Module.Basis (Fin (Module.finrank K S)) K S := Module.finBasis K S
    let degreeBound := power * (Module.finrank K V + 1)
    have hdegreeBound : 0 < degreeBound := by
      dsimp [degreeBound]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hpower) (Nat.succ_pos _)
    let wordBound := Fintype.card (Fin (Module.finrank K S)) * (degreeBound - 1)
    let idealSubmodule := AssociativeDerivation.idealSubmodule (K := K)
      (stableBaseIdeal σ ^ power)
    let boundedSpan := UniversalEnvelopingPBW.boundedWeightedWordSpan
      b (fun _ ↦ 1) wordBound
    have hmonomial : ∀ word : UniversalEnvelopingPBW.OrderedWord
        (Fin (Module.finrank K S)),
        UniversalEnvelopingPBW.pbwMonomial b word.1 ∈ idealSubmodule ⊔ boundedSpan := by
      intro orderedWord
      rcases orderedWord with ⟨word, hordered⟩
      induction hlength : word.length using Nat.strong_induction_on generalizing word with
      | ind length ih =>
        by_cases hlow : length ≤ wordBound
        · apply Submodule.mem_sup_right
          exact pbwMonomial_mem_boundedSpan_of_length_le b wordBound word
            (by simpa [hlength] using hlow)
        · have hpigeon : Fintype.card (Fin (Module.finrank K S)) * (degreeBound - 1) <
              Fintype.card (Fin word.length) := by
            simpa [wordBound, hlength] using (Nat.lt_of_not_ge hlow)
          obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
            (f := word.get) hpigeon
          have hfiber :
              ({position : Fin word.length | word.get position = i} : Finset _).card =
                word.count i := by
            change ({position : Fin word.length |
              List.Vector.get
                (⟨word, rfl⟩ : List.Vector (Fin (Module.finrank K S)) word.length) position = i} :
                Finset _).card = word.count i
            exact (Fin.card_filter_univ_eq_vector_get_eq_count i
              (⟨word, rfl⟩ : List.Vector (Fin (Module.finrank K S)) word.length)).symm
          rw [hfiber] at hi
          have hiCount : degreeBound ≤ word.count i := by omega
          obtain ⟨pre, suffix, hword⟩ :=
            pairwise_exists_replicate_infix_of_le_count i word hordered hiCount
          let generator := UniversalEnvelopingAlgebra.ι K (b i)
          let basePolynomial := (σ (b i)).charpoly * Polynomial.X
          let polynomial := basePolynomial ^ power
          let remainder := polynomial - Polynomial.X ^ degreeBound
          let evalAt := Polynomial.eval₂RingHom'
            (algebraMap K (UniversalEnvelopingAlgebra K S)) generator
            (fun c ↦ Algebra.commutes c generator)
          have hbaseMonic : basePolynomial.Monic := by
            exact (LinearMap.charpoly_monic (σ (b i))).mul Polynomial.monic_X
          have hpolynomialMonic : polynomial.Monic := hbaseMonic.pow power
          have hbaseDegree : basePolynomial.natDegree = Module.finrank K V + 1 := by
            rw [show basePolynomial = (σ (b i)).charpoly * Polynomial.X by rfl]
            rw [((LinearMap.charpoly_monic (σ (b i))).natDegree_mul Polynomial.monic_X),
              LinearMap.charpoly_natDegree, Polynomial.natDegree_X]
          have hpolynomialDegree : polynomial.natDegree = degreeBound := by
            rw [show polynomial = basePolynomial ^ power by rfl,
              hbaseMonic.natDegree_pow, hbaseDegree]
          have hremainderExponent {exponent : ℕ} (hexponent : exponent ∈ remainder.support) :
              exponent < degreeBound := by
            have hcoeff : remainder.coeff exponent ≠ 0 := Polynomial.mem_support_iff.mp hexponent
            have hexponentLe : exponent ≤ remainder.natDegree :=
              Polynomial.le_natDegree_of_ne_zero hcoeff
            have hremainderDegree : remainder.natDegree ≤ degreeBound := by
              calc
                remainder.natDegree ≤ max polynomial.natDegree
                    (Polynomial.X ^ degreeBound).natDegree := by
                  exact Polynomial.natDegree_sub_le _ _
                _ = degreeBound := by simp [hpolynomialDegree]
            have hexponentNe : exponent ≠ degreeBound := by
              intro hexponentEq
              subst exponent
              apply hcoeff
              have hleading : polynomial.coeff degreeBound = 1 := by
                rw [← hpolynomialDegree]
                exact hpolynomialMonic.coeff_natDegree
              simp [remainder, hleading]
            omega
          have hrelation : evalAt polynomial ∈ stableBaseIdeal σ ^ power := by
            simpa [generator, basePolynomial, polynomial, evalAt] using
              generatorPolynomial_mem_stableBaseIdeal_pow σ power b i
          have hdecomposition : evalAt polynomial =
              generator ^ degreeBound + evalAt remainder := by
            have hpoly : polynomial = Polynomial.X ^ degreeBound + remainder := by
              dsimp [remainder]
              abel
            rw [hpoly, map_add]
            change Polynomial.eval₂ _ generator (Polynomial.X ^ degreeBound) + _ = _
            rw [Polynomial.eval₂_X_pow]
          let preMonomial := UniversalEnvelopingPBW.pbwMonomial b pre
          let suffixMonomial := UniversalEnvelopingPBW.pbwMonomial b suffix
          have hrelationMul : preMonomial * evalAt polynomial * suffixMonomial ∈
              stableBaseIdeal σ ^ power := by
            exact (stableBaseIdeal σ ^ power).mul_mem_right suffixMonomial
              ((stableBaseIdeal σ ^ power).mul_mem_left preMonomial hrelation)
          have hremainderMul : preMonomial * evalAt remainder * suffixMonomial ∈
              idealSubmodule ⊔ boundedSpan := by
            rw [show evalAt remainder = Polynomial.eval₂
                (algebraMap K (UniversalEnvelopingAlgebra K S)) generator remainder by rfl,
              Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
            apply Submodule.sum_mem
            intro exponent hexponent
            let shorterWord := pre ++ List.replicate exponent i ++ suffix
            have hexponentLe : exponent ≤ degreeBound :=
              (hremainderExponent hexponent).le
            have hshorterSublist : shorterWord.Sublist word := by
              dsimp [shorterWord]
              rw [hword]
              simpa [List.append_assoc] using (List.Sublist.refl pre).append
                (((List.replicate_sublist_replicate i).mpr hexponentLe).append
                  (List.Sublist.refl suffix))
            have hshorterOrdered : shorterWord.Pairwise (· ≤ ·) :=
              hordered.sublist hshorterSublist
            have hshorterLength : shorterWord.length < length := by
              have hexponentLt := hremainderExponent hexponent
              simp only [shorterWord, List.length_append, List.length_replicate]
              rw [hword] at hlength
              simp only [List.length_append, List.length_replicate] at hlength
              omega
            have hshorter := ih shorterWord.length hshorterLength shorterWord hshorterOrdered rfl
            have hpbwShorter : UniversalEnvelopingPBW.pbwMonomial b shorterWord =
                preMonomial * generator ^ exponent * suffixMonomial := by
              simp [shorterWord, preMonomial, suffixMonomial, generator,
                UniversalEnvelopingPBW.pbwMonomial_append, pbwMonomial_replicate, mul_assoc]
            have hterm : preMonomial *
                (algebraMap K (UniversalEnvelopingAlgebra K S) (remainder.coeff exponent) *
                  generator ^ exponent) * suffixMonomial =
                remainder.coeff exponent •
                  (preMonomial * generator ^ exponent * suffixMonomial) := by
              rw [Algebra.smul_def]
              calc
                preMonomial *
                    (algebraMap K (UniversalEnvelopingAlgebra K S)
                      (remainder.coeff exponent) * generator ^ exponent) * suffixMonomial =
                    (preMonomial * algebraMap K (UniversalEnvelopingAlgebra K S)
                      (remainder.coeff exponent)) * generator ^ exponent * suffixMonomial := by
                  noncomm_ring
                _ = (algebraMap K (UniversalEnvelopingAlgebra K S)
                      (remainder.coeff exponent) * preMonomial) *
                    generator ^ exponent * suffixMonomial := by
                  rw [Algebra.commutes]
                _ = algebraMap K (UniversalEnvelopingAlgebra K S)
                      (remainder.coeff exponent) *
                    (preMonomial * generator ^ exponent * suffixMonomial) := by
                  noncomm_ring
            rw [hterm, ← hpbwShorter]
            exact (idealSubmodule ⊔ boundedSpan).smul_mem _ hshorter
          have hsum : UniversalEnvelopingPBW.pbwMonomial b word +
              preMonomial * evalAt remainder * suffixMonomial ∈
                idealSubmodule ⊔ boundedSpan := by
            apply Submodule.mem_sup_left
            have hrelationExpanded : preMonomial * evalAt polynomial * suffixMonomial =
                UniversalEnvelopingPBW.pbwMonomial b word +
                  preMonomial * evalAt remainder * suffixMonomial := by
              rw [hdecomposition, mul_add, add_mul]
              simp [hword, preMonomial, suffixMonomial, generator,
                UniversalEnvelopingPBW.pbwMonomial_append, pbwMonomial_replicate, mul_assoc]
            rw [← hrelationExpanded]
            exact hrelationMul
          simpa only [add_sub_cancel_right] using
            (idealSubmodule ⊔ boundedSpan).sub_mem hsum hremainderMul
    have hsup : idealSubmodule ⊔ boundedSpan = ⊤ := by
      apply top_unique
      rw [← UniversalEnvelopingPBW.orderedPBWMonomialSpan_eq_top b]
      apply Submodule.span_le.mpr
      rintro _ ⟨word, rfl⟩
      exact hmonomial word
    let quotientMap : boundedSpan →ₗ[K]
        UniversalEnvelopingAlgebra K S ⧸ idealSubmodule :=
      idealSubmodule.mkQ.comp boundedSpan.subtype
    apply FiniteDimensional.of_surjective quotientMap
    intro q
    rcases idealSubmodule.mkQ_surjective q with ⟨a, rfl⟩
    have ha : a ∈ idealSubmodule ⊔ boundedSpan := by
      rw [hsup]
      trivial
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨high, hhigh, low, hlow, rfl⟩
    refine ⟨⟨low, hlow⟩, ?_⟩
    simp [quotientMap, hhigh]

private theorem envelopingDerivation_one_eq_zero (D : LieDerivation K S S) :
    UniversalEnvelopingPBW.envelopingDerivation D (1 : US K S) = 0 := by
  have h : UniversalEnvelopingPBW.envelopingDerivation D 1 =
      UniversalEnvelopingPBW.envelopingDerivation D 1 +
        UniversalEnvelopingPBW.envelopingDerivation D 1 := by
    simpa using UniversalEnvelopingPBW.envelopingDerivation_mul D (1 : US K S) 1
  have h' := congrArg
    (fun z : US K S ↦ z - UniversalEnvelopingPBW.envelopingDerivation D 1) h
  simpa using h'.symm

/-- In a solvable stage, every extended derivation takes values in the ideal generated by the
local nilradical. -/
theorem envelopingDerivation_mem_nilradicalIdeal [CharZero K] [Module.Finite K S]
    [LieAlgebra.IsSolvable S] (D : LieDerivation K S S) (a : US K S) :
    UniversalEnvelopingPBW.envelopingDerivation D a ∈
      nilradicalIdeal (K := K) (S := S) := by
  induction a using enveloping_induction with
  | halgebraMap c =>
      rw [show algebraMap K (US K S) c = c • (1 : US K S) by
        simp [Algebra.smul_def]]
      rw [map_smul, envelopingDerivation_one_eq_zero]
      simp
  | hiota x =>
      rw [UniversalEnvelopingPBW.envelopingDerivation_ι]
      exact iota_mem_nilradicalIdeal (K := K)
        ⟨D x, Submission.Nilradical.derivation_mem_nilradical_of_isSolvable D x⟩
  | hmul a b ha hb =>
      rw [UniversalEnvelopingPBW.envelopingDerivation_mul]
      exact (nilradicalIdeal (K := K) (S := S)).add_mem
        ((nilradicalIdeal (K := K) (S := S)).mul_mem_right b ha)
        ((nilradicalIdeal (K := K) (S := S)).mul_mem_left a hb)
  | hadd a b ha hb =>
      rw [map_add]
      exact (nilradicalIdeal (K := K) (S := S)).add_mem ha hb

/-- The base ideal is stable under every extended derivation of a solvable stage. -/
theorem stableBaseIdeal_stable [CharZero K] [Module.Finite K S]
    [LieAlgebra.IsSolvable S] (σ : S →ₗ⁅K⁆ Module.End K V) (D : LieDerivation K S S) :
    AssociativeDerivation.Stable
      (AssociativeDerivation.idealSubmodule (K := K) (stableBaseIdeal σ))
      (UniversalEnvelopingPBW.envelopingAssociativeDerivationLieHom D) := by
  intro a _
  exact Submodule.mem_sup_right (envelopingDerivation_mem_nilradicalIdeal D a)

/-- Every power of the base ideal is stable under every extended derivation. -/
theorem stableBaseIdeal_pow_stable [CharZero K] [Module.Finite K S]
    [LieAlgebra.IsSolvable S] (σ : S →ₗ⁅K⁆ Module.End K V) (D : LieDerivation K S S)
    (power : ℕ) :
    AssociativeDerivation.Stable
      (AssociativeDerivation.idealSubmodule (K := K) (stableBaseIdeal σ ^ power))
      (UniversalEnvelopingPBW.envelopingAssociativeDerivationLieHom D) :=
  AssociativeDerivation.stable_idealSubmodule_pow _ _ (stableBaseIdeal_stable σ D) power

/-- Canonical images of local-nilradical elements lie in the base ideal and hence their powers
lie in the corresponding ideal powers. -/
theorem iota_pow_mem_stableBaseIdeal_pow (σ : S →ₗ⁅K⁆ Module.End K V)
    (x : Submission.Nilradical.nilradical K S) (power : ℕ) :
    (UniversalEnvelopingAlgebra.ι K (x : S)) ^ power ∈ stableBaseIdeal σ ^ power := by
  apply Ideal.pow_mem_pow
  exact Submodule.mem_sup_right (iota_mem_nilradicalIdeal (K := K) x)

/-- The powered stable refinement used at a general solvable successor stage. -/
structure StableNilradicalRefinement (σ : S →ₗ⁅K⁆ Module.End K V) where
  power : ℕ
  ideal : Submodule K (US K S)
  ideal_eq : ideal =
    AssociativeDerivation.idealSubmodule (K := K) (stableBaseIdeal σ ^ power)
  isLeftIdeal : AssociativeDerivation.IsLeftIdeal ideal
  isRightIdeal : AssociativeDerivation.IsRightIdeal ideal
  stable : ∀ D : LieDerivation K S S, AssociativeDerivation.Stable ideal
    (UniversalEnvelopingPBW.envelopingAssociativeDerivationLieHom D)
  quotientFiniteDimensional : FiniteDimensional K (US K S ⧸ ideal)
  le_actionKernel : ideal ≤
    LinearMap.ker (Submission.Nilrepresentation.envelopingAction σ).toLinearMap
  iota_pow_mem : ∀ x : Submission.Nilradical.nilradical K S,
    (UniversalEnvelopingAlgebra.ι K (x : S)) ^ power ∈ ideal

/-- A representation that is nilpotent on the local nilradical admits the general powered stable
refinement required by the codimension-one successor construction. -/
theorem exists_stableNilradicalRefinement [CharZero K] [FiniteDimensional K S]
    [LieAlgebra.IsSolvable S] [FiniteDimensional K V]
    (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσnil : Submission.Nilrepresentation.IsNilrepresentation
      (σ.comp (Submission.Nilradical.nilradical K S).incl)) :
    Nonempty (StableNilradicalRefinement σ) := by
  obtain ⟨power, hpower⟩ := exists_stableBaseIdeal_pow_le_actionKernel σ hσnil
  let J := AssociativeDerivation.idealSubmodule (K := K) (stableBaseIdeal σ ^ power)
  refine ⟨{
    power := power
    ideal := J
    ideal_eq := rfl
    isLeftIdeal := ?_
    isRightIdeal := ?_
    stable := ?_
    quotientFiniteDimensional := ?_
    le_actionKernel := ?_
    iota_pow_mem := ?_ }⟩
  · exact AssociativeDerivation.idealSubmodule_isLeftIdeal _
  · exact AssociativeDerivation.idealSubmodule_isRightIdeal _
  · intro D
    exact stableBaseIdeal_pow_stable σ D power
  · exact stableBaseIdeal_pow_quotient_finiteDimensional σ power
  · intro a ha
    rw [LinearMap.mem_ker]
    have hk := hpower ha
    change Submission.Nilrepresentation.envelopingAction σ a = 0 at hk
    exact hk
  · intro x
    exact iota_pow_mem_stableBaseIdeal_pow σ x power

namespace StableNilradicalRefinement

variable {σ : S →ₗ⁅K⁆ Module.End K V} (data : StableNilradicalRefinement σ)

/-- Forget the local-nilradical power bound and retain the common stable quotient data. -/
def toStableQuotient : Submission.Nilrepresentation.StableQuotient σ where
  ideal := data.ideal
  isLeftIdeal := data.isLeftIdeal
  isRightIdeal := data.isRightIdeal
  stable := data.stable
  quotientFiniteDimensional := data.quotientFiniteDimensional
  le_actionKernel := data.le_actionKernel

/-- The common quotient action is nilpotent on the predecessor's local nilradical. -/
theorem leftRepresentation_nilradical_isNilrepresentation :
    Submission.Nilrepresentation.IsNilrepresentation
      ((data.toStableQuotient.leftRepresentation).comp
        (Submission.Nilradical.nilradical K S).incl) := by
  intro x
  refine ⟨data.power, ?_⟩
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      rw [LieHom.coe_comp, Function.comp_apply,
        Submission.Nilrepresentation.StableQuotient.leftRepresentation_pow_apply_mk,
        LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero data.ideal).2
        (data.isRightIdeal (data.iota_pow_mem x) a)

section SemiDirect

variable {H : Type u} [LieRing H] [LieAlgebra K H]

/-- The split-extension action attached to a powered nilradical refinement. -/
def semiDirectRepresentation (ψ : H →ₗ⁅K⁆ LieDerivation K S S) :
    (S ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (US K S ⧸ data.ideal) :=
  data.toStableQuotient.semiDirectRepresentation ψ

@[simp]
theorem semiDirectRepresentation_inl (ψ : H →ₗ⁅K⁆ LieDerivation K S S) (x : S) :
    data.semiDirectRepresentation ψ (LieAlgebra.SemiDirectSum.inl ψ x) =
      data.toStableQuotient.leftRepresentation x :=
  Submission.Nilrepresentation.StableQuotient.semiDirectRepresentation_inl
    data.toStableQuotient ψ x

/-- The powered-refinement successor retains predecessor kernel control. -/
theorem semiDirectRepresentation_inl_kernel_le (ψ : H →ₗ⁅K⁆ LieDerivation K S S) :
    LinearMap.ker ((data.semiDirectRepresentation ψ).comp
      (LieAlgebra.SemiDirectSum.inl ψ)).toLinearMap ≤ LinearMap.ker σ.toLinearMap :=
  Submission.Nilrepresentation.StableQuotient.semiDirectRepresentation_inl_kernel_le
    data.toStableQuotient ψ

/-- If inclusion identifies the predecessor and successor nilradicals, the powered-refinement
successor action is nilpotent on the full successor nilradical. -/
theorem semiDirectRepresentation_nilradical_isNilrepresentation_of_equiv
    (ψ : H →ₗ⁅K⁆ LieDerivation K S S)
    (eN : Submission.Nilradical.nilradical K S ≃ₗ⁅K⁆
      Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H))
    (heN : ∀ x : Submission.Nilradical.nilradical K S,
      ((eN x : Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)) : S ⋊⁅ψ⁆ H) =
        LieAlgebra.SemiDirectSum.inl ψ (x : S)) :
    Submission.Nilrepresentation.IsNilrepresentation
      ((data.semiDirectRepresentation ψ).comp
        (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) := by
  intro y
  let x : Submission.Nilradical.nilradical K S := eN.symm y
  obtain ⟨power, hpower⟩ := data.leftRepresentation_nilradical_isNilrepresentation x
  refine ⟨power, ?_⟩
  have hy : (y : S ⋊⁅ψ⁆ H) = LieAlgebra.SemiDirectSum.inl ψ (x : S) := by
    rw [← heN x]
    exact congrArg Subtype.val (eN.apply_symm_apply y).symm
  have haction :
      ((data.semiDirectRepresentation ψ).comp
        (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) y =
        (data.toStableQuotient.leftRepresentation).comp
          (Submission.Nilradical.nilradical K S).incl x := by
    change data.semiDirectRepresentation ψ (y : S ⋊⁅ψ⁆ H) = _
    rw [hy, semiDirectRepresentation_inl]
    rfl
  rw [haction]
  exact hpower

end SemiDirect

end StableNilradicalRefinement

section UnifiedSuccessor

variable {H : Type u} [LieRing H] [LieAlgebra K H]

/-- A concrete uniform-tail successor is nilpotent on the successor nilradical when the whole
split extension is nilpotent. -/
theorem stableCofiniteTail_nilradical_isNilrepresentation_of_nilpotent
    [FiniteDimensional K S] [FiniteDimensional K H]
    {σ : S →ₗ⁅K⁆ Module.End K V}
    (data : Submission.Nilrepresentation.StableCofiniteTail σ)
    (ψ : H →ₗ⁅K⁆ LieDerivation K S S) [LieRing.IsNilpotent (S ⋊⁅ψ⁆ H)] :
    Submission.Nilrepresentation.IsNilrepresentation
      ((data.toStableQuotient.semiDirectRepresentation ψ).comp
        (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) := by
  intro x
  exact data.semiDirectRepresentation_isNilrepresentation_of_nilpotent ψ
    (x : S ⋊⁅ψ⁆ H)

/-- If inclusion identifies the predecessor and successor nilradicals, the concrete uniform-tail
successor action is nilpotent on the full successor nilradical. -/
theorem stableCofiniteTail_nilradical_isNilrepresentation_of_equiv
    {σ : S →ₗ⁅K⁆ Module.End K V}
    (data : Submission.Nilrepresentation.StableCofiniteTail σ)
    (ψ : H →ₗ⁅K⁆ LieDerivation K S S)
    (eN : Submission.Nilradical.nilradical K S ≃ₗ⁅K⁆
      Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H))
    (heN : ∀ x : Submission.Nilradical.nilradical K S,
      ((eN x : Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)) : S ⋊⁅ψ⁆ H) =
        LieAlgebra.SemiDirectSum.inl ψ (x : S)) :
    Submission.Nilrepresentation.IsNilrepresentation
      ((data.toStableQuotient.semiDirectRepresentation ψ).comp
        (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) := by
  intro y
  let x : Submission.Nilradical.nilradical K S := eN.symm y
  obtain ⟨power, hpower⟩ :=
    data.toStableQuotient_leftRepresentation_isNilrepresentation x
  refine ⟨power, ?_⟩
  have hy : (y : S ⋊⁅ψ⁆ H) = LieAlgebra.SemiDirectSum.inl ψ (x : S) := by
    rw [← heN x]
    exact congrArg Subtype.val (eN.apply_symm_apply y).symm
  have haction :
      ((data.toStableQuotient.semiDirectRepresentation ψ).comp
        (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) y =
        data.toStableQuotient.leftRepresentation (x : S) := by
    change data.toStableQuotient.semiDirectRepresentation ψ (y : S ⋊⁅ψ⁆ H) = _
    rw [hy, Submission.Nilrepresentation.StableQuotient.semiDirectRepresentation_inl]
  rw [haction]
  exact hpower

/-- Extend a finite-dimensional predecessor representation across a split successor while
preserving predecessor kernel control and nilpotence on the successor nilradical. -/
theorem exists_splitExtensionRepresentation [CharZero K]
    [FiniteDimensional K S] [LieAlgebra.IsSolvable S]
    [FiniteDimensional K H] [FiniteDimensional K V]
    (σ : S →ₗ⁅K⁆ Module.End K V)
    (hσnil : Submission.Nilrepresentation.IsNilrepresentation
      (σ.comp (Submission.Nilradical.nilradical K S).incl))
    (ψ : H →ₗ⁅K⁆ LieDerivation K S S)
    (hcase : LieRing.IsNilpotent (S ⋊⁅ψ⁆ H) ∨
      ∃ eN : Submission.Nilradical.nilradical K S ≃ₗ⁅K⁆
          Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H),
        ∀ x : Submission.Nilradical.nilradical K S,
          ((eN x : Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)) : S ⋊⁅ψ⁆ H) =
            LieAlgebra.SemiDirectSum.inl ψ (x : S)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module K Q)
      (_ : FiniteDimensional K Q) (τ : (S ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K Q),
      LinearMap.ker (τ.comp (LieAlgebra.SemiDirectSum.inl ψ)).toLinearMap ≤
          LinearMap.ker σ.toLinearMap ∧
        Submission.Nilrepresentation.IsNilrepresentation
          (τ.comp (Submission.Nilradical.nilradical K (S ⋊⁅ψ⁆ H)).incl) := by
  rcases hcase with hnil | ⟨eN, heN⟩
  · letI : LieRing.IsNilpotent (S ⋊⁅ψ⁆ H) := hnil
    letI : LieRing.IsNilpotent S :=
      (LieAlgebra.SemiDirectSum.inl_injective ψ).lieAlgebra_isNilpotent
    have htop : Submission.Nilradical.nilradical K S = ⊤ := by
      apply top_unique
      apply Submission.Nilradical.le_nilradical (⊤ : LieIdeal K S)
      exact ((⊤ : LieIdeal K S).incl_injective).lieAlgebra_isNilpotent
    have hσfull : Submission.Nilrepresentation.IsNilrepresentation σ := by
      intro x
      let xN : Submission.Nilradical.nilradical K S :=
        ⟨x, by rw [htop]; trivial⟩
      simpa [xN] using hσnil xN
    let data := (Submission.Nilrepresentation.exists_stableCofiniteTail σ hσfull).some
    letI := data.quotientFiniteDimensional
    refine ⟨US K S ⧸ data.ideal, inferInstance, inferInstance, inferInstance,
      data.toStableQuotient.semiDirectRepresentation ψ, ?_, ?_⟩
    · exact Submission.Nilrepresentation.StableQuotient.semiDirectRepresentation_inl_kernel_le
        data.toStableQuotient ψ
    · exact stableCofiniteTail_nilradical_isNilrepresentation_of_nilpotent data ψ
  · let data := (exists_stableNilradicalRefinement σ hσnil).some
    letI := data.quotientFiniteDimensional
    refine ⟨US K S ⧸ data.ideal, inferInstance, inferInstance, inferInstance,
      data.semiDirectRepresentation ψ, ?_, ?_⟩
    · exact data.semiDirectRepresentation_inl_kernel_le ψ
    · exact data.semiDirectRepresentation_nilradical_isNilrepresentation_of_equiv ψ eN heN

end UnifiedSuccessor

end StablePower

end Submission.CofiniteExtension
