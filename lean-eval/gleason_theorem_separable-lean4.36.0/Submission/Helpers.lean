import ChallengeDeps
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Circle

open scoped InnerProductSpace
open Set Submodule

-- Mathlib v4.36 dropped `@[simp]` from these inner-product lemmas; restore the old simp set.
attribute [simp] inner_add_left inner_add_right inner_sub_left inner_sub_right
  inner_smul_left inner_smul_right real_inner_smul_left real_inner_smul_right

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- A dense sequence with a prescribed first vector. -/
noncomputable def denseSeqWithHead (x : H) : ℕ → H
  | 0 => x
  | n + 1 => TopologicalSpace.denseSeq H n

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem denseRange_denseSeqWithHead (x : H) : DenseRange (denseSeqWithHead x) := by
  apply (TopologicalSpace.denseRange_denseSeq H).mono
  rintro y ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

/-- The nonzero vectors produced by Gram--Schmidt from `denseSeqWithHead`. -/
noncomputable def GSIndex (x : H) :=
  {n : ℕ // InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithHead x) n ≠ 0}

noncomputable def gsFamily (x : H) (i : GSIndex x) : H :=
  InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithHead x) i.1

omit [CompleteSpace H] in
theorem gsFamily_orthonormal (x : H) : Orthonormal ℂ (gsFamily x) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal' (denseSeqWithHead x)

omit [CompleteSpace H] in
theorem span_gsFamily (x : H) :
    span ℂ (range (gsFamily x)) =
      span ℂ (range (InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithHead x))) := by
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  · refine span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithHead x) n = 0
    · rw [hn]
      exact zero_mem _
    · exact subset_span ⟨⟨n, hn⟩, rfl⟩

omit [CompleteSpace H] in
theorem gsFamily_dense (x : H) :
    ⊤ ≤ (span ℂ (range (gsFamily x))).topologicalClosure := by
  rw [span_gsFamily, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt]
  have hdense : Dense (span ℂ (range (denseSeqWithHead x)) : Set H) :=
    (denseRange_denseSeqWithHead x).mono subset_span
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge

/-- A universe-polymorphic countable index for the basis containing `x`. -/
abbrev LiftedGSIndex (x : H) := ULift.{v} (GSIndex x)

/-- A Hilbert basis containing a prescribed vector of norm one. The index is lifted to an
arbitrary universe so it can be passed to a universe-polymorphic frame function. -/
noncomputable def hilbertBasisWithHead (x : H) : HilbertBasis (LiftedGSIndex.{u, v} x) ℂ H :=
  HilbertBasis.mk
    ((gsFamily_orthonormal x).comp (fun i : LiftedGSIndex.{u, v} x => i.down)
      ULift.down_injective)
    (by
      have hrange :
          range (gsFamily x ∘ fun i : LiftedGSIndex.{u, v} x => i.down) = range (gsFamily x) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.down, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨ULift.up i, rfl⟩
      rw [hrange]
      exact gsFamily_dense x)

@[simp]
theorem hilbertBasisWithHead_apply (x : H) (i : LiftedGSIndex.{u, v} x) :
    hilbertBasisWithHead x i = gsFamily x i.down := by
  simp [hilbertBasisWithHead]

omit [CompleteSpace H] in
theorem gramSchmidtNormed_denseSeqWithHead_zero (x : H) :
    InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithHead x) 0 =
      (‖x‖ : ℂ)⁻¹ • x := by
  have hgs : InnerProductSpace.gramSchmidt ℂ (denseSeqWithHead x) 0 = x := by
    simpa only [Nat.bot_eq_zero, denseSeqWithHead] using
      (InnerProductSpace.gramSchmidt_bot ℂ (denseSeqWithHead x))
  rw [InnerProductSpace.gramSchmidtNormed, hgs]
  rfl

/-- The index at which `hilbertBasisWithHead` takes the value `x`. -/
noncomputable def headIndex (x : Metric.sphere (0 : H) 1) :
    LiftedGSIndex.{u, v} (x : H) := by
  have hxnorm : ‖(x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : H) ≠ 0 := norm_ne_zero_iff.mp (by simp [hxnorm])
  exact ULift.up ⟨0, by simpa [gramSchmidtNormed_denseSeqWithHead_zero, hxnorm] using hx⟩

@[simp]
theorem hilbertBasisWithHead_head (x : Metric.sphere (0 : H) 1) :
    hilbertBasisWithHead (x : H) (headIndex x : LiftedGSIndex.{u, v} (x : H)) = (x : H) := by
  have hxnorm : ‖(x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp [headIndex, gsFamily, gramSchmidtNormed_denseSeqWithHead_zero, hxnorm]

section Phase

variable {ι : Type v}

/-- Multiply one vector in a Hilbert basis by a scalar. -/
noncomputable def phaseFamily (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ℂ) : ι → H := by
  classical
  exact Function.update b i₀ (c • b i₀)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem phaseFamily_orthonormal (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ℂ)
    (hc : ‖c‖ = 1) : Orthonormal ℂ (phaseFamily b i₀ c) := by
  classical
  have hb : ∀ i j, inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  constructor
  · intro i
    by_cases hi : i = i₀
    · subst i
      simp only [phaseFamily, Function.update_self]
      rw [norm_smul, hc, b.orthonormal.norm_eq_one, one_mul]
    · simp only [phaseFamily, Function.update_of_ne hi]
      exact b.orthonormal.norm_eq_one i
  · intro i j hij
    by_cases hi : i = i₀
    · subst i
      have hj : j ≠ i₀ := by
        intro h
        subst j
        exact hij rfl
      simp only [phaseFamily, Function.update_self, Function.update_of_ne hj]
      rw [inner_smul_left, hb i₀ j, if_neg hij]
      simp
    · by_cases hj : j = i₀
      · subst j
        simp only [phaseFamily, Function.update_self, Function.update_of_ne hi]
        rw [inner_smul_right, hb i i₀, if_neg hi]
        simp
      · simp only [phaseFamily, Function.update_of_ne hi, Function.update_of_ne hj]
        exact b.orthonormal.2 hij

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem span_phaseFamily_ge (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ℂ)
    (hc : ‖c‖ = 1) :
    span ℂ (range b) ≤ span ℂ (range (phaseFamily b i₀ c)) := by
  classical
  have hc0 : c ≠ 0 := by
    intro h
    simp [h] at hc
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = i₀
  · subst i
    simpa [phaseFamily, hc0] using
      (smul_mem (span ℂ (range (phaseFamily b i₀ c))) c⁻¹
        (subset_span (show phaseFamily b i₀ c i₀ ∈ range (phaseFamily b i₀ c) from ⟨i₀, rfl⟩)))
  · exact subset_span ⟨i, by simp [phaseFamily, hi]⟩

/-- Changing the phase of one vector in a Hilbert basis gives another Hilbert basis. -/
noncomputable def phaseHilbertBasis (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ℂ)
    (hc : ‖c‖ = 1) : HilbertBasis ι ℂ H :=
  HilbertBasis.mk (phaseFamily_orthonormal b i₀ c hc) (by
    rw [← b.dense_span]
    exact topologicalClosure_mono (span_phaseFamily_ge b i₀ c hc))

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem phaseHilbertBasis_apply (b : HilbertBasis ι ℂ H) (i₀ i : ι) (c : ℂ)
    (hc : ‖c‖ = 1) :
    phaseHilbertBasis b i₀ c hc i = phaseFamily b i₀ c i := by
  simp [phaseHilbertBasis]

end Phase

section FrameFunction

open LeanEval.Analysis

/-- A basis vector, regarded as a point of the unit sphere. -/
noncomputable def basisPoint {ι : Type v} (b : HilbertBasis ι ℂ H) (i : ι) :
    Metric.sphere (0 : H) 1 :=
  ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one i)⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem basisPoint_coe {ι : Type v} (b : HilbertBasis ι ℂ H) (i : ι) :
    (basisPoint b i : H) = b i := rfl

/-- Multiplication by a norm-one complex scalar preserves the unit sphere. -/
noncomputable def phasePoint (c : ℂ) (hc : ‖c‖ = 1) (x : Metric.sphere (0 : H) 1) :
    Metric.sphere (0 : H) 1 :=
  ⟨c • (x : H), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, hc, mem_sphere_zero_iff_norm.mp x.property, one_mul])⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem phasePoint_coe (c : ℂ) (hc : ‖c‖ = 1) (x : Metric.sphere (0 : H) 1) :
    (phasePoint c hc x : H) = c • (x : H) := rfl

/-- A frame function is unchanged when a unit vector is multiplied by a phase. -/
theorem sphereFrameFunction_phase_invariant
    (f : SphereFrameFunction.{u, v} H) (c : ℂ) (hc : ‖c‖ = 1)
    (x : Metric.sphere (0 : H) 1) :
    f.f (phasePoint c hc x) = f.f x := by
  classical
  let b : HilbertBasis (LiftedGSIndex.{u, v} (x : H)) ℂ H :=
    hilbertBasisWithHead (x : H)
  let i₀ : LiftedGSIndex.{u, v} (x : H) := headIndex x
  let b' : HilbertBasis (LiftedGSIndex.{u, v} (x : H)) ℂ H :=
    phaseHilbertBasis b i₀ c hc
  have hbhead : basisPoint b i₀ = x := by
    apply Subtype.ext
    exact hilbertBasisWithHead_head x
  have hb'head : basisPoint b' i₀ = phasePoint c hc x := by
    apply Subtype.ext
    change b' i₀ = c • (x : H)
    calc
      b' i₀ = c • b i₀ := by simp [b', phaseFamily]
      _ = c • (x : H) := by rw [show b i₀ = (x : H) from congrArg Subtype.val hbhead]
  have hfun :
      (fun i => f.f (basisPoint b' i)) =
        Function.update (fun i => f.f (basisPoint b i)) i₀ (f.f (phasePoint c hc x)) := by
    funext i
    by_cases hi : i = i₀
    · subst i
      rw [Function.update_self, hb'head]
    · rw [Function.update_of_ne hi]
      congr 1
      apply Subtype.ext
      change b' i = b i
      simp [b', phaseFamily, hi]
  have hs : HasSum (fun i => f.f (basisPoint b i)) 1 := f.basis_sum b
  have hs' :
      HasSum (Function.update (fun i => f.f (basisPoint b i)) i₀
        (f.f (phasePoint c hc x))) 1 := by
    rw [← hfun]
    exact f.basis_sum b'
  have heq := hs.update' i₀ (f.f (phasePoint c hc x)) hs'
  rw [hbhead] at heq
  linarith

/-- Every value of a nonnegative weight-one frame function lies in `[0, 1]`. -/
theorem sphereFrameFunction_mem_Icc (f : SphereFrameFunction.{u, v} H)
    (x : Metric.sphere (0 : H) 1) : f.f x ∈ Set.Icc (0 : ℝ) 1 := by
  let b : HilbertBasis (LiftedGSIndex.{u, v} (x : H)) ℂ H :=
    hilbertBasisWithHead (x : H)
  let i₀ : LiftedGSIndex.{u, v} (x : H) := headIndex x
  have hbhead : basisPoint b i₀ = x := by
    apply Subtype.ext
    exact hilbertBasisWithHead_head x
  constructor
  · exact f.nonneg x
  · have hs : HasSum (fun i => f.f (basisPoint b i)) 1 := f.basis_sum b
    have hle := sum_le_hasSum ({i₀} : Finset (LiftedGSIndex.{u, v} (x : H)))
      (fun i _ => f.nonneg (basisPoint b i)) hs
    simpa [hbhead] using hle

end FrameFunction

end Submission.Helpers
