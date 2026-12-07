import Submission.Plane

open scoped InnerProductSpace
open Set Submodule

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Three linearly independent vectors supplied by the rank hypothesis. -/
noncomputable def independentTriple (hdim : 3 ≤ Module.rank ℂ H) : Fin 3 → H :=
  Classical.choose (Module.le_rank_iff.mp hdim)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
  theorem independentTriple_linearIndependent (hdim : 3 ≤ Module.rank ℂ H) :
    LinearIndependent ℂ (independentTriple hdim) :=
  Classical.choose_spec (Module.le_rank_iff.mp hdim)

/-- An orthonormal triple obtained from the rank witness by Gram--Schmidt. -/
noncomputable def orthonormalTriple (hdim : 3 ≤ Module.rank ℂ H) : Fin 3 → H :=
  InnerProductSpace.gramSchmidtNormed ℂ (independentTriple hdim)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem orthonormalTriple_orthonormal (hdim : 3 ≤ Module.rank ℂ H) :
    Orthonormal ℂ (orthonormalTriple hdim) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (independentTriple_linearIndependent hdim)

/-- A dense sequence beginning with a prescribed orthonormal triple. -/
noncomputable def denseSeqWithTriple (p : Fin 3 → H) : ℕ → H
  | 0 => p 0
  | 1 => p 1
  | 2 => p 2
  | n + 3 => TopologicalSpace.denseSeq H n

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem denseRange_denseSeqWithTriple (p : Fin 3 → H) : DenseRange (denseSeqWithTriple p) := by
  apply (TopologicalSpace.denseRange_denseSeq H).mono
  rintro y ⟨n, rfl⟩
  exact ⟨n + 3, rfl⟩

omit [CompleteSpace H] in
theorem gramSchmidt_denseSeqWithTriple_zero (p : Fin 3 → H) :
    InnerProductSpace.gramSchmidt ℂ (denseSeqWithTriple p) 0 = p 0 := by
  simpa only [Nat.bot_eq_zero, denseSeqWithTriple] using
    (InnerProductSpace.gramSchmidt_bot ℂ (denseSeqWithTriple p))

omit [CompleteSpace H] in
theorem gramSchmidt_denseSeqWithTriple_one (p : Fin 3 → H) (hp : Orthonormal ℂ p) :
    InnerProductSpace.gramSchmidt ℂ (denseSeqWithTriple p) 1 = p 1 := by
  rw [InnerProductSpace.gramSchmidt_def]
  simp [Nat.Iio_eq_range, denseSeqWithTriple, gramSchmidt_denseSeqWithTriple_zero,
    Submodule.starProjection_singleton, hp.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]

omit [CompleteSpace H] in
theorem gramSchmidt_denseSeqWithTriple_two (p : Fin 3 → H) (hp : Orthonormal ℂ p) :
    InnerProductSpace.gramSchmidt ℂ (denseSeqWithTriple p) 2 = p 2 := by
  rw [InnerProductSpace.gramSchmidt_def]
  rw [Nat.Iio_eq_range, show Finset.range 2 = {0, 1} by decide]
  simp [denseSeqWithTriple, gramSchmidt_denseSeqWithTriple_zero,
    gramSchmidt_denseSeqWithTriple_one, hp, Submodule.starProjection_singleton,
    hp.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
    hp.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]

omit [CompleteSpace H] in
theorem gramSchmidtNormed_denseSeqWithTriple (p : Fin 3 → H) (hp : Orthonormal ℂ p)
    (i : Fin 3) :
    InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithTriple p) i = p i := by
  fin_cases i
  · rw [InnerProductSpace.gramSchmidtNormed, gramSchmidt_denseSeqWithTriple_zero]
    simp [hp.norm_eq_one]
  · rw [InnerProductSpace.gramSchmidtNormed, gramSchmidt_denseSeqWithTriple_one p hp]
    simp [hp.norm_eq_one]
  · rw [InnerProductSpace.gramSchmidtNormed, gramSchmidt_denseSeqWithTriple_two p hp]
    simp [hp.norm_eq_one]

/-- The nonzero Gram--Schmidt outputs of the triple-seeded dense sequence. -/
noncomputable def TripleGSIndex (p : Fin 3 → H) :=
  {n : ℕ // InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithTriple p) n ≠ 0}

noncomputable def tripleGSFamily (p : Fin 3 → H) (i : TripleGSIndex p) : H :=
  InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithTriple p) i.1

omit [CompleteSpace H] in
theorem tripleGSFamily_orthonormal (p : Fin 3 → H) : Orthonormal ℂ (tripleGSFamily p) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal' (denseSeqWithTriple p)

omit [CompleteSpace H] in
theorem span_tripleGSFamily (p : Fin 3 → H) :
    span ℂ (range (tripleGSFamily p)) =
      span ℂ (range (InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithTriple p))) := by
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  · refine span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : InnerProductSpace.gramSchmidtNormed ℂ (denseSeqWithTriple p) n = 0
    · rw [hn]
      exact zero_mem _
    · exact subset_span ⟨⟨n, hn⟩, rfl⟩

omit [CompleteSpace H] in
theorem tripleGSFamily_dense (p : Fin 3 → H) :
    ⊤ ≤ (span ℂ (range (tripleGSFamily p))).topologicalClosure := by
  rw [span_tripleGSFamily, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt]
  have hdense : Dense (span ℂ (range (denseSeqWithTriple p)) : Set H) :=
    (denseRange_denseSeqWithTriple p).mono subset_span
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge

/-- A countable index, lifted to the universe used by the frame function. -/
abbrev LiftedTripleGSIndex (p : Fin 3 → H) := ULift.{v} (TripleGSIndex p)

/-- A universe-polymorphic Hilbert basis containing a prescribed orthonormal triple. -/
noncomputable def hilbertBasisWithTriple (p : Fin 3 → H) :
    HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H :=
  HilbertBasis.mk
    ((tripleGSFamily_orthonormal p).comp
      (fun i : LiftedTripleGSIndex.{u, v} p => i.down) ULift.down_injective)
    (by
      have hrange :
          range (tripleGSFamily p ∘ fun i : LiftedTripleGSIndex.{u, v} p => i.down) =
            range (tripleGSFamily p) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.down, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨ULift.up i, rfl⟩
      rw [hrange]
      exact tripleGSFamily_dense p)

@[simp]
theorem hilbertBasisWithTriple_apply (p : Fin 3 → H)
    (i : LiftedTripleGSIndex.{u, v} p) :
    hilbertBasisWithTriple p i = tripleGSFamily p i.down := by
  simp [hilbertBasisWithTriple]

/-- The basis index occupied by the `i`th member of the seeded triple. -/
noncomputable def tripleIndex (p : Fin 3 → H) (hp : Orthonormal ℂ p) (i : Fin 3) :
    LiftedTripleGSIndex.{u, v} p := by
  have hpi : p i ≠ 0 := by
    intro h
    have := hp.norm_eq_one i
    simp [h] at this
  exact ULift.up ⟨i, by
    rw [gramSchmidtNormed_denseSeqWithTriple p hp i]
    exact hpi⟩

@[simp]
theorem hilbertBasisWithTriple_tripleIndex (p : Fin 3 → H) (hp : Orthonormal ℂ p)
    (i : Fin 3) :
    hilbertBasisWithTriple p (tripleIndex p hp i : LiftedTripleGSIndex.{u, v} p) = p i := by
  simp [tripleIndex, tripleGSFamily, gramSchmidtNormed_denseSeqWithTriple p hp i]

section TwoRotations

variable {ι : Type v}

/-- Two Givens rotations: first in the `(i₀,i₁)` plane, then in the `(i₀,i₂)` plane. -/
noncomputable def twoPlaneRotationHilbertBasis (b : HilbertBasis ι ℂ H)
    (i₀ i₁ i₂ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (a d c s : ℝ) (had : a ^ 2 + d ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    HilbertBasis ι ℂ H :=
  planeRotationHilbertBasis (planeRotationHilbertBasis b i₀ i₁ h01 a d had)
    i₀ i₂ h02 c s hcs

open LeanEval.Analysis

omit [TopologicalSpace.SeparableSpace H] in
/-- The frame-function sum over three selected coordinates is unchanged by two successive
plane rotations. -/
theorem sphereFrameFunction_twoPlaneRotations_triple
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i₀ i₁ i₂ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (a d c s : ℝ) (had : a ^ 2 + d ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    f.f (basisPoint (twoPlaneRotationHilbertBasis b i₀ i₁ i₂ h01 h02
          a d c s had hcs) i₀) +
        f.f (basisPoint (twoPlaneRotationHilbertBasis b i₀ i₁ i₂ h01 h02
          a d c s had hcs) i₁) +
        f.f (basisPoint (twoPlaneRotationHilbertBasis b i₀ i₁ i₂ h01 h02
          a d c s had hcs) i₂) =
      f.f (basisPoint b i₀) + f.f (basisPoint b i₁) + f.f (basisPoint b i₂) := by
  classical
  let b₁ := planeRotationHilbertBasis b i₀ i₁ h01 a d had
  let b₂ := planeRotationHilbertBasis b₁ i₀ i₂ h02 c s hcs
  change f.f (basisPoint b₂ i₀) + f.f (basisPoint b₂ i₁) +
      f.f (basisPoint b₂ i₂) =
    f.f (basisPoint b i₀) + f.f (basisPoint b i₁) + f.f (basisPoint b i₂)
  have hp01 := sphereFrameFunction_planeRotation_pair f b i₀ i₁ h01 a d had
  have hp02 := sphereFrameFunction_planeRotation_pair f b₁ i₀ i₂ h02 c s hcs
  have hb₁i₂ : basisPoint b₁ i₂ = basisPoint b i₂ := by
    apply Subtype.ext
    change b₁ i₂ = b i₂
    simp [b₁, planeRotationFamily, Ne.symm h02, Ne.symm h12]
  have hb₂i₁ : basisPoint b₂ i₁ = basisPoint b₁ i₁ := by
    apply Subtype.ext
    change b₂ i₁ = b₁ i₁
    simp [b₂, planeRotationFamily, Ne.symm h01, h12]
  rw [hb₁i₂] at hp02
  rw [hb₂i₁]
  linarith

end TwoRotations

end Submission.Helpers
