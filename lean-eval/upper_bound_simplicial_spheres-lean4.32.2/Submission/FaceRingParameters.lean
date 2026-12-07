import Submission.FaceRingPresentation
import Mathlib.LinearAlgebra.Vandermonde

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A rational label which separates the vertices of a finite type. -/
def vertexLabel (v : V) : ℚ :=
  (Fintype.equivFin V v : ℕ)

omit [LinearOrder V] in
lemma vertexLabel_injective : Function.Injective (vertexLabel (V := V)) := by
  intro v w hvw
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  have hq :
      (((Fintype.equivFin V v : Fin (Fintype.card V)) : ℕ) : ℚ) =
        (((Fintype.equivFin V w : Fin (Fintype.card V)) : ℕ) : ℚ) := by
    simpa only [vertexLabel] using hvw
  exact_mod_cast hq

/-- The moment-curve column of a vertex in `d` rational coordinates. -/
def momentColumn (d : ℕ) (v : V) : Fin d → ℚ :=
  fun i => vertexLabel v ^ (i : ℕ)

/-- The same moment system presented as a countable ordered sequence of
linear-form coefficients. -/
def momentCoefficientSequence : ℕ → V → ℚ :=
  fun i v => vertexLabel v ^ i

omit [LinearOrder V] in
@[simp]
lemma momentCoefficientSequence_apply (i : ℕ) (v : V) :
    momentCoefficientSequence i v = vertexLabel v ^ i :=
  rfl

/- Every collection of at most `d` moment-curve columns is linearly
independent. -/
omit [LinearOrder V] in
lemma momentColumns_linearIndependent (d : ℕ) (s : Finset V)
    (hs : s.card ≤ d) :
    LinearIndependent ℚ
      (fun v : s => momentColumn (V := V) d (v : V)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg v
  let e : s ≃ Fin s.card := Finset.equivFin s
  let f : Fin s.card → ℚ :=
    fun i => vertexLabel (V := V) (e.symm i : V)
  let a : Fin s.card → ℚ := fun i => g (e.symm i)
  have hf : Function.Injective f := by
    intro i k hik
    apply e.symm.injective
    apply Subtype.ext
    exact vertexLabel_injective hik
  have ha :
      a = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have hcoord := congrFun hg
      (⟨i, lt_of_lt_of_le i.isLt hs⟩ : Fin d)
    have hreindex :
        (∑ k : Fin s.card, a k * f k ^ (i : ℕ)) =
          ∑ x : s, g x * vertexLabel (V := V) (x : V) ^ (i : ℕ) := by
      apply Fintype.sum_equiv e.symm
      intro k
      rfl
    rw [hreindex]
    simpa [momentColumn, Pi.smul_apply, smul_eq_mul] using hcoord
  have hv := congrFun ha (e v)
  simpa [a, e] using hv

/-- Moment-curve columns, now indexed by a chosen pivot set. -/
def pivotMomentColumn (F : Finset V) (v : V) : Fin F.card → ℚ :=
  momentColumn F.card v

omit [LinearOrder V] in
lemma pivotMomentColumns_linearIndependent (F : Finset V) :
    LinearIndependent ℚ (fun r : F => pivotMomentColumn F r) := by
  simpa only [pivotMomentColumn] using
    (momentColumns_linearIndependent F.card F le_rfl)

/-- The pivot columns form a basis of their coordinate space. -/
def pivotMomentBasis (F : Finset V) :
    Module.Basis F ℚ (Fin F.card → ℚ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun r : F => pivotMomentColumn F r)
    (pivotMomentColumns_linearIndependent F)
    (by
      rw [Module.finrank_fintype_fun_eq_card]
      simp)

omit [LinearOrder V] in
@[simp]
lemma pivotMomentBasis_apply (F : Finset V) (r : F) :
    pivotMomentBasis F r = pivotMomentColumn F r := by
  simp [pivotMomentBasis]

/-- Coordinates in the moment-curve basis supplied by `F`. -/
def pivotCoordinates (F : Finset V) :
    (Fin F.card → ℚ) ≃ₗ[ℚ] F → ℚ :=
  (pivotMomentBasis F).repr ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℚ ℚ F

/-- Coefficients obtained by expressing every moment-curve column in the
basis formed by the pivot columns. -/
def genericNormalizedCoefficients (F : Finset V) : F → V → ℚ :=
  fun i v => pivotCoordinates F (pivotMomentColumn F v) i

@[simp]
lemma genericNormalizedCoefficients_pivot (F : Finset V) (i r : F) :
    genericNormalizedCoefficients F i r =
      if r = i then 1 else 0 := by
  change pivotCoordinates F (pivotMomentColumn F r) i =
    if r = i then 1 else 0
  change
    ((pivotMomentBasis F).repr (pivotMomentColumn F r)) i =
      if r = i then 1 else 0
  rw [← pivotMomentBasis_apply F r]
  exact Module.Basis.repr_self_apply (pivotMomentBasis F) r i

/-- The residual columns of the normalized moment-curve system. -/
def genericResidualCoefficients (F : Finset V) :
    F → ResidualVertex F → ℚ :=
  fun i v => genericNormalizedCoefficients F i v

lemma normalizedCoefficients_genericResidual (F : Finset V) :
    normalizedCoefficients F (genericResidualCoefficients F) =
      genericNormalizedCoefficients F := by
  funext i v
  by_cases hvF : v ∈ F
  · let r : F := ⟨v, hvF⟩
    rw [show v = (r : V) from rfl]
    simp [genericNormalizedCoefficients_pivot]
  · have hvi : v ≠ (i : V) := by
      intro h
      exact hvF (h.symm ▸ i.property)
    simp [normalizedCoefficients, genericResidualCoefficients, hvF, hvi]

/-- A coefficient system is nondegenerate on a simplicial complex when the
columns indexed by each face are linearly independent. -/
def IndependentOnFaces (K : PreAbstractSimplicialComplex V)
    {ι : Type*} [Fintype ι] (c : ι → V → ℚ) : Prop :=
  ∀ s ∈ K.faces, LinearIndependent ℚ (fun v : s => fun i => c i v)

/- Normalizing the rational moment curve on `F` preserves independence on
every face whose cardinality is at most `F.card`. -/
omit [LinearOrder V] in
lemma genericNormalizedCoefficients_independentOnFaces
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (hcard : ∀ s ∈ K.faces, s.card ≤ F.card) :
    IndependentOnFaces K (genericNormalizedCoefficients F) := by
  intro s hs
  have hraw :
      LinearIndependent ℚ (fun v : s => pivotMomentColumn F v) :=
    by
      simpa only [pivotMomentColumn] using
        (momentColumns_linearIndependent F.card s (hcard s hs))
  have hmapped :=
    hraw.map' (pivotCoordinates F).toLinearMap
      (LinearMap.ker_eq_bot.mpr (pivotCoordinates F).injective)
  simpa [genericNormalizedCoefficients, Function.comp_def] using hmapped

lemma normalized_genericResidual_independentOnFaces
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (hcard : ∀ s ∈ K.faces, s.card ≤ F.card) :
    IndependentOnFaces K
      (normalizedCoefficients F (genericResidualCoefficients F)) := by
  rw [normalizedCoefficients_genericResidual]
  exact genericNormalizedCoefficients_independentOnFaces K F hcard

end

end Submission.Helpers.FaceRing
