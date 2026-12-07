-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.Basic

/-!
# Trivialization over individual open faces

This extends the positive-simplex construction to a face of a larger target.
Coordinates outside that face stay zero. The resulting homeomorphism applies
to every fibre stratum of an actual simplicial map between finite complexes.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts

open Convexity

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- The relative interior of a coefficient simplex. -/
abbrev FaceInterior (s : Finset J) := {y : StdSimplex ℝ J // y.weights.support = s}

omit [Fintype I] [Fintype J] in
/-- Nonnegative barycentric coefficients cannot cancel under a vertex map. -/
theorem map_support (f : I → J) (x : StdSimplex ℝ I) :
    (x.map f).weights.support = x.weights.support.image f :=
  Finsupp.support_mapDomain_of_nonneg x.nonneg f

/-- A map carrying faces to faces maps their actual coefficient realizations. -/
theorem map_mem_realization (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    {x : StdSimplex ℝ I} (hx : x ∈ realization K) : x.map f ∈ realization L := by
  change (x.map f).weights.support ∈ L.faces
  rw [map_support]
  exact hf x.weights.support hx

/-- A nonzero source coefficient lies over a nonzero target coefficient. -/
theorem map_weights_ne_zero (f : I → J) (x : StdSimplex ℝ I) (i : I)
    (hi : x.weights i ≠ 0) : (x.map f).weights (f i) ≠ 0 := by
  apply Finsupp.mem_support_iff.mp
  rw [map_support]
  exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

/-- The fibrewise scaling formula, before its normalization is checked. -/
def scaledWeights (f : I → J) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) : I → ℝ :=
  fun i => x.weights i * y.weights (f i) / (x.map f).weights (f i)

theorem sum_scaledWeights_fibre (f : I → J) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) (j : J) :
    (∑ i with f i = j, scaledWeights f x y i) =
      (x.map f).weights j * y.weights j / (x.map f).weights j := by
  rw [map_weights, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [scaledWeights, (Finset.mem_filter.mp hi).2]
  rw [map_weights]

/-- The scaled weights sum to each desired target coefficient when the
old and new target points are in the same open face. -/
theorem sum_scaledWeights_fibre_eq {s : Finset J} (f : I → J)
    (x : StdSimplex ℝ I) (hx : (x.map f).weights.support = s)
    (y : FaceInterior s) (j : J) :
    (∑ i with f i = j, scaledWeights f x y.val i) = y.val.weights j := by
  rw [sum_scaledWeights_fibre]
  by_cases hj : j ∈ s
  · exact mul_div_cancel_left₀ _ (Finsupp.mem_support_iff.mp (hx.symm ▸ hj))
  · have hy : y.val.weights j = 0 := Finsupp.notMem_support_iff.mp (by simpa [y.property] using hj)
    simp [hy]

/-- Rescaling within a fixed target face. -/
def faceReweight {s : Finset J} (f : I → J) (x : StdSimplex ℝ I)
    (hx : (x.map f).weights.support = s) (y : FaceInterior s) : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm (scaledWeights f x y.val)
  nonneg i := div_nonneg
    (mul_nonneg (x.weights_nonneg i) (y.val.weights_nonneg (f i)))
    ((x.map f).weights_nonneg (f i))
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, scaledWeights f x y.val i) = 1
    rw [← sum_fibres f]
    simp_rw [sum_scaledWeights_fibre_eq f x hx y]
    exact y.val.total_of_fintype

@[simp]
theorem faceReweight_weights {s : Finset J} (f : I → J) (x : StdSimplex ℝ I)
    (hx : (x.map f).weights.support = s) (y : FaceInterior s) (i : I) :
    (faceReweight f x hx y).weights i =
      x.weights i * y.val.weights (f i) / (x.map f).weights (f i) := rfl

@[simp]
theorem map_faceReweight {s : Finset J} (f : I → J) (x : StdSimplex ℝ I)
    (hx : (x.map f).weights.support = s) (y : FaceInterior s) :
    (faceReweight f x hx y).map f = y.val := by
  ext j
  rw [map_weights]
  exact sum_scaledWeights_fibre_eq f x hx y j

/-- The scaling retains the exact source face. -/
theorem faceReweight_support {s : Finset J} (f : I → J) (x : StdSimplex ℝ I)
    (hx : (x.map f).weights.support = s) (y : FaceInterior s) :
    (faceReweight f x hx y).weights.support = x.weights.support := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, faceReweight_weights]
  constructor
  · intro hi hxi
    exact hi (by simp [hxi])
  · intro hxi
    have hm := map_weights_ne_zero f x i hxi
    have hy : y.val.weights (f i) ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [y.property, ← hx]; exact Finsupp.mem_support_iff.mpr hm)
    exact div_ne_zero (mul_ne_zero hxi hy) hm

/-- Successive changes of target coefficients compose as expected. -/
theorem faceReweight_faceReweight {s : Finset J} (f : I → J)
    (x : StdSimplex ℝ I) (hx : (x.map f).weights.support = s)
    (y z : FaceInterior s) :
    faceReweight f (faceReweight f x hx y) (by simpa using y.property) z =
      faceReweight f x hx z := by
  ext i
  simp only [faceReweight_weights, map_faceReweight]
  by_cases hi : x.weights i = 0
  · simp [hi]
  · have hm := map_weights_ne_zero f x i hi
    have hy : y.val.weights (f i) ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [y.property, ← hx]; exact Finsupp.mem_support_iff.mpr hm)
    field_simp [hm, hy]

@[simp]
theorem faceReweight_map {s : Finset J} (f : I → J) (x : StdSimplex ℝ I)
    (hx : (x.map f).weights.support = s) :
    faceReweight f x hx ⟨x.map f, hx⟩ = x := by
  ext i
  rw [faceReweight_weights]
  by_cases hi : x.weights i = 0
  · simp [hi]
  · exact mul_div_cancel_right₀ _ (map_weights_ne_zero f x i hi)

/-- Scaling is continuous on a fixed open target face, including its zero
coordinates in the ambient simplex. -/
theorem continuous_faceReweight {Z : Type*} [TopologicalSpace Z]
    {s : Finset J} (f : I → J) (x : Z → StdSimplex ℝ I) (hxc : Continuous x)
    (hx : ∀ z, ((x z).map f).weights.support = s)
    (y : Z → FaceInterior s) (hyc : Continuous y) :
    Continuous (fun z => faceReweight f (x z) (hx z) (y z)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff]
  apply continuous_pi
  intro i
  by_cases hi : f i ∈ s
  · exact ((StdSimplex.continuous_weights_apply ℝ i).comp hxc |>.mul
      ((StdSimplex.continuous_weights_apply ℝ (f i)).comp
        (continuous_subtype_val.comp hyc))).div
      ((StdSimplex.continuous_weights_apply ℝ (f i)).comp
        ((StdSimplex.continuous_map ℝ f).comp hxc))
      (fun z => Finsupp.mem_support_iff.mp (by rw [hx z]; exact hi))
  · have hzero (z : Z) : (y z).val.weights (f i) = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [(y z).property] using hi)
    simpa only [Function.comp_def, faceReweight_weights, hzero, mul_zero, zero_div] using
      (continuous_const : Continuous (fun _ : Z => (0 : ℝ)))

/-- The inverse image of an open target face in a coefficient realization. -/
abbrev FacePreimage (f : I → J) (C : Set (StdSimplex ℝ I)) (s : Finset J) :=
  {x : StdSimplex ℝ I // x ∈ C ∧ (x.map f).weights.support = s}

/-- Its actual fibre at a chosen point of that face. -/
abbrev FaceFibre (f : I → J) (C : Set (StdSimplex ℝ I)) {s : Finset J}
    (b : FaceInterior s) :=
  {x : StdSimplex ℝ I // x ∈ C ∧ x.map f = b.val}

/-- The actual product homeomorphism over an arbitrary open target face. -/
def faceTrivialization {s : Finset J} (f : I → J) (C : Set (StdSimplex ℝ I))
    (hC : ∀ x y : StdSimplex ℝ I,
      x.weights.support = y.weights.support → x ∈ C → y ∈ C)
    (b : FaceInterior s) : FacePreimage f C s ≃ₜ FaceFibre f C b × FaceInterior s where
  toFun x :=
    (⟨faceReweight f x.val x.property.2 b,
      hC _ _ (faceReweight_support f x.val x.property.2 b).symm x.property.1,
      map_faceReweight f x.val x.property.2 b⟩,
    ⟨x.val.map f, x.property.2⟩)
  invFun u :=
    ⟨faceReweight f u.1.val (by rw [u.1.property.2]; exact b.property) u.2,
      hC _ _ (faceReweight_support f u.1.val
        (by rw [u.1.property.2]; exact b.property) u.2).symm u.1.property.1,
      by simpa using u.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (faceReweight_faceReweight f x.val x.property.2 b
      ⟨x.val.map f, x.property.2⟩).trans (faceReweight_map f x.val x.property.2)
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      change faceReweight f (faceReweight f u.1.val
        (by rw [u.1.property.2]; exact b.property) u.2)
        (by simpa using u.2.property) b = u.1.val
      rw [faceReweight_faceReweight]
      have hx : (u.1.val.map f).weights.support = s := by
        simpa only [u.1.property.2] using b.property
      have hb : b = (⟨u.1.val.map f, hx⟩ : FaceInterior s) :=
        Subtype.ext u.1.property.2.symm
      exact (congrArg (fun z : FaceInterior s => faceReweight f u.1.val hx z) hb).trans
        (faceReweight_map f u.1.val hx)
    · apply Subtype.ext
      exact map_faceReweight f u.1.val
        (by rw [u.1.property.2]; exact b.property) u.2
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_faceReweight f (fun x : FacePreimage f C s => x.val)
        continuous_subtype_val (fun x => x.property.2) (fun _ => b) continuous_const
    · apply Continuous.subtype_mk
      exact (StdSimplex.continuous_map ℝ f).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_faceReweight f (fun u : FaceFibre f C b × FaceInterior s => u.1.val)
      (continuous_subtype_val.comp continuous_fst)
      (fun u => by rw [u.1.property.2]; exact b.property)
      (fun u => u.2) continuous_snd

/-- Specialization to an actual abstract simplicial complex. -/
def complexFaceTrivialization {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    FacePreimage f (realization K) s ≃ₜ FaceFibre f (realization K) b × FaceInterior s :=
  faceTrivialization f (realization K) (realization_supportInvariant K) b

@[simp]
theorem complexFaceTrivialization_snd {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s)
    (x : FacePreimage f (realization K) s) :
    (complexFaceTrivialization f K b x).2.val = x.val.map f := rfl

omit [DecidableEq J] in
/-- Every such fibre of a finite complex is compact. -/
theorem isCompact_faceFibre {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    IsCompact {x : StdSimplex ℝ I | x ∈ realization K ∧ x.map f = b.val} :=
  letI : T2Space (StdSimplex ℝ J) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).t2Space
  ((isClosed_realization K).inter
    (isClosed_eq (StdSimplex.continuous_map ℝ f) continuous_const)).isCompact

end

end Submission.Lib.HS304SimplicialLocalProducts
