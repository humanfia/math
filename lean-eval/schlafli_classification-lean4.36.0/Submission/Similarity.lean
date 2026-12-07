import ChallengeDeps

noncomputable section

namespace Submission.Similarity

open LeanEval.Geometry.SchlafliClassification

/-- Affine equivalences preserve the extreme points of a set. -/
theorem affineEquiv_image_extremePoints
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (f : V ≃ᵃ[ℝ] W) (s : Set V) :
    f '' Set.extremePoints ℝ s =
      Set.extremePoints ℝ (f '' s) := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  have hsegment : ∀ u v,
      f '' openSegment ℝ u v =
        openSegment ℝ (f u) (f v) :=
    fun u v => image_openSegment ℝ f.toAffineMap u v
  simp only [mem_extremePoints, f.surjective.forall,
    f.injective.mem_set_image, f.injective.eq_iff, ← hsegment]

/-- Multiplication by a nonzero real scalar, as an affine equivalence. -/
noncomputable def scaleAffineEquiv {n : ℕ} (a : ℝ) (ha : a ≠ 0) :
    E n ≃ᵃ[ℝ] E n := by
  let scaleMap : E n →ᵃ[ℝ] E n :=
    (a • LinearMap.id (R := ℝ) (M := E n)).toAffineMap
  apply AffineEquiv.ofBijective (φ := scaleMap)
  constructor
  · intro x y hxy
    have hxy' := congrArg (fun z : E n => a⁻¹ • z) hxy
    simpa [scaleMap, ha] using hxy'
  · intro y
    refine ⟨a⁻¹ • y, ?_⟩
    simp [scaleMap, ha]

theorem scaleAffineEquiv_apply {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (x : E n) :
    scaleAffineEquiv a ha x = a • x := by
  rfl

/-- Conjugating an affine isometry by a nonzero scalar dilation is again an
affine isometry. The formula is arranged so that the scalar dilation itself
does not have to be an isometry. -/
noncomputable def scaleConjugate {n : ℕ} (a : ℝ)
    (φ : ConvexPolytope.Isom n) :
    ConvexPolytope.Isom n :=
  φ.linearIsometryEquiv.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (E n) (a • φ 0))

theorem scaleConjugate_apply {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (φ : ConvexPolytope.Isom n) (x : E n) :
    scaleConjugate a φ x = a • φ (a⁻¹ • x) := by
  change a • φ 0 + φ.linearIsometryEquiv x = a • φ (a⁻¹ • x)
  rw [show φ (a⁻¹ • x) =
      φ.linearIsometryEquiv (a⁻¹ • x) + φ 0 by
    simpa [vadd_eq_add] using φ.map_vadd (0 : E n) (a⁻¹ • x)]
  simp [smul_add, ha, add_comm]

theorem similar_refl {n : ℕ} (P : ConvexPolytope n) :
    P.Similar P := by
  refine ⟨1, zero_lt_one, AffineIsometryEquiv.refl ℝ (E n), ?_⟩
  simp

theorem similar_symm {n : ℕ} {P Q : ConvexPolytope n}
    (h : P.Similar Q) :
    Q.Similar P := by
  rcases h with ⟨a, ha, φ, hQ⟩
  have ha0 : a ≠ 0 := ne_of_gt ha
  let ψ : ConvexPolytope.Isom n := scaleConjugate a φ.symm
  let f : E n → E n := fun x => a • φ x
  let g : E n → E n := fun y => a⁻¹ • ψ y
  have hgf : g ∘ f = id := by
    funext x
    simp only [g, f, Function.comp_apply, id_eq]
    rw [scaleConjugate_apply ha0]
    simp [ha0]
  have hf : f '' P.toSet = Q.toSet := by
    simpa [f, Set.image_image] using hQ.symm
  refine ⟨a⁻¹, inv_pos.mpr ha, ψ, ?_⟩
  have hPg : P.toSet = g '' Q.toSet := by
    rw [← hf]
    rw [Set.image_image]
    change P.toSet = (g ∘ f) '' P.toSet
    rw [hgf, Set.image_id]
  simpa [g, Set.image_image] using hPg

theorem similar_trans {n : ℕ} {P Q R : ConvexPolytope n}
    (hPQ : P.Similar Q) (hQR : Q.Similar R) :
    P.Similar R := by
  rcases hPQ with ⟨a, ha, φ, hQ⟩
  rcases hQR with ⟨b, hb, ψ, hR⟩
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hainv0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
  let χ : ConvexPolytope.Isom n :=
    φ.trans (scaleConjugate a⁻¹ ψ)
  let f : E n → E n := fun x => a • φ x
  let g : E n → E n := fun y => b • ψ y
  let k : E n → E n := fun x => (a * b) • χ x
  have hcomp : g ∘ f = k := by
    funext x
    simp only [g, f, k, χ, Function.comp_apply,
      AffineIsometryEquiv.coe_trans]
    rw [scaleConjugate_apply hainv0]
    simp only [inv_inv]
    rw [smul_smul]
    have hab : (a * b) * a⁻¹ = b := by
      field_simp
    rw [hab]
  have hf : f '' P.toSet = Q.toSet := by
    simpa [f, Set.image_image] using hQ.symm
  have hg : g '' Q.toSet = R.toSet := by
    simpa [g, Set.image_image] using hR.symm
  refine ⟨a * b, mul_pos ha hb, χ, ?_⟩
  have hk : k '' P.toSet = R.toSet := by
    rw [← hg, ← hf, Set.image_image]
    change k '' P.toSet = (g ∘ f) '' P.toSet
    rw [hcomp]
  simpa [k, Set.image_image] using hk.symm

/-- Similar convex polytopes have the same number of vertices. -/
theorem similar_vertexCard {n : ℕ} {P Q : ConvexPolytope n}
    (h : P.Similar Q) :
    Q.vertices.card = P.vertices.card := by
  rcases h with ⟨a, ha, φ, hQ⟩
  have ha0 : a ≠ 0 := ne_of_gt ha
  let f : E n ≃ᵃ[ℝ] E n :=
    φ.toAffineEquiv.trans (scaleAffineEquiv a ha0)
  have hf (x : E n) : f x = a • φ x := by
    simp [f, scaleAffineEquiv_apply]
  have htoSet : Q.toSet = f '' P.toSet := by
    simpa only [hf, Set.image_image] using hQ
  have hvertices :
      (Q.vertices : Set (E n)) =
        f '' (P.vertices : Set (E n)) := by
    calc
      (Q.vertices : Set (E n)) =
          Set.extremePoints ℝ Q.toSet :=
        Q.vertices_eq_extremePoints
      _ = Set.extremePoints ℝ (f '' P.toSet) := by rw [← htoSet]
      _ = f '' Set.extremePoints ℝ P.toSet :=
        (affineEquiv_image_extremePoints f P.toSet).symm
      _ = f '' (P.vertices : Set (E n)) := by
        simpa [ConvexPolytope.toSet] using
          congr_arg (fun t : Set (E n) => f '' t)
            P.vertices_eq_extremePoints.symm
  calc
    Q.vertices.card = (Q.vertices : Set (E n)).ncard := by simp
    _ = (f '' (P.vertices : Set (E n))).ncard := by rw [hvertices]
    _ = (P.vertices : Set (E n)).ncard :=
      Set.ncard_image_of_injective _ f.injective
    _ = P.vertices.card := by simp

theorem regularSimilar_refl (d : ℕ) (P : regularPolytopes d) :
    regularSimilar d P P := by
  change ConvexPolytope.Similar
    (P : ConvexPolytope d) (P : ConvexPolytope d)
  exact similar_refl (P : ConvexPolytope d)

theorem regularSimilar_symm (d : ℕ) {P Q : regularPolytopes d}
    (h : regularSimilar d P Q) :
    regularSimilar d Q P := by
  exact similar_symm h

theorem regularSimilar_trans (d : ℕ) {P Q R : regularPolytopes d}
    (hPQ : regularSimilar d P Q) (hQR : regularSimilar d Q R) :
    regularSimilar d P R := by
  exact similar_trans hPQ hQR

theorem regularSimilar_vertexCard (d : ℕ)
    {P Q : regularPolytopes d} (h : regularSimilar d P Q) :
    Q.val.vertices.card = P.val.vertices.card :=
  similar_vertexCard h

/-- The setoid whose quotient is the set of similarity classes of regular
polytopes in a fixed dimension. -/
def regularSimilarSetoid (d : ℕ) : Setoid (regularPolytopes d) where
  r := regularSimilar d
  iseqv :=
    ⟨regularSimilar_refl d, regularSimilar_symm d,
      regularSimilar_trans d⟩

/-- Vertex cardinality, descended to a similarity class. -/
def quotientVertexCard (d : ℕ) :
    Quotient (regularSimilarSetoid d) → ℕ :=
  Quotient.lift
    (fun P : regularPolytopes d => P.val.vertices.card)
    (fun _ _ h => (regularSimilar_vertexCard d h).symm)

@[simp]
theorem quotientVertexCard_mk (d : ℕ) (P : regularPolytopes d) :
    quotientVertexCard d (Quotient.mk _ P) = P.val.vertices.card :=
  rfl

theorem quotient_mk_ne_of_vertexCard_ne (d : ℕ)
    {P Q : regularPolytopes d}
    (hcard : P.val.vertices.card ≠ Q.val.vertices.card) :
    Quotient.mk (regularSimilarSetoid d) P ≠
      Quotient.mk (regularSimilarSetoid d) Q := by
  intro h
  apply hcard
  simpa using congr_arg (quotientVertexCard d) h

end Submission.Similarity
