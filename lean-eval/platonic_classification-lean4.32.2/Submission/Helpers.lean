import ChallengeDeps

namespace Submission.Helpers

open LeanEval.Geometry.PlatonicClassification

/-- The similarity class represented by a regular polytope. -/
def similarityClass (d : ℕ) (P : regularPolytopes d) :
    Set (regularPolytopes d) :=
  {Q | regularSimilar d P Q}

/-- The collection whose extended cardinality is `platonicCount d`. -/
def similarityClasses (d : ℕ) : Set (Set (regularPolytopes d)) :=
  {S | ∃ P, S = similarityClass d P}

theorem similar_refl {d : ℕ} (P : ConvexPolytope d) :
    ConvexPolytope.Similar P P := by
  refine
    ⟨1, zero_lt_one, AffineIsometryEquiv.refl ℝ
      (LeanEval.Geometry.PlatonicClassification.E d), ?_⟩
  simp

private noncomputable def inverseIsom {d : ℕ} (a : ℝ)
    (φ : ConvexPolytope.Isom d) : ConvexPolytope.Isom d :=
  φ.symm.linearIsometryEquiv.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ
      (LeanEval.Geometry.PlatonicClassification.E d) (a • φ.symm 0))

private theorem inv_scale_inverseIsom_apply {d : ℕ} {a : ℝ}
    (ha : a ≠ 0) (φ : ConvexPolytope.Isom d)
    (y : LeanEval.Geometry.PlatonicClassification.E d) :
    a⁻¹ • inverseIsom a φ y = φ.symm (a⁻¹ • y) := by
  have hdecomp :
      φ.symm (a⁻¹ • y) =
        φ.symm.linearIsometryEquiv (a⁻¹ • y) + φ.symm 0 := by
    simpa only [vadd_eq_add, add_zero] using
      φ.symm.map_vadd (0 : LeanEval.Geometry.PlatonicClassification.E d) (a⁻¹ • y)
  rw [hdecomp]
  simp [inverseIsom, Function.comp_apply, vadd_eq_add, smul_add,
    smul_smul, ha, add_comm]

theorem similar_symm {d : ℕ} {P Q : ConvexPolytope d}
    (h : ConvexPolytope.Similar P Q) :
    ConvexPolytope.Similar Q P := by
  rcases h with ⟨a, ha, φ, hQ⟩
  refine ⟨a⁻¹, inv_pos.mpr ha, inverseIsom a φ, ?_⟩
  have hleft :
      Function.LeftInverse
        (fun y => a⁻¹ • inverseIsom a φ y)
        (fun x => a • φ x) := by
    intro x
    change a⁻¹ • inverseIsom a φ (a • φ x) = x
    rw [inv_scale_inverseIsom_apply ha.ne' φ]
    simp [smul_smul, ha.ne']
  rw [hQ]
  simpa only [Set.image_image] using (hleft.image_image P.toSet).symm

private noncomputable def compositionIsom {d : ℕ} (a : ℝ)
    (φ ψ : ConvexPolytope.Isom d) : ConvexPolytope.Isom d :=
  (φ.trans ψ.linearIsometryEquiv.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ
      (LeanEval.Geometry.PlatonicClassification.E d) (a⁻¹ • ψ 0))

private theorem scale_compositionIsom_apply {d : ℕ} {a b : ℝ}
    (ha : a ≠ 0) (φ ψ : ConvexPolytope.Isom d)
    (x : LeanEval.Geometry.PlatonicClassification.E d) :
    (b * a) • compositionIsom a φ ψ x = b • ψ (a • φ x) := by
  have hdecomp :
      ψ (a • φ x) =
        ψ.linearIsometryEquiv (a • φ x) + ψ 0 := by
    simpa only [vadd_eq_add, add_zero] using
      ψ.map_vadd (0 : LeanEval.Geometry.PlatonicClassification.E d) (a • φ x)
  rw [hdecomp]
  simp [compositionIsom, Function.comp_apply, vadd_eq_add, smul_add,
    smul_smul, ha, add_comm]

theorem similar_trans {d : ℕ} {P Q R : ConvexPolytope d}
    (hPQ : ConvexPolytope.Similar P Q)
    (hQR : ConvexPolytope.Similar Q R) :
    ConvexPolytope.Similar P R := by
  rcases hPQ with ⟨a, ha, φ, hQ⟩
  rcases hQR with ⟨b, hb, ψ, hR⟩
  refine ⟨b * a, mul_pos hb ha, compositionIsom a φ ψ, ?_⟩
  rw [hR, hQ]
  simp only [Set.image_image]
  apply Set.image_congr
  intro x _
  exact (scale_compositionIsom_apply ha.ne' φ ψ x).symm

/-- An affine equivalence carries the extreme points of a set exactly to the
extreme points of its image. -/
theorem affineEquiv_image_extremePoints
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (f : E ≃ᵃ[ℝ] F) (s : Set E) :
    f '' Set.extremePoints ℝ s = Set.extremePoints ℝ (f '' s) := by
  ext b
  obtain ⟨a, rfl⟩ := f.surjective b
  have hsegment : ∀ x y,
      f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) :=
    fun x y => image_openSegment _ f.toAffineMap x y
  simp only [mem_extremePoints, f.surjective.forall,
    f.injective.mem_set_image, f.injective.eq_iff, ← hsegment]

/-- The affine equivalence underlying the positive-scale affine isometry in
the benchmark's definition of similarity. -/
private noncomputable def similarityAffineEquiv {d : ℕ} (a : ℝ)
    (ha : a ≠ 0) (φ : ConvexPolytope.Isom d) :
    LeanEval.Geometry.PlatonicClassification.E d ≃ᵃ[ℝ]
      LeanEval.Geometry.PlatonicClassification.E d :=
  φ.toAffineEquiv.trans
    (DistribMulAction.toLinearEquiv ℝ
      (LeanEval.Geometry.PlatonicClassification.E d)
      (Units.mk0 a ha)).toAffineEquiv

private theorem similarityAffineEquiv_apply {d : ℕ} {a : ℝ}
    (ha : a ≠ 0) (φ : ConvexPolytope.Isom d)
    (x : LeanEval.Geometry.PlatonicClassification.E d) :
    similarityAffineEquiv a ha φ x = a • φ x := by
  simp [similarityAffineEquiv]

/-- Similar convex polytopes have the same number of vertices. -/
theorem similar_vertex_card_eq {d : ℕ} {P Q : ConvexPolytope d}
    (h : ConvexPolytope.Similar P Q) :
    P.vertices.card = Q.vertices.card := by
  rcases h with ⟨a, ha, φ, hQ⟩
  let f := similarityAffineEquiv a ha.ne' φ
  have hf_apply (x : LeanEval.Geometry.PlatonicClassification.E d) :
      f x = a • φ x :=
    similarityAffineEquiv_apply ha.ne' φ x
  have hQ' : Q.toSet = f '' P.toSet := by
    rw [hQ, Set.image_image]
    apply Set.image_congr
    intro x _
    exact (hf_apply x).symm
  have hvertices :
      f '' (P.vertices : Set
        (LeanEval.Geometry.PlatonicClassification.E d)) =
        (Q.vertices : Set
          (LeanEval.Geometry.PlatonicClassification.E d)) := by
    calc
      f '' (P.vertices : Set
          (LeanEval.Geometry.PlatonicClassification.E d)) =
          f '' Set.extremePoints ℝ P.toSet := by
            exact congrArg (fun s : Set
              (LeanEval.Geometry.PlatonicClassification.E d) => f '' s)
              P.vertices_eq_extremePoints
      _ = Set.extremePoints ℝ (f '' P.toSet) :=
        affineEquiv_image_extremePoints f P.toSet
      _ = Set.extremePoints ℝ Q.toSet := by rw [hQ']
      _ = (Q.vertices : Set
          (LeanEval.Geometry.PlatonicClassification.E d)) :=
        Q.vertices_eq_extremePoints.symm
  calc
    P.vertices.card = (P.vertices : Set
      (LeanEval.Geometry.PlatonicClassification.E d)).ncard := by simp
    _ = (f '' (P.vertices : Set
      (LeanEval.Geometry.PlatonicClassification.E d))).ncard := by
        rw [Set.ncard_image_of_injective _ f.injective]
    _ = (Q.vertices : Set
      (LeanEval.Geometry.PlatonicClassification.E d)).ncard := by rw [hvertices]
    _ = Q.vertices.card := by simp

theorem mem_similarityClass_self {d : ℕ} (P : regularPolytopes d) :
    P ∈ similarityClass d P := by
  exact similar_refl (P : ConvexPolytope d)

def regularSimilaritySetoid (d : ℕ) : Setoid (regularPolytopes d) where
  r := regularSimilar d
  iseqv := {
    refl := fun P => similar_refl (P : ConvexPolytope d)
    symm := fun {_ _} h => similar_symm h
    trans := fun {_ _ _} hPQ hQR => similar_trans hPQ hQR
  }

theorem similarityClass_eq_iff {d : ℕ} {P Q : regularPolytopes d} :
    similarityClass d P = similarityClass d Q ↔ regularSimilar d P Q := by
  constructor
  · intro hclasses
    have hQP : regularSimilar d Q P := by
      change P ∈ similarityClass d Q
      rw [← hclasses]
      exact mem_similarityClass_self P
    exact similar_symm hQP
  · intro hPQ
    ext R
    constructor
    · intro hPR
      exact similar_trans (similar_symm hPQ) hPR
    · intro hQR
      exact similar_trans hPQ hQR

private noncomputable def classRepresentative {d : ℕ}
    (S : similarityClasses d) : regularPolytopes d :=
  Classical.choose S.property

private theorem classRepresentative_spec {d : ℕ}
    (S : similarityClasses d) :
    S.1 = similarityClass d (classRepresentative S) :=
  Classical.choose_spec S.property

noncomputable def similarityQuotientEquiv (d : ℕ) :
    Quotient (regularSimilaritySetoid d) ≃ similarityClasses d where
  toFun :=
    Quotient.lift
      (fun P => ⟨similarityClass d P, ⟨P, rfl⟩⟩)
      (fun _ _ h => Subtype.ext ((similarityClass_eq_iff).2 h))
  invFun := fun S =>
    Quotient.mk (regularSimilaritySetoid d) (classRepresentative S)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ P =>
        apply Quotient.sound
        exact (similarityClass_eq_iff).1
          (classRepresentative_spec
            (⟨similarityClass d P, ⟨P, rfl⟩⟩ : similarityClasses d)).symm
  right_inv := by
    intro S
    apply Subtype.ext
    exact (classRepresentative_spec S).symm

theorem similarityClasses_eq_range (d : ℕ) :
    similarityClasses d = Set.range (similarityClass d) := by
  ext S
  simp only [similarityClasses, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨P, rfl⟩

theorem platonicCount_eq_encard_similarityClasses (d : ℕ) :
    platonicCount d = (similarityClasses d).encard := by
  rfl

theorem platonicCount_eq_card_similarityQuotient (d : ℕ) :
    platonicCount d = ENat.card (Quotient (regularSimilaritySetoid d)) := by
  rw [platonicCount_eq_encard_similarityClasses]
  change
    ENat.card (similarityClasses d) =
      ENat.card (Quotient (regularSimilaritySetoid d))
  exact ENat.card_congr (similarityQuotientEquiv d).symm

theorem platonicCount_eq_top_of_infinite_quotient (d : ℕ)
    [Infinite (Quotient (regularSimilaritySetoid d))] :
    platonicCount d = ⊤ := by
  rw [platonicCount_eq_card_similarityQuotient]
  exact ENat.card_eq_top_of_infinite

theorem platonicCount_eq_of_quotient_equiv_fin {d n : ℕ}
    (e : Quotient (regularSimilaritySetoid d) ≃ Fin n) :
    platonicCount d = n := by
  rw [platonicCount_eq_card_similarityQuotient, ENat.card_congr e]
  simp

theorem classification_of_quotient_models
    [Infinite (Quotient (regularSimilaritySetoid 2))]
    (e3 : Quotient (regularSimilaritySetoid 3) ≃ Fin 5)
    (e4 : Quotient (regularSimilaritySetoid 4) ≃ Fin 6)
    (eHigh : ∀ d, 5 ≤ d →
      Quotient (regularSimilaritySetoid d) ≃ Fin 3) :
    platonicCount 2 = ⊤ ∧
      platonicCount 3 = 5 ∧
        platonicCount 4 = 6 ∧
          ∀ d, 5 ≤ d → platonicCount d = 3 := by
  refine
    ⟨platonicCount_eq_top_of_infinite_quotient 2,
      platonicCount_eq_of_quotient_equiv_fin e3,
      platonicCount_eq_of_quotient_equiv_fin e4, ?_⟩
  intro d hd
  exact platonicCount_eq_of_quotient_equiv_fin (eHigh d hd)

theorem platonicCount_eq_top_iff (d : ℕ) :
    platonicCount d = ⊤ ↔ (similarityClasses d).Infinite := by
  rw [platonicCount_eq_encard_similarityClasses, Set.encard_eq_top_iff]

theorem platonicCount_eq_of_equiv_fin {d n : ℕ}
    (e : similarityClasses d ≃ Fin n) :
    platonicCount d = n := by
  rw [platonicCount_eq_encard_similarityClasses]
  change ENat.card (similarityClasses d) = n
  rw [ENat.card_congr e]
  simp

theorem platonicCount_eq_of_exact_enumeration {d n : ℕ}
    (classes : Fin n → Set (regularPolytopes d))
    (hmem : ∀ i, classes i ∈ similarityClasses d)
    (hinj : Function.Injective classes)
    (hcover : ∀ S, S ∈ similarityClasses d → ∃ i, classes i = S) :
    platonicCount d = n := by
  classical
  apply platonicCount_eq_of_equiv_fin
  let chooseIndex (S : similarityClasses d) : Fin n :=
    Classical.choose (hcover S S.property)
  refine
    { toFun := chooseIndex
      invFun := fun i => ⟨classes i, hmem i⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro S
    apply Subtype.ext
    exact Classical.choose_spec (hcover S S.property)
  · intro i
    apply hinj
    exact Classical.choose_spec (hcover (classes i) (hmem i))

theorem platonicCount_eq_top_of_injective_classes {d : ℕ}
    (classes : ℕ → Set (regularPolytopes d))
    (hmem : ∀ n, classes n ∈ similarityClasses d)
    (hinj : Function.Injective classes) :
    platonicCount d = ⊤ := by
  rw [platonicCount_eq_top_iff]
  exact Set.infinite_of_injective_forall_mem hinj hmem

theorem platonicCount_eq_of_representatives {d n : ℕ}
    (representatives : Fin n → regularPolytopes d)
    (hdistinct : ∀ i j,
      regularSimilar d (representatives i) (representatives j) → i = j)
    (hcover : ∀ P, ∃ i, regularSimilar d (representatives i) P) :
    platonicCount d = n := by
  apply platonicCount_eq_of_exact_enumeration
    (fun i => similarityClass d (representatives i))
  · intro i
    exact ⟨representatives i, rfl⟩
  · intro i j hij
    exact hdistinct i j ((similarityClass_eq_iff).1 hij)
  · intro S hS
    rcases hS with ⟨P, rfl⟩
    rcases hcover P with ⟨i, hi⟩
    exact ⟨i, (similarityClass_eq_iff).2 hi⟩

theorem platonicCount_eq_top_of_pairwise_nonsimilar
    {d : ℕ} (polytopes : ℕ → regularPolytopes d)
    (hdistinct : ∀ i j, regularSimilar d (polytopes i) (polytopes j) → i = j) :
    platonicCount d = ⊤ := by
  apply platonicCount_eq_top_of_injective_classes
    (fun n => similarityClass d (polytopes n))
  · intro n
    exact ⟨polytopes n, rfl⟩
  · intro i j hij
    exact hdistinct i j ((similarityClass_eq_iff).1 hij)

/-- An infinite regular-polytope family with injective vertex counts gives
infinitely many similarity classes. -/
theorem platonicCount_eq_top_of_injective_vertex_cards
    {d : ℕ} (polytopes : ℕ → regularPolytopes d)
    (hcards : Function.Injective
      (fun n => (polytopes n).1.vertices.card)) :
    platonicCount d = ⊤ := by
  apply platonicCount_eq_top_of_pairwise_nonsimilar polytopes
  intro i j hij
  apply hcards
  exact similar_vertex_card_eq hij

/-- For an exhaustive finite list of regular polytopes, injective vertex
counts certify that the listed similarity classes are distinct. -/
theorem platonicCount_eq_of_vertex_card_representatives {d n : ℕ}
    (representatives : Fin n → regularPolytopes d)
    (hcards : Function.Injective
      (fun i => (representatives i).1.vertices.card))
    (hcover : ∀ P, ∃ i, regularSimilar d (representatives i) P) :
    platonicCount d = n := by
  apply platonicCount_eq_of_representatives representatives
  · intro i j hij
    apply hcards
    exact similar_vertex_card_eq hij
  · exact hcover

/-- A finite family of pairwise non-similar regular polytopes gives a
lower bound on the number of similarity classes. -/
theorem le_platonicCount_of_pairwise_nonsimilar {d n : ℕ}
    (representatives : Fin n → regularPolytopes d)
    (hdistinct : ∀ i j,
      regularSimilar d (representatives i) (representatives j) → i = j) :
    n ≤ platonicCount d := by
  let toQuotient : Fin n →
      Quotient (regularSimilaritySetoid d) :=
    fun i => Quotient.mk (regularSimilaritySetoid d) (representatives i)
  have hinjective : Function.Injective toQuotient := by
    intro i j hij
    apply hdistinct i j
    exact Quotient.exact hij
  rw [platonicCount_eq_card_similarityQuotient]
  simpa using ENat.card_le_card_of_injective hinjective

/-- A finite-valued invariant which is complete for similarity gives an
upper bound on the number of similarity classes.  No invariance under
similarity is needed: choose one representative from each class and use
completeness to prove that the resulting class code is injective. -/
theorem platonicCount_le_of_complete_invariant {d n : ℕ}
    (code : regularPolytopes d → Fin n)
    (hcomplete : ∀ P Q, code P = code Q →
      regularSimilar d P Q) :
    platonicCount d ≤ n := by
  let classCode : similarityClasses d → Fin n :=
    fun S => code (classRepresentative S)
  have hinjective : Function.Injective classCode := by
    intro S T hcode
    apply Subtype.ext
    rw [classRepresentative_spec S,
      classRepresentative_spec T]
    exact (similarityClass_eq_iff).2
      (hcomplete _ _ hcode)
  rw [platonicCount_eq_encard_similarityClasses]
  change ENat.card (similarityClasses d) ≤ n
  simpa using ENat.card_le_card_of_injective hinjective

end Submission.Helpers
