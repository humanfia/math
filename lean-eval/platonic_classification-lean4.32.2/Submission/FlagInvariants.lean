import Submission.SymmetryInvariants
import Submission.FaceFiniteness

namespace Submission.FlagInvariants

open LeanEval.Geometry.PlatonicClassification
open Submission.PolytopeFaces
open Submission.SymmetryInvariants

open scoped Topology

/-- A finite sequence is affinely independent if, at every step, a
linear functional is unchanged on the prefix and strictly drops at the
new point. -/
theorem affineIndependent_of_separating_chain
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ (n : ℕ) (p : Fin (n + 1) → V),
      (∀ i : Fin n, ∃ l : V →ₗ[ℝ] ℝ,
        (∀ j : Fin (n + 1), j ≤ i.castSucc →
          l (p j) = l (p i.castSucc)) ∧
        l (p i.succ) < l (p i.castSucc)) →
      AffineIndependent ℝ p := by
  intro n
  induction n with
  | zero =>
      intro p _h
      letI : Subsingleton (Fin 1) :=
        ⟨fun i j => Fin.ext (by omega)⟩
      exact affineIndependent_of_subsingleton ℝ p
  | succ n ih =>
      intro p h
      let q : Fin (n + 1) → V :=
        fun i => p i.castSucc
      have hq :
          ∀ i : Fin n, ∃ l : V →ₗ[ℝ] ℝ,
            (∀ j : Fin (n + 1), j ≤ i.castSucc →
              l (q j) = l (q i.castSucc)) ∧
            l (q i.succ) < l (q i.castSucc) := by
        intro i
        rcases h i.castSucc with ⟨l, hl, hlt⟩
        refine ⟨l, ?_, ?_⟩
        · intro j hj
          exact hl j.castSucc (by simpa using hj)
        · simpa only [q, Fin.succ_castSucc] using hlt
      have hqIndependent : AffineIndependent ℝ q :=
        ih q hq
      let e :
          {i : Fin (n + 2) | i ≠ Fin.last (n + 1)} ↪
            Fin (n + 1) :=
        { toFun := fun i => i.1.castPred i.2
          inj' := by
            intro i j hij
            apply Subtype.ext
            apply Fin.ext
            exact congrArg
              (fun x : Fin (n + 1) => x.val) hij }
      have hprefix :
          AffineIndependent ℝ
            (fun i :
              {j : Fin (n + 2) |
                j ≠ Fin.last (n + 1)} => p i) := by
        have hpullback :
            (q ∘ ⇑e) =
              (fun i :
                {j : Fin (n + 2) |
                  j ≠ Fin.last (n + 1)} => p i) := by
          funext i
          change p (i.1.castPred i.2).castSucc = p i.1
          rw [Fin.castSucc_castPred]
        rw [← hpullback]
        exact hqIndependent.comp_embedding e
      refine
        AffineIndependent.affineIndependent_of_notMem_span
          hprefix ?_
      rcases h (Fin.last n) with ⟨l, hl, hlt⟩
      let M : ℝ := l (p (Fin.last n).castSucc)
      let H : AffineSubspace ℝ V :=
        (affineSpan ℝ ({M} : Set ℝ)).comap
          l.toAffineMap
      have hgenerators :
          p '' {i : Fin (n + 2) |
            i ≠ Fin.last (n + 1)} ⊆ H := by
        rintro _ ⟨i, hi, rfl⟩
        have hile :
            i ≤ (Fin.last n).castSucc := by
          have hilt :
              i < Fin.last (n + 1) :=
            Fin.lt_last_iff_ne_last.mpr hi
          simp only [Fin.lt_def, Fin.val_last,
            Fin.le_iff_val_le_val, Fin.val_castSucc] at hilt ⊢
          omega
        have heq := hl i hile
        change l (p i) ∈ affineSpan ℝ ({M} : Set ℝ)
        rw [AffineSubspace.mem_affineSpan_singleton]
        simpa [M] using heq
      intro hlast
      have hlastH :
          p (Fin.last (n + 1)) ∈ H :=
        (affineSpan_le.2 hgenerators) hlast
      have heq :
          l (p (Fin.last (n + 1))) = M := by
        change
          l (p (Fin.last (n + 1))) ∈
            affineSpan ℝ ({M} : Set ℝ) at hlastH
        rw [AffineSubspace.mem_affineSpan_singleton] at hlastH
        simpa using hlastH
      have hsucc :
          (Fin.last n).succ =
            Fin.last (n + 1) := by
        ext
        rfl
      rw [hsucc] at hlt
      exact (ne_of_lt hlt) (by simpa [M] using heq)

/-- The centroid of the vertices contained in an exposed face. -/
noncomputable def faceCentroid {d : ℕ} (P : ConvexPolytope d)
    (F : Set (E d)) : E d :=
  (faceVertices P F).centroid ℝ id

/-- A nonempty exposed face contains the centroid of its vertices. -/
theorem faceCentroid_mem {d : ℕ} (P : ConvexPolytope d)
    {F : Set (E d)} (hF : P.IsFace F) :
    faceCentroid P F ∈ F := by
  have hcentroid :
      (faceVertices P F).centroid ℝ id ∈
        convexHull ℝ (faceVertices P F : Set (E d)) :=
    (faceVertices P F).centroid_mem_convexHull (R := ℝ)
      (faceVertices_nonempty P hF.1 hF.2)
  rw [← exposedFace_eq_convexHull_faceVertices P hF.1 hF.2]
    at hcentroid
  simpa only [faceCentroid] using hcentroid

/-- A chosen continuous linear functional exposing a nonempty face. -/
noncomputable def faceExposingFunctional {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) : StrongDual ℝ (E d) :=
  Classical.choose (hF.1 hF.2)

theorem faceExposingFunctional_spec {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    F =
      {x ∈ P.toSet |
        ∀ y ∈ P.toSet,
          faceExposingFunctional P hF y ≤
            faceExposingFunctional P hF x} :=
  Classical.choose_spec (hF.1 hF.2)

private theorem map_faceCentroid {d : ℕ}
    (P : ConvexPolytope d) (l : StrongDual ℝ (E d))
    {F : Set (E d)} (hF : P.IsFace F) :
    l (faceCentroid P F) =
      ∑ x ∈ faceVertices P F,
        ((faceVertices P F).card : ℝ)⁻¹ * l x := by
  let s := faceVertices P F
  have hs : s.Nonempty :=
    faceVertices_nonempty P hF.1 hF.2
  rw [faceCentroid, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination
      s id (s.centroidWeights ℝ)
      (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [s]

/-- Along a strict inclusion of nonempty exposed faces, the exposing
functional of the smaller face strictly separates their vertex
centroids. -/
theorem faceExposingFunctional_centroid_lt {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hFG : F ⊂ G) :
    faceExposingFunctional P hF (faceCentroid P G) <
      faceExposingFunctional P hF (faceCentroid P F) := by
  classical
  let l := faceExposingFunctional P hF
  let s := faceVertices P G
  have hs : s.Nonempty :=
    faceVertices_nonempty P hG.1 hG.2
  have hcentroidMax :
      ∀ y ∈ P.toSet, l y ≤ l (faceCentroid P F) := by
    have hmem :
        faceCentroid P F ∈
          {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
      rw [← faceExposingFunctional_spec P hF]
      exact faceCentroid_mem P hF
    exact hmem.2
  have houtside :
      ∃ z ∈ s, z ∉ F := by
    by_contra h
    push Not at h
    have hGF : G ⊆ F := by
      rw [exposedFace_eq_convexHull_faceVertices
        P hG.1 hG.2]
      apply convexHull_min
      · intro z hz
        exact h z hz
      · exact hF.1.convex
          (convex_convexHull ℝ
            (P.vertices : Set (E d)))
    exact hFG.2 hGF
  rcases houtside with ⟨z, hzs, hzF⟩
  have hzG : z ∈ G :=
    (mem_faceVertices P G z).1 hzs |>.2
  have hzP : z ∈ P.toSet := hG.1.subset hzG
  have hzlt :
      l z < l (faceCentroid P F) := by
    have hzNotMax :
        ¬∀ y ∈ P.toSet, l y ≤ l z := by
      intro hzMax
      apply hzF
      rw [faceExposingFunctional_spec P hF]
      exact ⟨hzP, hzMax⟩
    push Not at hzNotMax
    rcases hzNotMax with ⟨y, hyP, hy⟩
    exact hy.trans_le (hcentroidMax y hyP)
  have hcardPos : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hinvPos : 0 < (s.card : ℝ)⁻¹ :=
    inv_pos.mpr hcardPos
  have hsum :
      (∑ x ∈ s, (s.card : ℝ)⁻¹ * l x) <
        ∑ x ∈ s,
          (s.card : ℝ)⁻¹ * l (faceCentroid P F) := by
    apply Finset.sum_lt_sum
    · intro x hx
      apply mul_le_mul_of_nonneg_left _ hinvPos.le
      apply hcentroidMax
      exact hG.1.subset
        ((mem_faceVertices P G x).1 hx).2
    · exact
        ⟨z, hzs,
          mul_lt_mul_of_pos_left hzlt hinvPos⟩
  rw [map_faceCentroid P l hG]
  calc
    (∑ x ∈ s, (s.card : ℝ)⁻¹ * l x) <
        ∑ x ∈ s,
          (s.card : ℝ)⁻¹ * l (faceCentroid P F) :=
      hsum
    _ = l (faceCentroid P F) := by
      simp [hcardPos.ne']

/-- A set has affine dimension zero exactly when it is subsingleton. -/
theorem faceDim_eq_zero_iff_subsingleton {d : ℕ}
    (F : Set (E d)) :
    ConvexPolytope.faceDim F = 0 ↔ F.Subsingleton := by
  rw [ConvexPolytope.faceDim, Submodule.finrank_eq_zero,
    vectorSpan_eq_bot_iff_subsingleton]

/-- Every nonempty exposed zero-dimensional face is a singleton, and
its unique point is one of the polytope's listed vertices. -/
theorem zeroDimensional_face_eq_singleton_vertex {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F)
    (hdim : ConvexPolytope.faceDim F = 0) :
    ∃ v ∈ P.vertices, F = {v} := by
  have hsub : F.Subsingleton :=
    (faceDim_eq_zero_iff_subsingleton F).1 hdim
  rcases faceVertices_nonempty P hF.1 hF.2 with ⟨v, hv⟩
  have hvData := (mem_faceVertices P F v).1 hv
  refine ⟨v, hvData.1, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact Set.mem_singleton_iff.mpr (hsub hx hvData.2)
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hvData.2

/-- The rank-zero face in any flag is a singleton vertex. -/
theorem flag_zero_face_eq_singleton_vertex {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag)
    (k : Fin d) (hk : k.val = 0) :
    ∃ v ∈ P.vertices, F.face k = {v} := by
  apply zeroDimensional_face_eq_singleton_vertex P (F.isFace k)
  rw [F.dim_eq k, hk]

/-- A symmetry transports the vertices lying in a set when it transports
that set. -/
theorem symmetry_image_faceVertices {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F G : Set (E d)}
    (hFG : (φ : E d → E d) '' F = G) :
    (faceVertices P F).image φ = faceVertices P G := by
  classical
  apply Finset.coe_injective
  simp only [Finset.coe_image]
  rw [coe_faceVertices, coe_faceVertices,
    Set.image_inter φ.injective, hFG,
    symmetry_image_vertices P φ hφ]

/-- Corresponding faces under a symmetry contain the same number of
vertices. -/
theorem symmetry_faceVertices_card_eq {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F G : Set (E d)}
    (hFG : (φ : E d → E d) '' F = G) :
    (faceVertices P F).card = (faceVertices P G).card := by
  rw [← symmetry_image_faceVertices P φ hφ hFG,
    Finset.card_image_of_injective _ φ.injective]

private theorem affineIsometry_map_centroid {d : ℕ}
    (φ : ConvexPolytope.Isom d) (s : Finset (E d))
    (hs : s.Nonempty) :
    φ (s.centroid ℝ id) =
      s.centroid ℝ (fun x => φ x) := by
  change
    φ (s.affineCombination ℝ id (s.centroidWeights ℝ)) =
      s.affineCombination ℝ (fun x => φ x)
        (s.centroidWeights ℝ)
  calc
    φ (s.affineCombination ℝ id (s.centroidWeights ℝ)) =
        φ.toAffineEquiv
          (s.affineCombination ℝ id (s.centroidWeights ℝ)) := rfl
    _ = s.affineCombination ℝ
          (φ.toAffineEquiv ∘ id) (s.centroidWeights ℝ) :=
      s.map_affineCombination
        id (s.centroidWeights ℝ)
        (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)
        φ.toAffineEquiv.toAffineMap
    _ = s.affineCombination ℝ (fun x => φ x)
          (s.centroidWeights ℝ) := by
      congr 1

/-- A symmetry carries the vertex centroid of a transported nonempty
exposed face to the target face centroid. -/
theorem symmetry_faceCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F G : Set (E d)}
    (hF : P.IsFace F)
    (hFG : (φ : E d → E d) '' F = G) :
    φ (faceCentroid P F) = faceCentroid P G := by
  rw [faceCentroid, faceCentroid,
    affineIsometry_map_centroid φ (faceVertices P F)
      (faceVertices_nonempty P hF.1 hF.2)]
  apply
    (faceVertices P F).centroid_eq_of_inj_on_of_image_eq
      (s₂ := faceVertices P G) ℝ
  · intro _ _ _ _ h
    exact φ.injective h
  · intro _ _ _ _ h
    exact h
  · simpa only [Finset.coe_image, Set.image_id] using congrArg
      (fun s : Finset (E d) => (s : Set (E d)))
      (symmetry_image_faceVertices P φ hφ hFG)

/-- The centroid at each rank of a flag. -/
noncomputable def flagCentroid {d : ℕ} (P : ConvexPolytope d)
    (F : P.Flag) (k : Fin d) : E d :=
  faceCentroid P (F.face k)

/-- Flag-face centroids lie in their corresponding faces. -/
theorem flagCentroid_mem {d : ℕ} (P : ConvexPolytope d)
    (F : P.Flag) (k : Fin d) :
    flagCentroid P F k ∈ F.face k :=
  faceCentroid_mem P (F.isFace k)

/-- Regularity makes the number of vertices in every corresponding
rank of two flags equal. -/
theorem regular_flagFaceVertices_card_eq {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) (k : Fin d) :
    (faceVertices P (F.face k)).card =
      (faceVertices P (G.face k)).card := by
  rcases hP.2 F G with ⟨φ, hφ, hfaces⟩
  exact symmetry_faceVertices_card_eq P φ hφ (hfaces k)

/-- A flag-transitive symmetry carries all centroids in one flag to
the corresponding centroids in another. -/
theorem regular_flagCentroids_congruent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    ∃ φ : ConvexPolytope.Isom d,
      P.isSymmetry φ ∧
        ∀ k : Fin d, φ (flagCentroid P F k) =
          flagCentroid P G k := by
  rcases hP.2 F G with ⟨φ, hφ, hfaces⟩
  refine ⟨φ, hφ, ?_⟩
  intro k
  exact
    symmetry_faceCentroid P φ hφ (F.isFace k) (hfaces k)

/-- The complete distance matrix of flag-face centroids is independent
of the selected flag of a regular polytope. -/
theorem regular_flagCentroid_dist_eq {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) (i j : Fin d) :
    dist (flagCentroid P F i) (flagCentroid P F j) =
      dist (flagCentroid P G i) (flagCentroid P G j) := by
  rcases regular_flagCentroids_congruent P hP F G with
    ⟨φ, _hφ, hcentroids⟩
  calc
    dist (flagCentroid P F i) (flagCentroid P F j) =
        dist (φ (flagCentroid P F i))
          (φ (flagCentroid P F j)) :=
      (φ.isometry.dist_eq _ _).symm
    _ = dist (flagCentroid P G i)
          (flagCentroid P G j) := by
      rw [hcentroids i, hcentroids j]

/-- The centroid chain of a flag, extended by the centroid of the whole
polytope as its final point. -/
noncomputable def extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    Fin (d + 1) → E d :=
  Fin.lastCases (vertexCentroid P) (flagCentroid P F)

/-- The face chain of a flag, extended by the whole polytope as its
final face. -/
def extendedFlagFace {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    Fin (d + 1) → Set (E d) :=
  Fin.lastCases P.toSet F.face

@[simp]
theorem extendedFlagCentroid_castSucc {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (k : Fin d) :
    extendedFlagCentroid P F k.castSucc =
      flagCentroid P F k := by
  simp [extendedFlagCentroid]

@[simp]
theorem extendedFlagCentroid_last {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    extendedFlagCentroid P F (Fin.last d) =
      vertexCentroid P := by
  simp [extendedFlagCentroid]

@[simp]
theorem extendedFlagFace_castSucc {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (k : Fin d) :
    extendedFlagFace P F k.castSucc = F.face k := by
  simp [extendedFlagFace]

@[simp]
theorem extendedFlagFace_last {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    extendedFlagFace P F (Fin.last d) = P.toSet := by
  simp [extendedFlagFace]

/-- Every member of the extended flag chain is a face. -/
theorem extendedFlagFace_isFace {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag)
    (k : Fin (d + 1)) :
    P.IsFace (extendedFlagFace P F k) := by
  cases k using Fin.lastCases with
  | last =>
      simp only [extendedFlagFace_last]
      refine ⟨IsExposed.refl P.toSet, ?_⟩
      exact (convexHull_nonempty_iff (𝕜 := ℝ)).2
        (Finset.coe_nonempty.mpr P.vertices_nonempty)
  | cast k =>
      simpa using F.isFace k

/-- The extended face chain is monotone. -/
theorem extendedFlagFace_mono {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag)
    {i j : Fin (d + 1)} (hij : i ≤ j) :
    extendedFlagFace P F i ⊆ extendedFlagFace P F j := by
  cases i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last d :=
        le_antisymm (Fin.le_last j) hij
      subst j
      exact Set.Subset.rfl
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simpa only [extendedFlagFace_castSucc,
            extendedFlagFace_last] using (F.isFace i).1.subset
      | cast j =>
          have hij' : i ≤ j := by
            simpa using hij
          rcases hij'.eq_or_lt with hij' | hij'
          · subst j
            exact Set.Subset.rfl
          · simpa only [extendedFlagFace_castSucc] using
              (F.strict_mono i j hij').1

/-- Under full-dimensionality, the extended face chain is strictly
increasing. -/
theorem extendedFlagFace_strict_mono {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) {i j : Fin (d + 1)} (hij : i < j) :
    extendedFlagFace P F i ⊂ extendedFlagFace P F j := by
  have hPdim :
      ConvexPolytope.faceDim P.toSet = d := by
    exact hP
  cases i using Fin.lastCases with
  | last =>
      exact (not_lt_of_ge (Fin.le_last j) hij).elim
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          apply Set.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · simpa only [extendedFlagFace_castSucc,
              extendedFlagFace_last] using (F.isFace i).1.subset
          intro heq
          have heq' : F.face i = P.toSet := by
            simpa only [extendedFlagFace_castSucc,
              extendedFlagFace_last] using heq
          have hdim :=
            congrArg ConvexPolytope.faceDim heq'
          rw [F.dim_eq i, hPdim] at hdim
          exact (Nat.ne_of_lt i.isLt) hdim
      | cast j =>
          simpa only [extendedFlagFace_castSucc] using
            F.strict_mono i j (by simpa using hij)

theorem faceCentroid_toSet_eq_vertexCentroid {d : ℕ}
    (P : ConvexPolytope d) :
    faceCentroid P P.toSet = vertexCentroid P := by
  classical
  have hvertices :
      faceVertices P P.toSet = P.vertices := by
    ext x
    rw [mem_faceVertices]
    constructor
    · exact And.left
    · intro hx
      exact
        ⟨hx, subset_convexHull ℝ
          (P.vertices : Set (E d)) hx⟩
  simp [faceCentroid, vertexCentroid, hvertices]

/-- The centroids of the extended face chain are exactly the extended
flag-centroid points. -/
theorem extendedFlagCentroid_eq_faceCentroid {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag)
    (k : Fin (d + 1)) :
    extendedFlagCentroid P F k =
      faceCentroid P (extendedFlagFace P F k) := by
  cases k using Fin.lastCases with
  | last =>
      simp [faceCentroid_toSet_eq_vertexCentroid]
  | cast k =>
      simp only [extendedFlagCentroid_castSucc,
        extendedFlagFace_castSucc, flagCentroid]

/-- Each face's exposing functional strictly drops between consecutive
points of the extended centroid chain. -/
theorem extendedFlagCentroid_exposing_lt {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    faceExposingFunctional P
        (extendedFlagFace_isFace P F i.castSucc)
        (extendedFlagCentroid P F i.succ) <
      faceExposingFunctional P
        (extendedFlagFace_isFace P F i.castSucc)
        (extendedFlagCentroid P F i.castSucc) := by
  rw [extendedFlagCentroid_eq_faceCentroid,
    extendedFlagCentroid_eq_faceCentroid]
  exact
    faceExposingFunctional_centroid_lt P
      (extendedFlagFace_isFace P F i.castSucc)
      (extendedFlagFace_isFace P F i.succ)
      (extendedFlagFace_strict_mono P hP F
        Fin.castSucc_lt_succ)

/-- The extended centroid chain of every flag in a full-dimensional
polytope is affinely independent. -/
theorem extendedFlagCentroid_affineIndependent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    AffineIndependent ℝ (extendedFlagCentroid P F) := by
  apply affineIndependent_of_separating_chain d
    (extendedFlagCentroid P F)
  intro i
  let hFi := extendedFlagFace_isFace P F i.castSucc
  let l : StrongDual ℝ (E d) :=
    faceExposingFunctional P hFi
  refine ⟨l.toLinearMap, ?_, ?_⟩
  · intro j hji
    have hcj :
        extendedFlagCentroid P F j ∈
          extendedFlagFace P F i.castSucc := by
      apply extendedFlagFace_mono P F hji
      rw [extendedFlagCentroid_eq_faceCentroid]
      exact faceCentroid_mem P
        (extendedFlagFace_isFace P F j)
    have hci :
        extendedFlagCentroid P F i.castSucc ∈
          extendedFlagFace P F i.castSucc := by
      rw [extendedFlagCentroid_eq_faceCentroid]
      exact faceCentroid_mem P hFi
    have hjMax :
        ∀ y ∈ P.toSet,
          l y ≤ l (extendedFlagCentroid P F j) := by
      have hj :
          extendedFlagCentroid P F j ∈
            {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
        rw [← faceExposingFunctional_spec P hFi]
        exact hcj
      exact hj.2
    have hiMax :
        ∀ y ∈ P.toSet,
          l y ≤
            l (extendedFlagCentroid P F i.castSucc) := by
      have hi :
          extendedFlagCentroid P F i.castSucc ∈
            {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
        rw [← faceExposingFunctional_spec P hFi]
        exact hci
      exact hi.2
    exact le_antisymm
      (hiMax _ ((extendedFlagFace_isFace P F
        i.castSucc).1.subset hcj))
      (hjMax _ ((extendedFlagFace_isFace P F
        i.castSucc).1.subset hci))
  · exact extendedFlagCentroid_exposing_lt P hP F i

/-- The centroid chain of a flag is an affine basis of the ambient
Euclidean space. -/
noncomputable def flagAffineBasis {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    AffineBasis (Fin (d + 1)) ℝ (E d) where
  toFun := extendedFlagCentroid P F
  ind' := extendedFlagCentroid_affineIndependent P hP F
  tot' := by
    apply
      (extendedFlagCentroid_affineIndependent P hP F).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp

@[simp]
theorem flagAffineBasis_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin (d + 1)) :
    flagAffineBasis P hP F i =
      extendedFlagCentroid P F i :=
  rfl

/-- A flag-transitive symmetry carries the complete extended centroid
chain of one flag to that of another. -/
theorem regular_extendedFlagCentroids_congruent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    ∃ φ : ConvexPolytope.Isom d,
      P.isSymmetry φ ∧
        ∀ k : Fin (d + 1),
          φ (extendedFlagCentroid P F k) =
            extendedFlagCentroid P G k := by
  rcases hP.2 F G with ⟨φ, hφ, hfaces⟩
  refine ⟨φ, hφ, ?_⟩
  refine Fin.lastCases ?_ ?_
  · simp [symmetry_vertexCentroid P φ hφ]
  · intro k
    simp only [extendedFlagCentroid_castSucc]
    exact
      symmetry_faceCentroid P φ hφ (F.isFace k) (hfaces k)

/-- The complete distance matrix of the extended centroid chain is an
invariant of a regular polytope, independent of the selected flag. -/
theorem regular_extendedFlagCentroid_dist_eq {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) (i j : Fin (d + 1)) :
    dist (extendedFlagCentroid P F i)
        (extendedFlagCentroid P F j) =
      dist (extendedFlagCentroid P G i)
        (extendedFlagCentroid P G j) := by
  rcases regular_extendedFlagCentroids_congruent P hP F G with
    ⟨φ, _hφ, hcentroids⟩
  calc
    dist (extendedFlagCentroid P F i)
        (extendedFlagCentroid P F j) =
        dist (φ (extendedFlagCentroid P F i))
          (φ (extendedFlagCentroid P F j)) :=
      (φ.isometry.dist_eq _ _).symm
    _ = dist (extendedFlagCentroid P G i)
          (extendedFlagCentroid P G j) := by
      rw [hcentroids i, hcentroids j]

/-- A symmetry carrying one complete flag to another is unique. The
extended flag-centroid chain is an affine basis, so agreement on the
flag faces forces agreement on that basis. -/
theorem symmetry_eq_of_flag_faces {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag)
    (φ ψ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (hψ : P.isSymmetry ψ)
    (hφfaces :
      ∀ k : Fin d,
        (φ : E d → E d) '' F.face k = G.face k)
    (hψfaces :
      ∀ k : Fin d,
        (ψ : E d → E d) '' F.face k = G.face k) :
    φ = ψ := by
  have hφcentroids :
      ∀ k : Fin (d + 1),
        φ (extendedFlagCentroid P F k) =
          extendedFlagCentroid P G k := by
    refine Fin.lastCases ?_ ?_
    · simp [symmetry_vertexCentroid P φ hφ]
    · intro k
      simp only [extendedFlagCentroid_castSucc]
      exact symmetry_faceCentroid P φ hφ
        (F.isFace k) (hφfaces k)
  have hψcentroids :
      ∀ k : Fin (d + 1),
        ψ (extendedFlagCentroid P F k) =
          extendedFlagCentroid P G k := by
    refine Fin.lastCases ?_ ?_
    · simp [symmetry_vertexCentroid P ψ hψ]
    · intro k
      simp only [extendedFlagCentroid_castSucc]
      exact symmetry_faceCentroid P ψ hψ
        (F.isFace k) (hψfaces k)
  apply AffineIsometryEquiv.toAffineEquiv_injective
  apply AffineEquiv.ext_on
    (flagAffineBasis P hP.1 F).tot
  rintro _ ⟨k, rfl⟩
  exact (hφcentroids k).trans (hψcentroids k).symm

/-- The unique regular symmetry carrying one flag to another. -/
noncomputable def flagTransport {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    ConvexPolytope.Isom d :=
  Classical.choose (hP.2 F G)

theorem flagTransport_isSymmetry {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    P.isSymmetry (flagTransport P hP F G) :=
  (Classical.choose_spec (hP.2 F G)).1

theorem flagTransport_faces {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) (k : Fin d) :
    (flagTransport P hP F G : E d → E d) ''
        F.face k =
      G.face k :=
  (Classical.choose_spec (hP.2 F G)).2 k

/-- The canonical transport from a flag to itself is the identity. -/
theorem flagTransport_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    flagTransport P hP F F =
      AffineIsometryEquiv.refl ℝ (E d) := by
  apply symmetry_eq_of_flag_faces P hP F F
  · exact flagTransport_isSymmetry P hP F F
  · simp [ConvexPolytope.isSymmetry]
  · exact flagTransport_faces P hP F F
  · intro k
    simp

/-- Canonical flag transports compose. -/
theorem flagTransport_trans {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G H : P.Flag) :
    (flagTransport P hP F G).trans
        (flagTransport P hP G H) =
      flagTransport P hP F H := by
  apply symmetry_eq_of_flag_faces P hP F H
  · rw [ConvexPolytope.isSymmetry]
    rw [AffineIsometryEquiv.coe_trans]
    calc
      ((flagTransport P hP G H : E d → E d) ∘
            (flagTransport P hP F G : E d → E d)) '' P.toSet =
          (flagTransport P hP G H : E d → E d) ''
            ((flagTransport P hP F G : E d → E d) ''
              P.toSet) :=
        by
          change
            (fun x : E d =>
              flagTransport P hP G H
                (flagTransport P hP F G x)) '' P.toSet =
              (flagTransport P hP G H : E d → E d) ''
                ((flagTransport P hP F G : E d → E d) ''
                  P.toSet)
          exact (Set.image_image _ _ _).symm
      _ = P.toSet := by
        rw [flagTransport_isSymmetry P hP F G,
          flagTransport_isSymmetry P hP G H]
  · exact flagTransport_isSymmetry P hP F H
  · intro k
    rw [AffineIsometryEquiv.coe_trans]
    calc
      ((flagTransport P hP G H : E d → E d) ∘
            (flagTransport P hP F G : E d → E d)) '' F.face k =
          (flagTransport P hP G H : E d → E d) ''
            ((flagTransport P hP F G : E d → E d) ''
              F.face k) :=
        by
          change
            (fun x : E d =>
              flagTransport P hP G H
                (flagTransport P hP F G x)) '' F.face k =
              (flagTransport P hP G H : E d → E d) ''
                ((flagTransport P hP F G : E d → E d) ''
                  F.face k)
          exact (Set.image_image _ _ _).symm
      _ = H.face k := by
        rw [flagTransport_faces P hP F G,
          flagTransport_faces P hP G H]
  · exact flagTransport_faces P hP F H

/-- Flags with pointwise equal face families are equal. -/
theorem flag_eq_of_faces {d : ℕ}
    (P : ConvexPolytope d) {F G : P.Flag}
    (h : ∀ k, F.face k = G.face k) :
    F = G := by
  cases F with
  | mk Fface FisFace Fdim Fmono =>
      cases G with
      | mk Gface GisFace Gdim Gmono =>
          simp only at h
          have hface : Fface = Gface := funext h
          subst Gface
          rfl

/-- The flag obtained by applying a symmetry to a fixed base flag. -/
noncomputable def symmetryToFlag {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) :
    Symmetry P → P.Flag :=
  fun φ => mapFlag P φ.1 φ.2 F

/-- For a regular polytope, the action on a fixed flag faithfully
encodes every symmetry. -/
theorem symmetryToFlag_injective {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    Function.Injective (symmetryToFlag P F) := by
  intro φ ψ hφψ
  apply Subtype.ext
  apply symmetry_eq_of_flag_faces P hP F
    (symmetryToFlag P F φ) φ.1 ψ.1 φ.2 ψ.2
  · intro k
    rfl
  · intro k
    calc
      (ψ.1 : E d → E d) '' F.face k =
          (symmetryToFlag P F ψ).face k := rfl
      _ = (symmetryToFlag P F φ).face k := by
        rw [hφψ]

/-- Flag transitivity makes the action on a fixed base flag
surjective. -/
theorem symmetryToFlag_surjective {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    Function.Surjective (symmetryToFlag P F) := by
  intro G
  let φ : Symmetry P :=
    ⟨flagTransport P hP F G,
      flagTransport_isSymmetry P hP F G⟩
  refine ⟨φ, ?_⟩
  apply flag_eq_of_faces P
  intro k
  exact flagTransport_faces P hP F G k

/-- For any selected base flag of a regular polytope, its finite
symmetry type is equivalent to the type of all flags. -/
noncomputable def symmetryEquivFlags {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    Symmetry P ≃ P.Flag :=
  Equiv.ofBijective (symmetryToFlag P F)
    ⟨symmetryToFlag_injective P hP F,
      symmetryToFlag_surjective P hP F⟩

/-- Once a regular polytope has a flag, its complete flag type is
finite. -/
theorem finite_flags {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    Finite P.Flag := by
  letI : Finite (Symmetry P) :=
    finite_symmetry P hP.1
  exact Finite.of_equiv (Symmetry P)
    (symmetryEquivFlags P hP F)

end Submission.FlagInvariants
