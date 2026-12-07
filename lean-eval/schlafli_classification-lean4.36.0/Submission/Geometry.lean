import ChallengeDeps
import Submission.Flags

noncomputable section

namespace Submission.Geometry

open Affine
open LeanEval.Geometry.SchlafliClassification
open Submission.Flags

/-- An affinely independent family is convex independent. -/
theorem affineIndependent_convexIndependent {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] {p : ι → V}
    (hp : AffineIndependent ℝ p) :
    ConvexIndependent ℝ p := by
  intro s i hi
  exact (hp.mem_affineSpan_iff i s).1
    (convexHull_subset_affineSpan (𝕜 := ℝ) (p '' s) hi)

/-- The vertices of a full-dimensional simplex form an affine basis of
the ambient Euclidean space. -/
noncomputable def simplexAffineBasis {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    AffineBasis (Fin (n + 1)) ℝ (E n) where
  toFun := s.points
  ind' := s.independent
  tot' := s.span_eq_top (by simp [E])

@[simp]
theorem simplexAffineBasis_apply {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i : Fin (n + 1)) :
    simplexAffineBasis s i = s.points i :=
  rfl

@[simp]
theorem simplexAffineBasis_coord_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1)
    (i : Fin (n + 1)) :
    (simplexAffineBasis s).coord i
        (Finset.univ.affineCombination ℝ s.points w) =
      w i := by
  change
    (simplexAffineBasis s).coord i
        (Finset.univ.affineCombination ℝ (simplexAffineBasis s) w) =
      w i
  exact
    (simplexAffineBasis s).coord_apply_combination_of_mem
      (Finset.mem_univ i) hw

/-- The affine sum of the barycentric coordinates indexed by `fs`. -/
noncomputable def simplexFaceAffineMap {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (fs : Finset (Fin (n + 1))) :
    E n →ᵃ[ℝ] ℝ :=
  ∑ i ∈ fs, (simplexAffineBasis s).coord i

@[simp]
theorem simplexFaceAffineMap_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (fs : Finset (Fin (n + 1)))
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    simplexFaceAffineMap s fs
        (Finset.univ.affineCombination ℝ s.points w) =
      ∑ i ∈ fs, w i := by
  classical
  change
    (∑ i ∈ fs, (simplexAffineBasis s).coord i)
        (Finset.univ.affineCombination ℝ s.points w) =
      ∑ i ∈ fs, w i
  calc
    _ =
        ∑ i ∈ fs,
          (simplexAffineBasis s).coord i
            (Finset.univ.affineCombination ℝ s.points w) := by
      induction fs using Finset.induction_on with
      | empty => simp
      | @insert a fs ha ih => simp [ha, ih]
    _ = ∑ i ∈ fs, w i := by
      apply Finset.sum_congr rfl
      intro i _
      exact simplexAffineBasis_coord_affineCombination s hw i

/-- The linear part of a sum of barycentric coordinates. It exposes the
corresponding simplex face because the discarded affine offset cancels in
comparisons. -/
noncomputable def simplexFaceFunctional {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (fs : Finset (Fin (n + 1))) :
    StrongDual ℝ (E n) :=
  LinearMap.toContinuousLinearMap (simplexFaceAffineMap s fs).linear

theorem simplexFaceFunctional_le_iff {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (fs : Finset (Fin (n + 1))) (x y : E n) :
    simplexFaceFunctional s fs x ≤ simplexFaceFunctional s fs y ↔
      simplexFaceAffineMap s fs x ≤ simplexFaceAffineMap s fs y := by
  change
    (simplexFaceAffineMap s fs).linear x ≤
        (simplexFaceAffineMap s fs).linear y ↔
      simplexFaceAffineMap s fs x ≤ simplexFaceAffineMap s fs y
  have hx :
      simplexFaceAffineMap s fs x =
        (simplexFaceAffineMap s fs).linear x +
          simplexFaceAffineMap s fs 0 := by
    simpa [vadd_eq_add] using
      (simplexFaceAffineMap s fs).map_vadd (0 : E n) x
  have hy :
      simplexFaceAffineMap s fs y =
        (simplexFaceAffineMap s fs).linear y +
          simplexFaceAffineMap s fs 0 := by
    simpa [vadd_eq_add] using
      (simplexFaceAffineMap s fs).map_vadd (0 : E n) y
  rw [hx, hy, add_le_add_iff_right]

theorem simplexFaceAffineMap_le_one_of_mem_closedInterior {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (fs : Finset (Fin (n + 1))) {x : E n}
    (hx : x ∈ s.closedInterior) :
    simplexFaceAffineMap s fs x ≤ 1 := by
  rcases hx with ⟨w, hw, hwIcc, rfl⟩
  rw [simplexFaceAffineMap_affineCombination s fs hw, ← hw]
  exact
    Finset.sum_le_univ_sum_of_nonneg
      (fun i => (hwIcc i).1)

theorem simplexFaceAffineMap_eq_one_of_mem_face {n m : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    {fs : Finset (Fin (n + 1))} (hfs : fs.card = m + 1)
    {x : E n} (hx : x ∈ (s.face hfs).closedInterior) :
    simplexFaceAffineMap s fs x = 1 := by
  have hxclosed : x ∈ s.closedInterior :=
    s.closedInterior_face_subset_closedInterior hfs hx
  rcases hxclosed with ⟨w, hw, _, hwx⟩
  have hwface :
      (∀ i ∈ fs, 0 ≤ w i) ∧
        ∀ i ∉ fs, w i = 0 := by
    apply
      (s.affineCombination_mem_closedInterior_face_iff_nonneg
        hfs hw).1
    simpa [hwx] using hx
  rw [← hwx, simplexFaceAffineMap_affineCombination s fs hw]
  calc
    ∑ i ∈ fs, w i = ∑ i, w i :=
      Finset.sum_subset (Finset.subset_univ fs)
        (fun i _ hi => hwface.2 i hi)
    _ = 1 := hw

theorem mem_face_of_simplexFaceAffineMap_eq_one {n m : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    {fs : Finset (Fin (n + 1))} (hfs : fs.card = m + 1)
    {x : E n} (hx : x ∈ s.closedInterior)
    (hxone : simplexFaceAffineMap s fs x = 1) :
    x ∈ (s.face hfs).closedInterior := by
  rcases hx with ⟨w, hw, hwIcc, hwx⟩
  have hsumfs : ∑ i ∈ fs, w i = 1 := by
    rw [← simplexFaceAffineMap_affineCombination s fs hw, hwx]
    exact hxone
  rw [← hwx,
    s.affineCombination_mem_closedInterior_face_iff_nonneg hfs hw]
  refine ⟨fun i _ => (hwIcc i).1, ?_⟩
  intro j hj
  have hle :
      ∑ i ∈ insert j fs, w i ≤ ∑ i, w i :=
    Finset.sum_le_univ_sum_of_nonneg
      (s := insert j fs) (fun i => (hwIcc i).1)
  rw [Finset.sum_insert hj, hsumfs, hw] at hle
  exact le_antisymm (by linarith) (hwIcc j).1

/-- Every nonempty face spanned by a subset of simplex vertices is an
exposed face of the whole simplex. -/
theorem simplex_closedInterior_face_isExposed {n m : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    {fs : Finset (Fin (n + 1))} (hfs : fs.card = m + 1) :
    IsExposed ℝ s.closedInterior (s.face hfs).closedInterior := by
  intro hface
  refine ⟨simplexFaceFunctional s fs, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine
      ⟨s.closedInterior_face_subset_closedInterior hfs hx, ?_⟩
    intro y hy
    rw [simplexFaceFunctional_le_iff]
    exact
      (simplexFaceAffineMap_le_one_of_mem_closedInterior s fs hy).trans_eq
        (simplexFaceAffineMap_eq_one_of_mem_face s hfs hx).symm
  · rintro x ⟨hx, hmax⟩
    rcases hface with ⟨z, hz⟩
    have hzclosed : z ∈ s.closedInterior :=
      s.closedInterior_face_subset_closedInterior hfs hz
    have hzx := hmax z hzclosed
    rw [simplexFaceFunctional_le_iff] at hzx
    have hxone : simplexFaceAffineMap s fs x = 1 := by
      apply le_antisymm
      · exact simplexFaceAffineMap_le_one_of_mem_closedInterior s fs hx
      · rw [← simplexFaceAffineMap_eq_one_of_mem_face s hfs hz]
        exact hzx
    exact mem_face_of_simplexFaceAffineMap_eq_one s hfs hx hxone

/-- The vertices of a simplex are exactly the extreme points of its
closed interior. -/
theorem simplex_extremePoints_closedInterior {V : Type*}
    [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ V n) :
    Set.extremePoints ℝ s.closedInterior = Set.range s.points := by
  apply Set.Subset.antisymm
  · rw [← s.convexHull_eq_closedInterior]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    rw [mem_extremePoints]
    refine ⟨s.point_mem_closedInterior i, ?_⟩
    intro x hx y hy hxy
    rcases hx with ⟨wx, hwx, hwxIcc, rfl⟩
    rcases hy with ⟨wy, hwy, hwyIcc, rfl⟩
    rw [openSegment_eq_image_lineMap] at hxy
    rcases hxy with ⟨t, ht, hline⟩
    have hcoeff :
      ∀ j ∈ Finset.univ,
          (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j =
            AffineMap.lineMap (wx j) (wy j) t := by
      apply
        (s.independent.affineCombination_eq_lineMap_iff_weight_lineMap
          (Fintype.sum_pi_single' i (1 : ℝ)) hwx hwy t).1
      rw [Finset.univ.affineCombination_piSingle ℝ s.points
        (Finset.mem_univ i)]
      exact hline.symm
    have hxzero : ∀ j, j ≠ i → wx j = 0 := by
      intro j hji
      have hsum :
          (1 - t) * wx j + t * wy j = 0 := by
        simpa [hji, AffineMap.lineMap_apply_ring] using
          (hcoeff j (Finset.mem_univ j)).symm
      have hleft : 0 ≤ (1 - t) * wx j :=
        mul_nonneg (sub_nonneg.mpr ht.2.le) (hwxIcc j).1
      have hright : 0 ≤ t * wy j :=
        mul_nonneg ht.1.le (hwyIcc j).1
      have hz :=
        (add_eq_zero_iff_of_nonneg hleft hright).1 hsum
      exact (mul_eq_zero.mp hz.1).resolve_left
        (ne_of_gt (sub_pos.mpr ht.2))
    have hyzero : ∀ j, j ≠ i → wy j = 0 := by
      intro j hji
      have hsum :
          (1 - t) * wx j + t * wy j = 0 := by
        simpa [hji, AffineMap.lineMap_apply_ring] using
          (hcoeff j (Finset.mem_univ j)).symm
      have hleft : 0 ≤ (1 - t) * wx j :=
        mul_nonneg (sub_nonneg.mpr ht.2.le) (hwxIcc j).1
      have hright : 0 ≤ t * wy j :=
        mul_nonneg ht.1.le (hwyIcc j).1
      have hz :=
        (add_eq_zero_iff_of_nonneg hleft hright).1 hsum
      exact (mul_eq_zero.mp hz.2).resolve_left (ne_of_gt ht.1)
    have hwxi : wx i = 1 := by
      calc
        wx i = ∑ j, wx j := by
          symm
          apply Finset.sum_eq_single i
          · exact fun j _ hji => hxzero j hji
          · simp
        _ = 1 := hwx
    have hwyi : wy i = 1 := by
      calc
        wy i = ∑ j, wy j := by
          symm
          apply Finset.sum_eq_single i
          · exact fun j _ hji => hyzero j hji
          · simp
        _ = 1 := hwy
    have hwxeq : wx = Pi.single i 1 := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [hwxi]
      · simp [hji, hxzero j hji]
    have hwyeq : wy = Pi.single i 1 := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [hwyi]
      · simp [hji, hyzero j hji]
    constructor
    · rw [hwxeq, Finset.univ.affineCombination_piSingle ℝ s.points
        (Finset.mem_univ i)]
    · rw [hwyeq, Finset.univ.affineCombination_piSingle ℝ s.points
        (Finset.mem_univ i)]

/-- The convex polytope whose vertices are those of an affine simplex. -/
noncomputable def simplexPolytope {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    ConvexPolytope n where
  vertices := Finset.univ.image s.points
  vertices_nonempty := by
    simp
  vertices_eq_extremePoints := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Affine.Simplex.convexHull_eq_closedInterior]
    exact (simplex_extremePoints_closedInterior s).symm

theorem simplexPolytope_toSet {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    (simplexPolytope s).toSet = s.closedInterior := by
  change
    convexHull ℝ
        (↑(Finset.univ.image s.points) : Set (E n)) =
      s.closedInterior
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Affine.Simplex.convexHull_eq_closedInterior]

/-- A simplex polytope has the full ambient dimension. -/
theorem simplexPolytope_isFullDim {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    (simplexPolytope s).IsFullDim := by
  change
    Module.finrank ℝ
        (vectorSpan ℝ (simplexPolytope s).toSet) = n
  rw [simplexPolytope_toSet, ← s.convexHull_eq_closedInterior,
    ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  exact s.independent.finrank_vectorSpan (by simp)

/-- A simplex polytope has one more vertex than its dimension. -/
theorem simplexPolytope_vertexCard {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    (simplexPolytope s).vertices.card = n + 1 := by
  classical
  rw [simplexPolytope, Finset.card_image_of_injective]
  · simp
  · exact s.independent.injective

/-- The challenge dimension of a simplex face is its Mathlib simplex
dimension. -/
theorem simplex_closedInterior_faceDim {n m : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    {fs : Finset (Fin (n + 1))} (hfs : fs.card = m + 1) :
    ConvexPolytope.faceDim (s.face hfs).closedInterior = m := by
  unfold ConvexPolytope.faceDim
  rw [← (s.face hfs).convexHull_eq_closedInterior,
    ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  exact (s.face hfs).independent.finrank_vectorSpan (by simp)

/-- Every nonempty exposed face of a simplex is the convex hull of a
nonempty subset of its vertices. -/
theorem simplexPolytope_isFace_iff_exists_face {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (F : Set (E n)) :
    (simplexPolytope s).IsFace F ↔
      ∃ (fs : Finset (Fin (n + 1))) (m : ℕ),
        ∃ hfs : fs.card = m + 1,
          F = (s.face hfs).closedInterior := by
  classical
  constructor
  · rintro ⟨hface, hF⟩
    rw [simplexPolytope_toSet] at hface
    let fs : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i => s.points i ∈ F
    have hextreme :
        Set.extremePoints ℝ F = s.points '' (fs : Set (Fin (n + 1))) := by
      rw [hface.isExtreme.extremePoints_eq,
        simplex_extremePoints_closedInterior s]
      ext x
      constructor
      · rintro ⟨hxF, i, rfl⟩
        exact ⟨i, by simp [fs, hxF], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hiF : s.points i ∈ F := by
          simpa [fs] using hi
        exact ⟨hiF, ⟨i, rfl⟩⟩
    have hcompact : IsCompact F :=
      hface.isCompact s.isCompact_closedInterior
    have hconvex : Convex ℝ F := by
      apply hface.convex
      rw [← s.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ (Set.range s.points)
    have hfinite :
        (s.points '' (fs : Set (Fin (n + 1)))).Finite :=
      fs.finite_toSet.image s.points
    have hclosed :
        IsClosed
          (convexHull ℝ
            (s.points '' (fs : Set (Fin (n + 1))))) :=
      hfinite.isClosed_convexHull ℝ
    have hFhull :
        F =
          convexHull ℝ
            (s.points '' (fs : Set (Fin (n + 1)))) := by
      calc
        F = closure (convexHull ℝ (Set.extremePoints ℝ F)) :=
          (closure_convexHull_extremePoints hcompact hconvex).symm
        _ =
            closure
              (convexHull ℝ
                (s.points '' (fs : Set (Fin (n + 1))))) := by
          rw [hextreme]
        _ =
            convexHull ℝ
              (s.points '' (fs : Set (Fin (n + 1)))) :=
          hclosed.closure_eq
    have hfs_nonempty : fs.Nonempty := by
      rcases hcompact.extremePoints_nonempty hF with ⟨x, hx⟩
      rw [hextreme] at hx
      rcases hx with ⟨i, hi, _⟩
      exact ⟨i, hi⟩
    obtain ⟨m, hm⟩ : ∃ m, fs.card = m + 1 := by
      use fs.card - 1
      have := hfs_nonempty.card_pos
      omega
    refine ⟨fs, m, hm, ?_⟩
    rw [← (s.face hm).convexHull_eq_closedInterior,
      s.range_face_points hm]
    exact hFhull
  · rintro ⟨fs, m, hfs, rfl⟩
    constructor
    · rw [simplexPolytope_toSet]
      exact simplex_closedInterior_face_isExposed s hfs
    · exact
        ⟨(s.face hfs).points 0,
          (s.face hfs).point_mem_closedInterior 0⟩

/-- A face in a challenge flag on a simplex is represented by exactly one
more simplex vertex than its dimension. -/
theorem simplexFlag_exists_face {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (F : (simplexPolytope s).Flag) (k : Fin n) :
    ∃ (fs : Finset (Fin (n + 1))),
      ∃ hfs : fs.card = k.val + 1,
        F.face k = (s.face hfs).closedInterior := by
  rcases (simplexPolytope_isFace_iff_exists_face s (F.face k)).1
      (F.isFace k) with
    ⟨fs, m, hfs, hface⟩
  have hmk : m = k.val := by
    have hdim := F.dim_eq k
    rw [hface, simplex_closedInterior_faceDim s hfs] at hdim
    exact hdim
  subst m
  exact ⟨fs, hfs, hface⟩

/-- The vertex subset underlying one face of a simplex flag. -/
noncomputable def simplexFlagVertices {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (F : (simplexPolytope s).Flag) (k : Fin n) :
    Finset (Fin (n + 1)) :=
  Classical.choose (simplexFlag_exists_face s F k)

theorem simplexFlagVertices_card {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (F : (simplexPolytope s).Flag) (k : Fin n) :
    (simplexFlagVertices s F k).card = k.val + 1 :=
  Classical.choose
    (Classical.choose_spec (simplexFlag_exists_face s F k))

theorem simplexFlagVertices_face_eq {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (F : (simplexPolytope s).Flag) (k : Fin n) :
    F.face k =
      (s.face (simplexFlagVertices_card s F k)).closedInterior :=
  Classical.choose_spec
    (Classical.choose_spec (simplexFlag_exists_face s F k))

/-- Challenge flags on a simplex determine maximal nested chains of its
vertex subsets. -/
noncomputable def simplexVertexFlag {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (F : (simplexPolytope s).Flag) :
    VertexFlag (Fin (n + 1)) n where
  face := simplexFlagVertices s F
  card_face := simplexFlagVertices_card s F
  mono_face := by
    intro i j hij a ha
    have hai : s.points a ∈ F.face i := by
      rw [simplexFlagVertices_face_eq s F i,
        s.point_mem_closedInterior_face_iff
          (simplexFlagVertices_card s F i)]
      exact ha
    have haj : s.points a ∈ F.face j := by
      obtain rfl | hij := hij.eq_or_lt
      · exact hai
      · exact (F.strict_mono i j hij).1 hai
    rw [simplexFlagVertices_face_eq s F j,
      s.point_mem_closedInterior_face_iff
        (simplexFlagVertices_card s F j)] at haj
    exact haj
  card_type := by simp

/-- An affine isometry that permutes simplex vertices carries the whole
simplex to itself. -/
theorem image_simplex_closedInterior_of_perm {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (φ : ConvexPolytope.Isom n)
    (σ : Equiv.Perm (Fin (n + 1)))
    (hpoints : ∀ i, φ (s.points i) = s.points (σ i)) :
    (φ : E n → E n) '' s.closedInterior = s.closedInterior := by
  rw [← s.convexHull_eq_closedInterior]
  calc
    (φ : E n → E n) '' convexHull ℝ (Set.range s.points) =
        convexHull ℝ
          ((φ : E n → E n) '' Set.range s.points) :=
      φ.toAffineEquiv.toAffineMap.image_convexHull _
    _ = convexHull ℝ (Set.range s.points) := by
      congr 1
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨σ i, (hpoints i).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨s.points (σ.symm i), ⟨σ.symm i, rfl⟩, ?_⟩
        rw [hpoints]
        simp

/-- An affine isometry that maps one vertex subset to another maps their
simplex faces to one another. -/
theorem image_simplex_face_of_perm {n m : ℕ}
    (s : Affine.Simplex ℝ (E n) n)
    (φ : ConvexPolytope.Isom n)
    (σ : Equiv.Perm (Fin (n + 1)))
    (hpoints : ∀ i, φ (s.points i) = s.points (σ i))
    {fs gs : Finset (Fin (n + 1))}
    (hfs : fs.card = m + 1) (hgs : gs.card = m + 1)
    (hmap : fs.map σ.toEmbedding = gs) :
    (φ : E n → E n) '' (s.face hfs).closedInterior =
      (s.face hgs).closedInterior := by
  rw [← (s.face hfs).convexHull_eq_closedInterior,
    ← (s.face hgs).convexHull_eq_closedInterior]
  calc
    (φ : E n → E n) ''
          convexHull ℝ (Set.range (s.face hfs).points) =
        convexHull ℝ
          ((φ : E n → E n) ''
            Set.range (s.face hfs).points) :=
      φ.toAffineEquiv.toAffineMap.image_convexHull _
    _ = convexHull ℝ (Set.range (s.face hgs).points) := by
      congr 1
      rw [s.range_face_points hfs, s.range_face_points hgs]
      ext x
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        have hσi : σ i ∈ gs := by
          rw [← hmap]
          exact Finset.mem_map.2 ⟨i, hi, rfl⟩
        exact ⟨σ i, hσi, (hpoints i).symm⟩
      · rintro ⟨j, hj, rfl⟩
        rw [← hmap] at hj
        rcases Finset.mem_map.1 hj with ⟨i, hi, hij⟩
        subst j
        exact ⟨s.points i, ⟨i, hi, rfl⟩, hpoints i⟩

/-- Mathlib's metric regularity predicate for a full-dimensional simplex
implies the challenge's flag-transitivity predicate. -/
theorem simplexPolytope_isRegular {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (hs : s.Regular) :
    (simplexPolytope s).IsRegular := by
  refine ⟨simplexPolytope_isFullDim s, ?_⟩
  intro F G
  let VF := simplexVertexFlag s F
  let VG := simplexVertexFlag s G
  let σ : Equiv.Perm (Fin (n + 1)) := VF.perm VG
  rcases hs σ with ⟨x, hx⟩
  let φ : ConvexPolytope.Isom n :=
    x.toRealAffineIsometryEquiv
  have hpoints : ∀ i, φ (s.points i) = s.points (σ i) := by
    intro i
    exact (congr_fun hx i).symm
  refine ⟨φ, ?_, ?_⟩
  · change (φ : E n → E n) '' (simplexPolytope s).toSet =
      (simplexPolytope s).toSet
    rw [simplexPolytope_toSet]
    exact image_simplex_closedInterior_of_perm s φ σ hpoints
  · intro k
    rw [simplexFlagVertices_face_eq s F k,
      simplexFlagVertices_face_eq s G k]
    apply image_simplex_face_of_perm s φ σ hpoints
    exact (VF.map_face_perm VG k)

end Submission.Geometry
