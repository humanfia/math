import Submission.FaceLattice
import Submission.FlagInvariants

noncomputable section

namespace Submission.FlagChambers

open LeanEval.Geometry.SchlafliClassification
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.PolytopeFaces
open Submission.SymmetryInvariants

/-- A dimension-indexed chain of nonempty exposed faces.  Unlike a challenge
flag, its length is independent of the ambient dimension; this lets us remove
the largest face and argue inductively. -/
structure FaceChain {d : ℕ} (P : ConvexPolytope d) (n : ℕ) where
  face : Fin (n + 1) → Set (E d)
  isFace : ∀ i, P.IsFace (face i)
  dim_eq : ∀ i, ConvexPolytope.faceDim (face i) = i.val
  strict_mono : ∀ i j, i < j → face i ⊂ face j

namespace FaceChain

theorem face_mono {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P n) {i j : Fin (n + 1)} (hij : i ≤ j) :
    C.face i ⊆ C.face j := by
  obtain rfl | hij := hij.eq_or_lt
  · exact Set.Subset.rfl
  · exact (C.strict_mono i j hij).1

/-- The centroids along a strict exposed-face chain form a simplex. -/
noncomputable def simplex {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P n) :
    Affine.Simplex ℝ (E d) n where
  points i := faceCentroid P (C.face i)
  independent := by
    apply affineIndependent_of_separating_chain n
      (fun i => faceCentroid P (C.face i))
    intro i
    let hFi := C.isFace i.castSucc
    let l : StrongDual ℝ (E d) :=
      faceExposingFunctional P hFi
    refine ⟨l.toLinearMap, ?_, ?_⟩
    · intro j hji
      have hcj :
          faceCentroid P (C.face j) ∈ C.face i.castSucc :=
        C.face_mono hji (faceCentroid_mem P (C.isFace j))
      have hci :
          faceCentroid P (C.face i.castSucc) ∈
            C.face i.castSucc :=
        faceCentroid_mem P hFi
      have hjMax :
          ∀ y ∈ P.toSet,
            l y ≤ l (faceCentroid P (C.face j)) := by
        have hj :
            faceCentroid P (C.face j) ∈
              {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
          rw [← faceExposingFunctional_spec P hFi]
          exact hcj
        exact hj.2
      have hiMax :
          ∀ y ∈ P.toSet,
            l y ≤ l (faceCentroid P (C.face i.castSucc)) := by
        have hi :
            faceCentroid P (C.face i.castSucc) ∈
              {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
          rw [← faceExposingFunctional_spec P hFi]
          exact hci
        exact hi.2
      exact le_antisymm
        (hiMax _ ((C.isFace i.castSucc).1.subset hcj))
        (hjMax _ ((C.isFace i.castSucc).1.subset hci))
    · exact
        faceExposingFunctional_centroid_lt P hFi
          (C.isFace i.succ)
          (C.strict_mono i.castSucc i.succ
            Fin.castSucc_lt_succ)

@[simp]
theorem simplex_points {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P n) (i : Fin (n + 1)) :
    C.simplex.points i = faceCentroid P (C.face i) :=
  rfl

/-- Every point of the chain simplex lies in its largest face. -/
theorem simplex_closedInterior_subset_top {d n : ℕ}
    {P : ConvexPolytope d} (C : FaceChain P n) :
    C.simplex.closedInterior ⊆ C.face (Fin.last n) := by
  rw [← C.simplex.convexHull_eq_closedInterior]
  apply convexHull_min (𝕜 := ℝ)
  · rintro _ ⟨i, rfl⟩
    exact C.face_mono (Fin.le_last i)
      (faceCentroid_mem P (C.isFace i))
  · exact (C.isFace (Fin.last n)).1.convex
      (convex_convexHull ℝ (P.vertices : Set (E d)))

/-- In particular, every point of the open chain simplex lies in its
largest face. -/
theorem simplex_interior_subset_top {d n : ℕ}
    {P : ConvexPolytope d} (C : FaceChain P n) :
    C.simplex.interior ⊆ C.face (Fin.last n) :=
  C.simplex.interior_subset_closedInterior.trans
    C.simplex_closedInterior_subset_top

/-- The relative-open simplex described by strictly positive barycentric
coordinates.  We use `Ioi 0`, rather than Mathlib's `Simplex.interior`,
so that the unique point of a zero-simplex is included. -/
def positiveInterior {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P n) : Set (E d) :=
  C.simplex.setInterior (Set.Ioi 0)

/-- Positive barycentric combinations of a face chain still lie in its
largest face. -/
theorem positiveInterior_subset_top {d n : ℕ}
    {P : ConvexPolytope d} (C : FaceChain P n) :
    C.positiveInterior ⊆ C.face (Fin.last n) := by
  rintro x ⟨w, hw, hwpos, rfl⟩
  apply convexHull_min (𝕜 := ℝ)
    (s := Set.range C.simplex.points)
    (t := C.face (Fin.last n))
  · rintro _ ⟨i, rfl⟩
    exact C.face_mono (Fin.le_last i)
      (faceCentroid_mem P (C.isFace i))
  · exact (C.isFace (Fin.last n)).1.convex
      (convex_convexHull ℝ (P.vertices : Set (E d)))
  · exact affineCombination_mem_convexHull
      (fun i _hi => (hwpos i).le) hw

/-- Remove the largest face from a nontrivial face chain. -/
def init {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P (n + 1)) :
    FaceChain P n where
  face i := C.face i.castSucc
  isFace i := C.isFace i.castSucc
  dim_eq i := C.dim_eq i.castSucc
  strict_mono i j hij :=
    C.strict_mono i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij)

@[simp]
theorem init_face {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P (n + 1)) (i : Fin (n + 1)) :
    C.init.face i = C.face i.castSucc :=
  rfl

@[simp]
theorem init_simplex_points {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P (n + 1)) (i : Fin (n + 1)) :
    C.init.simplex.points i = C.simplex.points i.castSucc :=
  rfl

/-- Split a positive point of a nontrivial chain simplex into the line
segment from the largest-face centroid to a positive point of the
truncated chain simplex. -/
theorem exists_lineMap_init_of_mem_positiveInterior
    {d n : ℕ} {P : ConvexPolytope d}
    (C : FaceChain P (n + 1)) {x : E d}
    (hx : x ∈ C.positiveInterior) :
    ∃ a : ℝ, a ∈ Set.Ioo 0 1 ∧
      ∃ y ∈ C.init.positiveInterior,
        x =
          AffineMap.lineMap
            (faceCentroid P (C.face (Fin.last (n + 1))))
            y a := by
  rcases hx with ⟨w, hw, hwpos, hcomb⟩
  let t : ℝ := w (Fin.last (n + 1))
  let a : ℝ := 1 - t
  have hsplit :
      (∑ i : Fin (n + 1), w i.castSucc) + t = 1 := by
    have hall := Fin.sum_univ_castSucc w
    rw [hw] at hall
    simpa only [t] using hall.symm
  have hprefixPos :
      0 < ∑ i : Fin (n + 1), w i.castSucc := by
    apply Finset.sum_pos'
    · intro i _hi
      exact (hwpos i.castSucc).le
    · exact ⟨0, Finset.mem_univ 0, hwpos 0⟩
  have htpos : 0 < t := hwpos _
  have htlt : t < 1 := by
    linarith
  have hapos : 0 < a := sub_pos.mpr htlt
  have halt : a < 1 := by
    dsimp only [a]
    linarith
  let w' : Fin (n + 1) → ℝ :=
    fun i => w i.castSucc / a
  have hw'sum : ∑ i, w' i = 1 := by
    simp only [w']
    have hprefix :
        ∑ i : Fin (n + 1), w i.castSucc = a := by
      dsimp only [a]
      linarith
    rw [← Finset.sum_div, hprefix, div_self hapos.ne']
  have hw'pos (i : Fin (n + 1)) : 0 < w' i := by
    exact div_pos (hwpos i.castSucc) hapos
  let y : E d :=
    Finset.univ.affineCombination ℝ
      C.init.simplex.points w'
  have hy : y ∈ C.init.positiveInterior :=
    ⟨w', hw'sum, hw'pos, rfl⟩
  have hay :
      a • y =
        ∑ i : Fin (n + 1),
          w i.castSucc • C.simplex.points i.castSucc := by
    rw [show y =
        ∑ i : Fin (n + 1),
          w' i • C.init.simplex.points i by
      dsimp only [y]
      exact
        Finset.affineCombination_eq_linear_combination
          Finset.univ C.init.simplex.points w' hw'sum]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [smul_smul]
    simp only [w', init_simplex_points]
    congr 1
    field_simp
  refine ⟨a, ⟨hapos, halt⟩, y, hy, ?_⟩
  calc
    x =
        ∑ i : Fin (n + 2),
          w i • C.simplex.points i := by
      rw [← hcomb]
      exact
        Finset.affineCombination_eq_linear_combination
          Finset.univ C.simplex.points w hw
    _ =
        (∑ i : Fin (n + 1),
            w i.castSucc • C.simplex.points i.castSucc) +
          t • C.simplex.points (Fin.last (n + 1)) := by
      rw [Fin.sum_univ_castSucc]
    _ =
        (1 - a) •
            faceCentroid P (C.face (Fin.last (n + 1))) +
          a • y := by
      rw [← hay]
      simp only [simplex_points]
      dsimp only [a]
      rw [show 1 - (1 - t) = t by ring]
      abel
    _ =
        AffineMap.lineMap
          (faceCentroid P (C.face (Fin.last (n + 1))))
          y a :=
      (AffineMap.lineMap_apply_module _ _ _).symm

end FaceChain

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

/-- If a face is not contained in another exposed face, the centroid of
the former lies strictly below the maximum of an exposing functional for
the latter. -/
theorem faceExposingFunctional_centroid_lt_of_not_subset {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hGF : ¬G ⊆ F) :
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
    apply hGF
    rw [exposedFace_eq_convexHull_faceVertices
      P hG.1 hG.2]
    apply convexHull_min
    · intro z hz
      exact h z hz
    · exact hF.1.convex
        (convex_convexHull ℝ (P.vertices : Set (E d)))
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

/-- A face centroid belongs to another face exactly when the whole first
face is contained in the second. -/
theorem faceCentroid_mem_iff_subset {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G) :
    faceCentroid P G ∈ F ↔ G ⊆ F := by
  constructor
  · intro hcG
    by_contra hsubset
    have hlt :=
      faceExposingFunctional_centroid_lt_of_not_subset
        P hF hG hsubset
    let l := faceExposingFunctional P hF
    have hcFmax :
        ∀ y ∈ P.toSet,
          l y ≤ l (faceCentroid P F) := by
      have hmem :
          faceCentroid P F ∈
            {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
        rw [← faceExposingFunctional_spec P hF]
        exact faceCentroid_mem P hF
      exact hmem.2
    have hcGmax :
        ∀ y ∈ P.toSet,
          l y ≤ l (faceCentroid P G) := by
      have hmem :
          faceCentroid P G ∈
            {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x} := by
        rw [← faceExposingFunctional_spec P hF]
        exact hcG
      exact hmem.2
    have heq :
        l (faceCentroid P G) =
          l (faceCentroid P F) := by
      apply le_antisymm
      · exact hcFmax _ (hG.1.subset (faceCentroid_mem P hG))
      · exact hcGmax _ (hF.1.subset (faceCentroid_mem P hF))
    exact (ne_of_lt hlt) heq
  · intro hGF
    exact hGF (faceCentroid_mem P hG)

/-- An exposing functional has one value throughout the face it exposes. -/
theorem faceExposingFunctional_eq_of_mem {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) {x y : E d}
    (hx : x ∈ F) (hy : y ∈ F) :
    faceExposingFunctional P hF x =
      faceExposingFunctional P hF y := by
  let l := faceExposingFunctional P hF
  have hxMax :
      ∀ z ∈ P.toSet, l z ≤ l x := by
    have hx' :
        x ∈ {z ∈ P.toSet | ∀ w ∈ P.toSet, l w ≤ l z} := by
      rw [← faceExposingFunctional_spec P hF]
      exact hx
    exact hx'.2
  have hyMax :
      ∀ z ∈ P.toSet, l z ≤ l y := by
    have hy' :
        y ∈ {z ∈ P.toSet | ∀ w ∈ P.toSet, l w ≤ l z} := by
      rw [← faceExposingFunctional_spec P hF]
      exact hy
    exact hy'.2
  exact le_antisymm
    (hyMax x (hF.1.subset hx))
    (hxMax y (hF.1.subset hy))

/-- A ray from the centroid of a face meets its proper exposed boundary
at a unique affine parameter. -/
theorem lineMap_parameter_eq_of_face_endpoints {d : ℕ}
    (P : ConvexPolytope d) {A B T : Set (E d)}
    (hA : P.IsFace A) (hB : P.IsFace B) (hT : P.IsFace T)
    (hAT : A ⊂ T) (hBT : B ⊂ T)
    {y z : E d} (hy : y ∈ A) (hz : z ∈ B)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1)
    (hline :
      AffineMap.lineMap (faceCentroid P T) y a =
        AffineMap.lineMap (faceCentroid P T) z b) :
    a = b := by
  let c := faceCentroid P T
  let cA := faceCentroid P A
  let cB := faceCentroid P B
  let lA := faceExposingFunctional P hA
  let lB := faceExposingFunctional P hB
  have hcA : lA c < lA cA := by
    simpa [c, cA, lA] using
      faceExposingFunctional_centroid_lt P hA hT hAT
  have hcB : lB c < lB cB := by
    simpa [c, cB, lB] using
      faceExposingFunctional_centroid_lt P hB hT hBT
  have hyA : lA y = lA cA := by
    exact faceExposingFunctional_eq_of_mem P hA hy
      (faceCentroid_mem P hA)
  have hzB : lB z = lB cB := by
    exact faceExposingFunctional_eq_of_mem P hB hz
      (faceCentroid_mem P hB)
  have hzA : lA z ≤ lA cA := by
    have hcAMax :
        ∀ q ∈ P.toSet, lA q ≤ lA cA := by
      have hcA' :
          cA ∈ {q ∈ P.toSet |
            ∀ r ∈ P.toSet, lA r ≤ lA q} := by
        rw [← faceExposingFunctional_spec P hA]
        exact faceCentroid_mem P hA
      exact hcA'.2
    exact hcAMax z (hT.1.subset (hBT.1 hz))
  have hyB : lB y ≤ lB cB := by
    have hcBMax :
        ∀ q ∈ P.toSet, lB q ≤ lB cB := by
      have hcB' :
          cB ∈ {q ∈ P.toSet |
            ∀ r ∈ P.toSet, lB r ≤ lB q} := by
        rw [← faceExposingFunctional_spec P hB]
        exact faceCentroid_mem P hB
      exact hcB'.2
    exact hcBMax y (hT.1.subset (hAT.1 hy))
  have hlineA := congrArg lA hline
  have hlineB := congrArg lB hline
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul,
    smul_eq_mul]
    at hlineA hlineB
  rw [hyA] at hlineA
  rw [hzB] at hlineB
  have hbmul : b * lA z ≤ b * lA cA :=
    mul_le_mul_of_nonneg_left hzA hb.1.le
  have hamul : a * lB y ≤ a * lB cB :=
    mul_le_mul_of_nonneg_left hyB ha.1.le
  have hab : a ≤ b := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hcA)
    nlinarith
  have hba : b ≤ a := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hcB)
    nlinarith
  exact le_antisymm hab hba

/-- A positive point of a chain simplex belongs to an exposed face exactly
when the largest face in the chain is contained in it. -/
theorem FaceChain.positiveInterior_mem_face_iff {d n : ℕ}
    {P : ConvexPolytope d} (C : FaceChain P n)
    {F : Set (E d)} (hF : P.IsFace F)
    {x : E d} (hx : x ∈ C.positiveInterior) :
    x ∈ F ↔ C.face (Fin.last n) ⊆ F := by
  constructor
  · intro hxF
    by_contra htop
    let l := faceExposingFunctional P hF
    let cF := faceCentroid P F
    have hmax :
        ∀ y ∈ P.toSet, l y ≤ l cF := by
      have hcF :
          cF ∈ {y ∈ P.toSet |
            ∀ z ∈ P.toSet, l z ≤ l y} := by
        rw [← faceExposingFunctional_spec P hF]
        exact faceCentroid_mem P hF
      exact hcF.2
    have htoplt :
        l (C.simplex.points (Fin.last n)) < l cF := by
      simpa [l, cF] using
        faceExposingFunctional_centroid_lt_of_not_subset
          P hF (C.isFace (Fin.last n)) htop
    rcases hx with ⟨w, hwsum, hwpos, hcomb⟩
    have hsumlt :
        (∑ i, w i * l (C.simplex.points i)) <
          ∑ i, w i * l cF := by
      apply Finset.sum_lt_sum
      · intro i _hi
        exact mul_le_mul_of_nonneg_left
          (hmax _ ((C.isFace (Fin.last n)).1.subset
            (C.face_mono (Fin.le_last i)
              (faceCentroid_mem P (C.isFace i)))))
          (hwpos i).le
      · exact
          ⟨Fin.last n, Finset.mem_univ _, by
            exact mul_lt_mul_of_pos_left htoplt
              (hwpos (Fin.last n))⟩
    have hxlt : l x < l cF := by
      have hmap :
          l x =
            ∑ i, w i * l (C.simplex.points i) := by
        rw [← hcomb,
          Finset.affineCombination_eq_linear_combination
            Finset.univ C.simplex.points w hwsum,
          map_sum]
        simp
      rw [hmap]
      calc
        (∑ i, w i * l (C.simplex.points i)) <
            ∑ i, w i * l cF :=
          hsumlt
        _ = l cF := by
          rw [← Finset.sum_mul, hwsum, one_mul]
    have hxeq : l x = l cF := by
      exact faceExposingFunctional_eq_of_mem P hF hxF
        (faceCentroid_mem P hF)
    exact (ne_of_lt hxlt) hxeq
  · intro htop
    exact htop (C.positiveInterior_subset_top hx)

/-- Two face chains with the same largest face have disjoint positive
simplex interiors unless the chains themselves are equal. -/
theorem FaceChain.eq_of_common_top_of_positiveInterior_inter {d : ℕ}
    {P : ConvexPolytope d} :
    ∀ {n : ℕ} (C D : FaceChain P n),
      C.face (Fin.last n) = D.face (Fin.last n) →
      (C.positiveInterior ∩ D.positiveInterior).Nonempty →
      C = D := by
  intro n
  induction n with
  | zero =>
      intro C D htop _hne
      cases C with
      | mk Cface CisFace Cdim Cmono =>
          cases D with
          | mk Dface DisFace Ddim Dmono =>
              have hface : Cface = Dface := by
                funext i
                have hi : i = 0 := Fin.eq_zero i
                subst i
                exact htop
              subst Dface
              rfl
  | succ n ih =>
      intro C D htop hne
      rcases hne with ⟨x, hxC, hxD⟩
      rcases C.exists_lineMap_init_of_mem_positiveInterior hxC with
        ⟨a, ha, y, hy, hxy⟩
      rcases D.exists_lineMap_init_of_mem_positiveInterior hxD with
        ⟨b, hb, z, hz, hxz⟩
      have hCproper :
          C.init.face (Fin.last n) ⊂
            C.face (Fin.last (n + 1)) := by
        exact C.strict_mono
          (Fin.last n).castSucc (Fin.last (n + 1))
          (Fin.castSucc_lt_last _)
      have hDproper :
          D.init.face (Fin.last n) ⊂
            C.face (Fin.last (n + 1)) := by
        rw [htop]
        exact D.strict_mono
          (Fin.last n).castSucc (Fin.last (n + 1))
          (Fin.castSucc_lt_last _)
      have hyA :
          y ∈ C.init.face (Fin.last n) :=
        C.init.positiveInterior_subset_top hy
      have hzB :
          z ∈ D.init.face (Fin.last n) :=
        D.init.positiveInterior_subset_top hz
      have hline :
          AffineMap.lineMap
              (faceCentroid P (C.face (Fin.last (n + 1))))
              y a =
            AffineMap.lineMap
              (faceCentroid P (C.face (Fin.last (n + 1))))
              z b := by
        have hxz' := hxz
        rw [← htop] at hxz'
        exact hxy.symm.trans hxz'
      have hab : a = b :=
        lineMap_parameter_eq_of_face_endpoints P
          (C.init.isFace (Fin.last n))
          (D.init.isFace (Fin.last n))
          (C.isFace (Fin.last (n + 1)))
          hCproper hDproper hyA hzB ha hb hline
      subst b
      have hyz : y = z := by
        apply smul_right_injective (E d) ha.1.ne'
        simp only [AffineMap.lineMap_apply_module] at hline
        exact add_left_cancel hline
      subst z
      have hAB :
          C.init.face (Fin.last n) ⊆
            D.init.face (Fin.last n) :=
        (C.init.positiveInterior_mem_face_iff
          (D.init.isFace (Fin.last n)) hy).1 hzB
      have hBA :
          D.init.face (Fin.last n) ⊆
            C.init.face (Fin.last n) :=
        (D.init.positiveInterior_mem_face_iff
          (C.init.isFace (Fin.last n)) hz).1 hyA
      have hinitTop :
          C.init.face (Fin.last n) =
            D.init.face (Fin.last n) :=
        Set.Subset.antisymm hAB hBA
      have hinit : C.init = D.init :=
        ih C.init D.init hinitTop ⟨y, hy, hz⟩
      cases C with
      | mk Cface CisFace Cdim Cmono =>
          cases D with
          | mk Dface DisFace Ddim Dmono =>
              have hface : Cface = Dface := by
                funext i
                cases i using Fin.lastCases with
                | last =>
                    exact htop
                | cast i =>
                    have h :=
                      congrArg
                        (fun K : FaceChain P n => K.face i)
                        hinit
                    exact h
              subst Dface
              rfl

/-- The extended face chain attached to a challenge flag. -/
def flagFaceChain {d : ℕ} (P : ConvexPolytope d)
    (hP : P.IsFullDim) (F : P.Flag) :
    FaceChain P d where
  face := extendedFlagFace P F
  isFace := extendedFlagFace_isFace P F
  dim_eq i := by
    cases i using Fin.lastCases with
    | last =>
        rw [extendedFlagFace_last]
        change P.dim = d
        exact hP
    | cast i =>
        simpa [extendedFlagFace_castSucc] using F.dim_eq i
  strict_mono i j hij :=
    extendedFlagFace_strict_mono P hP F hij

@[simp]
theorem flagFaceChain_face {d : ℕ} (P : ConvexPolytope d)
    (hP : P.IsFullDim) (F : P.Flag) (i : Fin (d + 1)) :
    (flagFaceChain P hP F).face i =
      extendedFlagFace P F i :=
  rfl

@[simp]
theorem flagFaceChain_simplex_points {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin (d + 1)) :
    (flagFaceChain P hP F).simplex.points i =
      extendedFlagCentroid P F i := by
  rw [FaceChain.simplex_points,
    extendedFlagCentroid_eq_faceCentroid]
  rfl

/-- Distinct challenge flags determine centroid-chain simplices with
disjoint positive barycentric interiors. -/
theorem flag_eq_of_positiveInteriors_inter {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    {F G : P.Flag}
    (hne :
      ((flagFaceChain P hP F).positiveInterior ∩
        (flagFaceChain P hP G).positiveInterior).Nonempty) :
    F = G := by
  have hchain :
      flagFaceChain P hP F =
        flagFaceChain P hP G := by
    apply
      FaceChain.eq_of_common_top_of_positiveInterior_inter
        (flagFaceChain P hP F) (flagFaceChain P hP G)
    · simp
    · exact hne
  apply flag_eq_of_faces P
  intro i
  have h :=
    congrArg
      (fun C : FaceChain P d => C.face i.castSucc)
      hchain
  simpa only [flagFaceChain_face,
    extendedFlagFace_castSucc] using h

/-- For a full flag, positive barycentric interior is the ordinary
topological interior of its centroid simplex. -/
theorem flagPositiveInterior_eq_interior_convexHull {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    (flagFaceChain P hP F).positiveInterior =
      interior
        (convexHull ℝ
          (Set.range (extendedFlagCentroid P F))) := by
  let b := flagAffineBasis P hP F
  have hbpoints :
      (b : Fin (d + 1) → E d) =
        (flagFaceChain P hP F).simplex.points := by
    funext i
    calc
      b i = extendedFlagCentroid P F i :=
        flagAffineBasis_apply P hP F i
      _ = (flagFaceChain P hP F).simplex.points i :=
        (flagFaceChain_simplex_points P hP F i).symm
  have hrange :
      Set.range (extendedFlagCentroid P F) =
        Set.range b := by
    apply congrArg Set.range
    funext i
    exact (flagAffineBasis_apply P hP F i).symm
  rw [hrange, AffineBasis.interior_convexHull b]
  ext x
  constructor
  · rintro ⟨w, hwsum, hwpos, hcomb⟩
    intro i
    have hcoord :=
      b.coord_apply_combination_of_mem
        (s := Finset.univ) (Finset.mem_univ i) hwsum
    rw [show
      Finset.univ.affineCombination ℝ b w = x by
        rw [hbpoints]
        exact hcomb] at hcoord
    exact hcoord.symm ▸ hwpos i
  · intro hcoord
    refine
      ⟨fun i => b.coord i x,
        b.sum_coord_apply_eq_one x, hcoord, ?_⟩
    rw [← hbpoints]
    exact b.affineCombination_coord_eq_self x

/-- A full flag chamber is open. -/
theorem isOpen_flagPositiveInterior {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    IsOpen (flagFaceChain P hP F).positiveInterior := by
  rw [flagPositiveInterior_eq_interior_convexHull]
  exact isOpen_interior

/-- A full flag chamber is convex. -/
theorem convex_flagPositiveInterior {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    Convex ℝ (flagFaceChain P hP F).positiveInterior := by
  rw [flagPositiveInterior_eq_interior_convexHull]
  exact (convex_convexHull ℝ _).interior

/-- Every flag chamber contains its equal-weight barycenter. -/
theorem flagPositiveInterior_nonempty {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) :
    (flagFaceChain P hP F).positiveInterior.Nonempty := by
  let w : Fin (d + 1) → ℝ :=
    fun _ => ((d + 1 : ℕ) : ℝ)⁻¹
  let x :=
    Finset.univ.affineCombination ℝ
      (flagFaceChain P hP F).simplex.points w
  refine ⟨x, w, ?_, ?_, rfl⟩
  · simp [w]
    field_simp
  · intro i
    dsimp only [w]
    change 0 < (((d + 1 : ℕ) : ℝ))⁻¹
    positivity

/-- Every extended flag centroid is in the closure of the corresponding
positive chamber. -/
theorem extendedFlagCentroid_mem_closure_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin (d + 1)) :
    extendedFlagCentroid P F i ∈
      closure (flagFaceChain P hP F).positiveInterior := by
  let K : Set (E d) :=
    convexHull ℝ (Set.range (extendedFlagCentroid P F))
  have hiK : extendedFlagCentroid P F i ∈ K := by
    apply subset_convexHull ℝ
    exact ⟨i, rfl⟩
  have hKconv : Convex ℝ K :=
    convex_convexHull ℝ _
  have hKint :
      (interior K).Nonempty := by
    rw [← flagPositiveInterior_eq_interior_convexHull P hP F]
    exact flagPositiveInterior_nonempty P hP F
  rw [flagPositiveInterior_eq_interior_convexHull P hP F]
  change extendedFlagCentroid P F i ∈ closure (interior K)
  rw [hKconv.closure_interior_eq_closure_of_nonempty_interior hKint]
  exact subset_closure hiK

/-- A polytope symmetry transports every point of an extended flag-centroid
chain to the corresponding centroid of the image flag. -/
theorem symmetry_extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F : P.Flag) (i : Fin (d + 1)) :
    φ (extendedFlagCentroid P F i) =
      extendedFlagCentroid P (mapFlag P φ hφ F) i := by
  cases i using Fin.lastCases with
  | last =>
      simp only [extendedFlagCentroid_last]
      exact symmetry_vertexCentroid P φ hφ
  | cast i =>
      simp only [extendedFlagCentroid_castSucc, flagCentroid]
      exact
        symmetry_faceCentroid P φ hφ (F.isFace i)
          (mapFlag_face P φ hφ F i).symm

/-- A symmetry maps the positive centroid chamber of a flag onto the
positive centroid chamber of the image flag. -/
theorem image_flagPositiveInterior {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (φ : ConvexPolytope.Isom d) (hφ : P.isSymmetry φ)
    (F : P.Flag) :
    (φ : E d → E d) ''
        (flagFaceChain P hP F).positiveInterior =
      (flagFaceChain P hP (mapFlag P φ hφ F)).positiveInterior := by
  ext y
  constructor
  · rintro ⟨x, ⟨w, hwsum, hwpos, hcomb⟩, rfl⟩
    refine ⟨w, hwsum, hwpos, ?_⟩
    calc
      Finset.univ.affineCombination ℝ
          (flagFaceChain P hP (mapFlag P φ hφ F)).simplex.points w =
          Finset.univ.affineCombination ℝ
            (φ ∘ (flagFaceChain P hP F).simplex.points) w := by
        congr 2
        funext i
        simpa only [Function.comp_apply,
          flagFaceChain_simplex_points] using
            (symmetry_extendedFlagCentroid P φ hφ F i).symm
      _ =
          φ (Finset.univ.affineCombination ℝ
            (flagFaceChain P hP F).simplex.points w) := by
        exact
          (Finset.univ.map_affineCombination
            (flagFaceChain P hP F).simplex.points w hwsum
            φ.toAffineEquiv.toAffineMap).symm
      _ = φ x := congrArg φ hcomb
  · intro hy
    rcases hy with ⟨w, hwsum, hwpos, hcomb⟩
    let x :=
      Finset.univ.affineCombination ℝ
        (flagFaceChain P hP F).simplex.points w
    have hx :
        x ∈ (flagFaceChain P hP F).positiveInterior :=
      ⟨w, hwsum, hwpos, rfl⟩
    refine ⟨x, hx, ?_⟩
    calc
      φ x =
          Finset.univ.affineCombination ℝ
            (φ ∘ (flagFaceChain P hP F).simplex.points) w := by
        exact
          Finset.univ.map_affineCombination
            (flagFaceChain P hP F).simplex.points w hwsum
            φ.toAffineEquiv.toAffineMap
      _ =
          Finset.univ.affineCombination ℝ
            (flagFaceChain P hP (mapFlag P φ hφ F)).simplex.points w := by
        congr 2
        funext i
        simpa only [Function.comp_apply,
          flagFaceChain_simplex_points] using
            symmetry_extendedFlagCentroid P φ hφ F i
      _ = y := hcomb

end Submission.FlagChambers
