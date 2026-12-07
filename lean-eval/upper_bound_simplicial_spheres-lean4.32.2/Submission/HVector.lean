import Submission.Helpers
import Submission.ReisnerTopology
import Submission.FaceRingHilbert
import Submission.FaceRingKoszul

open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem
open BigOperators

namespace Submission.Helpers
namespace HVector

noncomputable section

set_option maxHeartbeats 1000000

open Polynomial
open DehnSommerville
open DehnSommerville.FinitePolyhedron

local instance hVectorDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma cast_momentColumn
    {V : Type*} [Fintype V] {r s : ℕ} (h : r = s) (v : V) :
    LinearEquiv.cast (R := ℚ) (M := fun n => Fin n → ℚ) h
        (FaceRing.momentColumn r v) =
      FaceRing.momentColumn s v := by
  subst s
  rfl

private lemma finrank_reducedPiece_eq_artinianPiece
    {V ι : Type*} [Fintype V] [LinearOrder V] [Fintype ι]
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q) :
    Module.finrank ℚ (FaceRing.ReducedPiece K c q) =
      Module.finrank ℚ (FaceRing.ArtinianPiece K c (q - 1)) := by
  cases q with
  | zero => omega
  | succ q => rfl

/-- The adapted local Dehn--Sommerville development supplies symmetry for the
h-vector used in the upper-bound argument. -/
lemma sphere_hVector_symm {d j : ℕ} (X : FiniteSimplicialSphere d) (hj : j ≤ d) :
    hVector X j = hVector X (d - j) := by
  exact dehn_sommerville_of_hasSignedEulerianLinks X
    (hasSignedEulerianLinks_of_hasSphereDeletionEuler X
      (FinitePolyhedron.hasSphereDeletionEuler d X)) hj

lemma natDegree_reciprocalPolynomial_le {d : ℕ} (X : FiniteSimplicialSphere d) :
    (reciprocalPolynomial X).natDegree ≤ d := by
  rw [← Polynomial.natDegree_taylor (reciprocalPolynomial X) 1]
  exact natDegree_taylor_reciprocalPolynomial_le X

/-- Every face in the finite vertex model has at most `d` vertices. -/
lemma vertexComplex_face_card_le_dim {d : ℕ}
    (X : FiniteSimplicialSphere d)
    (s : Finset (Vertex X)) (hs : s ∈ (vertexComplex X).faces) :
    s.card ≤ d := by
  have hsmap :
      s.map (vertexEmbedding X) ∈ augmentedFaces X :=
    mem_augmentedFaces.mpr
      (Or.inr (mem_vertexComplex_faces.mp hs))
  have hle :=
    card_le_dim_of_hasSignedEulerianLinks X
      (hasSignedEulerianLinks_of_hasSphereDeletionEuler X
        (FinitePolyhedron.hasSphereDeletionEuler d X))
      hsmap
  simpa using hle

/-- Relabeling the finite vertex model preserves arbitrary sums which depend
only on the cardinality of an augmented face. -/
lemma sum_vertexAugmentedFaces_eq_original {d : ℕ}
    (X : FiniteSimplicialSphere d) (f : ℕ → ℤ) :
    (∑ s : AugmentedAbstractFace (vertexComplex X), f s.1.card) =
      ∑ s : OriginalAugmentedFace X, f s.1.card := by
  exact Fintype.sum_equiv (vertexAugmentedFaceEquivOriginal X)
    (fun s : AugmentedAbstractFace (vertexComplex X) => f s.1.card)
    (fun s : OriginalAugmentedFace X => f s.1.card)
    (fun s => by
      rw [vertexAugmentedFaceEquivOriginal_card])

/-- A subtype sum over all original augmented faces is the corresponding
sum over the concrete finite face set. -/
lemma sum_originalAugmentedFaces_eq_finset {d : ℕ}
    (X : FiniteSimplicialSphere d) (f : ℕ → ℤ) :
    (∑ s : OriginalAugmentedFace X, f s.1.card) =
      ∑ s ∈ augmentedFaceFinset X, f s.card := by
  let e : {s // s ∈ augmentedFaceFinset X} ↪ OriginalAugmentedFace X :=
    ⟨fun s => ⟨s.1, mem_augmentedFaceFinset.mp s.2⟩,
      fun s t h => Subtype.ext
        (congrArg (fun z : OriginalAugmentedFace X => z.1) h)⟩
  let A : Finset (OriginalAugmentedFace X) :=
    (augmentedFaceFinset X).attach.map e
  have hA : A = Finset.univ := by
    ext s
    simp only [Finset.mem_univ, iff_true]
    rw [Finset.mem_map]
    let t : {u // u ∈ augmentedFaceFinset X} :=
      ⟨s.1, mem_augmentedFaceFinset.mpr s.2⟩
    refine ⟨t, by simp [t], ?_⟩
    apply Subtype.ext
    rfl
  rw [← hA, Finset.sum_map]
  simpa [e] using
    (Finset.sum_attach (augmentedFaceFinset X) (fun s => f s.card))

/-- Grouping the augmented faces by cardinality identifies the supportwise
`h`-summands with the defining binomial transform. -/
lemma sum_augmentedFaces_hTerm_eq_hVector {d : ℕ}
    (X : FiniteSimplicialSphere d) (q : ℕ) :
    (∑ G ∈ augmentedFaceFinset X,
        if G.card ≤ q then
          (-1 : ℤ) ^ (q - G.card) *
            (Nat.choose (d - G.card) (q - G.card) : ℤ)
        else 0) =
      hVector X q := by
  rw [← Finset.sum_filter]
  calc
    (∑ G ∈ (augmentedFaceFinset X).filter (fun G => G.card ≤ q),
        (-1 : ℤ) ^ (q - G.card) *
          (Nat.choose (d - G.card) (q - G.card) : ℤ)) =
        ∑ i ∈ Finset.range (q + 1),
          ∑ G ∈ augmentedFacesOfCardFinset X i,
            (-1 : ℤ) ^ (q - G.card) *
              (Nat.choose (d - G.card) (q - G.card) : ℤ) := by
      symm
      calc
        (∑ i ∈ Finset.range (q + 1),
            ∑ G ∈ augmentedFacesOfCardFinset X i,
              (-1 : ℤ) ^ (q - G.card) *
                (Nat.choose (d - G.card) (q - G.card) : ℤ)) =
            ∑ i ∈ Finset.range (q + 1),
              ∑ G ∈
                  ((augmentedFaceFinset X).filter
                    (fun G => G.card ≤ q)).filter (fun G => G.card = i),
                (-1 : ℤ) ^ (q - G.card) *
                  (Nat.choose (d - G.card) (q - G.card) : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiq : i ≤ q :=
            Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          congr 1
          ext G
          simp only [Finset.mem_filter, mem_augmentedFaceFinset,
            mem_augmentedFacesOfCardFinset]
          aesop
        _ = ∑ G ∈
              (augmentedFaceFinset X).filter (fun G => G.card ≤ q),
              (-1 : ℤ) ^ (q - G.card) *
                (Nat.choose (d - G.card) (q - G.card) : ℤ) := by
          apply Finset.sum_fiberwise_of_maps_to
          intro G hG
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_filter.mp hG).2)
    _ = ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ (q - i) *
          (Nat.choose (d - i) (q - i) : ℤ) *
            (extendedFaceCount X i : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      calc
        (∑ G ∈ augmentedFacesOfCardFinset X i,
            (-1 : ℤ) ^ (q - G.card) *
              (Nat.choose (d - G.card) (q - G.card) : ℤ)) =
            ∑ _G ∈ augmentedFacesOfCardFinset X i,
              (-1 : ℤ) ^ (q - i) *
                (Nat.choose (d - i) (q - i) : ℤ) := by
          apply Finset.sum_congr rfl
          intro G hG
          rw [(mem_augmentedFacesOfCardFinset.mp hG).2]
        _ = (-1 : ℤ) ^ (q - i) *
              (Nat.choose (d - i) (q - i) : ℤ) *
                (extendedFaceCount X i : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            card_augmentedFacesOfCardFinset]
          ring
    _ = hVector X q := by
      simp [hVector]

/-- The `d`th difference of the face-ring Hilbert function is the sphere's
`h`-vector. -/
lemma iteratedDifference_piece_eq_hVector {d q : ℕ}
    (X : FiniteSimplicialSphere d) :
    FaceRing.iteratedDifference
        (fun q =>
          (Module.finrank ℚ
            (FaceRing.Piece (vertexComplex X) q) : ℤ)) d q =
      hVector X q := by
  rw [FaceRing.iteratedDifference_piece_eq_sum]
  calc
    (∑ s : AugmentedAbstractFace (vertexComplex X),
        FaceRing.iteratedDifference
          (FaceRing.supportHilbert s.1.card) d q) =
        ∑ s : AugmentedAbstractFace (vertexComplex X),
          if s.1.card ≤ q then
            (-1 : ℤ) ^ (q - s.1.card) *
              (Nat.choose (d - s.1.card) (q - s.1.card) : ℤ)
          else 0 := by
      apply Fintype.sum_congr
      intro s
      apply FaceRing.iteratedDifference_supportHilbert
      rcases s.2 with hempty | hs
      · simp [hempty]
      · exact vertexComplex_face_card_le_dim X s.1 hs
    _ = ∑ G ∈ augmentedFaceFinset X,
          if G.card ≤ q then
            (-1 : ℤ) ^ (q - G.card) *
              (Nat.choose (d - G.card) (q - G.card) : ℤ)
          else 0 := by
      exact
        (sum_vertexAugmentedFaces_eq_original X
          (fun r =>
            if r ≤ q then
              (-1 : ℤ) ^ (q - r) *
                (Nat.choose (d - r) (q - r) : ℤ)
            else 0)).trans
          (sum_originalAugmentedFaces_eq_finset X
            (fun r =>
              if r ≤ q then
                (-1 : ℤ) ^ (q - r) *
                  (Nat.choose (d - r) (q - r) : ℤ)
              else 0))
    _ = hVector X q :=
      sum_augmentedFaces_hTerm_eq_hVector X q

/-- A degreewise regular length-`d` parameter sequence realizes the
`h`-vector as the Hilbert function of its reduction. -/
lemma finrank_reducedPiece_eq_hVector_of_regular {d q : ℕ}
    (X : FiniteSimplicialSphere d)
    (c : ℕ → Vertex X → ℚ)
    (hregular : FaceRing.IsRegularThrough
      (vertexComplex X) c d) :
    (Module.finrank ℚ
        (FaceRing.ReducedPiece (vertexComplex X)
          (FaceRing.coefficientStage c d) q) : ℤ) =
      hVector X q := by
  rw [FaceRing.finrank_reducedPiece_eq_iteratedDifference
    (vertexComplex X) c d q hregular]
  exact iteratedDifference_piece_eq_hVector X

/-- Choose `d` vertices to normalize a parameter matrix. -/
lemma exists_pivotSet_card_dim {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d ≤ n) :
    ∃ F : Finset (Vertex X), F.card = d := by
  have hvertices :
      Fintype.card (Vertex X) = n := by
    rw [Set.fintypeCard_eq_ncard, ← faceCount_zero_eq_vertices_ncard, hn]
  have hcard : d ≤ (Finset.univ : Finset (Vertex X)).card := by
    simpa [hvertices] using hdn
  obtain ⟨F, _hF, hFcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Vertex X))) hcard
  exact ⟨F, hFcard⟩

/-- Inverse h-to-f transform, in the extended f-vector indexing. -/
lemma extendedFaceCount_eq_sum_choose_mul_hVector {d r : ℕ}
    (X : FiniteSimplicialSphere d) (hr : r ≤ d) :
    (extendedFaceCount X r : ℤ) =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose (d - j) (r - j) : ℤ) * hVector X j := by
  let p : ℤ[X] := reciprocalPolynomial X
  have hpdeg : p.natDegree < d + 1 := by
    exact Nat.lt_succ_of_le (natDegree_reciprocalPolynomial_le X)
  have hp :
      p = ∑ q ∈ Finset.range (d + 1),
        C (hVector X (d - q)) * Polynomial.X ^ q := by
    calc
      p = ∑ q ∈ Finset.range (d + 1), C (p.coeff q) * Polynomial.X ^ q := by
        simpa only [C_mul_X_pow_eq_monomial] using
          p.as_sum_range_C_mul_X_pow' hpdeg
      _ = ∑ q ∈ Finset.range (d + 1),
          C (hVector X (d - q)) * Polynomial.X ^ q := by
        apply Finset.sum_congr rfl
        intro q hq
        have hqd : q ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
        rw [coeff_reciprocalPolynomial X q hqd]
  have hcoeff := coeff_taylor_reciprocalPolynomial X r hr
  change (Polynomial.taylor 1 p).coeff (d - r) =
    (extendedFaceCount X r : ℤ) at hcoeff
  rw [hp] at hcoeff
  simp only [map_sum, Polynomial.taylor_mul, Polynomial.taylor_C,
    Polynomial.taylor_X_pow, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, one_pow, one_mul] at hcoeff
  have hreflect :
      (∑ q ∈ Finset.range (d + 1),
          hVector X (d - q) * (Nat.choose q (d - r) : ℤ)) =
        ∑ j ∈ Finset.range (d + 1),
          hVector X j * (Nat.choose (d - j) (d - r) : ℤ) := by
    calc
      (∑ q ∈ Finset.range (d + 1),
          hVector X (d - q) * (Nat.choose q (d - r) : ℤ)) =
          ∑ j ∈ Finset.range (d + 1),
            hVector X (d - (d + 1 - 1 - j)) *
              (Nat.choose (d + 1 - 1 - j) (d - r) : ℤ) :=
        (Finset.sum_range_reflect
          (fun q => hVector X (d - q) *
            (Nat.choose q (d - r) : ℤ)) (d + 1)).symm
      _ = ∑ j ∈ Finset.range (d + 1),
          hVector X j * (Nat.choose (d - j) (d - r) : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hindex : d + 1 - 1 - j = d - j := by omega
        rw [hindex, Nat.sub_sub_self hjd]
  rw [hreflect] at hcoeff
  have hrestrict :
      (∑ j ∈ Finset.range (d + 1),
          hVector X j * (Nat.choose (d - j) (d - r) : ℤ)) =
        ∑ j ∈ Finset.range (r + 1),
          hVector X j * (Nat.choose (d - j) (d - r) : ℤ) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
    intro j hjd hjr
    have hrj : r < j := by
      simp only [Finset.mem_range, not_lt] at hjr
      omega
    have hdj : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hjd)
    rw [Nat.choose_eq_zero_of_lt]
    · simp
    · omega
  rw [hrestrict] at hcoeff
  rw [← hcoeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hdr : d - r ≤ d - j := Nat.sub_le_sub_left hjr d
  have hsub : d - j - (d - r) = r - j := by omega
  rw [mul_comm]
  congr 1
  rw [← hsub]
  exact_mod_cast (Nat.choose_symm hdr).symm

/-- Ordinary face counts are the inverse transform one index later. -/
lemma faceCount_eq_sum_choose_mul_hVector {d k : ℕ}
    (X : FiniteSimplicialSphere d) (hk : k < d) :
    (faceCount X k : ℤ) =
      ∑ j ∈ Finset.range (k + 2),
        (Nat.choose (d - j) (k + 1 - j) : ℤ) * hVector X j := by
  simpa [extendedFaceCount_succ] using
    extendedFaceCount_eq_sum_choose_mul_hVector X (r := k + 1) (by omega)

/-- In the first half, the cyclic h-vector is the Hilbert function of a
polynomial ring on `n - d` degree-one generators. -/
lemma cyclicH_eq_multichoose_of_le_half {n d j : ℕ}
    (hdn : d < n) (hj : 2 * j ≤ d) :
    cyclicH n d j = (n - d).multichoose j := by
  have hjd : j ≤ d - j := by omega
  rw [cyclicH, min_eq_left hjd, Nat.multichoose_eq]
  congr 1
  omega

lemma cyclicH_symm {n d j : ℕ} (hj : j ≤ d) :
    cyclicH n d j = cyclicH n d (d - j) := by
  simp only [cyclicH, Nat.sub_sub_self hj]
  rw [min_comm]

/-- The first h-entry records the number of vertices beyond a simplex. -/
lemma hVector_one {d : ℕ} (X : FiniteSimplicialSphere d) :
    hVector X 1 = (faceCount X 0 : ℤ) - d := by
  simp [hVector, extendedFaceCount, Finset.sum_range_succ]
  ring

/-- The second h-entry is the corresponding transform of the edge count. -/
lemma hVector_two {d : ℕ} (X : FiniteSimplicialSphere d) :
    hVector X 2 =
      (d.choose 2 : ℤ) - (d - 1 : ℕ) * faceCount X 0 + faceCount X 1 := by
  simp [hVector, extendedFaceCount, Finset.sum_range_succ]
  ring

lemma hVector_one_le_multichoose {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n) (hdn : d < n) :
    hVector X 1 ≤ ((n - d).multichoose 1 : ℤ) := by
  rw [hVector_one, hn, Nat.multichoose_one_right]
  omega

lemma hVector_two_le_multichoose {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d < n) (hd : 4 ≤ d) :
    hVector X 2 ≤ ((n - d).multichoose 2 : ℤ) := by
  have hfaces :
      (faceCount X 1 : ℤ) ≤ (n.choose 2 : ℤ) := by
    exact_mod_cast faceCount_le_choose_of_faceCount_zero_eq X hn (k := 1)
  rw [hVector_two, hn]
  calc
    (d.choose 2 : ℤ) - (d - 1 : ℕ) * n + faceCount X 1 ≤
        (d.choose 2 : ℤ) - (d - 1 : ℕ) * n + n.choose 2 := by
      linarith
    _ = ((n - d).multichoose 2 : ℤ) :=
      Arithmetic.choose_two_transform d n (by omega) (Nat.le_of_lt hdn)

/-- Once a positive h-entry is realized as a normalized Artinian piece,
the residual-monomial presentation gives the stars-and-bars bound. -/
lemma hVector_le_multichoose_of_normalizedArtinianPiece
    {d n j : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n) (F : Finset (Vertex X))
    (hF : F.card = d)
    (a : F → FaceRing.ResidualVertex F → ℚ) (hj : 0 < j)
    (hfinrank :
      hVector X j =
        (Module.finrank ℚ
          (FaceRing.ArtinianPiece (vertexComplex X)
            (FaceRing.normalizedCoefficients F a) (j - 1)) : ℤ)) :
    hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  letI : DecidableEq (Vertex X) :=
    fun v w => Classical.propDecidable (v = w)
  have hvertices :
      Fintype.card (Vertex X) = n := by
    rw [Set.fintypeCard_eq_ncard, ← faceCount_zero_eq_vertices_ncard, hn]
  have hresidual :
      Fintype.card (FaceRing.ResidualVertex F) = n - d := by
    rw [FaceRing.card_residualVertex, hvertices, hF]
  have hle :=
    FaceRing.finrank_artinianPiece_le_residual_multichoose
      (vertexComplex X) F a (j - 1)
  have hjone : 1 ≤ j := hj
  have hle' :
      Module.finrank ℚ
          (FaceRing.ArtinianPiece (vertexComplex X)
            (FaceRing.normalizedCoefficients F a) (j - 1)) ≤
        (n - d).multichoose j := by
    calc
      Module.finrank ℚ
          (FaceRing.ArtinianPiece (vertexComplex X)
            (FaceRing.normalizedCoefficients F a) (j - 1)) ≤
          (Fintype.card (FaceRing.ResidualVertex F)).multichoose
            (j - 1 + 1) :=
        hle
      _ = (n - d).multichoose j :=
        congrArg₂ Nat.multichoose hresidual
          (Nat.sub_add_cancel hjone)
  rw [hfinrank]
  exact_mod_cast hle'

/-- A normalized Artinian realization is the exact algebraic conclusion of
the degreewise Reisner argument. -/
def HasNormalizedArtinianRealization {d : ℕ}
    (X : FiniteSimplicialSphere d) : Prop :=
  ∃ (F : Finset (Vertex X))
      (a : F → FaceRing.ResidualVertex F → ℚ),
    F.card = d ∧
      ∀ j, 0 < j →
        hVector X j =
          (Module.finrank ℚ
          (FaceRing.ArtinianPiece (vertexComplex X)
              (FaceRing.normalizedCoefficients F a) (j - 1)) : ℤ)

/-- Regularity of the full moment-parameter sequence gives the normalized
Artinian realization used by the numerical upper-bound argument. -/
lemma hasNormalizedArtinianRealization_of_moment_regular {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d ≤ n)
    (hregular :
      FaceRing.IsRegularThrough (vertexComplex X)
        (FaceRing.momentCoefficientSequence (V := Vertex X)) d) :
    HasNormalizedArtinianRealization X := by
  obtain ⟨F, hF⟩ := exists_pivotSet_card_dim X hn hdn
  let a : F → FaceRing.ResidualVertex F → ℚ :=
    FaceRing.genericResidualCoefficients F
  let L :
      (FaceRing.ParameterIndex d → ℚ) ≃ₗ[ℚ] (F → ℚ) :=
    (FaceRing.parameterCoordinateEquiv d).symm ≪≫ₗ
      LinearEquiv.cast (R := ℚ) (M := fun r => Fin r → ℚ) hF.symm ≪≫ₗ
      FaceRing.pivotCoordinates F
  have hcolumn :
      ∀ v : Vertex X,
        (fun i => FaceRing.genericNormalizedCoefficients F i v) =
          L (fun i =>
            FaceRing.coefficientStage
              (FaceRing.momentCoefficientSequence (V := Vertex X))
              d i v) := by
    intro v
    rw [FaceRing.momentCoefficientStage_column]
    simp [L, FaceRing.genericNormalizedCoefficients,
      FaceRing.pivotMomentColumn]
    exact (cast_momentColumn hF.symm v).symm
  refine ⟨F, a, hF, ?_⟩
  intro j hj
  have hjone : 1 ≤ j := by omega
  have hjdecomp : j - 1 + 1 = j := Nat.sub_add_cancel hjone
  have hequiv :
      FaceRing.ReducedPiece (vertexComplex X)
          (FaceRing.genericNormalizedCoefficients F) j ≃ₗ[ℚ]
        FaceRing.ReducedPiece (vertexComplex X)
          (FaceRing.coefficientStage
            (FaceRing.momentCoefficientSequence (V := Vertex X))
            d) j :=
    FaceRing.reducedPieceEquivRows (vertexComplex X)
      (FaceRing.coefficientStage
        (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
      (FaceRing.genericNormalizedCoefficients F) L hcolumn j
  have hmoment :=
    finrank_reducedPiece_eq_hVector_of_regular X
      (FaceRing.momentCoefficientSequence (V := Vertex X))
      hregular (q := j)
  rw [← hmoment]
  have hfinrank := hequiv.finrank_eq
  dsimp [a]
  rw [FaceRing.normalizedCoefficients_genericResidual]
  calc
    (Module.finrank ℚ
        (FaceRing.ReducedPiece (vertexComplex X)
          (FaceRing.coefficientStage
            (FaceRing.momentCoefficientSequence (V := Vertex X)) d) j) : ℤ) =
        (Module.finrank ℚ
          (FaceRing.ReducedPiece (vertexComplex X)
            (FaceRing.genericNormalizedCoefficients F) j) : ℤ) :=
      congrArg (fun m : ℕ => (m : ℤ)) hfinrank.symm
    _ = (Module.finrank ℚ
        (FaceRing.ArtinianPiece (vertexComplex X)
          (FaceRing.genericNormalizedCoefficients F) (j - 1)) : ℤ) :=
      congrArg (fun m : ℕ => (m : ℤ))
        (finrank_reducedPiece_eq_artinianPiece
          (vertexComplex X) (FaceRing.genericNormalizedCoefficients F) j hj)

/-- A degreewise exact normalized Koszul complex gives the first-half
h-vector estimates without passing through prefix regularity. -/
lemma hVector_le_multichoose_firstHalf_of_normalizedKoszulExact
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n)
    (F : Finset (Vertex X)) (hF : F.card = d)
    (a : F → FaceRing.ResidualVertex F → ℚ)
    (hexact : ∀ j (hj : 0 < j) (_hjhalf : 2 * j ≤ d),
      FaceRing.KoszulExactInDegree (vertexComplex X)
        (FaceRing.normalizedCoefficients F a) j hj) :
    ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  intro j hjhalf
  cases j with
  | zero =>
      simp [hVector]
  | succ j =>
      let j' := j + 1
      have hj : 0 < j' := by omega
      have hjd : j' ≤ F.card := by omega
      have hEuler :=
        FaceRing.finrank_artinianPiece_eq_iteratedDifference_of_koszulExact
          (vertexComplex X) (FaceRing.normalizedCoefficients F a)
          F.card j' (by simp) hj hjd
          (hexact j' hj hjhalf)
      have hrealize :
          hVector X j' =
            (Module.finrank ℚ
              (FaceRing.ArtinianPiece (vertexComplex X)
                (FaceRing.normalizedCoefficients F a) (j' - 1)) : ℤ) := by
        rw [← iteratedDifference_piece_eq_hVector X]
        simpa only [hF] using hEuler.symm
      exact hVector_le_multichoose_of_normalizedArtinianPiece
        X hn F hF a hj hrealize

/-- Degreewise exactness of the full moment Koszul complex supplies all
first-half bounds directly.  Unlike prefix regularity, this hypothesis uses
the coefficient matrix in the all-face range where its columns are
independent. -/
lemma hVector_le_multichoose_firstHalf_of_moment_koszulExact
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n) (hdn : d ≤ n)
    (hexact : ∀ j (hj : 0 < j) (_hjhalf : 2 * j ≤ d),
      FaceRing.KoszulExactInDegree (vertexComplex X)
        (FaceRing.coefficientStage
          (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
        j hj) :
    ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  obtain ⟨F, hF⟩ := exists_pivotSet_card_dim X hn hdn
  let a : F → FaceRing.ResidualVertex F → ℚ :=
    FaceRing.genericResidualCoefficients F
  let L :
      (FaceRing.ParameterIndex d → ℚ) ≃ₗ[ℚ] (F → ℚ) :=
    (FaceRing.parameterCoordinateEquiv d).symm ≪≫ₗ
      LinearEquiv.cast (R := ℚ) (M := fun r => Fin r → ℚ) hF.symm ≪≫ₗ
      FaceRing.pivotCoordinates F
  have hcolumn :
      ∀ v : Vertex X,
        (fun i => FaceRing.genericNormalizedCoefficients F i v) =
          L (fun i =>
            FaceRing.coefficientStage
              (FaceRing.momentCoefficientSequence (V := Vertex X))
              d i v) := by
    intro v
    rw [FaceRing.momentCoefficientStage_column]
    simp [L, FaceRing.genericNormalizedCoefficients,
      FaceRing.pivotMomentColumn]
    exact (cast_momentColumn hF.symm v).symm
  intro j hjhalf
  cases j with
  | zero =>
      simp [hVector]
  | succ j =>
      let j' := j + 1
      have hj : 0 < j' := by omega
      have hjd : j' ≤ d := by omega
      have hjdecomp : j' - 1 + 1 = j' := Nat.sub_add_cancel (by omega)
      have hequiv :
          FaceRing.ReducedPiece (vertexComplex X)
              (FaceRing.genericNormalizedCoefficients F) j' ≃ₗ[ℚ]
            FaceRing.ReducedPiece (vertexComplex X)
              (FaceRing.coefficientStage
                (FaceRing.momentCoefficientSequence (V := Vertex X))
                d) j' :=
        FaceRing.reducedPieceEquivRows (vertexComplex X)
          (FaceRing.coefficientStage
            (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
          (FaceRing.genericNormalizedCoefficients F) L hcolumn j'
      have hEuler :=
        FaceRing.finrank_artinianPiece_eq_iteratedDifference_of_koszulExact
          (vertexComplex X)
          (FaceRing.coefficientStage
            (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
          d j' (by
            calc
              Fintype.card (FaceRing.ParameterIndex d) =
                  Fintype.card (Fin d) :=
                Fintype.card_congr (FaceRing.parameterIndexEquiv d)
              _ = d := Fintype.card_fin d)
          hj hjd (hexact j' hj hjhalf)
      have hmoment :
          (Module.finrank ℚ
            (FaceRing.ReducedPiece (vertexComplex X)
              (FaceRing.coefficientStage
                (FaceRing.momentCoefficientSequence (V := Vertex X))
                d) j') : ℤ) =
            hVector X j' := by
        rw [← iteratedDifference_piece_eq_hVector X]
        calc
          (Module.finrank ℚ
              (FaceRing.ReducedPiece (vertexComplex X)
                (FaceRing.coefficientStage
                  (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
                j') : ℤ) =
              (Module.finrank ℚ
                (FaceRing.ArtinianPiece (vertexComplex X)
                  (FaceRing.coefficientStage
                    (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
                  (j' - 1)) : ℤ) :=
            congrArg (fun m : ℕ => (m : ℤ))
              (finrank_reducedPiece_eq_artinianPiece
                (vertexComplex X)
                (FaceRing.coefficientStage
                  (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
                j' hj)
          _ = FaceRing.iteratedDifference
              (fun q =>
                (Module.finrank ℚ
                  (FaceRing.Piece (vertexComplex X) q) : ℤ)) d j' :=
            hEuler
      have hfinrank := hequiv.finrank_eq
      have hrealize :
          hVector X j' =
            (Module.finrank ℚ
              (FaceRing.ArtinianPiece (vertexComplex X)
                (FaceRing.normalizedCoefficients F a) (j' - 1)) : ℤ) := by
        rw [← hmoment]
        dsimp [a]
        rw [FaceRing.normalizedCoefficients_genericResidual]
        calc
          (Module.finrank ℚ
              (FaceRing.ReducedPiece (vertexComplex X)
                (FaceRing.coefficientStage
                  (FaceRing.momentCoefficientSequence (V := Vertex X)) d)
                j') : ℤ) =
              (Module.finrank ℚ
                (FaceRing.ReducedPiece (vertexComplex X)
                  (FaceRing.genericNormalizedCoefficients F) j') : ℤ) :=
            congrArg (fun m : ℕ => (m : ℤ)) hfinrank.symm
          _ = (Module.finrank ℚ
              (FaceRing.ArtinianPiece (vertexComplex X)
                (FaceRing.genericNormalizedCoefficients F) (j' - 1)) : ℤ) :=
            congrArg (fun m : ℕ => (m : ℤ))
              (finrank_reducedPiece_eq_artinianPiece
                (vertexComplex X)
                (FaceRing.genericNormalizedCoefficients F) j' hj)
      exact hVector_le_multichoose_of_normalizedArtinianPiece
        X hn F hF a hj hrealize

lemma hVector_le_multichoose_firstHalf_of_artinianRealization
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n)
    (hrealize : HasNormalizedArtinianRealization X) :
    ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  obtain ⟨F, a, hF, hfinrank⟩ := hrealize
  intro j hjhalf
  cases j with
  | zero =>
      simp [hVector]
  | succ j =>
      exact hVector_le_multichoose_of_normalizedArtinianPiece
        X hn F hF a (by omega) (hfinrank (j + 1) (by omega))

/-- Degrees zero through two satisfy the desired first-half estimate by the
empty-face identity, the vertex identity, and the all-edges bound. -/
lemma hVector_le_multichoose_of_le_two {d n j : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d < n) (hj : j ≤ 2) (hjhalf : 2 * j ≤ d) :
    hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  interval_cases j
  · simp [hVector]
  · exact hVector_one_le_multichoose X hn hdn
  · exact hVector_two_le_multichoose X hn hdn (by omega)

/-- In dimensions at most five, every first-half h-entry has degree at most
two, so the elementary face-subset bounds suffice. -/
lemma hVector_le_multichoose_firstHalf_of_dim_le_five {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d < n) (hd : d ≤ 5) :
    ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  intro j hj
  exact hVector_le_multichoose_of_le_two X hn hdn (by omega) hj

/-- Dehn--Sommerville reflects a first-half h-bound to every h-entry. -/
lemma hVector_le_cyclicH_of_le_multichoose_firstHalf {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hdn : d < n)
    (hfirst : ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ))
    {j : ℕ} (hjd : j ≤ d) :
    hVector X j ≤ (cyclicH n d j : ℤ) := by
  by_cases hjhalf : 2 * j ≤ d
  · simpa [cyclicH_eq_multichoose_of_le_half hdn hjhalf] using hfirst j hjhalf
  · have hreflect : 2 * (d - j) ≤ d := by omega
    rw [sphere_hVector_symm X hjd, cyclicH_symm hjd]
    simpa [cyclicH_eq_multichoose_of_le_half hdn hreflect] using
      hfirst (d - j) hreflect

/-- Positive inverse-transform coefficients turn entrywise h-vector bounds
into every face-number bound. -/
lemma faceCount_le_cyclicPolytopeFaceCount_of_hVector_firstHalf {d n k : ℕ}
    (X : FiniteSimplicialSphere d) (hdn : d < n) (hk : k < d)
    (hfirst : ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ)) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  have hsum :
      (∑ j ∈ Finset.range (k + 2),
          (Nat.choose (d - j) (k + 1 - j) : ℤ) * hVector X j) ≤
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (d - j) (k + 1 - j) : ℤ) * (cyclicH n d j : ℤ) := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · apply hVector_le_cyclicH_of_le_multichoose_firstHalf X hdn hfirst
      rw [Finset.mem_range] at hj
      omega
    · positivity
  have hcast :
      ((cyclicPolytopeFaceCount n d k : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (d - j) (k + 1 - j) : ℤ) * (cyclicH n d j : ℤ) := by
    simp [cyclicPolytopeFaceCount]
  exact_mod_cast
    (show (faceCount X k : ℤ) ≤ (cyclicPolytopeFaceCount n d k : ℤ) by
      rw [faceCount_eq_sum_choose_mul_hVector X hk, hcast]
      exact hsum)

/-- The upper-bound theorem follows in dimensions at most five without the
higher-degree Artinian-reduction argument. -/
lemma faceCount_le_cyclicPolytopeFaceCount_of_dim_le_five {d n k : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hdn : d < n) (hk : k < d) (hd : d ≤ 5) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  exact faceCount_le_cyclicPolytopeFaceCount_of_hVector_firstHalf X hdn hk
    (hVector_le_multichoose_firstHalf_of_dim_le_five X hn hdn hd)

end

end HVector
end Submission.Helpers
