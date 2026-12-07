import Mathlib
import Submission.SingularExcision.CellHomology.Reduced

/-!
# Singular homology of spheres

This file computes the top-dimensional singular homology of a sphere by identifying the sphere
with the boundary of a standard simplex. The calculation uses relative singular homology,
deformation retractions, a low-dimensional base case, and dimension shifting.

The excision input is isolated by `RelativeBoundaryIsoData`, so the sphere calculation is
independent of the construction of the required relative-boundary comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped BigOperators ContinuousMap Simplicial Topology

universe u v w

namespace Submission.SingularExcision
namespace CellHomology

namespace ContinuousMap

/-- A continuous map is a homotopy equivalence when it is the forward map of a
`ContinuousMap.HomotopyEquiv`. -/
def IsHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∃ e : X ≃ₕ Y, e.toFun = f

end ContinuousMap

lemma singularChainComplex_map_quasiIso_of_isHomotopyEquiv
    (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : ContinuousMap.IsHomotopyEquiv f.hom) :
    QuasiIso ((singularChainComplex R).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((singularHomology R n).map f)
  rcases hf with ⟨e, he⟩
  have hg' := e.left_inv
  have hf' := e.right_inv
  rw [he] at hg' hf'
  rcases hg' with ⟨hg⟩
  rcases hf' with ⟨hf⟩
  let g' : Y ⟶ X := TopCat.ofHom e.invFun
  have hg' : TopCat.Homotopy (f ≫ g') (𝟙 X) := by
    apply ContinuousMap.Homotopy.cast hg
    · ext x
      rfl
    · ext x
      rfl
  have hf' : TopCat.Homotopy (g' ≫ f) (𝟙 Y) := by
    apply ContinuousMap.Homotopy.cast hf
    · ext x
      rfl
    · ext x
      rfl
  have hgf :
      (singularHomology R n).map f ≫
          (singularHomology R n).map g' = 𝟙 _ := by
    rw [← (singularHomology R n).map_comp]
    rw [singularHomology_map_eq_of_homotopy R n hg']
    exact (singularHomology R n).map_id X
  have hfg :
      (singularHomology R n).map g' ≫
          (singularHomology R n).map f = 𝟙 _ := by
    rw [← (singularHomology R n).map_comp]
    rw [singularHomology_map_eq_of_homotopy R n hf']
    exact (singularHomology R n).map_id Y
  exact ⟨⟨(singularHomology R n).map g', hgf, hfg⟩⟩

/-! ## Standard simplices and their boundaries -/

/-- The standard topological `n`-simplex over `ℝ`. -/
abbrev topologicalSimplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

/-- A vertex of the standard topological simplex. -/
abbrev vertex (n : ℕ) (i : Fin (n + 1)) : topologicalSimplex n :=
  stdSimplex.vertex i

/-- The boundary of the standard topological simplex, consisting of points with a zero
coordinate. -/
def topologicalSimplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  stdSimplex ℝ (Fin (n + 1)) ∩ {p | ∃ i, p i = 0}

/-- The simplex boundary with its bottom face removed. -/
def topologicalSimplexBoundaryMinusBottomFace (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundary n ∩ {p | 0 < p 0}

/-- The simplex boundary with its top vertex removed. -/
def topologicalSimplexBoundaryMinusTopVertex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundary n \ {((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ)}

/-- The simplex boundary with the relative interior of its bottom face removed. -/
def topologicalSimplexBoundaryMinusInteriorOfBottomFace (n : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundary n ∩ {p | ∃ i, i ≠ 0 ∧ p i = 0}

/-- The simplex boundary with both the bottom face and top vertex removed. -/
def topologicalSimplexBoundaryMinusBottomFaceMinusTopVertex (n : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundaryMinusBottomFace n ∩ topologicalSimplexBoundaryMinusTopVertex n

/-- The simplex boundary with both the interior of the bottom face and the top vertex removed. -/
def topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex (n : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundaryMinusInteriorOfBottomFace n ∩
    topologicalSimplexBoundaryMinusTopVertex n

/-- The bottom face of the standard topological simplex. -/
def topologicalSimplexBottomFace (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  stdSimplex ℝ (Fin (n + 1)) ∩ {p | p 0 = 0}

/-- The standard topological simplex with its top vertex removed. -/
def topologicalSimplexMinusTopVertex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  stdSimplex ℝ (Fin (n + 1)) \ {((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ)}

/-- The boundary of the bottom face of the standard topological simplex. -/
def topologicalSimplexBottomFaceBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n ∩ {p | p 0 = 0}

lemma vertex_coord_one (n : ℕ) (i : Fin (n + 1)) :
    ((vertex n i : topologicalSimplex n) : Fin (n + 1) → ℝ) i = 1 := by
  simp [vertex]

lemma vertex_coord_zero (n : ℕ) (i j : Fin (n + 1)) (h : i ≠ j) :
    ((vertex n i : topologicalSimplex n) : Fin (n + 1) → ℝ) j = 0 := by
  simp [vertex, h.symm]

lemma topologicalSimplex.coord_le_one (n : ℕ) (i : Fin (n + 1))
    (x : topologicalSimplex n) : x i ≤ 1 :=
  stdSimplex.le_one x i

lemma topologicalSimplex.coord_eq_zero_of_coord_eq_one (n : ℕ) (i : Fin (n + 1))
    (x : topologicalSimplex n) (h : x i = 1) : ∀ j, i ≠ j → x j = 0 := by
  intro j hij
  have hs : ∑ k ∈ Finset.univ.erase i, x k = 0 := by
    have hxsum : ∑ k : Fin (n + 1), x k = 1 := stdSimplex.sum_eq_one x
    have hdecomp :
        ∑ k : Fin (n + 1), x k = x i + ∑ k ∈ Finset.univ.erase i, x k := by
      rw [← Finset.sum_insert (Finset.notMem_erase i Finset.univ),
        Finset.insert_erase (Finset.mem_univ i)]
    rw [hdecomp, h] at hxsum
    linarith
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (by intro k _; exact stdSimplex.zero_le x k)).mp hs j hjmem

lemma topologicalSimplex.eq_vertex_of_coord_eq_one
    (n : ℕ) (i : Fin (n + 1)) (x : topologicalSimplex n)
    (h : x i = 1) : x = vertex n i := by
  ext j
  by_cases hij : i = j
  · subst i
    simp [vertex, h]
  · simp [topologicalSimplex.coord_eq_zero_of_coord_eq_one n i x h j hij,
      Pi.single_eq_of_ne (Ne.symm hij)]

lemma topologicalSimplexBoundaryMinusTopVertex_alt_desc (n : ℕ) :
    topologicalSimplexBoundaryMinusTopVertex n =
      topologicalSimplexBoundary n ∩ {p | p 0 ≠ 1} := by
  ext p
  constructor
  · rintro ⟨hp, hpv⟩
    refine ⟨hp, ?_⟩
    intro h0
    apply hpv
    simp only [Set.mem_singleton_iff]
    exact congrArg Subtype.val
      (topologicalSimplex.eq_vertex_of_coord_eq_one n 0 ⟨p, hp.1⟩ h0)
  · rintro ⟨hp, hp0⟩
    refine ⟨hp, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hv
    apply hp0
    rw [hv]
    exact vertex_coord_one n 0

lemma topologicalSimplexBoundaryMinusBottomFace_isOpen (n : ℕ) :
    IsOpen ((Subtype.val ⁻¹' topologicalSimplexBoundaryMinusBottomFace n) :
      Set (topologicalSimplexBoundary n)) := by
  rw [isOpen_induced_iff]
  refine ⟨{p | 0 < p 0}, ?_, ?_⟩
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · ext p
    simp [topologicalSimplexBoundaryMinusBottomFace]

lemma topologicalSimplexBoundaryMinusTopVertex_isOpen (n : ℕ) :
    IsOpen ((Subtype.val ⁻¹' topologicalSimplexBoundaryMinusTopVertex n) :
      Set (topologicalSimplexBoundary n)) := by
  rw [topologicalSimplexBoundaryMinusTopVertex_alt_desc, isOpen_induced_iff]
  refine ⟨{p | p 0 ≠ 1}, ?_, ?_⟩
  · exact isOpen_compl_singleton.preimage (continuous_apply 0)
  · ext p
    simp

lemma boundaryMinusTopVertex_union_boundaryMinusBottomFace (n : ℕ) :
    topologicalSimplexBoundaryMinusTopVertex n ∪
      topologicalSimplexBoundaryMinusBottomFace n =
    topologicalSimplexBoundary n := by
  rw [topologicalSimplexBoundaryMinusTopVertex_alt_desc]
  ext p
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases hp0 : p 0 = 1
    · right
      refine ⟨hp, ?_⟩
      by_contra hle
      have h0le : p 0 ≤ 0 := le_of_not_gt hle
      have : (1 : ℝ) ≤ 0 := by simpa [hp0] using h0le
      linarith
    · left
      exact ⟨hp, hp0⟩

lemma topologicalSimplexBoundaryMinusBottomFace_alt_desc (n : ℕ) :
    topologicalSimplexBoundaryMinusBottomFace n =
      topologicalSimplexBoundaryMinusInteriorOfBottomFace n ∩ {p | 0 < p 0} := by
  ext p
  constructor
  · rintro ⟨⟨hp, i, hi⟩, hp0⟩
    refine ⟨⟨⟨hp, i, hi⟩, ?_⟩, hp0⟩
    have hne : i ≠ 0 := by
      intro h
      rw [h] at hi
      exact (ne_of_gt hp0) hi
    exact ⟨i, hne, hi⟩
  · rintro ⟨⟨hp, _i, _hi0, _hi⟩, hp0⟩
    exact ⟨hp, hp0⟩

lemma topologicalSimplexBoundaryMinusBottomFace_subset_minusInteriorOfBottomFace (n : ℕ) :
    topologicalSimplexBoundaryMinusBottomFace n ⊆
      topologicalSimplexBoundaryMinusInteriorOfBottomFace n := by
  intro p hp
  rw [topologicalSimplexBoundaryMinusBottomFace_alt_desc] at hp
  exact hp.1

lemma topologicalSimplexBoundaryMinusInteriorOfBottomFace_starConvex (n : ℕ) :
    StarConvex ℝ
      ((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ)
      (topologicalSimplexBoundaryMinusInteriorOfBottomFace n) := by
  rintro y ⟨⟨hySimplex, _hyBoundary⟩, ⟨i, hi0, hiy⟩⟩ a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (convex_stdSimplex ℝ (Fin (n + 1)))
      (vertex n 0 : topologicalSimplex n).property hySimplex ha hb hab
  · refine ⟨i, ?_⟩
    change a * (((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ) i) +
        b * y i = 0
    rw [vertex_coord_zero n 0 i (Ne.symm hi0), hiy]
    ring
  · refine ⟨i, hi0, ?_⟩
    change a * (((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ) i) +
        b * y i = 0
    rw [vertex_coord_zero n 0 i (Ne.symm hi0), hiy]
    ring

lemma topologicalSimplexBoundaryMinusBottomFace_starConvex (n : ℕ) :
    StarConvex ℝ
      ((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ)
      (topologicalSimplexBoundaryMinusBottomFace n) := by
  intro y hy a b ha hb hab
  rw [topologicalSimplexBoundaryMinusBottomFace_alt_desc]
  refine ⟨?_, ?_⟩
  · exact topologicalSimplexBoundaryMinusInteriorOfBottomFace_starConvex n
      (topologicalSimplexBoundaryMinusBottomFace_subset_minusInteriorOfBottomFace n hy)
      ha hb hab
  · have hcenter :
        0 < (((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ) 0) := by
      rw [vertex_coord_one]
      norm_num
    have hpos :
        0 < a • (((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ) 0) +
          b • y 0 :=
      (convex_Ioi (0 : ℝ)) hcenter hy.2 ha hb hab
    simpa using hpos

lemma topologicalSimplexMinusTopVertex_alt_desc (n : ℕ) :
    topologicalSimplexMinusTopVertex n =
      stdSimplex ℝ (Fin (n + 1)) ∩ {p | p 0 ≠ 1} := by
  ext p
  constructor
  · rintro ⟨hp, hpv⟩
    refine ⟨hp, ?_⟩
    intro h0
    apply hpv
    simp only [Set.mem_singleton_iff]
    exact congrArg Subtype.val
      (topologicalSimplex.eq_vertex_of_coord_eq_one n 0 ⟨p, hp⟩ h0)
  · rintro ⟨hp, hp0⟩
    refine ⟨hp, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hv
    apply hp0
    rw [hv]
    exact vertex_coord_one n 0

lemma topologicalSimplexBottomFace_subset_boundaryMinusTopVertex (n : ℕ) :
    topologicalSimplexBottomFace n ⊆ topologicalSimplexBoundaryMinusTopVertex n := by
  intro p hp
  rw [topologicalSimplexBoundaryMinusTopVertex_alt_desc]
  refine ⟨⟨hp.1, ⟨0, hp.2⟩⟩, ?_⟩
  change p 0 ≠ 1
  rw [hp.2]
  norm_num

lemma topologicalSimplexBoundaryMinusTopVertex_subset_simplexMinusTopVertex (n : ℕ) :
    topologicalSimplexBoundaryMinusTopVertex n ⊆ topologicalSimplexMinusTopVertex n := by
  intro p hp
  exact ⟨hp.1.1, hp.2⟩

/-- Normalization away from the top vertex, used in the simplex deformation retracts. -/
def bottomFaceRetract (n : ℕ) :
    C(topologicalSimplexMinusTopVertex n, topologicalSimplexBottomFace n) where
  toFun p := ⟨fun i ↦ if i = 0 then 0 else p.1 i / (1 - p.1 0), by
    have hp :
        p.1 ∈ stdSimplex ℝ (Fin (n + 1)) ∩ {q | q 0 ≠ 1} := by
      simpa only [topologicalSimplexMinusTopVertex_alt_desc] using p.property
    have hp0le : p.1 0 ≤ 1 :=
      topologicalSimplex.coord_le_one n 0 ⟨p.1, hp.1⟩
    have hdenom : 0 < 1 - p.1 0 :=
      sub_pos.mpr (lt_of_le_of_ne hp0le hp.2)
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        change 0 ≤ if i = 0 then 0 else p.1 i / (1 - p.1 0)
        split_ifs
        · exact le_rfl
        · exact div_nonneg (hp.1.1 i) hdenom.le
      · simp only [Fin.sum_univ_succ, if_pos, zero_add]
        have htail : ∑ i : Fin n, p.1 i.succ = 1 - p.1 0 := by
          have hsum : p.1 0 + ∑ i : Fin n, p.1 i.succ = 1 := by
            simpa [Fin.sum_univ_succ] using hp.1.2
          linarith
        simp only [Fin.succ_ne_zero, if_false, ← Finset.sum_div, htail, div_self hdenom.ne']
    · simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      fun_prop
    · simp only [hi, if_false]
      apply Continuous.div
      · exact (continuous_apply i).comp continuous_subtype_val
      · exact continuous_const.sub
          ((continuous_apply 0).comp continuous_subtype_val)
      · intro p
        have hp :
            p.1 ∈ stdSimplex ℝ (Fin (n + 1)) ∩ {q | q 0 ≠ 1} := by
          simpa only [topologicalSimplexMinusTopVertex_alt_desc] using p.property
        exact sub_ne_zero.mpr hp.2.symm

def bottomFaceInclusionToSimplexMinusTopVertex (n : ℕ) :
    C(topologicalSimplexBottomFace n, topologicalSimplexMinusTopVertex n) :=
  ContinuousMap.inclusion
    ((topologicalSimplexBottomFace_subset_boundaryMinusTopVertex n).trans
      (topologicalSimplexBoundaryMinusTopVertex_subset_simplexMinusTopVertex n))

def simplexMinusTopVertexHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((bottomFaceInclusionToSimplexMinusTopVertex n).comp (bottomFaceRetract n))
      (ContinuousMap.id (topologicalSimplexMinusTopVertex n)) where
  toFun z := ⟨fun i ↦
      (1 - (z.1 : ℝ)) * (bottomFaceRetract n z.2).1 i +
        (z.1 : ℝ) * z.2.1 i, by
    have hp :
        z.2.1 ∈ stdSimplex ℝ (Fin (n + 1)) ∩ {q | q 0 ≠ 1} := by
      simpa only [topologicalSimplexMinusTopVertex_alt_desc] using z.2.property
    have hq := (bottomFaceRetract n z.2).property
    have hsimplex :
        (fun i ↦
          (1 - (z.1 : ℝ)) * (bottomFaceRetract n z.2).1 i +
            (z.1 : ℝ) * z.2.1 i) ∈ stdSimplex ℝ (Fin (n + 1)) :=
      (convex_stdSimplex ℝ (Fin (n + 1))) hq.1 hp.1
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)
    have hcoord :
        (1 - (z.1 : ℝ)) * (bottomFaceRetract n z.2).1 0 +
          (z.1 : ℝ) * z.2.1 0 ≠ 1 := by
      have hq0 : (bottomFaceRetract n z.2).1 0 = 0 := hq.2
      rw [hq0, mul_zero, zero_add]
      apply ne_of_lt
      calc
        (z.1 : ℝ) * z.2.1 0 ≤ 1 * z.2.1 0 :=
          mul_le_mul_of_nonneg_right z.1.property.2 (hp.1.1 0)
        _ = z.2.1 0 := one_mul _
        _ < 1 := lt_of_le_of_ne
          (topologicalSimplex.coord_le_one n 0 ⟨z.2.1, hp.1⟩) hp.2
    change
      (fun i ↦
        (1 - (z.1 : ℝ)) * (bottomFaceRetract n z.2).1 i +
          (z.1 : ℝ) * z.2.1 i) ∈
        stdSimplex ℝ (Fin (n + 1)) \
          {((vertex n 0 : topologicalSimplex n) : Fin (n + 1) → ℝ)}
    refine ⟨hsimplex, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hv
    apply hcoord
    exact (congrFun hv 0).trans (vertex_coord_one n 0)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have ht : Continuous (fun z : unitInterval × topologicalSimplexMinusTopVertex n ↦
        (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hp : Continuous (fun z : unitInterval × topologicalSimplexMinusTopVertex n ↦
        z.2.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous (fun z : unitInterval × topologicalSimplexMinusTopVertex n ↦
        (bottomFaceRetract n z.2).1 i) :=
      (continuous_apply i).comp
        (continuous_subtype_val.comp
          ((bottomFaceRetract n).continuous.comp continuous_snd))
    exact (continuous_const.sub ht).mul hq |>.add (ht.mul hp)
  map_zero_left p := by
    apply Subtype.ext
    funext i
    simp [bottomFaceInclusionToSimplexMinusTopVertex] <;> rfl
  map_one_left p := by
    apply Subtype.ext
    funext i
    simp

def boundaryMinusTopToSimplexMinusTop (n : ℕ) :
    C(topologicalSimplexBoundaryMinusTopVertex n,
      topologicalSimplexMinusTopVertex n) :=
  ContinuousMap.inclusion
    (topologicalSimplexBoundaryMinusTopVertex_subset_simplexMinusTopVertex n)

def bottomFaceToBoundaryMinusTop (n : ℕ) :
    C(topologicalSimplexBottomFace n,
      topologicalSimplexBoundaryMinusTopVertex n) :=
  ContinuousMap.inclusion (topologicalSimplexBottomFace_subset_boundaryMinusTopVertex n)

def boundaryMinusTopRetract (n : ℕ) :
    C(topologicalSimplexBoundaryMinusTopVertex n,
      topologicalSimplexBottomFace n) :=
  (bottomFaceRetract n).comp (boundaryMinusTopToSimplexMinusTop n)

def simplexBoundaryMinusTopVertexHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((bottomFaceToBoundaryMinusTop n).comp (boundaryMinusTopRetract n))
      (ContinuousMap.id (topologicalSimplexBoundaryMinusTopVertex n)) where
  toFun z := ⟨
    (simplexMinusTopVertexHomotopy n)
      (z.1, boundaryMinusTopToSimplexMinusTop n z.2) |>.1, by
    let w := (simplexMinusTopVertexHomotopy n)
      (z.1, boundaryMinusTopToSimplexMinusTop n z.2)
    have hw : w.1 ∈ topologicalSimplexMinusTopVertex n := w.property
    rcases z.2.property.1.2 with ⟨i, hi⟩
    refine ⟨⟨hw.1, ⟨i, ?_⟩⟩, hw.2⟩
    change
      (1 - (z.1 : ℝ)) *
          (bottomFaceRetract n
            (boundaryMinusTopToSimplexMinusTop n z.2)).1 i +
        (z.1 : ℝ) * z.2.1 i = 0
    have hqi :
        (bottomFaceRetract n
          (boundaryMinusTopToSimplexMinusTop n z.2)).1 i = 0 := by
      change
        (if i = 0 then 0 else z.2.1 i / (1 - z.2.1 0)) = 0
      by_cases h0 : i = 0
      · simp [h0]
      · simp [h0, hi]
    rw [hqi, hi]
    ring⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((simplexMinusTopVertexHomotopy n).continuous.comp
          (continuous_fst.prodMk
            ((boundaryMinusTopToSimplexMinusTop n).continuous.comp
              continuous_snd)))) _
  map_zero_left p := by
    apply Subtype.ext
    funext i
    simp [simplexMinusTopVertexHomotopy,
      bottomFaceToBoundaryMinusTop, boundaryMinusTopRetract]
    rfl
  map_one_left p := by
    apply Subtype.ext
    funext i
    simp [simplexMinusTopVertexHomotopy]
    rfl

/-- The canonical bottom face is homotopy equivalent to the simplex boundary with its top vertex
removed. -/
def bottomFaceHomotopyEquivBoundaryMinusTop (n : ℕ) :
    topologicalSimplexBottomFace n ≃ₕ topologicalSimplexBoundaryMinusTopVertex n where
  toFun := bottomFaceToBoundaryMinusTop n
  invFun := boundaryMinusTopRetract n
  left_inv := by
    rw [show (boundaryMinusTopRetract n).comp (bottomFaceToBoundaryMinusTop n) =
        ContinuousMap.id _ by
      ext p i
      change (if i = 0 then 0 else p.1 i / (1 - p.1 0)) = p.1 i
      by_cases hi : i = 0
      · subst i
        simpa using p.property.2.symm
      · rw [if_neg hi, p.property.2]
        simp]
  right_inv := ⟨simplexBoundaryMinusTopVertexHomotopy n⟩

def bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop (n : ℕ) :
    C(topologicalSimplexBottomFaceBoundary n,
      topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n) :=
  ContinuousMap.inclusion Set.inter_subset_left

def boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop (n : ℕ) :
    C(topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n,
      topologicalSimplexMinusTopVertex n) :=
  ContinuousMap.inclusion
    (Set.inter_subset_right.trans
      (topologicalSimplexBoundaryMinusTopVertex_subset_simplexMinusTopVertex n))

def boundaryMinusInteriorBottomFaceMinusTopRetract (n : ℕ) :
    C(topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n,
      topologicalSimplexBottomFaceBoundary n) where
  toFun p := ⟨
    (bottomFaceRetract n
      (boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n p)).1, by
    have hq := (bottomFaceRetract n
      (boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n p)).property
    have hqBoundaryMinusTop :=
      topologicalSimplexBottomFace_subset_boundaryMinusTopVertex n hq
    rcases p.property.1.2 with ⟨i, hi0, hi⟩
    refine ⟨⟨⟨hqBoundaryMinusTop.1, ⟨i, hi0, ?_⟩⟩,
      hqBoundaryMinusTop⟩, hq.2⟩
    change (if i = 0 then 0 else p.1 i / (1 - p.1 0)) = 0
    simp [hi0, hi]⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((bottomFaceRetract n).continuous.comp
          (boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n).continuous)) _

def boundaryMinusInteriorBottomFaceMinusTopHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop n).comp
        (boundaryMinusInteriorBottomFaceMinusTopRetract n))
      (ContinuousMap.id
        (topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n)) where
  toFun z := ⟨
    (simplexMinusTopVertexHomotopy n)
      (z.1, boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n z.2) |>.1, by
    let w := (simplexMinusTopVertexHomotopy n)
      (z.1, boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n z.2)
    have hw : w.1 ∈ topologicalSimplexMinusTopVertex n := w.property
    rcases z.2.property.1.2 with ⟨i, hi0, hi⟩
    have hwi : w.1 i = 0 := by
      change
        (1 - (z.1 : ℝ)) *
            (bottomFaceRetract n
              (boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n z.2)).1 i +
          (z.1 : ℝ) * z.2.1 i = 0
      have hqi :
          (bottomFaceRetract n
            (boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n z.2)).1 i = 0 := by
        change (if i = 0 then 0 else z.2.1 i / (1 - z.2.1 0)) = 0
        simp [hi0, hi]
      rw [hqi, hi]
      ring
    have hwBoundary : w.1 ∈ topologicalSimplexBoundary n :=
      ⟨hw.1, ⟨i, hwi⟩⟩
    exact ⟨⟨hwBoundary, ⟨i, hi0, hwi⟩⟩, ⟨hwBoundary, hw.2⟩⟩⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((simplexMinusTopVertexHomotopy n).continuous.comp
          (continuous_fst.prodMk
            ((boundaryMinusInteriorBottomFaceMinusTopToSimplexMinusTop n).continuous.comp
              continuous_snd)))) _
  map_zero_left p := by
    apply Subtype.ext
    funext i
    simp [simplexMinusTopVertexHomotopy,
      bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop,
      boundaryMinusInteriorBottomFaceMinusTopRetract]
    rfl
  map_one_left p := by
    apply Subtype.ext
    funext i
    simp [simplexMinusTopVertexHomotopy]
    rfl

/-- The canonical bottom-face boundary is homotopy equivalent to the boundary with the bottom-face
interior and top vertex removed. -/
def bottomFaceBoundaryHomotopyEquivBoundaryMinusInteriorBottomFaceMinusTop (n : ℕ) :
    topologicalSimplexBottomFaceBoundary n ≃ₕ
      topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex n where
  toFun := bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop n
  invFun := boundaryMinusInteriorBottomFaceMinusTopRetract n
  left_inv := by
    rw [show (boundaryMinusInteriorBottomFaceMinusTopRetract n).comp
        (bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop n) =
          ContinuousMap.id _ by
      ext p i
      change (if i = 0 then 0 else p.1 i / (1 - p.1 0)) = p.1 i
      by_cases hi : i = 0
      · subst i
        simpa using p.property.2.symm
      · rw [if_neg hi, p.property.2]
        simp]
  right_inv := ⟨boundaryMinusInteriorBottomFaceMinusTopHomotopy n⟩

/-- Embed a standard simplex as the bottom face of the next simplex boundary with the top vertex
removed. -/
def includeSimplexAsBottomFace (n : ℕ) :
    C(topologicalSimplex n, topologicalSimplexBoundaryMinusTopVertex (n + 1)) where
  toFun p := ⟨Fin.cons (0 : ℝ) (fun i : Fin (n + 1) ↦ (p : Fin (n + 1) → ℝ) i), by
    rw [topologicalSimplexBoundaryMinusTopVertex_alt_desc]
    refine ⟨⟨?_, ⟨0, by simp⟩⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i => simp
      · simp [Fin.sum_univ_succ]
    · simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
        exact (continuous_apply i).comp continuous_subtype_val

/-- Embed a simplex boundary as the boundary of the bottom face in one dimension higher. -/
def includeSimplexBoundaryAsBottomFace (n : ℕ) :
    C(topologicalSimplexBoundary n,
      topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex (n + 1)) where
  toFun p := ⟨Fin.cons (0 : ℝ) (fun i : Fin (n + 1) ↦ (p : Fin (n + 1) → ℝ) i), by
    rcases p.property with ⟨hpSimplex, ⟨i, hi⟩⟩
    have hsimplex :
        Fin.cons (0 : ℝ) (fun i : Fin (n + 1) ↦ (p : Fin (n + 1) → ℝ) i) ∈
          stdSimplex ℝ (Fin (n + 2)) := by
      refine ⟨?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simp
        | succ j => exact hpSimplex.1 j
      · rw [Fin.sum_univ_succ]
        simpa using hpSimplex.2
    have hboundary :
        Fin.cons (0 : ℝ) (fun i : Fin (n + 1) ↦ (p : Fin (n + 1) → ℝ) i) ∈
          topologicalSimplexBoundary (n + 1) :=
      ⟨hsimplex, ⟨0, by simp⟩⟩
    refine ⟨⟨hboundary, ?_⟩, ?_⟩
    · exact ⟨i.succ, Fin.succ_ne_zero i, hi⟩
    · rw [topologicalSimplexBoundaryMinusTopVertex_alt_desc]
      exact ⟨hboundary, by simp⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
        exact (continuous_apply i).comp continuous_subtype_val

/-- The inclusion of the boundary of a standard topological simplex into the simplex. -/
def topologicalSimplexBoundaryInclTopologicalSimplex (n : ℕ) :
    TopCat.of (topologicalSimplexBoundary n) ⟶ TopCat.of (topologicalSimplex n) :=
  TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left :
    topologicalSimplexBoundary n ⊆ stdSimplex ℝ (Fin (n + 1))))

lemma boundaryOfZeroSimplex_empty :
    IsEmpty (topologicalSimplexBoundary 0) := by
  refine ⟨?_⟩
  rintro ⟨p, hp⟩
  rcases hp.2 with ⟨i, hi⟩
  fin_cases i
  have hsum : p 0 = 1 := by
    simpa [Fin.sum_univ_one] using hp.1.2
  exact zero_ne_one (hi.symm.trans hsum)

def equivFinTwoOfExactlyTwoElements {α : Type*} (x0 x1 : α)
    (h01 : x0 ≠ x1) (hcover : ∀ x, x = x0 ∨ x = x1) : Fin 2 ≃ α :=
  Equiv.ofBijective (fun i : Fin 2 ↦ if i = 0 then x0 else x1) <| by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm]
    · intro x
      rcases hcover x with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [show (1 : Fin 2) ≠ 0 by decide]⟩

lemma vertex_mem_boundary (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    ((vertex n i : topologicalSimplex n) : Fin (n + 1) → ℝ) ∈
      topologicalSimplexBoundary n := by
  refine ⟨(vertex n i : topologicalSimplex n).property, ?_⟩
  let j : Fin (n + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ hn⟩ else 0
  refine ⟨j, vertex_coord_zero n i j ?_⟩
  dsimp [j]
  split_ifs with h
  · subst i
    intro h01
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  · exact h

lemma boundaryOfOneSimplex_desc (x : topologicalSimplexBoundary 1) :
    x = ⟨((vertex 1 0 : topologicalSimplex 1) : Fin 2 → ℝ),
          vertex_mem_boundary 1 zero_lt_one 0⟩ ∨
      x = ⟨((vertex 1 (1 : Fin 2) : topologicalSimplex 1) : Fin 2 → ℝ),
          vertex_mem_boundary 1 zero_lt_one (1 : Fin 2)⟩ := by
  rcases x with ⟨p, hp⟩
  rcases hp.2 with ⟨i, hi⟩
  have h0or1 : i = 0 ∨ i = 1 := by
    by_cases h0 : i = 0
    · exact Or.inl h0
    · exact Or.inr (Fin.eq_one_of_ne_zero i h0)
  have hsum : p 0 + p 1 = 1 := by
    simpa [Fin.sum_univ_two] using hp.1.2
  cases h0or1 with
  | inl hi0 =>
      right
      apply Subtype.ext
      ext j
      fin_cases j
      · simpa [hi0] using hi
      · have hp1 : p 1 = 1 := by
          rw [hi0] at hi
          linarith
        exact hp1.trans (vertex_coord_one 1 (1 : Fin 2)).symm
  | inr hi1 =>
      left
      apply Subtype.ext
      ext j
      fin_cases j
      · have hp0 : p 0 = 1 := by
          rw [hi1] at hi
          linarith
        exact hp0.trans (vertex_coord_one 1 0).symm
      · simpa [hi1] using hi

/-! ## Elementary singular-homology calculations -/

/-!
The concrete singular chain complex uses `ModuleCat.free`, so its degree-zero homology is computed
directly as the free module on simplicial connected components.
-/
namespace CompatibilitySSet

variable (X : SSet) (R : Type) [Ring R]

/-- The copy of `R` generated by a simplex in the concrete singular chain complex. -/
def freeIotaChainComplex {n : ℕ} (x : X _⦋n⦌) :
    ModuleCat.of R R ⟶ ((freeComplexOnSSet R).obj X).X n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (simplexToChain x R))

/-- The quotient map from zero-chains to the free module on connected components. -/
def freePiZeroFromChainComplexXZero :
    ((freeComplexOnSSet R).obj X).X 0 ⟶
      (ModuleCat.free R).obj (SSet.π₀ X) :=
  (ModuleCat.free R).map (↾SSet.π₀.mk)

lemma freePiZeroFromChainComplexXZero_apply (x : X _⦋0⦌) :
    freePiZeroFromChainComplexXZero X R (simplexToChain x R) =
      ModuleCat.freeMk (SSet.π₀.mk x) := by
  exact ModuleCat.free_map_apply (↾SSet.π₀.mk) x

@[reassoc]
lemma freeIotaChainComplex_comp_freePiZeroFromChainComplexXZero (x : X _⦋0⦌) :
    freeIotaChainComplex X R x ≫ freePiZeroFromChainComplexXZero X R =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _
        (ModuleCat.freeMk (SSet.π₀.mk x))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change freePiZeroFromChainComplexXZero X R (r • simplexToChain x R) =
    r • ModuleCat.freeMk (SSet.π₀.mk x)
  rw [map_smul, freePiZeroFromChainComplexXZero_apply]

set_option backward.isDefEq.respectTransparency false in
lemma freePiZero_d_comp (n : ℕ) :
    ((freeComplexOnSSet R).obj X).d n 0 ≫
      freePiZeroFromChainComplexXZero X R = 0 := by
  by_cases hn : n = 1
  · subst n
    dsimp only [freeComplexOnSSet, Functor.comp_obj]
    apply ModuleCat.free_hom_ext
    intro x
    simp only [ModuleCat.comp_apply]
    change freePiZeroFromChainComplexXZero X R
      (((freeComplexOnSSet R).obj X).d 1 0 (simplexToChain x R)) = 0
    rw [freeComplexOnSSet_differential_desc R]
    rw [Fin.sum_univ_two]
    norm_num
    change freePiZeroFromChainComplexXZero X R (simplexToChain (X.δ 0 x) R) +
      -freePiZeroFromChainComplexXZero X R (simplexToChain (X.δ 1 x) R) = 0
    rw [freePiZeroFromChainComplexXZero_apply, freePiZeroFromChainComplexXZero_apply]
    rw [SSet.π₀.sound (SSet.Edge.mk' x)]
    simp
  · rw [HomologicalComplex.shape _ _ _]
    · exact zero_comp
    · simp only [ComplexShape.down_Rel]
      omega

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map from zero-chains to the free module on `π₀` is a cokernel of `d₁`. -/
def freeIsColimitCokernelCoforkChainComplexDOneZero :
    IsColimit (CokernelCofork.ofπ _ (freePiZero_d_comp X R 1)) := by
  letI := (ModuleCat.adj R).isLeftAdjoint
  refine (IsColimit.equivOfNatIsoOfIso ?_ _ _ ?_).1
    (Preadditive.isColimitCokernelCoforkOfCofork
      ((isColimitMapCoconeCoforkEquiv _ _).1
        (isColimitOfPreserves (ModuleCat.free R) X.isColimitCoforkπ₀)))
  · refine parallelPair.ext (-Iso.refl _) (Iso.refl _) ?_ (by simp)
    simp [freeComplexOnSSet, sub_eq_neg_add]
  · refine Cofork.ext (Iso.refl _) ?_
    ext
    simp [freeComplexOnSSet, freePiZeroFromChainComplexXZero]

@[simps! left_K left_H right_Q right_H]
def freeHomologyDataZero :
    ((((freeComplexOnSSet R).obj X).sc' 1 0 0)).HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork _ (by cat_disch) _
    (freeIsColimitCokernelCoforkChainComplexDOneZero X R)

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma freeHomologyDataZero_left_π :
    dsimp% (freeHomologyDataZero X R).left.π =
      freePiZeroFromChainComplexXZero X R := rfl

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma freeHomologyDataZero_left_i :
    dsimp% (freeHomologyDataZero X R).left.i = 𝟙 _ := rfl

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma freeHomologyDataZero_left_liftK {T : ModuleCat R}
    (f : T ⟶ ((freeComplexOnSSet R).obj X).X 0) :
    dsimp% (freeHomologyDataZero X R).left.liftK f (by cat_disch) = f :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork_liftK ..

/-- Zeroth homology of the concrete singular chain complex is free on `π₀`. -/
def freeHomologyZeroIso :
    ((freeComplexOnSSet R).obj X).homology 0 ≅
      (ModuleCat.free R).obj (SSet.π₀ X) :=
  ShortComplex.homologyMapIso
      (HomologicalComplex.isoSc' _ 1 0 0 (by simp) (by simp)) ≪≫
    (freeHomologyDataZero X R).left.homologyIso

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma freeGenerator_homologyZeroIso (x : X _⦋0⦌) :
    ((freeComplexOnSSet R).obj X).liftCycles
        (freeIotaChainComplex X R x) 0 (by simp) (by simp) ≫
      ((freeComplexOnSSet R).obj X).homologyπ 0 ≫
      (freeHomologyZeroIso X R).hom =
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _
      (ModuleCat.freeMk (SSet.π₀.mk x))) := by
  simp [freeHomologyZeroIso, HomologicalComplex.homologyπ,
    HomologicalComplex.liftCycles,
    freeIotaChainComplex_comp_freePiZeroFromChainComplexXZero]

/-- The canonical map from zero-chains to zeroth homology. -/
def freeChainToHomologyZero :
    ((freeComplexOnSSet R).obj X).X 0 ⟶
      ((freeComplexOnSSet R).obj X).homology 0 :=
  ((freeComplexOnSSet R).obj X).liftCycles (𝟙 _) 0 (by simp) (by simp) ≫
    ((freeComplexOnSSet R).obj X).homologyπ 0

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma freeChainToHomologyZero_comp_iso :
    freeChainToHomologyZero X R ≫ (freeHomologyZeroIso X R).hom =
      freePiZeroFromChainComplexXZero X R := by
  dsimp only [freeComplexOnSSet, Functor.comp_obj]
  apply ModuleCat.free_hom_ext
  intro x
  simp only [ModuleCat.comp_apply]
  change (freeHomologyZeroIso X R).hom
      (freeChainToHomologyZero X R (simplexToChain x R)) =
    freePiZeroFromChainComplexXZero X R (simplexToChain x R)
  rw [freePiZeroFromChainComplexXZero_apply]
  have hcat :
      freeIotaChainComplex X R x ≫ freeChainToHomologyZero X R ≫
          (freeHomologyZeroIso X R).hom =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R _
          (ModuleCat.freeMk (SSet.π₀.mk x))) := by
    dsimp only [freeChainToHomologyZero]
    rw [Category.assoc, HomologicalComplex.comp_liftCycles_assoc]
    simpa using freeGenerator_homologyZeroIso X R x
  have h := congrArg (fun q ↦ q (1 : R)) hcat
  change (freeHomologyZeroIso X R).hom
      (freeChainToHomologyZero X R
        ((LinearMap.toSpanSingleton R _ (simplexToChain x R)) 1)) =
    (LinearMap.toSpanSingleton R _
      (ModuleCat.freeMk (SSet.π₀.mk x))) 1 at h
  simpa using h

lemma freePiZeroFromChainComplexXZero_epi :
    Epi (freePiZeroFromChainComplexXZero X R) := by
  rw [ModuleCat.epi_iff_surjective]
  exact Finsupp.mapDomain_surjective SSet.π₀.mk_surjective

lemma freeChainToHomologyZero_epi :
    Epi (freeChainToHomologyZero X R) := by
  rw [← epi_comp_iff_of_isIso (freeChainToHomologyZero X R)
    (freeHomologyZeroIso X R).hom]
  rw [freeChainToHomologyZero_comp_iso]
  exact freePiZeroFromChainComplexXZero_epi X R

lemma freeChainToHomologyZero_naturality {Y : SSet} (f : X ⟶ Y) :
    freeChainToHomologyZero X R ≫
        HomologicalComplex.homologyMap ((freeComplexOnSSet R).map f) 0 =
      ((freeComplexOnSSet R).map f).f 0 ≫
        freeChainToHomologyZero Y R := by
  dsimp only [freeChainToHomologyZero]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  rw [HomologicalComplex.comp_liftCycles_assoc]
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma freePiZeroFromChainComplexXZero_naturality {Y : SSet} (f : X ⟶ Y) :
    ((freeComplexOnSSet R).map f).f 0 ≫
        freePiZeroFromChainComplexXZero Y R =
      freePiZeroFromChainComplexXZero X R ≫
        (ModuleCat.free R).map (↾SSet.mapπ₀ f) := by
  apply ModuleCat.free_hom_ext
  intro x
  simp only [freeComplexOnSSet, freePiZeroFromChainComplexXZero,
    Functor.comp_map, alternatingFaceMapComplex_map_f,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, ModuleCat.comp_apply]
  erw [ModuleCat.free_map_apply, ModuleCat.free_map_apply,
    ModuleCat.free_map_apply, ModuleCat.free_map_apply]
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma freeHomologyZeroIso_naturality {Y : SSet} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap ((freeComplexOnSSet R).map f) 0 ≫
        (freeHomologyZeroIso Y R).hom =
      (freeHomologyZeroIso X R).hom ≫
        (ModuleCat.free R).map (↾SSet.mapπ₀ f) := by
  letI := freeChainToHomologyZero_epi X R
  apply (cancel_epi (freeChainToHomologyZero X R)).1
  calc
    freeChainToHomologyZero X R ≫
          HomologicalComplex.homologyMap ((freeComplexOnSSet R).map f) 0 ≫
          (freeHomologyZeroIso Y R).hom =
        (((freeComplexOnSSet R).map f).f 0 ≫
          freeChainToHomologyZero Y R) ≫
          (freeHomologyZeroIso Y R).hom := by
            rw [← Category.assoc, freeChainToHomologyZero_naturality]
    _ = ((freeComplexOnSSet R).map f).f 0 ≫
          freePiZeroFromChainComplexXZero Y R := by
            rw [Category.assoc, freeChainToHomologyZero_comp_iso]
    _ = freePiZeroFromChainComplexXZero X R ≫
          (ModuleCat.free R).map (↾SSet.mapπ₀ f) :=
            freePiZeroFromChainComplexXZero_naturality X R f
    _ = (freeChainToHomologyZero X R ≫
          (freeHomologyZeroIso X R).hom) ≫
          (ModuleCat.free R).map (↾SSet.mapπ₀ f) := by
            rw [freeChainToHomologyZero_comp_iso]
    _ = freeChainToHomologyZero X R ≫
          (freeHomologyZeroIso X R).hom ≫
          (ModuleCat.free R).map (↾SSet.mapπ₀ f) := by
            rw [Category.assoc]

end CompatibilitySSet

/-- The two vertices enumerate the boundary of the one-simplex. -/
def finTwoEquivBoundaryOfOneSimplex :
    Fin 2 ≃ topologicalSimplexBoundary 1 := by
  let x0 : topologicalSimplexBoundary 1 :=
    ⟨((vertex 1 0 : topologicalSimplex 1) : Fin 2 → ℝ),
      vertex_mem_boundary 1 zero_lt_one 0⟩
  let x1 : topologicalSimplexBoundary 1 :=
    ⟨((vertex 1 (1 : Fin 2) : topologicalSimplex 1) : Fin 2 → ℝ),
      vertex_mem_boundary 1 zero_lt_one (1 : Fin 2)⟩
  exact equivFinTwoOfExactlyTwoElements x0 x1 (by
    intro h
    have h' := congrArg (fun x : topologicalSimplexBoundary 1 ↦ x.1 0) h
    simp [x0, x1, vertex_coord_one, vertex_coord_zero] at h')
    boundaryOfOneSimplex_desc

/-- The two vertices are also the two simplicial connected components of the
boundary of the one-simplex. -/
def finTwoEquivPiZeroBoundaryOfOneSimplex :
    Fin 2 ≃ (TopCat.toSSet.obj
      (TopCat.of (topologicalSimplexBoundary 1))).π₀ := by
  let e := finTwoEquivBoundaryOfOneSimplex
  letI : Fintype (topologicalSimplexBoundary 1) :=
    Fintype.ofEquiv (Fin 2) e
  let X := TopCat.of (topologicalSimplexBoundary 1)
  let toFun : Fin 2 → (TopCat.toSSet.obj X).π₀ :=
    fun i ↦ SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (e i))
  let invFun : (TopCat.toSSet.obj X).π₀ → Fin 2 :=
    SSet.π₀.lift
      (fun x ↦ e.symm (TopCat.toSSetObj₀Equiv x))
      (fun x y hxy ↦ by
        let p' : X.Path (TopCat.toSSetObj₀Equiv x)
            (TopCat.toSSetObj₀Equiv y) := {
          hom := X.toSSetObj₁Equiv hxy.edge
          hom₀ := by
            simp
          hom₁ := by
            simp }
        let p := TopCat.pathEquiv p'
        have hp : p 0 = p 1 :=
          TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
        exact congrArg e.symm (by simpa [p] using hp))
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro i
        simp [toFun, invFun]
      right_inv := by
        intro x
        induction x
        simp [toFun, invFun] }

lemma freeMapEquivFinTwoToSubsingleton_apply
    (R : Type) [CommRing R] {α β : Type} [Subsingleton β]
    (e : Fin 2 ≃ α) (f : α → β) (x : α →₀ R) :
    Finsupp.lmapDomain R R f x =
      Finsupp.single (f (e 0)) (x (e 0) + x (e 1)) := by
  have hx :
      x = Finsupp.single (e 0) (x (e 0)) +
        Finsupp.single (e 1) (x (e 1)) := by
    apply Finsupp.ext
    intro a
    obtain ⟨i, rfl⟩ := e.surjective a
    fin_cases i <;> simp
  rw [hx, map_add]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Subsingleton.elim (f (e 1)) (f (e 0))]
  ext b
  by_cases hb : f (e 0) = b <;> simp [hb]

/-- If a two-element basis is sent to one point, the kernel of the induced
map of free modules is free of rank one. -/
def freeMapEquivFinTwoToSubsingletonKerEquiv
    (R : Type) [CommRing R] {α β : Type} [Subsingleton β]
    (e : Fin 2 ≃ α) (f : α → β) :
    LinearMap.ker (Finsupp.lmapDomain R R f) ≃ₗ[R] R where
  toFun x := x.1 (e 0)
  invFun r := ⟨Finsupp.single (e 0) r - Finsupp.single (e 1) r, by
    rw [LinearMap.mem_ker]
    rw [freeMapEquivFinTwoToSubsingleton_apply R e f]
    simp⟩
  left_inv x := by
    have hxsum : x.1 (e 0) + x.1 (e 1) = 0 := by
      have hx : Finsupp.lmapDomain R R f x.1 = 0 :=
        (LinearMap.mem_ker).mp x.property
      rw [freeMapEquivFinTwoToSubsingleton_apply R e f] at hx
      have hx' := congrArg (fun z : β →₀ R ↦ z (f (e 0))) hx
      simpa using hx'
    have hx1 : x.1 (e 1) = -x.1 (e 0) :=
      eq_neg_of_add_eq_zero_right hxsum
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    obtain ⟨i, rfl⟩ := e.surjective a
    fin_cases i
    · simp
    · simp [hx1]
  right_inv r := by
    simp
  map_add' x y := by
    simp
  map_smul' r x := by
    simp

lemma singularHomologyConnectingHomomorphism_isIso_of_simplexBoundary
    (R : Type) [CommRing R] (n k : ℕ) (hk : k > 0) :
    IsIso (singularHomologyConnectingHomomorphism R k
      (topologicalSimplexBoundaryInclTopologicalSimplex n)
      (Set.inclusion_injective (Set.inter_subset_left :
        topologicalSimplexBoundary n ⊆ topologicalSimplex n))) := by
  apply singularHomologyConnectingHomomorphism_isIso_of_contractibleSpace R
    (TopCat.of (topologicalSimplexBoundary n))
    (TopCat.of (topologicalSimplex n))
    (topologicalSimplexBoundaryInclTopologicalSimplex n)
    (Set.inclusion_injective (Set.inter_subset_left :
      topologicalSimplexBoundary n ⊆ topologicalSimplex n))
  · exact (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨vertex n 0, (vertex n 0).property⟩
  · exact hk

/-- The kernel of the map on zeroth homology induced by
`∂Δ¹ ↪ Δ¹` is free of rank one. -/
def zerothHomologyBoundaryOneInclusionKernelIso
    (R : Type) [CommRing R] :
    kernel ((singularHomology R 0).map
      (topologicalSimplexBoundaryInclTopologicalSimplex 1)) ≅
      ModuleCat.of R R := by
  let X := TopCat.of (topologicalSimplexBoundary 1)
  let Y := TopCat.of (topologicalSimplex 1)
  let i : X ⟶ Y := topologicalSimplexBoundaryInclTopologicalSimplex 1
  let f : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Y :=
    TopCat.toSSet.map i
  let eX := CompatibilitySSet.freeHomologyZeroIso
    (TopCat.toSSet.obj X) R
  let eY := CompatibilitySSet.freeHomologyZeroIso
    (TopCat.toSSet.obj Y) R
  let m : (ModuleCat.free R).obj (TopCat.toSSet.obj X).π₀ ⟶
      (ModuleCat.free R).obj (TopCat.toSSet.obj Y).π₀ :=
    (ModuleCat.free R).map (↾SSet.mapπ₀ f)
  have hw :
      (singularHomology R 0).map i ≫ eY.hom =
        eX.hom ≫ m := by
    change
      HomologicalComplex.homologyMap
            ((freeComplexOnSSet R).map f) 0 ≫ eY.hom =
        eX.hom ≫ m
    exact CompatibilitySSet.freeHomologyZeroIso_naturality
      (TopCat.toSSet.obj X) R f
  letI : Subsingleton (TopCat.toSSet.obj Y).π₀ := inferInstance
  let e := finTwoEquivPiZeroBoundaryOfOneSimplex
  exact
    kernel.mapIso ((singularHomology R 0).map i) m eX eY hw ≪≫
      ModuleCat.kernelIsoKer m ≪≫
      (freeMapEquivFinTwoToSubsingletonKerEquiv R e (SSet.mapπ₀ f)).toModuleIso

/-- The connecting homomorphism identifies `H₁(Δ¹,∂Δ¹)` with the
kernel of `H₀(∂Δ¹) ⟶ H₀(Δ¹)`. -/
def simplexOneRelativeHomologyOneIsoKernel
    (R : Type) [CommRing R] :
    (singularHomologyOfPair R 1).obj
        (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex 1)) ≅
      kernel ((singularHomology R 0).map
        (topologicalSimplexBoundaryInclTopologicalSimplex 1)) := by
  let i := topologicalSimplexBoundaryInclTopologicalSimplex 1
  let hi : Function.Injective i :=
    Set.inclusion_injective (Set.inter_subset_left :
      topologicalSimplexBoundary 1 ⊆ topologicalSimplex 1)
  let S := singularChainComplexPairShortComplex R i
  let hS := singularChainComplexPairShortExact R i hi
  have hij : (ComplexShape.down ℕ).Rel 1 0 := by
    simp [ComplexShape.down_Rel]
  let δ := singularHomologyConnectingHomomorphism R 0 i hi
  have hX₁ : IsZero ((singularHomology R 1).obj
      (TopCat.of (topologicalSimplex 1))) :=
    isZero_singularHomology_of_contractibleSpace R
      (TopCat.of (topologicalSimplex 1))
      ((convex_stdSimplex ℝ (Fin 2)).contractibleSpace
        ⟨vertex 1 0, (vertex 1 0).property⟩)
      1 one_ne_zero
  have hmapZero : HomologicalComplex.homologyMap S.g 1 = 0 := by
    exact hX₁.eq_of_src _ _
  haveI : Mono δ := by
    exact ((hS.homology_exact₃ 1 0 hij).mono_g_iff).2 hmapZero
  let l := kernel.lift ((singularHomology R 0).map i) δ
    (hS.δ_comp 1 0 hij)
  haveI : Mono l := by
    dsimp [l]
    apply kernel.lift_mono
  haveI : Epi l := by
    dsimp [l]
    exact (hS.homology_exact₁ 1 0 hij).epi_kernelLift
  letI : IsIso l := isIso_of_mono_of_epi l
  exact asIso l

/-- Once the excision comparison is supplied, the first homology of the
two-simplex boundary is the coefficient ring. -/
def firstHomologyOfBoundaryOfTwoSimplexOfRelativeIso
    (R : Type) [CommRing R]
    (e :
      (singularHomology R 1).obj
          (TopCat.of (topologicalSimplexBoundary 2)) ≅
        (singularHomologyOfPair R 1).obj
          (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex 1))) :
    (singularHomology R 1).obj
        (TopCat.of (topologicalSimplexBoundary 2)) ≅
      ModuleCat.of R R :=
  e ≪≫ simplexOneRelativeHomologyOneIsoKernel R ≪≫
    zerothHomologyBoundaryOneInclusionKernelIso R

/-! ## Finite affine combinations and convex hulls -/

lemma takeLinearCombination_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) : Continuous (Fintype.linearCombination ℝ v) := by
  exact continuous_finsetSum Finset.univ
    (fun i _ ↦ (continuous_apply i).smul continuous_const)

lemma affineCombination_univ_eq_takeLinearCombination (R : Type*) {E : Type*}
    [Field R] [AddCommGroup E] [Module R E] {ι : Type*} [Fintype ι]
    (v : ι → E) {c : ι → R} (hc : ∑ i, c i = 1) :
    (Finset.affineCombination R Finset.univ v) c = Fintype.linearCombination R v c := by
  rw [affineCombination_eq_centerMass]
  · rw [Finset.centerMass_eq_of_sum_1]
    · rfl
    · simpa using hc
  · simpa using hc

lemma takeLinearCombination_image_stdSimplex_eq_convexHull_range (R : Type*) {E : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup E] [Module R E] {ι : Type*} [Fintype ι] (v : ι → E) :
    Fintype.linearCombination R v '' stdSimplex R ι = convexHull R (Set.range v) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Finset.univ, c, ?_, ?_, ?_⟩
    · intro i _hi
      exact hc.1 i
    · simpa using hc.2
    · exact affineCombination_univ_eq_takeLinearCombination R v hc.2
  · rintro ⟨s, w, hw_nonneg, hw_sum, hw_aff⟩
    let c : ι → R := fun i ↦ if i ∈ s then w i else 0
    refine ⟨c, ?_, ?_⟩
    · constructor
      · intro i
        by_cases hi : i ∈ s
        · simp [c, hi, hw_nonneg i hi]
        · simp [c, hi]
      · calc
          ∑ i, c i = ∑ i, (if i ∈ s then w i else 0) := rfl
          _ = ∑ i ∈ s, (if i ∈ s then w i else 0) := by
            exact (Finset.sum_subset
              (by intro i hi; simp)
              (by intro i _hi his; simp [his])).symm
          _ = ∑ i ∈ s, w i := by
            exact Finset.sum_congr rfl (by intro i hi; simp [hi])
          _ = 1 := hw_sum
    · calc
        Fintype.linearCombination R v c = ∑ i, (if i ∈ s then w i else 0) • v i := rfl
        _ = ∑ i ∈ s, (if i ∈ s then w i else 0) • v i := by
          exact (Finset.sum_subset
            (by intro i hi; simp)
            (by intro i _hi his; simp [his])).symm
        _ = ∑ i ∈ s, w i • v i := by
          exact Finset.sum_congr rfl (by intro i hi; simp [hi])
        _ = s.centerMass w v := (Finset.centerMass_eq_of_sum_1 s v hw_sum).symm
        _ = (Finset.affineCombination R s v) w := (affineCombination_eq_centerMass hw_sum).symm
        _ = x := hw_aff

/-- The map from a standard simplex to the convex hull obtained by taking the corresponding
linear combination of vertices. -/
def stdSimplexToConvexHull (R : Type*) {E : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup E] [Module R E] {ι : Type*} [Fintype ι] (v : ι → E) :
    stdSimplex R ι → convexHull R (Set.range v) :=
  fun x ↦ ⟨Fintype.linearCombination R v x, by
    rw [← takeLinearCombination_image_stdSimplex_eq_convexHull_range R v]
    exact Set.mem_image_of_mem _ x.property⟩

lemma stdSimplexToConvexHull_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) : Continuous (stdSimplexToConvexHull ℝ v) := by
  refine Continuous.subtype_mk ?_ _
  exact (takeLinearCombination_continuous v).comp continuous_subtype_val

lemma stdSimplexToConvexHull_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) :
    Function.Surjective (stdSimplexToConvexHull ℝ v) := by
  intro y
  rcases y with ⟨y, hy⟩
  rw [← takeLinearCombination_image_stdSimplex_eq_convexHull_range ℝ v] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

lemma takeLinearCombination_bijOn_stdSimplex_of_affineIndependent {E : Type*}
    [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : AffineIndependent ℝ v) :
    Set.BijOn (Fintype.linearCombination ℝ v) (stdSimplex ℝ ι)
      (convexHull ℝ (Set.range v)) := by
  refine Set.BijOn.mk ?_ ?_ ?_
  · intro x hx
    rw [← takeLinearCombination_image_stdSimplex_eq_convexHull_range ℝ v]
    exact Set.mem_image_of_mem _ hx
  · intro x hx y hy hxy
    have hAffEq :
        (Finset.affineCombination ℝ Finset.univ v) x =
          (Finset.affineCombination ℝ Finset.univ v) y := by
      rw [affineCombination_univ_eq_takeLinearCombination ℝ v hx.2,
        affineCombination_univ_eq_takeLinearCombination ℝ v hy.2]
      exact hxy
    exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv x y hx.2 hy.2
      hAffEq
  · intro z hz
    rw [← takeLinearCombination_image_stdSimplex_eq_convexHull_range ℝ v] at hz
    exact hz

lemma stdSimplexToConvexHull_bijective_of_affineIndependent {E : Type*}
    [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : AffineIndependent ℝ v) :
    Function.Bijective (stdSimplexToConvexHull ℝ v) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact (takeLinearCombination_bijOn_stdSimplex_of_affineIndependent v hv).injOn x.property
      y.property (Subtype.ext_iff.mp hxy)
  · exact stdSimplexToConvexHull_surjective v

lemma stdSimplexToConvexHull_eq_affineCombination (R : Type*) {E : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup E] [Module R E] {ι : Type*} [Fintype ι] (v : ι → E)
    (x : stdSimplex R ι) :
    (stdSimplexToConvexHull R v x : E) =
      (Finset.affineCombination R Finset.univ v) (x : ι → R) :=
  (affineCombination_univ_eq_takeLinearCombination R v x.property.2).symm

/-- The forward homeomorphism induced by affine-independent vertices. -/
def stdSimplexHomeomorphConvexHullOfAffineIndependent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : AffineIndependent ℝ v) :
    stdSimplex ℝ ι ≃ₜ convexHull ℝ (Set.range v) :=
  Equiv.ofBijective (stdSimplexToConvexHull ℝ v)
    (stdSimplexToConvexHull_bijective_of_affineIndependent v hv)
    |>.toHomeomorphOfContinuousClosed (stdSimplexToConvexHull_continuous v)
      (stdSimplexToConvexHull_continuous v).isClosedMap

lemma stdSimplexHomeomorphConvexHullOfAffineIndependent_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : AffineIndependent ℝ v) (x : stdSimplex ℝ ι) :
    stdSimplexHomeomorphConvexHullOfAffineIndependent v hv x =
      stdSimplexToConvexHull ℝ v x :=
  rfl

lemma affineBasis_coord_stdSimplexToConvexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ E) (x : stdSimplex ℝ ι) (i : ι) :
    b.coord i (stdSimplexToConvexHull ℝ b x) = (x : ι → ℝ) i := by
  rw [stdSimplexToConvexHull_eq_affineCombination]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) x.property.2

lemma interiorOfConvexHullOfAffineBasis {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ E) :
    Fintype.linearCombination ℝ b '' (stdSimplex ℝ ι \ {p | ∃ i, p i = 0}) =
      interior (convexHull ℝ (Set.range b)) := by
  rw [b.interior_convexHull]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    intro i
    have hcoord := affineBasis_coord_stdSimplexToConvexHull b ⟨x, hx⟩ i
    change 0 < b.coord i (stdSimplexToConvexHull ℝ b ⟨x, hx⟩)
    rw [hcoord]
    exact lt_of_le_of_ne (hx.1 i) (by
      intro h
      exact hx0 ⟨i, h.symm⟩)
  · intro hy
    let x : ι → ℝ := fun i ↦ b.coord i y
    have hx : x ∈ stdSimplex ℝ ι := by
      refine ⟨?_, ?_⟩
      · intro i
        exact le_of_lt (hy i)
      · exact b.sum_coord_apply_eq_one y
    have hx0 : x ∉ {p | ∃ i, p i = 0} := by
      rintro ⟨i, hi⟩
      exact (ne_of_gt (hy i)) hi
    refine ⟨x, ⟨hx, hx0⟩, ?_⟩
    exact (affineCombination_univ_eq_takeLinearCombination ℝ b hx.2).symm.trans
      (b.affineCombination_coord_eq_self y)

lemma frontierOfConvexHullOfAffineBasis {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ E) :
    Fintype.linearCombination ℝ b '' (stdSimplex ℝ ι ∩ {p | ∃ i, p i = 0}) =
      frontier (convexHull ℝ (Set.range b)) := by
  let s : Set (ι → ℝ) := stdSimplex ℝ ι
  let t : Set (ι → ℝ) := {p | ∃ i, p i = 0}
  let f : (ι → ℝ) → E := Fintype.linearCombination ℝ b
  have hst : s ∩ t = s \ (s \ t) := by
    ext x
    simp [s, t]
  have hbij : Set.BijOn f s (convexHull ℝ (Set.range b)) :=
    takeLinearCombination_bijOn_stdSimplex_of_affineIndependent b b.ind'
  have hclosed : IsClosed (convexHull ℝ (Set.range b)) :=
    Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
  calc
    f '' (s ∩ t) = f '' (s \ (s \ t)) := by rw [hst]
    _ = f '' s \ f '' (s \ t) := by
      exact hbij.injOn.image_sdiff_subset Set.sdiff_subset
    _ = convexHull ℝ (Set.range b) \ interior (convexHull ℝ (Set.range b)) := by
      rw [hbij.surjOn.image_eq_of_mapsTo hbij.mapsTo, interiorOfConvexHullOfAffineBasis b]
    _ = frontier (convexHull ℝ (Set.range b)) := by
      rw [hclosed.frontier_eq]

lemma stdSimplexToConvexHull_mem_frontier_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (b : AffineBasis (Fin (n + 1)) ℝ E) (x : stdSimplex ℝ (Fin (n + 1))) :
    (stdSimplexToConvexHull ℝ b x : E) ∈ frontier (convexHull ℝ (Set.range b)) ↔
      (x : Fin (n + 1) → ℝ) ∈ topologicalSimplexBoundary n := by
  rw [← frontierOfConvexHullOfAffineBasis b]
  change Fintype.linearCombination ℝ b x ∈
      Fintype.linearCombination ℝ b ''
        (stdSimplex ℝ (Fin (n + 1)) ∩ {p | ∃ i, p i = 0}) ↔
    (x : Fin (n + 1) → ℝ) ∈ topologicalSimplexBoundary n
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hbij : Set.BijOn (Fintype.linearCombination ℝ b) (stdSimplex ℝ (Fin (n + 1)))
        (convexHull ℝ (Set.range b)) :=
      takeLinearCombination_bijOn_stdSimplex_of_affineIndependent b b.ind'
    have hyx : y = (x : Fin (n + 1) → ℝ) :=
      hbij.injOn hy.1 x.property hxy
    rw [← hyx]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

def frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (b : AffineBasis (Fin (n + 1)) ℝ E) :
    frontier (convexHull ℝ (Set.range b)) ≃ₜ topologicalSimplexBoundary n := by
  let G := (stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').symm
  have hclosed : IsClosed (convexHull ℝ (Set.range b)) :=
    Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
  have hfrontier : frontier (convexHull ℝ (Set.range b)) ⊆
      convexHull ℝ (Set.range b) := by
    simpa only [hclosed.closure_eq] using
      (frontier_subset_closure : frontier (convexHull ℝ (Set.range b)) ⊆
        closure (convexHull ℝ (Set.range b)))
  let H :
      {y : convexHull ℝ (Set.range b) //
        (y : E) ∈ frontier (convexHull ℝ (Set.range b))} ≃ₜ
        {x : stdSimplex ℝ (Fin (n + 1)) //
          (x : Fin (n + 1) → ℝ) ∈ topologicalSimplexBoundary n} := G.subtype
    (by
      intro y
      rw [← stdSimplexToConvexHull_mem_frontier_iff n b (G y)]
      have hGy : stdSimplexToConvexHull ℝ b (G y) = y := by
        rw [← stdSimplexHomeomorphConvexHullOfAffineIndependent_apply b b.ind']
        exact (stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').apply_symm_apply y
      rw [hGy])
  exact ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      ((↑) : convexHull ℝ (Set.range b) → E)).homeomorphOfSubsetRange
      (s := frontier (convexHull ℝ (Set.range b)))
      (by rwa [Subtype.range_val])).symm |>.trans H |>.trans
    ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      ((↑) : stdSimplex ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)).homeomorphOfSubsetRange
      (s := topologicalSimplexBoundary n)
      (by rw [Subtype.range_val]; exact Set.inter_subset_left))

lemma sphereHomeomorphTopologicalSimplexBoundary (n : ℕ) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      topologicalSimplexBoundary n) := by
  by_cases hn : n = 0
  · subst n
    have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ :=
      Metric.sphere_eq_empty_of_subsingleton one_ne_zero
    letI : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun x ↦ by rw [hsphere] at x; exact x.property⟩
    letI : IsEmpty (topologicalSimplexBoundary 0) := boundaryOfZeroSimplex_empty
    exact ⟨Homeomorph.empty⟩
  · have hcard :
        Fintype.card (Fin (n + 1)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    rcases AffineBasis.exists_affineBasis_of_finiteDimensional
        (P := EuclideanSpace ℝ (Fin n)) hcard with ⟨b⟩
    let simplex : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range b)
    have hconvex : Convex ℝ simplex := convex_convexHull ℝ (Set.range b)
    have hnonempty : (interior simplex).Nonempty := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl,
        ← interiorOfConvexHullOfAffineBasis b]
      exact ⟨Fintype.linearCombination ℝ b
          ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) :
            Fin (n + 1) → ℝ), by
        refine ⟨(stdSimplex.barycenter : Fin (n + 1) → ℝ), ?_, rfl⟩
        constructor
        · exact (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).property
        · rintro ⟨i, hi⟩
          have hpos : 0 <
              ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) :
                Fin (n + 1) → ℝ) i := by
            change 0 < (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
            exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩))
          exact (ne_of_gt hpos) hi⟩
    have hbounded : Bornology.IsBounded simplex := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl, isBounded_convexHull]
      exact (Set.finite_range b).isBounded
    rcases exists_homeomorph_image_interior_closure_frontier_eq_unitBall
        hconvex hnonempty hbounded with ⟨F, _hFint, hFcl, hFfrontier⟩
    have hclosed : IsClosed simplex := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl]
      exact Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
    have hsphereFrontier :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ frontier simplex := by
      refine (F.symm.subtype ?_)
      intro x
      constructor
      · intro hx
        have hx' : x ∈ F '' frontier simplex := by
          rw [hFfrontier]
          exact hx
        rcases hx' with ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        have : F (F.symm x) ∈ F '' frontier simplex :=
          ⟨F.symm x, hx, rfl⟩
        rw [hFfrontier] at this
        simpa using this
    exact ⟨hsphereFrontier.trans
      (frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary n b)⟩

/-- The excision comparison needed to compute all simplex-boundary homology
groups.  It is separated out so that the consequences can be checked
independently of the geometric excision construction. -/
abbrev RelativeBoundaryIsoData (R : Type) [CommRing R] :=
  ∀ (n k : ℕ), k > 0 →
    ((singularHomology R k).obj
        (TopCat.of (topologicalSimplexBoundary (n + 1))) ≅
      (singularHomologyOfPair R k).obj
        (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n)))

/-- The relative-boundary comparison followed by the connecting map lowers
both simplex dimension and homological degree by one. -/
lemma homologyOfBoundary_dropDegree_isIso_of_relativeIso
    (R : Type) [CommRing R] (hrel : RelativeBoundaryIsoData R)
    (n k : ℕ) (hk : k > 0) :
    IsIso ((hrel n (k + 1) (by omega)).hom ≫
      singularHomologyConnectingHomomorphism R k
        (topologicalSimplexBoundaryInclTopologicalSimplex n)
        (Set.inclusion_injective (Set.inter_subset_left :
          topologicalSimplexBoundary n ⊆ topologicalSimplex n))) := by
  let e := hrel n (k + 1) (by omega)
  let δ := singularHomologyConnectingHomomorphism R k
    (topologicalSimplexBoundaryInclTopologicalSimplex n)
    (Set.inclusion_injective (Set.inter_subset_left :
      topologicalSimplexBoundary n ⊆ topologicalSimplex n))
  haveI : IsIso e.hom := e.isIso_hom
  haveI : IsIso δ :=
    singularHomologyConnectingHomomorphism_isIso_of_simplexBoundary R n k hk
  change IsIso (e.hom ≫ δ)
  infer_instance

/-- The top nonzero homology group of a simplex boundary, assuming the
relative-boundary comparison. -/
def nthHomologyOfBoundaryOfNPlusOneSimplexOfRelativeIso
    {R : Type} [CommRing R] (hrel : RelativeBoundaryIsoData R)
    (n : ℕ) (hn : n > 0) :
    (singularHomology R n).obj
        (TopCat.of (topologicalSimplexBoundary (n + 1))) ≅
      ModuleCat.of R R := by
  cases n with
  | zero => omega
  | succ m =>
      induction m with
      | zero =>
          exact firstHomologyOfBoundaryOfTwoSimplexOfRelativeIso R
            (hrel 1 1 zero_lt_one)
      | succ m ih =>
          let e := hrel (m + 2) (m + 2) (by omega)
          let δ := singularHomologyConnectingHomomorphism R (m + 1)
            (topologicalSimplexBoundaryInclTopologicalSimplex (m + 2))
            (Set.inclusion_injective (Set.inter_subset_left :
              topologicalSimplexBoundary (m + 2) ⊆
                topologicalSimplex (m + 2)))
          haveI : IsIso (e.hom ≫ δ) :=
            homologyOfBoundary_dropDegree_isIso_of_relativeIso
              R hrel (m + 2) (m + 1) (by omega)
          exact asIso (e.hom ≫ δ) ≪≫ ih (by omega)

/-- Transport the preceding calculation across the sphere-simplex-boundary
homeomorphism. -/
lemma nthHomologyOfNSphere_of_relativeIso
    {R : Type} [CommRing R] (hrel : RelativeBoundaryIsoData R)
    (n : ℕ) (hn : n > 0) :
    IsIsomorphic
      ((singularHomology R n).obj
        (TopCat.of (Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
      (ModuleCat.of R R) := by
  obtain ⟨G⟩ := sphereHomeomorphTopologicalSimplexBoundary (n + 1)
  let e : TopCat.of (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≅
      TopCat.of (topologicalSimplexBoundary (n + 1)) :=
    TopCat.isoOfHomeo G
  exact ⟨(singularHomology R n).mapIso e ≪≫
    nthHomologyOfBoundaryOfNPlusOneSimplexOfRelativeIso hrel n hn⟩

/-!
## Specialized excision interface

The core simplex geometry, three main deformation retractions, low-degree homology calculations,
and sphere homeomorphism are implemented above. `RelativeBoundaryIsoData R` isolates the one
positive-degree comparison needed by the calculation:

`Hₖ(∂Δⁿ⁺¹; R) ≅ Hₖ(Δⁿ, ∂Δⁿ; R)`.

This file deliberately leaves that comparison as an input. The downstream cell-homology modules
construct it from subdivision, excision, and pair equivalences, then use
`nthHomologyOfNSphere_of_relativeIso` to package the resulting sphere-homology calculation.
-/

end CellHomology
end Submission.SingularExcision
