import Submission.CoxeterRelations

namespace Submission.PanelNormals

open LeanEval.Geometry.PlatonicClassification
open Module
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.CoxeterRelations
open Submission.SymmetryInvariants

/-- A panel transport fixes the centroid at every unchanged rank. -/
theorem adjacentTransport_flagCentroid_fixed {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i k : Fin d) (hki : k ≠ i) :
    adjacentTransport P hP hdiamond F i
        (flagCentroid P F k) =
      flagCentroid P F k := by
  exact
    symmetry_faceCentroid P
      (adjacentTransport P hP hdiamond F i)
      (adjacentTransport_isSymmetry
        P hP hdiamond F i)
      (F.isFace k)
      (adjacentTransport_fixed_face
        P hP hdiamond F i k hki)

/-- A panel transport fixes every point of the extended centroid
affine basis except the point at its own rank. -/
theorem adjacentTransport_extendedFlagCentroid_fixed {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) (k : Fin (d + 1))
    (hki : k ≠ i.castSucc) :
    adjacentTransport P hP hdiamond F i
        (extendedFlagCentroid P F k) =
      extendedFlagCentroid P F k := by
  cases k using Fin.lastCases with
  | last =>
      simpa only [extendedFlagCentroid_last] using
        symmetry_vertexCentroid P
          (adjacentTransport P hP hdiamond F i)
          (adjacentTransport_isSymmetry
            P hP hdiamond F i)
  | cast k =>
      have hki' : k ≠ i := by
        intro h
        subst k
        exact hki rfl
      simpa only [extendedFlagCentroid_castSucc] using
        adjacentTransport_flagCentroid_fixed
          P hP hdiamond F i k hki'

/-- The normal displacement associated to crossing a flag panel. -/
noncomputable def panelNormal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) : E d :=
  adjacentTransport P hP hdiamond F i
      (flagCentroid P F i) -
    flagCentroid P F i

/-- A panel normal is nonzero: otherwise the panel transport would fix
the complete centroid affine basis and hence be the identity. -/
theorem panelNormal_ne_zero {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelNormal P hP hdiamond F i ≠ 0 := by
  intro hzero
  have hmove :
      adjacentTransport P hP hdiamond F i
          (flagCentroid P F i) =
        flagCentroid P F i := by
    exact sub_eq_zero.mp (by
      simpa only [panelNormal] using hzero)
  have hidentity :
      adjacentTransport P hP hdiamond F i =
        AffineIsometryEquiv.refl ℝ (E d) := by
    apply AffineIsometryEquiv.toAffineEquiv_injective
    apply AffineEquiv.ext_on
      (flagAffineBasis P hP.1 F).tot
    rintro _ ⟨k, rfl⟩
    rw [flagAffineBasis_apply]
    by_cases hki : k = i.castSucc
    · subst k
      rw [extendedFlagCentroid_castSucc]
      change
        adjacentTransport P hP hdiamond F i
            (flagCentroid P F i) =
          flagCentroid P F i
      exact hmove
    · change
        adjacentTransport P hP hdiamond F i
            (extendedFlagCentroid P F k) =
          extendedFlagCentroid P F k
      exact adjacentTransport_extendedFlagCentroid_fixed
        P hP hdiamond F i k hki
  have hface :=
    adjacentTransport_faces P hP hdiamond F i i
  rw [hidentity] at hface
  simp only [AffineIsometryEquiv.coe_refl,
    Set.image_id] at hface
  exact
    (adjacentFlag_face_ne P hdiamond F i)
      hface.symm

/-- A panel normal is orthogonal to every radial centroid direction
at a different rank. -/
theorem inner_radial_panelNormal_eq_zero {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i k : Fin d} (hki : k ≠ i) :
    inner ℝ
        (flagCentroid P F k - vertexCentroid P)
        (panelNormal P hP hdiamond F i) =
      0 := by
  let φ :=
    adjacentTransport P hP hdiamond F i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry
      P hP hdiamond F i
  have hcenter :
      φ (vertexCentroid P) =
        vertexCentroid P :=
    symmetry_vertexCentroid P φ hφ
  have hkfixed :
      φ (flagCentroid P F k) =
        flagCentroid P F k :=
    adjacentTransport_flagCentroid_fixed
      P hP hdiamond F i k hki
  have hdistCenter :
      dist (flagCentroid P F i) (vertexCentroid P) =
        dist (φ (flagCentroid P F i))
          (vertexCentroid P) := by
    calc
      dist (flagCentroid P F i) (vertexCentroid P) =
          dist (φ (flagCentroid P F i))
            (φ (vertexCentroid P)) :=
        (φ.isometry.dist_eq _ _).symm
      _ = dist (φ (flagCentroid P F i))
            (vertexCentroid P) := by
        rw [hcenter]
  have hdistRank :
      dist (flagCentroid P F i) (flagCentroid P F k) =
        dist (φ (flagCentroid P F i))
          (flagCentroid P F k) := by
    calc
      dist (flagCentroid P F i) (flagCentroid P F k) =
          dist (φ (flagCentroid P F i))
            (φ (flagCentroid P F k)) :=
        (φ.isometry.dist_eq _ _).symm
      _ = dist (φ (flagCentroid P F i))
            (flagCentroid P F k) := by
        rw [hkfixed]
  have hinner :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      hdistCenter hdistRank
  simpa only [panelNormal, φ, vsub_eq_sub] using hinner

/-- The same orthogonality with the panel normal in the first slot. -/
theorem inner_panelNormal_radial_eq_zero {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i k : Fin d} (hki : k ≠ i) :
    inner ℝ
        (panelNormal P hP hdiamond F i)
        (flagCentroid P F k - vertexCentroid P) =
      0 := by
  rw [real_inner_comm]
  exact inner_radial_panelNormal_eq_zero
    P hP hdiamond F hki

/-- Identify the rank indices with all indices of an extended flag
except its final (whole-polytope) centroid. -/
def radialIndexEquiv (d : ℕ) :
    Fin d ≃
      {k : Fin (d + 1) // k ≠ Fin.last d} where
  toFun k := ⟨k.castSucc, by simp⟩
  invFun k := k.1.castPred k.2
  left_inv k := by
    simp
  right_inv k := by
    apply Subtype.ext
    exact Fin.castSucc_castPred k.1 k.2

@[simp]
theorem radialIndexEquiv_apply_coe (d : ℕ) (k : Fin d) :
    ((radialIndexEquiv d k : {k : Fin (d + 1) // k ≠ Fin.last d}) : Fin (d + 1)) =
      k.castSucc := rfl

/-- The radial vectors from the whole-polytope centroid to the flag
face centroids form a basis. -/
noncomputable def radialCentroidBasis {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) :
    Basis (Fin d) ℝ (E d) :=
  ((flagAffineBasis P hP.1 F).basisOf (Fin.last d)).reindex
    (radialIndexEquiv d).symm

@[simp]
theorem radialCentroidBasis_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F : P.Flag) (k : Fin d) :
    radialCentroidBasis P hP F k =
      flagCentroid P F k - vertexCentroid P := by
  simp [radialCentroidBasis, radialIndexEquiv_apply_coe,
    flagAffineBasis_apply, vsub_eq_sub, extendedFlagCentroid_castSucc]

/-- The diagonal pairing between a radial centroid vector and its
corresponding panel normal is nonzero. -/
theorem inner_radial_panelNormal_ne_zero {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    inner ℝ
        (flagCentroid P F i - vertexCentroid P)
        (panelNormal P hP hdiamond F i) ≠
      0 := by
  intro hdiagonal
  let b := radialCentroidBasis P hP F
  let n := panelNormal P hP hdiamond F i
  have hpairing (k : Fin d) :
      inner ℝ (b k) n = 0 := by
    by_cases hki : k = i
    · subst k
      simpa [b, n] using hdiagonal
    · simpa [b, n] using
        inner_radial_panelNormal_eq_zero
          P hP hdiamond F hki
  have hself : inner ℝ n n = 0 := by
    calc
      inner ℝ n n =
          inner ℝ
            (∑ k, (b.repr n k) • b k) n := by
        rw [b.sum_repr]
      _ = 0 := by
        simp only [sum_inner, real_inner_smul_left, hpairing,
          mul_zero, Finset.sum_const_zero]
  have hn : n = 0 :=
    inner_self_eq_zero.mp hself
  exact
    (panelNormal_ne_zero P hP hdiamond F i)
      (by simpa [n] using hn)

/-- The diagonal radial/normal pairing has the exact value forced by
reflection across the panel: the displacement is twice the normal
component, with the opposite orientation. -/
theorem two_mul_inner_radial_panelNormal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    2 *
        inner ℝ
          (flagCentroid P F i - vertexCentroid P)
          (panelNormal P hP hdiamond F i) =
      -(‖panelNormal P hP hdiamond F i‖ ^ 2) := by
  let φ :=
    adjacentTransport P hP hdiamond F i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry
      P hP hdiamond F i
  let v :=
    flagCentroid P F i - vertexCentroid P
  let n :=
    panelNormal P hP hdiamond F i
  have hmap : φ.linearIsometryEquiv v = v + n := by
    calc
      φ.linearIsometryEquiv v =
          φ (flagCentroid P F i) - vertexCentroid P := by
        exact symmetry_centered_apply P φ hφ
          (flagCentroid P F i)
      _ = v + n := by
        simp only [v, n, panelNormal, φ]
        abel
  have hnorm : ‖v + n‖ = ‖v‖ := by
    rw [← hmap, LinearIsometryEquiv.norm_map]
  have hsquare :=
    congrArg (fun x : ℝ => x ^ 2) hnorm
  rw [norm_add_sq_real] at hsquare
  simpa only [v, n] using (by linarith : 2 * inner ℝ v n = -(‖n‖ ^ 2))

/-- The panel normals form a linearly independent family. -/
theorem panelNormals_linearIndependent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) :
    LinearIndependent ℝ
      (panelNormal P hP hdiamond F) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let r :=
    flagCentroid P F i - vertexCentroid P
  have hinner :
      inner ℝ r
          (∑ j, a j •
            panelNormal P hP hdiamond F j) =
        0 := by
    rw [ha]
    simp
  have hsum :
      ∑ j, a j *
          inner ℝ r
            (panelNormal P hP hdiamond F j) =
        a i *
          inner ℝ r
            (panelNormal P hP hdiamond F i) := by
    apply Finset.sum_eq_single i
    · intro j _hj hji
      have hij : i ≠ j := Ne.symm hji
      rw [inner_radial_panelNormal_eq_zero
        P hP hdiamond F hij]
      simp
    · simp
  have hproduct :
      a i *
          inner ℝ r
            (panelNormal P hP hdiamond F i) =
        0 := by
    rw [← hsum]
    simpa only [inner_sum, real_inner_smul_right]
      using hinner
  exact
    (mul_eq_zero.mp hproduct).resolve_right
      (by
        simpa [r] using
          inner_radial_panelNormal_ne_zero
            P hP hdiamond F i)

/-- The independent panel normals are a basis of the ambient
`d`-dimensional Euclidean space. -/
noncomputable def panelNormalBasis {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) :
    Basis (Fin d) ℝ (E d) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (panelNormal P hP hdiamond F)
    (panelNormals_linearIndependent P hP hdiamond F)
    (by simp)

@[simp]
theorem panelNormalBasis_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelNormalBasis P hP hdiamond F i =
      panelNormal P hP hdiamond F i := by
  simp [panelNormalBasis]

/-- The linear hyperplane fixed by a panel reflection. -/
noncomputable def panelHyperplane {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    Submodule ℝ (E d) :=
  (ℝ ∙ panelNormal P hP hdiamond F i)ᗮ

theorem radialCentroid_mem_panelHyperplane {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i k : Fin d} (hki : k ≠ i) :
    flagCentroid P F k - vertexCentroid P ∈
      panelHyperplane P hP hdiamond F i := by
  rw [panelHyperplane,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact inner_panelNormal_radial_eq_zero
    P hP hdiamond F hki

/-- The centered linear part of a panel transport is reflection in the
hyperplane orthogonal to its panel normal. -/
theorem adjacentTransport_linear_eq_reflection {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (adjacentTransport P hP hdiamond F i).linearIsometryEquiv =
      (panelHyperplane P hP hdiamond F i).reflection := by
  let φ :=
    adjacentTransport P hP hdiamond F i
  let c := vertexCentroid P
  let v := flagCentroid P F i - c
  let w := φ (flagCentroid P F i) - c
  let n := panelNormal P hP hdiamond F i
  have hφ :
      P.isSymmetry φ :=
    adjacentTransport_isSymmetry
      P hP hdiamond F i
  have hc : φ c = c :=
    symmetry_vertexCentroid P φ hφ
  have hnorm : ‖v‖ = ‖w‖ := by
    have hdist :=
      φ.isometry.dist_eq
        (flagCentroid P F i) c
    simpa only [v, w, dist_eq_norm, hc] using
      hdist.symm
  have hvn : v - w = -n := by
    simp only [v, w, n, c, panelNormal, φ]
    abel
  have hnegspan :
      ℝ ∙ (-n) = ℝ ∙ n := by
    simpa using
      (Submodule.span_singleton_group_smul_eq
        ℝ (-1 : ℝˣ) n)
  have hhyperplane :
      (ℝ ∙ (v - w))ᗮ =
        panelHyperplane P hP hdiamond F i := by
    rw [hvn, hnegspan]
    rfl
  have hreflect :
      (panelHyperplane P hP hdiamond F i).reflection v =
        w := by
    rw [← hhyperplane]
    exact Submodule.reflection_sub hnorm
  apply
    (radialCentroidBasis P hP F).ext_linearIsometryEquiv
  intro k
  rw [radialCentroidBasis_apply]
  by_cases hki : k = i
  · subst k
    calc
      φ.linearIsometryEquiv
          (flagCentroid P F i - vertexCentroid P) =
          φ (flagCentroid P F i) - vertexCentroid P :=
        symmetry_centered_apply P φ hφ
          (flagCentroid P F i)
      _ = (panelHyperplane P hP hdiamond F i).reflection
          (flagCentroid P F i - vertexCentroid P) := by
        exact hreflect.symm
  · calc
      φ.linearIsometryEquiv
          (flagCentroid P F k - vertexCentroid P) =
          φ (flagCentroid P F k) - vertexCentroid P :=
        symmetry_centered_apply P φ hφ
          (flagCentroid P F k)
      _ = flagCentroid P F k - vertexCentroid P := by
        rw [adjacentTransport_flagCentroid_fixed
          P hP hdiamond F i k hki]
      _ = (panelHyperplane P hP hdiamond F i).reflection
          (flagCentroid P F k - vertexCentroid P) := by
        symm
        apply Submodule.reflection_mem_subspace_eq_self
        exact radialCentroid_mem_panelHyperplane
          P hP hdiamond F hki

/-- The negative eigenspace of a panel reflection is the line spanned
by its panel normal. -/
theorem panelReflection_eq_neg_iff {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) (x : E d) :
    (panelHyperplane P hP hdiamond F i).reflection x = -x ↔
      x ∈ ℝ ∙ panelNormal P hP hdiamond F i := by
  rw [panelHyperplane,
    Submodule.reflection_orthogonal_apply]
  simp only [neg_inj]
  exact Submodule.reflection_eq_self_iff x

/-- Reflections at nonconsecutive panel ranks commute. -/
theorem panelReflections_comm_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d)
    (hij : i.val + 1 < j.val) :
    (panelHyperplane P hP hdiamond F i).reflection *
        (panelHyperplane P hP hdiamond F j).reflection =
      (panelHyperplane P hP hdiamond F j).reflection *
        (panelHyperplane P hP hdiamond F i).reflection := by
  have hgenerators :=
    panelGenerator_comm_of_separated
      P hP hdiamond F i j hij
  have hval :=
    congrArg Subtype.val hgenerators
  have hlinear :=
    congrArg
      (fun φ : ConvexPolytope.Isom d =>
        φ.linearIsometryEquiv)
      hval
  change
    (adjacentTransport P hP hdiamond F j).linearIsometryEquiv.trans
        (adjacentTransport P hP hdiamond F i).linearIsometryEquiv =
      (adjacentTransport P hP hdiamond F i).linearIsometryEquiv.trans
        (adjacentTransport P hP hdiamond F j).linearIsometryEquiv
      at hlinear
  rw [adjacentTransport_linear_eq_reflection
      P hP hdiamond F i,
    adjacentTransport_linear_eq_reflection
      P hP hdiamond F j] at hlinear
  change
    (panelHyperplane P hP hdiamond F j).reflection.trans
        (panelHyperplane P hP hdiamond F i).reflection =
      (panelHyperplane P hP hdiamond F i).reflection.trans
        (panelHyperplane P hP hdiamond F j).reflection
  exact hlinear

/-- Panel normals at nonconsecutive ranks are orthogonal. -/
theorem inner_panelNormals_eq_zero_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d)
    (hij : i.val + 1 < j.val) :
    inner ℝ
        (panelNormal P hP hdiamond F i)
        (panelNormal P hP hdiamond F j) =
      0 := by
  let ni := panelNormal P hP hdiamond F i
  let nj := panelNormal P hP hdiamond F j
  let Ri :=
    (panelHyperplane P hP hdiamond F i).reflection
  let Rj :=
    (panelHyperplane P hP hdiamond F j).reflection
  have hcomm : Ri * Rj = Rj * Ri :=
    panelReflections_comm_of_separated
      P hP hdiamond F i j hij
  have hjneg : Rj nj = -nj := by
    simpa [Rj, nj, panelHyperplane] using
      (Submodule.reflection_orthogonalComplement_singleton_eq_neg
        nj)
  have heigen : Rj (Ri nj) = -(Ri nj) := by
    calc
      Rj (Ri nj) = Ri (Rj nj) := by
        have happly :=
          congrArg
            (fun T : E d ≃ₗᵢ[ℝ] E d => T nj)
            hcomm
        simpa only [LinearIsometryEquiv.coe_mul,
          Function.comp_apply] using happly.symm
      _ = Ri (-nj) := by rw [hjneg]
      _ = -(Ri nj) := by simp
  have hinvariant : Ri nj ∈ ℝ ∙ nj := by
    exact
      (panelReflection_eq_neg_iff
        P hP hdiamond F j (Ri nj)).1 heigen
  rcases
      (Submodule.mem_span_singleton.mp hinvariant) with
    ⟨a, ha⟩
  have hvec : (a * a) • nj = nj := by
    calc
      (a * a) • nj = a • (a • nj) := by
        rw [smul_smul]
      _ = a • Ri nj := by rw [ha]
      _ = Ri (a • nj) := by simp
      _ = Ri (Ri nj) := by rw [ha]
      _ = nj := by
        dsimp only [Ri]
        exact Submodule.reflection_reflection
          (panelHyperplane P hP hdiamond F i) nj
  have ha2 : a * a = 1 := by
    apply
      (smul_left_injective ℝ
        (panelNormal_ne_zero P hP hdiamond F j))
    simpa [nj] using hvec
  rcases (mul_self_eq_one_iff.mp ha2) with haone | haneg
  · have hfixed : Ri nj = nj := by
      simpa [haone] using ha.symm
    have hmem :
        nj ∈ panelHyperplane P hP hdiamond F i := by
      exact
        (Submodule.reflection_eq_self_iff nj).1
          (by simpa [Ri] using hfixed)
    rw [panelHyperplane,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
      at hmem
    simpa [ni, nj] using hmem
  · have hineg : Ri nj = -nj := by
      simpa [haneg] using ha.symm
    have hspan : nj ∈ ℝ ∙ ni := by
      exact
        (panelReflection_eq_neg_iff
          P hP hdiamond F i nj).1
          (by simpa [Ri] using hineg)
    rcases (Submodule.mem_span_singleton.mp hspan) with
      ⟨b, hb⟩
    have hji : j = i :=
      (panelNormals_linearIndependent
        P hP hdiamond F).eq_of_smul_apply_eq_smul_apply
          (1 : ℝ) b j i one_ne_zero
          (by simpa [ni, nj] using hb.symm)
    subst j
    omega

end Submission.PanelNormals
