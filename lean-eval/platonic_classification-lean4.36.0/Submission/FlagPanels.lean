import Submission.FlagInvariants
import Submission.FaceSections

namespace Submission.FlagPanels

open LeanEval.Geometry.PlatonicClassification
open Submission.FlagInvariants
open Submission.SymmetryInvariants

/-- Two flags lie in the same rank-`i` panel when all of their faces
away from rank `i` agree. -/
def SamePanelAt {d : ℕ} {P : ConvexPolytope d}
    (F G : P.Flag) (i : Fin d) : Prop :=
  ∀ k, k ≠ i → F.face k = G.face k

theorem samePanelAt_refl {d : ℕ} {P : ConvexPolytope d}
    (F : P.Flag) (i : Fin d) :
    SamePanelAt F F i := by
  intro k _hki
  rfl

theorem SamePanelAt.symm {d : ℕ} {P : ConvexPolytope d}
    {F G : P.Flag} {i : Fin d}
    (hFG : SamePanelAt F G i) :
    SamePanelAt G F i := by
  intro k hki
  exact (hFG k hki).symm

theorem SamePanelAt.trans {d : ℕ} {P : ConvexPolytope d}
    {F G H : P.Flag} {i : Fin d}
    (hFG : SamePanelAt F G i)
    (hGH : SamePanelAt G H i) :
    SamePanelAt F H i := by
  intro k hki
  exact (hFG k hki).trans (hGH k hki)

/-- The diamond property says that every flag has a unique distinct
partner in each panel. -/
def HasDiamondPanels {d : ℕ} (P : ConvexPolytope d) : Prop :=
  ∀ (F : P.Flag) (i : Fin d),
    ∃! G : P.Flag, G ≠ F ∧ SamePanelAt F G i

/-- The unique flag across the rank-`i` panel. -/
noncomputable def adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    P.Flag :=
  Classical.choose (hdiamond F i)

theorem adjacentFlag_ne {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentFlag P hdiamond F i ≠ F :=
  (Classical.choose_spec (hdiamond F i)).1.1

theorem adjacentFlag_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    SamePanelAt F (adjacentFlag P hdiamond F i) i :=
  (Classical.choose_spec (hdiamond F i)).1.2

theorem adjacentFlag_unique {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F G : P.Flag) (i : Fin d)
    (hGF : G ≠ F) (hpanel : SamePanelAt F G i) :
    G = adjacentFlag P hdiamond F i :=
  (Classical.choose_spec (hdiamond F i)).2 G
    ⟨hGF, hpanel⟩

/-- Crossing the same abstract panel twice returns to the original
flag. -/
theorem adjacentFlag_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F i) i =
      F := by
  exact
    (adjacentFlag_unique P hdiamond
      (adjacentFlag P hdiamond F i) F i
      (adjacentFlag_ne P hdiamond F i).symm
      (adjacentFlag_samePanelAt P hdiamond F i).symm).symm

/-- Crossing a fixed rank panel is an involutive permutation of the
complete flag type. -/
noncomputable def panelEquiv {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (i : Fin d) :
    P.Flag ≃ P.Flag where
  toFun := fun F => adjacentFlag P hdiamond F i
  invFun := fun F => adjacentFlag P hdiamond F i
  left_inv := fun F => adjacentFlag_adjacentFlag P hdiamond F i
  right_inv := fun F => adjacentFlag_adjacentFlag P hdiamond F i

@[simp]
theorem panelEquiv_apply {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (i : Fin d) (F : P.Flag) :
    panelEquiv P hdiamond i F =
      adjacentFlag P hdiamond F i :=
  rfl

@[simp]
theorem panelEquiv_symm {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (i : Fin d) :
    (panelEquiv P hdiamond i).symm =
      panelEquiv P hdiamond i :=
  rfl

/-- Applying a symmetry to flags is injective. -/
theorem mapFlag_injective {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) :
    Function.Injective (mapFlag P φ hφ) := by
  intro F G hFG
  apply flag_eq_of_faces P
  intro k
  have hk := congrArg (fun H : P.Flag => H.face k) hFG
  change
    (φ : E d → E d) '' F.face k =
      (φ : E d → E d) '' G.face k at hk
  exact (Set.image_injective.mpr φ.injective) hk

/-- Applying a symmetry preserves membership in a panel. -/
theorem mapFlag_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F G : P.Flag} {i : Fin d}
    (hpanel : SamePanelAt F G i) :
    SamePanelAt (mapFlag P φ hφ F)
      (mapFlag P φ hφ G) i := by
  intro k hki
  change
    (φ : E d → E d) '' F.face k =
      (φ : E d → E d) '' G.face k
  rw [hpanel k hki]

/-- Symmetries commute with the abstract operation of crossing a
diamond panel. -/
theorem mapFlag_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (φ : ConvexPolytope.Isom d) (hφ : P.isSymmetry φ)
    (F : P.Flag) (i : Fin d) :
    mapFlag P φ hφ (adjacentFlag P hdiamond F i) =
      adjacentFlag P hdiamond (mapFlag P φ hφ F) i := by
  apply adjacentFlag_unique P hdiamond
    (mapFlag P φ hφ F)
    (mapFlag P φ hφ (adjacentFlag P hdiamond F i)) i
  · intro hEq
    exact adjacentFlag_ne P hdiamond F i
      (mapFlag_injective P φ hφ hEq)
  · exact mapFlag_samePanelAt P φ hφ
      (adjacentFlag_samePanelAt P hdiamond F i)

/-- The flag encoded by the image faces of a symmetry is the target
flag whenever those image faces agree rank by rank. -/
theorem mapFlag_eq_of_faces {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F G : P.Flag)
    (hfaces : ∀ k,
      (φ : E d → E d) '' F.face k = G.face k) :
    mapFlag P φ hφ F = G := by
  apply flag_eq_of_faces P
  exact hfaces

theorem flagTransport_mapFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    mapFlag P (flagTransport P hP F G)
        (flagTransport_isSymmetry P hP F G) F =
      G :=
  mapFlag_eq_of_faces P _ _ F G
    (flagTransport_faces P hP F G)

/-- The canonical symmetry transporting a flag across one panel. -/
noncomputable def adjacentTransport {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    ConvexPolytope.Isom d :=
  flagTransport P hP F (adjacentFlag P hdiamond F i)

theorem adjacentTransport_isSymmetry {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    P.isSymmetry (adjacentTransport P hP hdiamond F i) :=
  flagTransport_isSymmetry P hP F
    (adjacentFlag P hdiamond F i)

theorem adjacentTransport_faces {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i k : Fin d) :
    (adjacentTransport P hP hdiamond F i : E d → E d) ''
        F.face k =
      (adjacentFlag P hdiamond F i).face k :=
  flagTransport_faces P hP F
    (adjacentFlag P hdiamond F i) k

theorem adjacentTransport_mapFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    mapFlag P (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i) F =
      adjacentFlag P hdiamond F i :=
  flagTransport_mapFlag P hP F
    (adjacentFlag P hdiamond F i)

/-- Panel transport fixes every face of the base flag away from its
changed rank. -/
theorem adjacentTransport_fixed_face {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i k : Fin d) (hki : k ≠ i) :
    (adjacentTransport P hP hdiamond F i : E d → E d) ''
        F.face k =
      F.face k := by
  rw [adjacentTransport_faces P hP hdiamond F i k]
  exact (adjacentFlag_samePanelAt P hdiamond F i k hki).symm

/-- Panel transport fixes every point in the extended centroid basis
except the centroid at the crossed rank. -/
theorem adjacentTransport_fixed_extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) (k : Fin (d + 1))
    (hki : k ≠ i.castSucc) :
    adjacentTransport P hP hdiamond F i
        (extendedFlagCentroid P F k) =
      extendedFlagCentroid P F k := by
  cases k using Fin.lastCases with
  | last =>
      simp only [extendedFlagCentroid_last]
      exact symmetry_vertexCentroid P
        (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i)
  | cast k =>
      have hki' : k ≠ i := by
        intro h
        apply hki
        simpa using h
      simp only [extendedFlagCentroid_castSucc, flagCentroid]
      exact symmetry_faceCentroid P
        (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i)
        (F.isFace k)
        (adjacentTransport_fixed_face
          P hP hdiamond F i k hki')

/-- Flags in one panel have the same extended centroids away from the
panel's changed rank. -/
theorem extendedFlagCentroid_eq_of_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) {F G : P.Flag} {i : Fin d}
    (hpanel : SamePanelAt F G i) (k : Fin (d + 1))
    (hki : k ≠ i.castSucc) :
    extendedFlagCentroid P F k =
      extendedFlagCentroid P G k := by
  cases k using Fin.lastCases with
  | last =>
      simp only [extendedFlagCentroid_last]
  | cast k =>
      have hki' : k ≠ i := by
        intro h
        apply hki
        simpa using h
      simp only [extendedFlagCentroid_castSucc, flagCentroid]
      rw [hpanel k hki']

/-- A symmetry carries the full extended centroid family of a flag to
that of the image flag. -/
theorem map_extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F : P.Flag)
    (k : Fin (d + 1)) :
    φ (extendedFlagCentroid P F k) =
      extendedFlagCentroid P (mapFlag P φ hφ F) k := by
  cases k using Fin.lastCases with
  | last =>
      simp only [extendedFlagCentroid_last]
      exact symmetry_vertexCentroid P φ hφ
  | cast k =>
      simp only [extendedFlagCentroid_castSucc, flagCentroid]
      exact symmetry_faceCentroid P φ hφ
        (F.isFace k) (mapFlag_face P φ hφ F k).symm

/-- At the crossed rank, panel transport carries the old face
centroid to the new one. -/
theorem adjacentTransport_changed_extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentTransport P hP hdiamond F i
        (extendedFlagCentroid P F i.castSucc) =
      extendedFlagCentroid P
        (adjacentFlag P hdiamond F i) i.castSucc := by
  simp only [extendedFlagCentroid_castSucc, flagCentroid]
  exact symmetry_faceCentroid P
    (adjacentTransport P hP hdiamond F i)
    (adjacentTransport_isSymmetry P hP hdiamond F i)
    (F.isFace i)
    (adjacentTransport_faces P hP hdiamond F i i)

/-- The one centroid not fixed by panel transport is genuinely moved.
Otherwise the symmetry would fix the full affine basis and hence be
the identity, contradicting that it crosses to a distinct flag. -/
theorem adjacentTransport_moves_extendedFlagCentroid {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentTransport P hP hdiamond F i
        (extendedFlagCentroid P F i.castSucc) ≠
      extendedFlagCentroid P F i.castSucc := by
  intro hfixed
  have hfixBasis :
      ∀ k : Fin (d + 1),
        adjacentTransport P hP hdiamond F i
            (extendedFlagCentroid P F k) =
          extendedFlagCentroid P F k := by
    intro k
    by_cases hki : k = i.castSucc
    · subst k
      exact hfixed
    · exact adjacentTransport_fixed_extendedFlagCentroid
        P hP hdiamond F i k hki
  have hidentity :
      adjacentTransport P hP hdiamond F i =
        AffineIsometryEquiv.refl ℝ (E d) := by
    apply AffineIsometryEquiv.toAffineEquiv_injective
    apply AffineEquiv.ext_on
      (flagAffineBasis P hP.1 F).tot
    rintro _ ⟨k, rfl⟩
    exact hfixBasis k
  have hmap :
      mapFlag P (adjacentTransport P hP hdiamond F i)
          (adjacentTransport_isSymmetry P hP hdiamond F i) F =
        F := by
    apply flag_eq_of_faces P
    intro k
    change
      (adjacentTransport P hP hdiamond F i : E d → E d) ''
          F.face k =
        F.face k
    rw [hidentity]
    simp
  apply adjacentFlag_ne P hdiamond F i
  rw [← adjacentTransport_mapFlag P hP hdiamond F i]
  exact hmap

/-- The affine hyperplane spanned by all extended flag centroids other
than the centroid at rank `i`. -/
noncomputable def panelHyperplane {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d) :
    AffineSubspace ℝ (E d) :=
  affineSpan ℝ
    (Set.range fun j : Fin d =>
      extendedFlagCentroid P F (i.castSucc.succAbove j))

noncomputable instance panelHyperplaneNonempty {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d) :
    Nonempty (panelHyperplane P F i) := by
  refine
    ⟨⟨extendedFlagCentroid P F
        (i.castSucc.succAbove i), ?_⟩⟩
  apply subset_affineSpan ℝ
  exact Set.mem_range_self i

/-- The panel hyperplane depends only on the panel, not on which flag
in that panel is used to describe it. -/
theorem panelHyperplane_eq_of_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) {F G : P.Flag} {i : Fin d}
    (hpanel : SamePanelAt F G i) :
    panelHyperplane P F i = panelHyperplane P G i := by
  have hpoints :
      (fun j : Fin d =>
          extendedFlagCentroid P F
            (i.castSucc.succAbove j)) =
        (fun j : Fin d =>
          extendedFlagCentroid P G
            (i.castSucc.succAbove j)) := by
    funext j
    exact extendedFlagCentroid_eq_of_samePanelAt
      P hpanel (i.castSucc.succAbove j)
      (Fin.succAbove_ne i.castSucc j)
  unfold panelHyperplane
  rw [hpoints]

/-- Symmetries carry a flag's panel hyperplane to the corresponding
panel hyperplane of the image flag. -/
theorem map_panelHyperplane {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F : P.Flag) (i : Fin d) :
    (panelHyperplane P F i).map
        φ.toAffineIsometry.toAffineMap =
      panelHyperplane P (mapFlag P φ hφ F) i := by
  unfold panelHyperplane
  rw [AffineSubspace.map_span]
  apply congrArg (affineSpan ℝ)
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    exact (map_extendedFlagCentroid P φ hφ F
      (i.castSucc.succAbove j)).symm
  · rintro ⟨j, rfl⟩
    refine
      ⟨extendedFlagCentroid P F
        (i.castSucc.succAbove j), ⟨j, rfl⟩, ?_⟩
    exact map_extendedFlagCentroid P φ hφ F
      (i.castSucc.succAbove j)

/-- The points spanning a panel hyperplane are affinely independent. -/
theorem panelPoints_affineIndependent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    AffineIndependent ℝ
      (fun j : Fin d =>
        extendedFlagCentroid P F (i.castSucc.succAbove j)) := by
  simpa only [Function.comp_def, Fin.coe_succAboveEmb] using
    (extendedFlagCentroid_affineIndependent P hP F).comp_embedding
      (Fin.succAboveEmb i.castSucc)

/-- A panel hyperplane has the expected codimension one. -/
theorem panelHyperplane_finrank {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    Module.finrank ℝ (panelHyperplane P F i).direction =
      d - 1 := by
  rw [panelHyperplane, direction_affineSpan]
  apply (panelPoints_affineIndependent P hP F i).finrank_vectorSpan
  have hd : 1 ≤ d :=
    (Nat.succ_le_succ (Nat.zero_le i.val)).trans i.isLt
  simpa using (Nat.sub_add_cancel hd).symm

/-- Panel transport fixes its panel hyperplane pointwise. -/
theorem adjacentTransport_fixed_panelHyperplane {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) {x : E d}
    (hx : x ∈ panelHyperplane P F i) :
    adjacentTransport P hP hdiamond F i x = x := by
  have hgenerators :
      Set.EqOn
        (adjacentTransport P hP hdiamond F i).toAffineEquiv.toAffineMap
        (AffineMap.id ℝ (E d))
        (Set.range fun j : Fin d =>
          extendedFlagCentroid P F
            (i.castSucc.succAbove j)) := by
    rintro _ ⟨j, rfl⟩
    simpa using
      adjacentTransport_fixed_extendedFlagCentroid
        P hP hdiamond F i
        (i.castSucc.succAbove j)
        (Fin.succAbove_ne i.castSucc j)
  change
    x ∈ affineSpan ℝ
      (Set.range fun j : Fin d =>
        extendedFlagCentroid P F
          (i.castSucc.succAbove j)) at hx
  simpa using AffineMap.eqOn_affineSpan hgenerators hx

/-- The fixed panel hyperplane is the perpendicular bisector of the
old rank centroid and its transported image. -/
theorem panelHyperplane_eq_perpBisector {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelHyperplane P F i =
      AffineSubspace.perpBisector
        (extendedFlagCentroid P F i.castSucc)
        (adjacentTransport P hP hdiamond F i
          (extendedFlagCentroid P F i.castSucc)) := by
  let φ := adjacentTransport P hP hdiamond F i
  let p := extendedFlagCentroid P F i.castSucc
  have hφp : φ p ≠ p :=
    adjacentTransport_moves_extendedFlagCentroid
      P hP hdiamond F i
  have hle :
      panelHyperplane P F i ≤
        AffineSubspace.perpBisector p (φ p) := by
    rw [panelHyperplane]
    apply affineSpan_le.2
    rintro _ ⟨j, rfl⟩
    change
      extendedFlagCentroid P F
          (i.castSucc.succAbove j) ∈
        AffineSubspace.perpBisector p (φ p)
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    calc
      dist
          (extendedFlagCentroid P F
            (i.castSucc.succAbove j)) p =
          dist
            (φ (extendedFlagCentroid P F
              (i.castSucc.succAbove j)))
            (φ p) :=
        (φ.isometry.dist_eq _ _).symm
      _ = dist
          (extendedFlagCentroid P F
            (i.castSucc.succAbove j))
          (φ p) := by
        rw [adjacentTransport_fixed_extendedFlagCentroid
          P hP hdiamond F i
          (i.castSucc.succAbove j)
          (Fin.succAbove_ne i.castSucc j)]
  have hv : φ p -ᵥ p ≠ 0 := by
    simpa only [ne_eq, vsub_eq_zero_iff_eq] using hφp
  have hspan :
      Module.finrank ℝ (ℝ ∙ (φ p -ᵥ p)) = 1 :=
    finrank_span_singleton hv
  have hadd :=
    (ℝ ∙ (φ p -ᵥ p)).finrank_add_finrank_orthogonal
  have hambient :
      Module.finrank ℝ (E d) = d := by
    simp
  have hperpRank :
      Module.finrank ℝ
          (AffineSubspace.perpBisector p (φ p)).direction =
        d - 1 := by
    rw [AffineSubspace.direction_perpBisector]
    rw [hspan, hambient] at hadd
    omega
  have hdirection :
      (panelHyperplane P F i).direction =
        (AffineSubspace.perpBisector p (φ p)).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le hle)
    rw [panelHyperplane_finrank P hP.1 F i, hperpRank]
  have hnonempty :
      ((panelHyperplane P F i : AffineSubspace ℝ (E d)) :
          Set (E d)).Nonempty := by
    refine
      ⟨extendedFlagCentroid P F
        (i.castSucc.succAbove i), ?_⟩
    apply subset_affineSpan ℝ
    exact Set.mem_range_self i
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    hdirection hnonempty hle

noncomputable instance perpBisectorNonempty {d : ℕ}
    (p q : E d) :
    Nonempty (AffineSubspace.perpBisector p q) :=
  (AffineSubspace.perpBisector_nonempty
    (p₁ := p) (p₂ := q)).to_subtype

/-- Reflection in a perpendicular bisector exchanges the segment's
right endpoint with its left endpoint. -/
theorem reflection_perpBisector_right {d : ℕ}
    (p q : E d) :
    EuclideanGeometry.reflection
        (AffineSubspace.perpBisector p q) q =
      p := by
  rw [EuclideanGeometry.reflection_apply_of_mem
    (AffineSubspace.perpBisector p q) q
    (AffineSubspace.midpoint_mem_perpBisector p q)]
  have key : ∀ (K K' : Submodule ℝ (E d)) [K.HasOrthogonalProjection]
      [K'.HasOrthogonalProjection], K = K' → ∀ v, K.reflection v = K'.reflection v := by
    intro K K' _ _ h v
    subst h
    rfl
  rw [key _ _ (AffineSubspace.direction_perpBisector p q),
    right_vsub_midpoint, map_smul,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    neg_vsub_eq_vsub_rev, ← left_vsub_midpoint,
    vsub_vadd]

/-- Reflection in a perpendicular bisector also exchanges the left
endpoint with the right endpoint. -/
theorem reflection_perpBisector_left {d : ℕ}
    (p q : E d) :
    EuclideanGeometry.reflection
        (AffineSubspace.perpBisector p q) p =
      q := by
  calc
    EuclideanGeometry.reflection
        (AffineSubspace.perpBisector p q) p =
        EuclideanGeometry.reflection
          (AffineSubspace.perpBisector q p) p :=
      EuclideanGeometry.eq_reflection_of_eq_subspace
        (AffineSubspace.perpBisector_comm p q) p
    _ = q :=
      reflection_perpBisector_right q p

/-- The canonical symmetry crossing a panel is exactly Euclidean
reflection in the panel hyperplane. -/
theorem adjacentTransport_eq_panelReflection {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentTransport P hP hdiamond F i =
      EuclideanGeometry.reflection (panelHyperplane P F i) := by
  apply AffineIsometryEquiv.toAffineEquiv_injective
  apply AffineEquiv.ext_on
    (flagAffineBasis P hP.1 F).tot
  rintro _ ⟨k, rfl⟩
  change
    adjacentTransport P hP hdiamond F i
        (extendedFlagCentroid P F k) =
      EuclideanGeometry.reflection
        (panelHyperplane P F i)
        (extendedFlagCentroid P F k)
  by_cases hki : k = i.castSucc
  · subst k
    let p := extendedFlagCentroid P F i.castSucc
    let φ := adjacentTransport P hP hdiamond F i
    have hpanel :
        panelHyperplane P F i =
          AffineSubspace.perpBisector p (φ p) :=
      panelHyperplane_eq_perpBisector
        P hP hdiamond F i
    calc
      φ p =
          EuclideanGeometry.reflection
            (AffineSubspace.perpBisector p (φ p)) p :=
        (reflection_perpBisector_left p (φ p)).symm
      _ =
          EuclideanGeometry.reflection
            (panelHyperplane P F i) p :=
        (EuclideanGeometry.eq_reflection_of_eq_subspace
          hpanel p).symm
  · rw [adjacentTransport_fixed_extendedFlagCentroid
      P hP hdiamond F i k hki]
    symm
    apply
      (EuclideanGeometry.reflection_eq_self_iff
        (s := panelHyperplane P F i)
        (extendedFlagCentroid P F k)).2
    rw [panelHyperplane]
    apply subset_affineSpan ℝ
    rcases Fin.exists_succAbove_eq hki with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change
      extendedFlagCentroid P F
          (i.castSucc.succAbove j) =
        extendedFlagCentroid P F k
    rw [hj]

/-- Canonical panel reflections are equivariant under every polytope
symmetry. -/
theorem adjacentTransport_equivariant {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (φ : ConvexPolytope.Isom d) (hφ : P.isSymmetry φ)
    (F : P.Flag) (i : Fin d) (x : E d) :
    adjacentTransport P hP hdiamond
        (mapFlag P φ hφ F) i (φ x) =
      φ (adjacentTransport P hP hdiamond F i x) := by
  rw [adjacentTransport_eq_panelReflection
      P hP hdiamond (mapFlag P φ hφ F) i,
    adjacentTransport_eq_panelReflection
      P hP hdiamond F i]
  calc
    EuclideanGeometry.reflection
        (panelHyperplane P (mapFlag P φ hφ F) i)
        (φ x) =
        EuclideanGeometry.reflection
          ((panelHyperplane P F i).map
            φ.toAffineIsometry.toAffineMap)
          (φ x) :=
      EuclideanGeometry.eq_reflection_of_eq_subspace
        (map_panelHyperplane P φ hφ F i).symm (φ x)
    _ = φ
          (EuclideanGeometry.reflection
            (panelHyperplane P F i) x) :=
      EuclideanGeometry.reflection_map
        (panelHyperplane P F i)
        φ.toAffineIsometry x

/-- Describing a panel crossing from the opposite flag produces the
same canonical reflection. -/
theorem adjacentTransport_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentTransport P hP hdiamond
        (adjacentFlag P hdiamond F i) i =
      adjacentTransport P hP hdiamond F i := by
  let G := adjacentFlag P hdiamond F i
  have hhyperplane :
      panelHyperplane P G i =
        panelHyperplane P F i :=
    (panelHyperplane_eq_of_samePanelAt P
      (adjacentFlag_samePanelAt P hdiamond F i)).symm
  calc
    adjacentTransport P hP hdiamond G i =
        EuclideanGeometry.reflection
          (panelHyperplane P G i) :=
      adjacentTransport_eq_panelReflection
        P hP hdiamond G i
    _ =
        EuclideanGeometry.reflection
          (panelHyperplane P F i) := by
      apply AffineIsometryEquiv.ext
      intro x
      exact EuclideanGeometry.eq_reflection_of_eq_subspace
        hhyperplane x
    _ = adjacentTransport P hP hdiamond F i :=
      (adjacentTransport_eq_panelReflection
        P hP hdiamond F i).symm

/-- Crossing a panel twice returns to the original flag. -/
theorem adjacentTransport_map_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    mapFlag P (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i)
        (adjacentFlag P hdiamond F i) =
      F := by
  calc
    mapFlag P (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i)
        (adjacentFlag P hdiamond F i) =
        adjacentFlag P hdiamond
          (mapFlag P (adjacentTransport P hP hdiamond F i)
            (adjacentTransport_isSymmetry P hP hdiamond F i) F) i :=
      mapFlag_adjacentFlag P hdiamond
        (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i) F i
    _ = adjacentFlag P hdiamond
          (adjacentFlag P hdiamond F i) i := by
      rw [adjacentTransport_mapFlag]
    _ = F :=
      adjacentFlag_adjacentFlag P hdiamond F i

/-- The symmetry crossing a diamond panel is an involution. -/
theorem adjacentTransport_trans_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (adjacentTransport P hP hdiamond F i).trans
        (adjacentTransport P hP hdiamond F i) =
      AffineIsometryEquiv.refl ℝ (E d) := by
  let φ := adjacentTransport P hP hdiamond F i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry P hP hdiamond F i
  have hcomp : P.isSymmetry (φ.trans φ) := by
    rw [ConvexPolytope.isSymmetry,
      AffineIsometryEquiv.coe_trans]
    calc
      ((φ : E d → E d) ∘ (φ : E d → E d)) '' P.toSet =
          (φ : E d → E d) '' ((φ : E d → E d) '' P.toSet) :=
        by
          change
            (fun x : E d => φ (φ x)) '' P.toSet =
              (φ : E d → E d) '' ((φ : E d → E d) '' P.toSet)
          exact (Set.image_image _ _ _).symm
      _ = P.toSet := by rw [hφ, hφ]
  apply symmetry_eq_of_flag_faces P hP F F
  · exact hcomp
  · simp [ConvexPolytope.isSymmetry]
  · intro k
    rw [AffineIsometryEquiv.coe_trans]
    calc
      ((φ : E d → E d) ∘ (φ : E d → E d)) '' F.face k =
          (φ : E d → E d) '' ((φ : E d → E d) '' F.face k) :=
        by
          change
            (fun x : E d => φ (φ x)) '' F.face k =
              (φ : E d → E d) '' ((φ : E d → E d) '' F.face k)
          exact (Set.image_image _ _ _).symm
      _ = F.face k := by
        rw [adjacentTransport_faces P hP hdiamond F i k]
        change
          (mapFlag P φ hφ
              (adjacentFlag P hdiamond F i)).face k =
            F.face k
        rw [adjacentTransport_map_adjacentFlag
          P hP hdiamond F i]
  · intro k
    simp

end Submission.FlagPanels
