import Submission.PanelGeneration
import Submission.SchlafliRigidity
import Submission.VertexFlags

noncomputable section

namespace Submission.SchlafliSimilarity

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelGeneration
open Submission.PanelNormals
open Submission.PanelOrders
open Submission.PanelReflections
open Submission.SchlafliInvariant
open Submission.SchlafliLongGram
open Submission.SchlafliRigidity
open Submission.SymmetryInvariants
open Submission.VertexFlags

/-- A canonical panel generator is reflection in its unit panel normal. -/
theorem symmetryLinearHom_panelGenerator_apply
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) (x : E d) :
    symmetryLinearHom P
        (panelGenerator P hP hdiamond F i) x =
      x -
        (2 * inner ℝ
          (unitPanelNormal P hP hdiamond F i) x) •
          unitPanelNormal P hP hdiamond F i := by
  let n := panelNormal P hP hdiamond F i
  have hn : ‖n‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (panelNormal_ne_zero P hP hdiamond F i)
  rw [symmetryLinearHom_panelGenerator]
  change
    (panelHyperplane P hP hdiamond F i).reflection.toLinearEquiv x =
      _
  rw [panelReflection_toLinearEquiv, Module.reflection_apply,
    panelCoroot_apply, unitPanelNormal,
    real_inner_smul_left]
  dsimp only [n] at hn ⊢
  field_simp [hn]
  module

/-- The normalized panel-frame isometry intertwines corresponding
canonical panel generators. -/
theorem normalizedPanelLinearIsometryEquiv_panelGenerator
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (i : Fin d) (x : E d) :
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
        (symmetryLinearHom P
          (panelGenerator P hP (regularDiamond P hP)
            (regularBaseFlag P hP) i) x) =
      symmetryLinearHom Q
        (panelGenerator Q hQ (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) i)
        (normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol x) := by
  let L :=
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
  let uP :=
    unitPanelNormal P hP (regularDiamond P hP)
      (regularBaseFlag P hP) i
  let uQ :=
    unitPanelNormal Q hQ (regularDiamond Q hQ)
      (regularBaseFlag Q hQ) i
  have hu : L uP = uQ := by
    simpa only [uP, uQ, unitPanelBasis_apply] using
      normalizedPanelLinearIsometryEquiv_apply_unitPanelBasis
        P Q hP hQ hsymbol i
  have hinner :
      inner ℝ uP x = inner ℝ uQ (L x) := by
    rw [← hu, L.inner_map_map]
  rw [symmetryLinearHom_panelGenerator_apply,
    symmetryLinearHom_panelGenerator_apply]
  simp only [map_sub, map_smul, L, uP, uQ, hu, hinner]

/-- Conjugating a canonical panel generator by the normalized frame
isometry gives the corresponding generator of the second polytope. -/
theorem normalizedPanelLinearIsometryEquiv_conj_panelGenerator
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (i : Fin d) :
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol *
          symmetryLinearHom P
            (panelGenerator P hP (regularDiamond P hP)
              (regularBaseFlag P hP) i) *
          (normalizedPanelLinearIsometryEquiv
            P Q hP hQ hsymbol)⁻¹ =
      symmetryLinearHom Q
        (panelGenerator Q hQ (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) i) := by
  apply LinearIsometryEquiv.ext
  intro x
  have h :=
    normalizedPanelLinearIsometryEquiv_panelGenerator
      P Q hP hQ hsymbol i
        ((normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol)⁻¹ x)
  change
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
        (symmetryLinearHom P
          (panelGenerator P hP (regularDiamond P hP)
            (regularBaseFlag P hP) i)
          ((normalizedPanelLinearIsometryEquiv
            P Q hP hQ hsymbol)⁻¹ x)) =
      symmetryLinearHom Q
        (panelGenerator Q hQ (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) i) x
  simpa using h

/-- Every symmetry of the first regular polytope has a corresponding
symmetry of the second whose centered linear action is conjugate by the
normalized panel-frame isometry. -/
theorem exists_conjugate_symmetry
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hd : 0 < d)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (g : Symmetry P) :
    ∃ h : Symmetry Q,
      normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol *
            symmetryLinearHom P g *
            (normalizedPanelLinearIsometryEquiv
              P Q hP hQ hsymbol)⁻¹ =
        symmetryLinearHom Q h := by
  let L :=
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
  have hg :
      g ∈ Subgroup.closure
        (Set.range
          (panelGenerator P hP (regularDiamond P hP)
            (regularBaseFlag P hP))) := by
    simpa only [panelSubgroup] using
      mem_panelSubgroup P hP (regularDiamond P hP) hd
        (regularBaseFlag P hP) g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      rcases hg with ⟨i, rfl⟩
      refine
        ⟨panelGenerator Q hQ (regularDiamond Q hQ)
            (regularBaseFlag Q hQ) i, ?_⟩
      exact
        normalizedPanelLinearIsometryEquiv_conj_panelGenerator
          P Q hP hQ hsymbol i
  | one =>
      refine ⟨1, ?_⟩
      simp
  | mul g₁ g₂ _hg₁ _hg₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, hh₁⟩
      rcases ih₂ with ⟨h₂, hh₂⟩
      refine ⟨h₁ * h₂, ?_⟩
      rw [map_mul]
      calc
        L * (symmetryLinearHom P g₁ *
              symmetryLinearHom P g₂) * L⁻¹ =
            (L * symmetryLinearHom P g₁ * L⁻¹) *
              (L * symmetryLinearHom P g₂ * L⁻¹) := by
          group
        _ = symmetryLinearHom Q h₁ *
              symmetryLinearHom Q h₂ := by rw [hh₁, hh₂]
        _ = symmetryLinearHom Q (h₁ * h₂) := by rw [map_mul]
  | inv g _hg ih =>
      rcases ih with ⟨h, hh⟩
      refine ⟨h⁻¹, ?_⟩
      rw [map_inv]
      calc
        L * (symmetryLinearHom P g)⁻¹ * L⁻¹ =
            (L * symmetryLinearHom P g * L⁻¹)⁻¹ := by
          group
        _ = (symmetryLinearHom Q h)⁻¹ := by rw [hh]
        _ = symmetryLinearHom Q h⁻¹ := by rw [map_inv]

/-- Conversely, every symmetry of the second polytope is obtained by
conjugating a symmetry of the first. -/
theorem exists_preimage_conjugate_symmetry
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hd : 0 < d)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (h : Symmetry Q) :
    ∃ g : Symmetry P,
      normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol *
            symmetryLinearHom P g *
            (normalizedPanelLinearIsometryEquiv
              P Q hP hQ hsymbol)⁻¹ =
        symmetryLinearHom Q h := by
  let L :=
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
  have hh :
      h ∈ Subgroup.closure
        (Set.range
          (panelGenerator Q hQ (regularDiamond Q hQ)
            (regularBaseFlag Q hQ))) := by
    simpa only [panelSubgroup] using
      mem_panelSubgroup Q hQ (regularDiamond Q hQ) hd
        (regularBaseFlag Q hQ) h
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
      rcases hh with ⟨i, rfl⟩
      refine
        ⟨panelGenerator P hP (regularDiamond P hP)
            (regularBaseFlag P hP) i, ?_⟩
      exact
        normalizedPanelLinearIsometryEquiv_conj_panelGenerator
          P Q hP hQ hsymbol i
  | one =>
      refine ⟨1, ?_⟩
      simp
  | mul h₁ h₂ _hh₁ _hh₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨g₁, hg₁⟩
      rcases ih₂ with ⟨g₂, hg₂⟩
      refine ⟨g₁ * g₂, ?_⟩
      rw [map_mul]
      calc
        L * (symmetryLinearHom P g₁ *
              symmetryLinearHom P g₂) * L⁻¹ =
            (L * symmetryLinearHom P g₁ * L⁻¹) *
              (L * symmetryLinearHom P g₂ * L⁻¹) := by
          group
        _ = symmetryLinearHom Q h₁ *
              symmetryLinearHom Q h₂ := by rw [hg₁, hg₂]
        _ = symmetryLinearHom Q (h₁ * h₂) := by rw [map_mul]
  | inv h _hh ih =>
      rcases ih with ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [map_inv]
      calc
        L * (symmetryLinearHom P g)⁻¹ * L⁻¹ =
            (L * symmetryLinearHom P g * L⁻¹)⁻¹ := by
          group
        _ = (symmetryLinearHom Q h)⁻¹ := by rw [hg]
        _ = symmetryLinearHom Q h⁻¹ := by rw [map_inv]

/-- Equal Schläfli symbols identify the complete centered vertex sets,
up to the positive radial scale between their base vertices. -/
theorem image_centered_vertices_eq
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hd : 0 < d)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ) :
    ∃ a : ℝ, 0 < a ∧
      (fun z =>
        normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol z) ''
          ((fun p => p - vertexCentroid P) ''
            (P.vertices : Set (E d))) =
        (fun z => a • z) ''
          ((fun q => q - vertexCentroid Q) ''
            (Q.vertices : Set (E d))) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let p₀ := flagCentroid P (regularBaseFlag P hP) i₀
  let q₀ := flagCentroid Q (regularBaseFlag Q hQ) i₀
  let rP := p₀ - vertexCentroid P
  let rQ := q₀ - vertexCentroid Q
  let L :=
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
  rcases
      exists_pos_normalizedPanelLinearIsometryEquiv_baseRadial
        P Q hP hQ hd hsymbol with
    ⟨a, ha, hbase⟩
  have hp₀ : p₀ ∈ P.vertices := by
    exact flagCentroid_zero_mem_vertices
      P (regularBaseFlag P hP) i₀ rfl
  have hq₀ : q₀ ∈ Q.vertices := by
    exact flagCentroid_zero_mem_vertices
      Q (regularBaseFlag Q hQ) i₀ rfl
  have hbase' : L rP = a • rQ := by
    simpa only [L, rP, rQ, p₀, q₀, baseRadial] using hbase
  refine ⟨a, ha, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ :=
      exists_symmetry_apply_flagCentroid_zero_eq_vertex
        P hP hd (regularBaseFlag P hP) p hp
    obtain ⟨h, hconj⟩ :=
      exists_conjugate_symmetry
        P Q hP hQ hd hsymbol g
    have hq : h.1 q₀ ∈ Q.vertices := by
      have himage :
          h.1 q₀ ∈
            (h.1 : E d → E d) ''
              (Q.vertices : Set (E d)) :=
        ⟨q₀, hq₀, rfl⟩
      rw [symmetry_image_vertices Q h.1 h.2] at himage
      exact himage
    refine
      ⟨h.1 q₀ - vertexCentroid Q,
        ⟨h.1 q₀, hq, rfl⟩, ?_⟩
    have hintertwine :
        L (symmetryLinearHom P g rP) =
          symmetryLinearHom Q h (L rP) := by
      have hfun :=
        LinearIsometryEquiv.congr_fun hconj (L rP)
      change
        L (symmetryLinearHom P g (L⁻¹ (L rP))) =
          symmetryLinearHom Q h (L rP) at hfun
      simpa using hfun
    have hPcenter :
        symmetryLinearHom P g rP =
          p - vertexCentroid P := by
      change
        g.1.linearIsometryEquiv rP =
          p - vertexCentroid P
      simpa only [rP, p₀] using
        (symmetry_centered_apply P g.1 g.2 p₀).trans
          (congrArg (fun z => z - vertexCentroid P) hg)
    have hQcenter :
        symmetryLinearHom Q h rQ =
          h.1 q₀ - vertexCentroid Q := by
      change
        h.1.linearIsometryEquiv rQ =
          h.1 q₀ - vertexCentroid Q
      simpa only [rQ, q₀] using
        symmetry_centered_apply Q h.1 h.2 q₀
    symm
    calc
      L (p - vertexCentroid P) =
          L (symmetryLinearHom P g rP) := by rw [hPcenter]
      _ = symmetryLinearHom Q h (L rP) := hintertwine
      _ = symmetryLinearHom Q h (a • rQ) := by rw [hbase']
      _ = a • symmetryLinearHom Q h rQ := by simp
      _ = a • (h.1 q₀ - vertexCentroid Q) := by rw [hQcenter]
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨h, hh⟩ :=
      exists_symmetry_apply_flagCentroid_zero_eq_vertex
        Q hQ hd (regularBaseFlag Q hQ) q hq
    obtain ⟨g, hconj⟩ :=
      exists_preimage_conjugate_symmetry
        P Q hP hQ hd hsymbol h
    have hp : g.1 p₀ ∈ P.vertices := by
      have himage :
          g.1 p₀ ∈
            (g.1 : E d → E d) ''
              (P.vertices : Set (E d)) :=
        ⟨p₀, hp₀, rfl⟩
      rw [symmetry_image_vertices P g.1 g.2] at himage
      exact himage
    refine
      ⟨g.1 p₀ - vertexCentroid P,
        ⟨g.1 p₀, hp, rfl⟩, ?_⟩
    have hintertwine :
        L (symmetryLinearHom P g rP) =
          symmetryLinearHom Q h (L rP) := by
      have hfun :=
        LinearIsometryEquiv.congr_fun hconj (L rP)
      change
        L (symmetryLinearHom P g (L⁻¹ (L rP))) =
          symmetryLinearHom Q h (L rP) at hfun
      simpa using hfun
    have hPcenter :
        symmetryLinearHom P g rP =
          g.1 p₀ - vertexCentroid P := by
      change
        g.1.linearIsometryEquiv rP =
          g.1 p₀ - vertexCentroid P
      simpa only [rP, p₀] using
        symmetry_centered_apply P g.1 g.2 p₀
    have hQcenter :
        symmetryLinearHom Q h rQ =
          q - vertexCentroid Q := by
      change
        h.1.linearIsometryEquiv rQ =
          q - vertexCentroid Q
      simpa only [rQ, q₀] using
        (symmetry_centered_apply Q h.1 h.2 q₀).trans
          (congrArg (fun z => z - vertexCentroid Q) hh)
    symm
    calc
      a • (q - vertexCentroid Q) =
          a • symmetryLinearHom Q h rQ := by rw [hQcenter]
      _ = symmetryLinearHom Q h (a • rQ) := by simp
      _ = symmetryLinearHom Q h (L rP) := by rw [hbase']
      _ = L (symmetryLinearHom P g rP) := hintertwine.symm
      _ = L (g.1 p₀ - vertexCentroid P) := by rw [hPcenter]

/-- The affine isometry used to turn the centered vertex-set comparison
into the benchmark's origin-based notion of similarity. -/
noncomputable def symbolSimilarityIsom
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (a : ℝ) :
    ConvexPolytope.Isom d :=
  (normalizedPanelLinearIsometryEquiv
      P Q hP hQ hsymbol).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (E d)
      (a • vertexCentroid Q -
        normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol (vertexCentroid P)))

theorem symbolSimilarityIsom_apply
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (a : ℝ) (x : E d) :
    symbolSimilarityIsom P Q hP hQ hsymbol a x =
      a • vertexCentroid Q +
        normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol (x - vertexCentroid P) := by
  change
    (a • vertexCentroid Q -
        normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol (vertexCentroid P)) +
      normalizedPanelLinearIsometryEquiv
        P Q hP hQ hsymbol x =
      a • vertexCentroid Q +
        normalizedPanelLinearIsometryEquiv
          P Q hP hQ hsymbol (x - vertexCentroid P)
  rw [map_sub]
  abel

/-- The Schläfli symbol is a complete similarity invariant for regular
positive-dimensional polytopes. -/
theorem similar_of_schlafliSymbol_eq
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hd : 0 < d)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ) :
    ConvexPolytope.Similar P Q := by
  rcases image_centered_vertices_eq
      P Q hP hQ hd hsymbol with
    ⟨a, ha, hcentered⟩
  let b := a⁻¹
  let φ := symbolSimilarityIsom P Q hP hQ hsymbol a
  have hab : b * a = 1 := by
    dsimp only [b]
    exact inv_mul_cancel₀ ha.ne'
  have hvertices :
      (Q.vertices : Set (E d)) =
        (fun z : E d => b • z) ''
          ((φ : E d → E d) ''
            (P.vertices : Set (E d))) := by
    ext q
    constructor
    · intro hq
      have hscaled :
          a • (q - vertexCentroid Q) ∈
            (fun z =>
              normalizedPanelLinearIsometryEquiv
                P Q hP hQ hsymbol z) ''
              ((fun p => p - vertexCentroid P) ''
                (P.vertices : Set (E d))) := by
        rw [hcentered]
        exact
          ⟨q - vertexCentroid Q,
            ⟨q, hq, rfl⟩, rfl⟩
      rcases hscaled with ⟨_, ⟨p, hp, rfl⟩, hpq⟩
      refine ⟨φ p, ⟨p, hp, rfl⟩, ?_⟩
      change
        b • symbolSimilarityIsom
          P Q hP hQ hsymbol a p = q
      change
        normalizedPanelLinearIsometryEquiv
            P Q hP hQ hsymbol
            (p - vertexCentroid P) =
          a • (q - vertexCentroid Q) at hpq
      rw [symbolSimilarityIsom_apply]
      rw [hpq]
      simp only [smul_add, smul_smul, hab, one_smul]
      abel
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hpcenter :
          normalizedPanelLinearIsometryEquiv
              P Q hP hQ hsymbol
              (p - vertexCentroid P) ∈
            (fun z => a • z) ''
              ((fun q => q - vertexCentroid Q) ''
                (Q.vertices : Set (E d))) := by
        rw [← hcentered]
        exact
          ⟨p - vertexCentroid P,
            ⟨p, hp, rfl⟩, rfl⟩
      rcases hpcenter with ⟨_, ⟨q, hq, rfl⟩, hpq⟩
      change
        b • symbolSimilarityIsom
          P Q hP hQ hsymbol a p ∈ Q.vertices
      change
        a • (q - vertexCentroid Q) =
          normalizedPanelLinearIsometryEquiv
            P Q hP hQ hsymbol
            (p - vertexCentroid P) at hpq
      rw [symbolSimilarityIsom_apply, ← hpq]
      simp only [smul_add, smul_smul, hab, one_smul]
      have heq :
          vertexCentroid Q +
              (q - vertexCentroid Q) =
            q := by
        abel
      rw [heq]
      simpa only [Finset.mem_coe] using hq
  refine ⟨b, inv_pos.mpr ha, φ, ?_⟩
  rw [ConvexPolytope.toSet, ConvexPolytope.toSet]
  calc
    convexHull ℝ (Q.vertices : Set (E d)) =
        convexHull ℝ
          ((fun z : E d => b • z) ''
            ((φ : E d → E d) ''
              (P.vertices : Set (E d)))) := by
      rw [hvertices]
    _ = (fun z : E d => b • z) ''
          convexHull ℝ
            ((φ : E d → E d) ''
              (P.vertices : Set (E d))) := by
      exact
        ((LinearMap.lsmul ℝ (E d) b).image_convexHull
          ((φ : E d → E d) ''
            (P.vertices : Set (E d)))).symm
    _ = (fun z : E d => b • z) ''
          ((φ : E d → E d) ''
            convexHull ℝ (P.vertices : Set (E d))) := by
      have hφ :
          convexHull ℝ
              ((φ : E d → E d) ''
                (P.vertices : Set (E d))) =
            (φ : E d → E d) ''
              convexHull ℝ (P.vertices : Set (E d)) := by
        change
          convexHull ℝ
              (φ.toAffineEquiv.toAffineMap ''
                (P.vertices : Set (E d))) =
            φ.toAffineEquiv.toAffineMap ''
              convexHull ℝ (P.vertices : Set (E d))
        exact
          (φ.toAffineEquiv.toAffineMap.image_convexHull
            (P.vertices : Set (E d))).symm
      rw [hφ]

end Submission.SchlafliSimilarity
