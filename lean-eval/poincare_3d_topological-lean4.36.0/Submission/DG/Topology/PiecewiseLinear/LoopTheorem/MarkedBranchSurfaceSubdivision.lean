-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchCaseOneTubeCarrier.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarQuarterReading.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchChartPL.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartTransitionRealisation.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceSubdivision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.DerivedCellSubcomplex
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskOfDoubleCell
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodCylinder
import Submission.DG.Topology.PiecewiseLinear.PieceMap
import Submission.DG.Topology.PiecewiseLinear.Subcomplex
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarFibers
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSides
import Submission.DG.Topology.PiecewiseLinear.FourSpokeLabels
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchTubeCharts
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneTransport
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.InteriorTwoSided
import Submission.DG.Topology.PiecewiseLinear.PolyhedronLocalConnectedness
import Submission.DG.Topology.PiecewiseLinear.CrossHalfPlaneCharts
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSourceCharts
import Submission.DG.Topology.PiecewiseLinear.DerivedCellCover

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchCaseOneTubeCarrier.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_one_val_image_branchCarrier (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : SingularTwoCell L.space) (BdM : Set L.space)
      (T : NormalSingularSetTriangulation D BdM) (c : T.Branch), ¬T.IsBoundaryBranch c →
      IsPLSphere 1 (Subtype.val '' T.branchCarrier c) := by
  classical
  let _ := combinatorialChartedSpace L hL
  intro D BdM T c hc
  let _ : Finite (T.branchComplex c).faces := (T.branchComplex_faces_finite c).to_subtype
  have hid : IsPiecewiseAffineOn
      (id : EuclideanSpace ℝ (Fin T.piece.ambientDim) →
        EuclideanSpace ℝ (Fin T.piece.ambientDim)) (T.branchComplex c).space :=
    (isPolyhedron_space (T.branchComplex c)).isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hPL : IsPLOn T.piece.ambientDim 3 (T.branchPieceIn c).map (T.branchComplex c).space :=
    (T.branchPieceIn c).isPLOn_comp hid (mapsTo_id _)
  have hval : IsPiecewiseAffineOn
      (fun x => (((T.branchPieceIn c).map x : L.space) : E)) (T.branchComplex c).space :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL (T.branchComplex c).space _ hPL
  have hinj : InjOn (fun x => (((T.branchPieceIn c).map x : L.space) : E))
      (T.branchComplex c).space := fun x hx y hy hxy =>
    (T.branchPieceIn c).bijOn.injOn hx hy (Subtype.ext hxy)
  obtain ⟨G, -, hGspace, hGpl⟩ := exists_isPLHomeomorphOn_image (T.branchComplex c) hval hinj
  have hcarrier : Subtype.val '' T.branchCarrier c =
      (fun x => (((T.branchPieceIn c).map x : L.space) : E)) '' (T.branchComplex c).space := by
    change Subtype.val '' (T.piece.piece.map '' (T.branchComplex c).space) = _
    exact image_image _ _ _
  rw [hcarrier, ← hGspace]
  exact (T.branchComplex_isPLSphere hc).of_isPLHomeomorphOn hGpl

theorem SingularTwoCell.isPolyhedron_val_image (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ D : SingularTwoCell L.space, IsPolyhedron (Subtype.val '' (⇑D '' D.domain)) := by
  classical
  let _ := combinatorialChartedSpace L hL
  intro D
  have hval : IsPiecewiseAffineOn (fun x => ((D x : L.space) : E)) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  rw [image_image]
  exact hval.isPolyhedron_image D.isPLBall_domain.isPolyhedron

theorem exists_circle_subcomplex_branchCarrier (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : SingularTwoCell L.space) (BdM : Set L.space)
      (T : NormalSingularSetTriangulation D BdM) (c : T.Branch), ¬T.IsBoundaryBranch c →
      ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R L ∧ R.faces.Finite ∧
        (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)).space =
            Subtype.val '' T.branchCarrier c ∧
          IsCombinatorialManifold 1
            (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)) ∧
          IsConnected
            (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)).space ∧
          (PiecewiseLinear.restrict R (Subtype.val '' (⇑D '' D.domain))).space =
            Subtype.val '' (⇑D '' D.domain) := by
  classical
  let _ := combinatorialChartedSpace L hL
  intro D BdM T c hc
  have hsphere := isPLSphere_one_val_image_branchCarrier L hL D BdM T c hc
  have hZpoly := SingularTwoCell.isPolyhedron_val_image L hL D
  have hsubval : ∀ S : Set L.space, Subtype.val '' S ⊆ L.space := by
    rintro S _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨R, hRL, hRfin, hQ⟩ :=
    exists_isSubdivision_subcomplexes L
      (fun b : Bool => cond b (Subtype.val '' T.branchCarrier c)
        (Subtype.val '' (⇑D '' D.domain)))
      (fun b => by cases b; exacts [hZpoly, hsphere.isPolyhedron])
      (fun b => by cases b; exacts [hsubval _, hsubval _])
  have hΓspace : (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)).space =
      Subtype.val '' T.branchCarrier c := restrict_space_of_eq_biUnion R _ (hQ true)
  have hZspace : (PiecewiseLinear.restrict R (Subtype.val '' (⇑D '' D.domain))).space =
      Subtype.val '' (⇑D '' D.domain) := restrict_space_of_eq_biUnion R _ (hQ false)
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)).faces :=
    (restrict_faces_finite R (Subtype.val '' T.branchCarrier c)).to_subtype
  have hΓsphere :
      IsPLSphere 1 (PiecewiseLinear.restrict R (Subtype.val '' T.branchCarrier c)).space := by
    rw [hΓspace]
    exact hsphere
  exact ⟨R, hRL, hRfin, hΓspace, IsPLSphere.isCombinatorialManifold (n := 0) hΓsphere,
    hΓsphere.isConnected, hZspace⟩

open Classical in
theorem isOrientable_derivedNeighborhood_of_isSubdivision
    {L R : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite R.faces]
    (hL : IsCombinatorialManifold 3 L) (hor : IsOrientable 3 L) (hRL : IsSubdivision R L)
    (Lc : Geometry.SimplicialComplex ℝ E) :
    letI : Finite (derivedNeighborhood R Lc).faces :=
      (derivedNeighborhood_faces_finite R Lc).to_subtype
    letI : Finite (boundaryComplex 3 (derivedNeighborhood R Lc)).faces :=
      (boundaryComplex_faces_finite 3 (derivedNeighborhood R Lc)).to_subtype
    IsOrientable 3 (derivedNeighborhood R Lc) ∧
      IsOrientable 2 (boundaryComplex 3 (derivedNeighborhood R Lc)) := by
  classical
  let _ : Finite (derivedNeighborhood R Lc).faces :=
    (derivedNeighborhood_faces_finite R Lc).to_subtype
  let _ : Finite (boundaryComplex 3 (derivedNeighborhood R Lc)).faces :=
    (boundaryComplex_faces_finite 3 (derivedNeighborhood R Lc)).to_subtype
  have hRb : IsCombinatorialManifoldWithBoundary 3 R :=
    (hL.of_isSubdivision hRL).isCombinatorialManifoldWithBoundary
  have horR : IsOrientable 3 R := hor.subdivision hL.isCombinatorialManifoldWithBoundary hRL
  have hN : IsOrientable 3 (derivedNeighborhood R Lc) :=
    IsOrientable.of_le (secondDerived R) (derivedNeighborhood R Lc)
      (derivedNeighborhood_faces_subset R Lc) hRb.secondDerived (hRb.derivedNeighborhood Lc)
      ((horR.barycentricSubdivision hRb).barycentricSubdivision hRb.barycentricSubdivision)
  exact ⟨hN, IsOrientable.boundary (derivedNeighborhood R Lc) (hRb.derivedNeighborhood Lc) hN⟩

omit [FiniteDimensional ℝ E] in
open Classical in
theorem derivedNeighborhoodCell_inter_eq_coneSet_upperLink_restrict
    (R : Geometry.SimplicialComplex ℝ E) {Γ Z : Set E} (hΓZ : Γ ⊆ Z)
    (hZ : (PiecewiseLinear.restrict R Z).space = Z) {s : Finset E}
    (hs : s ∈ (PiecewiseLinear.restrict R Γ).faces) :
    (derivedNeighborhoodCell R s).space ∩ Z =
      coneSet (s.centroid ℝ id)
        (upperLink (barycentricSubdivision (PiecewiseLinear.restrict R Z))
          {s.centroid ℝ id}).space := by
  have hsR := (mem_restrict_faces_iff R Γ).mp hs
  have hsZ : s ∈ (PiecewiseLinear.restrict R Z).faces :=
    (mem_restrict_faces_iff R Z).mpr ⟨hsR.1, hsR.2.trans hΓZ⟩
  calc (derivedNeighborhoodCell R s).space ∩ Z
      = (derivedNeighborhoodCell R s).space ∩ (PiecewiseLinear.restrict R Z).space := by
        rw [hZ]
    _ = (derivedNeighborhoodCell (PiecewiseLinear.restrict R Z) s).space :=
        derivedNeighborhoodCell_inter_subcomplex R _ (restrict_faces_subset R Z) hsZ
    _ = _ := derivedNeighborhoodCell_space_eq_coneSet (PiecewiseLinear.restrict R Z) hsZ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchCaseOneTubeCarrier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_subdivision_branchCarrier_collarArms
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}
      (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch},
      ¬hD.singularSet.IsBoundaryBranch c →
      ∀ {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
        {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)},
        hD.IsTwoSidedBranchCollar c J Q C ρ →
        ∀ (a : Bool → EuclideanSpace ℝ (Fin 2)), (∀ b, a b ∈ J) →
          ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R L ∧ R.faces.Finite ∧
            ({((D (a false) : L.space) : E)} : Finset E) ∈ R.faces ∧
            (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space =
              Subtype.val '' hD.singularSet.branchCarrier c ∧
            IsCombinatorialManifold 1
              (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)) ∧
            IsConnected
              (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space ∧
            (PiecewiseLinear.restrict R (Subtype.val '' (D '' D.domain))).space =
              Subtype.val '' (D '' D.domain) ∧
            ∀ b σ : Bool,
              (PiecewiseLinear.restrict R
                ((fun t : ℝ => ((D (ρ (a b, t)) : L.space) : E)) ''
                  (if σ then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))).space =
                (fun t : ℝ => ((D (ρ (a b, t)) : L.space) : E)) ''
                  (if σ then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B hD c hc J Q C ρ hρ a ha
  let F : Bool → ℝ → E := fun b t => ((D (ρ (a b, t)) : L.space) : E)
  let I : Bool → Set ℝ := fun σ => if σ then Icc 0 1 else Icc (-1) 0
  have hPL : IsPiecewiseAffineOn (Subtype.val ∘ D) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hF : ∀ b, IsPLHomeomorphOn (F b) (Icc (-1 : ℝ) 1)
      (F b '' Icc (-1 : ℝ) 1) := fun b =>
    hD.isPLHomeomorphOn_collarFiber Subtype.val_injective hPL hρ (ha b)
  have hI : ∀ σ, IsPolyhedron (I σ) := by
    intro σ
    cases σ <;> exact isHPolytope_Icc.isPolyhedron
  have hIsub : ∀ σ, I σ ⊆ Icc (-1 : ℝ) 1 := by
    intro σ t ht
    cases σ
    · exact ⟨ht.1, ht.2.trans zero_le_one⟩
    · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2⟩
  have hFpoly : ∀ b σ, IsPolyhedron (F b '' I σ) := fun b σ =>
    ((hF b).isPiecewiseAffineOn.mono_of_isPolyhedron (hI σ) (hIsub σ)).isPolyhedron_image (hI σ)
  have hΓ := isPLSphere_one_val_image_branchCarrier L hL D BdM hD.singularSet c hc
  let P : Bool ⊕ (Bool × Bool) → Set E := Sum.elim
    (fun b => if b then Subtype.val '' (D '' D.domain)
      else Subtype.val '' hD.singularSet.branchCarrier c)
    (fun b => F b.1 '' I b.2)
  have hPpoly : ∀ i, IsPolyhedron (P i) := by
    intro i
    rcases i with b | ⟨b, σ⟩
    · cases b
      · exact hΓ.isPolyhedron
      · exact SingularTwoCell.isPolyhedron_val_image L hL D
    · exact hFpoly b σ
  have hPLspace : ∀ i, P i ⊆ L.space := by
    intro i
    rcases i with b | ⟨b, σ⟩
    · cases b <;> rintro x ⟨y, -, rfl⟩ <;> exact y.2
    · rintro x ⟨t, -, rfl⟩
      exact (D (ρ (a b, t))).2
  obtain ⟨R₀, hR₀L, hR₀fin, hyR₀⟩ :=
    exists_isSubdivision_singleton_mem L (D (a false)).2
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  obtain ⟨R, hRR₀, hRfin, hPR⟩ := exists_isSubdivision_subcomplexes R₀ P hPpoly
    (fun i => hR₀L.space_eq.symm ▸ hPLspace i)
  have hPspace : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i :=
    fun i => restrict_space_of_eq_biUnion R (P i) (hPR i)
  have hΓspace :
      (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space =
        Subtype.val '' hD.singularSet.branchCarrier c := hPspace (Sum.inl false)
  have hΓR : IsPLSphere 1
      (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space := by
    rw [hΓspace]
    exact hΓ
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (PiecewiseLinear.restrict R
      (Subtype.val '' hD.singularSet.branchCarrier c)).faces :=
    (restrict_faces_finite R _).to_subtype
  exact ⟨R, hRR₀.trans hR₀L, hRfin, hRR₀.singleton_mem hyR₀, hΓspace,
    IsPLSphere.isCombinatorialManifold (n := 0) hΓR, hΓR.isConnected,
    hPspace (Sum.inl true), fun b σ => hPspace (Sum.inr (b, σ))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarQuarterReading.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem mem_source_quarter_iff_crossHalfPlane (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {A : Bool → Set (EuclideanSpace ℝ (Fin 2))} (hAC : ∀ b, A b ⊆ C)
    {U : Set M} {e : M → ℝ × ℝ × ℝ}
    (hsheet : ∀ b y, y ∈ U → (y ∈ D '' A b ↔ if b then (e y).2.1 = 0 else (e y).2.2 = 0))
    (hbranch : ∀ y ∈ U, y ∈ hD.singularSet.branchCarrier c ↔ (e y).2 = 0)
    (hpos : ∀ b x, x ∈ A b →
      (0 < (if b then (e (D x)).2.2 else (e (D x)).2.1) ↔
        ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)))
    (i : Fin 4) {y : M} (hy : y ∈ U) :
    y ∈ D '' (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) ↔
      crossNormalFormEquiv (e y) ∈ crossHalfPlane i := by
  let b := (fourSpokeLabel i).1
  let positive := (fourSpokeLabel i).2
  have hside : ∀ x ∈ A b, D x ∈ U →
      (x ∈ collarHalf J ρ positive ↔
        if positive then 0 ≤ (if b then (e (D x)).2.2 else (e (D x)).2.1)
        else (if b then (e (D x)).2.2 else (e (D x)).2.1) ≤ 0) := by
    intro x hx hxU
    apply hD.mem_collarHalf_iff_coordinate hρ (hAC b hx) _ (hpos b x hx) positive
    rw [hbranch _ hxU]
    have hother := (hsheet b (D x) hxU).mp ⟨x, hx, rfl⟩
    cases hb : b
    · simp only [hb, Bool.false_eq_true, ite_false] at hother ⊢
      constructor
      · intro hz
        exact Prod.ext hz hother
      · intro hz
        exact congrArg Prod.fst hz
    · simp only [hb, ite_true] at hother ⊢
      constructor
      · intro hz
        exact Prod.ext hother hz
      · intro hz
        exact congrArg Prod.snd hz
  rw [mem_crossHalfPlane_iff_label]
  change y ∈ D '' (A b ∩ collarHalf J ρ positive) ↔
    (if b then (e y).2.1 = 0 else (e y).2.2 = 0) ∧
    (if positive then 0 ≤ (if b then (e y).2.2 else (e y).2.1)
      else (if b then (e y).2.2 else (e y).2.1) ≤ 0)
  constructor
  · rintro ⟨x, ⟨hxA, hxH⟩, rfl⟩
    exact ⟨(hsheet b _ hy).mp ⟨x, hxA, rfl⟩, (hside x hxA hy).mp hxH⟩
  · rintro ⟨hs, hsgn⟩
    obtain ⟨x, hxA, rfl⟩ := (hsheet b _ hy).mpr hs
    exact ⟨x, ⟨hxA, (hside x hxA hy).mpr hsgn⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarQuarterReading.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchChartPL.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private noncomputable def signScale (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
  (LinearEquiv.refl ℝ ℝ).prodCongr
    ((LinearEquiv.smulOfNeZero ℝ ℝ p hp).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ q hq))

private theorem signScale_apply {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (z : ℝ × ℝ × ℝ) :
    signScale p q hp hq z = (z.1, p * z.2.1, q * z.2.2) := by
  simp [signScale]

private theorem hasPLTwoSidedCrossingAt_comm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A B : Set F} {x : F} (hx : HasPLTwoSidedCrossingAt A B x) :
    HasPLTwoSidedCrossingAt B A x := by
  obtain ⟨U, V, g, P, Q, hU, hV, hxU, hg, hgx, hP, hQ, hI, hsup, hnear⟩ := hx
  refine ⟨U, V, g, Q, P, hU, hV, hxU, hg, hgx, hQ, hP, ?_, ?_, ?_⟩
  · exact (congrArg (fun R : Submodule ℝ F => Module.finrank ℝ R) (inf_comm Q P)).trans hI
  · simpa only [sup_comm] using hsup
  · filter_upwards [hnear] with y hy
    exact hy.symm

private theorem exists_isOpen_image_inter_subset_image {X Y : Type*} [TopologicalSpace X]
    [Nonempty X] [TopologicalSpace Y] {f : X → Y} {A S : Set X} (hinj : InjOn f A)
    (hcont : ContinuousOn (Function.invFunOn f A) (f '' A)) {x : X} (hxA : x ∈ A)
    (hS : S ∈ 𝓝 x) : ∃ O : Set Y, IsOpen O ∧ f x ∈ O ∧ f '' A ∩ O ⊆ f '' S := by
  have hinvx : Function.invFunOn f A (f x) = x := hinj.leftInvOn_invFunOn hxA
  have hmem : Function.invFunOn f A ⁻¹' S ∈ 𝓝[f '' A] (f x) := by
    refine hcont (f x) ⟨x, hxA, rfl⟩ ?_
    rw [hinvx]
    exact hS
  obtain ⟨O, hO, hfxO, hsub⟩ := mem_nhdsWithin.mp hmem
  refine ⟨O, hO, hfxO, ?_⟩
  rintro _ ⟨⟨z, hzA, rfl⟩, hzO⟩
  refine ⟨Function.invFunOn f A (f z), hsub ⟨hzO, ⟨z, hzA, rfl⟩⟩, ?_⟩
  rw [hinj.leftInvOn_invFunOn hzA]

private theorem exists_isPreconnected_arc {J C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hCpoly : IsPolyhedron C)
    (hρpl : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ J) {Va : Set (EuclideanSpace ℝ (Fin 2))} (hVa : IsOpen Va) (haVa : a ∈ Va)
    {δ : ℝ} (hδpos : 0 < δ) :
    ∃ Ja : Set (EuclideanSpace ℝ (Fin 2)), Ja ⊆ J ∧ Ja ⊆ Va ∧ a ∈ Ja ∧ IsPreconnected Ja ∧
      Ja ∈ 𝓝[J] a := by
  classical
  have hCloc : LocallyConnectedSpace C := hCpoly.locallyConnectedSpace
  have hTloc : LocallyConnectedSpace (J ×ˢ Icc (-1 : ℝ) 1 :
      Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := hρpl.homeomorph.locallyConnectedSpace
  have haT : ((a, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨ha, by constructor <;> norm_num⟩
  have hSopen : IsOpen ((Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ)) :
      Set (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
    (hVa.prod isOpen_Ioo).preimage continuous_subtype_val
  have hx₀S : (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ∈
      Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ) := ⟨haVa, by constructor <;> linarith⟩
  have hK'open : IsOpen (connectedComponentIn (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ))
      (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))) :=
    hSopen.connectedComponentIn
  have hx₀K' : (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ∈
      connectedComponentIn (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ)) ⟨(a, 0), haT⟩ :=
    mem_connectedComponentIn hx₀S
  obtain ⟨W, hWnhds, hWsub⟩ :=
    (mem_nhds_subtype _ ⟨(a, 0), haT⟩ _).mp (hK'open.mem_nhds hx₀K')
  refine ⟨Prod.fst '' (Subtype.val '' connectedComponentIn
    (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ))
    (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))),
    ?_, ?_, ⟨(a, 0), ⟨⟨(a, 0), haT⟩, hx₀K', rfl⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact v.2.1
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (connectedComponentIn_subset _ _ hv).1
  · exact (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).image _ continuous_fst.continuousOn
  · obtain ⟨W', hW'sub, hW'open, haW'⟩ := mem_nhds_iff.mp hWnhds
    obtain ⟨V₁, V₂, hV₁, hV₂, haV₁, h0V₂, hV12⟩ := isOpen_prod_iff.mp hW'open a 0 haW'
    refine mem_nhdsWithin.mpr ⟨V₁, hV₁, haV₁, ?_⟩
    rintro w ⟨hwV₁, hwJ⟩
    have hwT : ((w, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hwJ, by constructor <;> norm_num⟩
    exact ⟨(w, 0), ⟨⟨(w, 0), hwT⟩, hWsub (hW'sub (hV12 ⟨hwV₁, h0V₂⟩)), rfl⟩, rfl⟩

private theorem exists_collar_half_sign {J C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hCpoly : IsPolyhedron C)
    (hρpl : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) (hCa : C ∈ 𝓝 a)
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O) (haO : a ∈ O)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} (hGcont : ContinuousOn G O) (hGinj : InjOn G O)
    (hGzero : ∀ x ∈ C ∩ O, ((G x).2 = 0 ↔ x ∈ J)) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ), σ ≠ 0 ∧ IsOpen P ∧ a ∈ P ∧ P ⊆ C ∩ O ∧
      ∀ x ∈ P, (0 < σ * (G x).2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) := by
  classical
  have haC : a ∈ C := mem_of_mem_nhds hCa
  have haT : ((a, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨ha, by constructor <;> norm_num⟩
  have hρa : ρ (a, 0) = a := hρ0 a ha
  have hρcont : ContinuousOn ρ (J ×ˢ Icc (-1 : ℝ) 1) := hρpl.isPiecewiseAffineOn.continuousOn
  obtain ⟨Ja, δ, hδpos, hδ1, hJaJ, haJa, hJaconn, hJanhds, hJaO⟩ :
      ∃ (Ja : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Ja ⊆ J ∧ a ∈ Ja ∧
        IsPreconnected Ja ∧ Ja ∈ 𝓝[J] a ∧ ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ O := by
    have hmem : ρ ⁻¹' O ∈ 𝓝[J ×ˢ Icc (-1 : ℝ) 1] ((a, (0 : ℝ))) := by
      refine hρcont _ haT ?_
      rw [hρa]
      exact hO.mem_nhds haO
    obtain ⟨O₁, hO₁, haO₁, hO₁sub⟩ := mem_nhdsWithin.mp hmem
    obtain ⟨Va, Vs, hVa, hVs, haVa, h0Vs, hbox⟩ := isOpen_prod_iff.mp hO₁ a 0 haO₁
    obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.isOpen_iff.mp hVs 0 h0Vs
    obtain ⟨δ, hδpos, hδ1, hIooVs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Ioo (-δ) δ ⊆ Vs := by
      refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun t ht => hδ₀sub ?_⟩
      have h1 : min δ₀ 1 ≤ δ₀ := min_le_left _ _
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIooIcc : Ioo (-δ) δ ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨Ja, hJaJ, hJaVa, haJa, hJaconn, hJanhds⟩ :=
      exists_isPreconnected_arc hCpoly hρpl ha hVa haVa hδpos
    refine ⟨Ja, δ, hδpos, hδ1, hJaJ, haJa, hJaconn, hJanhds, ?_⟩
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    exact hO₁sub ⟨hbox ⟨hJaVa hw, hIooVs hs⟩, ⟨hJaJ hw, hIooIcc hs⟩⟩
  have hIooIcc : Ioo (-δ) δ ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprodT : Ja ×ˢ Ioo (-δ) δ ⊆ J ×ˢ Icc (-1 : ℝ) 1 := fun z hz => ⟨hJaJ hz.1, hIooIcc hz.2⟩
  have hZC : ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact hρpl.bijOn.mapsTo (hprodT hz)
  have hZsub : ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ C ∩ O := fun x hx => ⟨hZC hx, hJaO hx⟩
  have hZnhds : ρ '' (Ja ×ˢ Ioo (-δ) δ) ∈ 𝓝 a := by
    have hψcont : ContinuousOn (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1)) C :=
      hρpl.isPiecewiseAffineOn_invFunOn.continuousOn
    have hψa : Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) a = (a, 0) := by
      have h1 := hρpl.bijOn.injOn.leftInvOn_invFunOn haT
      rwa [hρa] at h1
    have hprodnhds : Ja ×ˢ Ioo (-δ) δ ∈ 𝓝[J ×ˢ Icc (-1 : ℝ) 1] ((a, (0 : ℝ))) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hJanhds
        (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, hδpos⟩))
    have htend : Filter.Tendsto (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1)) (𝓝[C] a)
        (𝓝[J ×ˢ Icc (-1 : ℝ) 1] (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hψcont a haC)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          hρpl.bijOn.surjOn.mapsTo_invFunOn hx)
    rw [hψa] at htend
    obtain ⟨O₂, hO₂open, haO₂, hO₂sub⟩ := mem_nhdsWithin.mp (htend hprodnhds)
    refine Filter.mem_of_superset (Filter.inter_mem hCa (hO₂open.mem_nhds haO₂)) ?_
    rintro x ⟨hxC, hxO₂⟩
    exact ⟨Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) x, hO₂sub ⟨hxO₂, hxC⟩,
      hρpl.bijOn.invOn_invFunOn.2 hxC⟩
  have haZ : a ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)) := mem_interior_iff_mem_nhds.mpr hZnhds
  have hzeroJ : ∀ w ∈ J, ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → ρ (w, s) ∈ J → s = 0 := by
    intro w hw s hs hmem
    have h1 : ρ (ρ (w, s), 0) = ρ (w, s) := hρ0 _ hmem
    have h2 := hρpl.bijOn.injOn
      (⟨hmem, by constructor <;> norm_num⟩ :
        ((ρ (w, s), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1)
      ⟨hw, hs⟩ h1
    exact (congrArg Prod.snd h2).symm
  have hsign : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) δ), ((G x).2 = 0 ↔ x ∈ J) := fun x hx =>
    hGzero x (hZsub hx)
  have hZpZ : ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ⊆ ρ '' (Ja ×ˢ Ioo (-δ) δ) := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩
    exact ⟨(w, s), ⟨hws.1, by linarith [hws.2.1], hws.2.2⟩, rfl⟩
  have hZmZ : ρ '' (Ja ×ˢ Ioo (-δ) 0) ⊆ ρ '' (Ja ×ˢ Ioo (-δ) δ) := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩
    exact ⟨(w, s), ⟨hws.1, hws.2.1, by linarith [hws.2.2]⟩, rfl⟩
  have hnzp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), (G x).2 ≠ 0 := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩ hzero
    have hJ' : ρ (w, s) ∈ J := (hsign _ (hZpZ ⟨(w, s), hws, rfl⟩)).mp hzero
    have hs0 := hzeroJ w (hJaJ hws.1) s (hIooIcc ⟨by linarith [hws.2.1], hws.2.2⟩) hJ'
    linarith [hws.2.1]
  have hnzm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x).2 ≠ 0 := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩ hzero
    have hJ' : ρ (w, s) ∈ J := (hsign _ (hZmZ ⟨(w, s), hws, rfl⟩)).mp hzero
    have hs0 := hzeroJ w (hJaJ hws.1) s (hIooIcc ⟨hws.2.1, by linarith [hws.2.2]⟩) hJ'
    linarith [hws.2.2]
  have hconst : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S → S ⊆ O →
      (∀ x ∈ S, (G x).2 ≠ 0) → ∀ x ∈ S, ∀ x' ∈ S, 0 < (G x).2 → 0 < (G x').2 := by
    intro S hS hSO hSne x hx x' hx' hpos
    by_contra hcon
    have hneg : (G x').2 < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hSne x' hx')
    have himg : IsPreconnected ((fun z => (G z).2) '' S) := hS.image _ (hGcont.mono hSO).snd
    obtain ⟨z, hz, hz0⟩ := himg.ordConnected.out ⟨x', hx', rfl⟩ ⟨x, hx, rfl⟩
      (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Icc (G x').2 (G x).2)
    exact hSne z hz hz0
  have hZpconn : IsPreconnected (ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ)) :=
    (hJaconn.prod (convex_Ioo (0 : ℝ) δ).isPreconnected).image _
      (hρcont.mono fun z hz => ⟨hJaJ hz.1, hIooIcc ⟨by linarith [hz.2.1], hz.2.2⟩⟩)
  have hZmconn : IsPreconnected (ρ '' (Ja ×ˢ Ioo (-δ) 0)) :=
    (hJaconn.prod (convex_Ioo (-δ) (0 : ℝ)).isPreconnected).image _
      (hρcont.mono fun z hz => ⟨hJaJ hz.1, hIooIcc ⟨hz.2.1, by linarith [hz.2.2]⟩⟩)
  have hZpO : ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ⊆ O := fun x hx => hJaO (hZpZ hx)
  have hZmO : ρ '' (Ja ×ˢ Ioo (-δ) 0) ⊆ O := fun x hx => hJaO (hZmZ hx)
  have hGa : (G a).2 = 0 := (hGzero a ⟨haC, haO⟩).mpr ha
  have hGopen : IsOpen (G '' interior (ρ '' (Ja ×ˢ Ioo (-δ) δ))) := by
    refine invariance_of_domain_isOpen_image_of_finrank_eq ?_ isOpen_interior
      (hGcont.mono (interior_subset.trans hJaO)) (hGinj.mono (interior_subset.trans hJaO))
    simp [Module.finrank_prod]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hGopen (G a) ⟨a, haZ, rfl⟩
  have hnear : ∀ t : ℝ, |t| < ε →
      ∃ x ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), (G x).2 = t := by
    intro t ht
    have hdist : dist (((G a).1, t) : ℝ × ℝ) (G a) < ε := by
      rw [Prod.dist_eq]
      have h1 : dist ((G a).1) ((G a).1) = 0 := dist_self _
      have h2 : dist t ((G a).2) = |t| := by rw [Real.dist_eq, hGa, sub_zero]
      rw [h1, h2]
      exact max_lt hε ht
    obtain ⟨x, hx, hxeq⟩ := hball (Metric.mem_ball.mpr hdist)
    exact ⟨x, hx, by rw [hxeq]⟩
  obtain ⟨xp, hxp, hxpval⟩ := hnear (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨xm, hxm, hxmval⟩ := hnear (-(ε / 2)) (by rw [abs_of_neg (by linarith)]; linarith)
  have hclass : ∀ x ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), (G x).2 ≠ 0 →
      x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ∨ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0) := by
    intro x hx hne
    obtain ⟨⟨w, s⟩, hws, rfl⟩ := interior_subset hx
    rcases lt_trichotomy s 0 with hlt | heq | hgt
    · exact Or.inr ⟨(w, s), ⟨hws.1, hws.2.1, hlt⟩, rfl⟩
    · refine absurd ((hsign _ ⟨(w, s), hws, rfl⟩).mpr ?_) hne
      rw [heq, hρ0 w (hJaJ hws.1)]
      exact hJaJ hws.1
    · exact Or.inl ⟨(w, s), ⟨hws.1, hgt, hws.2.2⟩, rfl⟩
  obtain ⟨σ, hσ0, hσp, hσm⟩ : ∃ σ : ℝ, σ ≠ 0 ∧
      (∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < σ * (G x).2) ∧
      (∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), σ * (G x).2 < 0) := by
    by_cases hcase : ∃ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < (G x).2
    · obtain ⟨x₁, hx₁, hx₁pos⟩ := hcase
      have hallp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < (G x).2 := fun x hx =>
        hconst _ hZpconn hZpO hnzp x₁ hx₁ x hx hx₁pos
      have hallm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x).2 < 0 := by
        intro x hx
        by_contra hcon
        have hxpos : 0 < (G x).2 := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hnzm x hx))
        have hm : ∀ x' ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), 0 < (G x').2 := fun x' hx' =>
          hconst _ hZmconn hZmO hnzm x hx x' hx' hxpos
        rcases hclass xm hxm (by rw [hxmval]; intro hz; linarith) with hin | hin
        · have h := hallp xm hin
          rw [hxmval] at h
          linarith
        · have h := hm xm hin
          rw [hxmval] at h
          linarith
      exact ⟨1, one_ne_zero, fun x hx => by have := hallp x hx; linarith,
        fun x hx => by have := hallm x hx; linarith⟩
    · have hcase' : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), ¬0 < (G x).2 := fun x hx hpos =>
        hcase ⟨x, hx, hpos⟩
      have hallp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), (G x).2 < 0 := fun x hx =>
        lt_of_le_of_ne (not_lt.mp (hcase' x hx)) (hnzp x hx)
      have hallm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), 0 < (G x).2 := by
        intro x hx
        by_contra hcon
        have hxneg : (G x).2 < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hnzm x hx)
        have hm : ∀ x' ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x').2 < 0 := by
          intro x' hx'
          by_contra hcon'
          have hx'pos : 0 < (G x').2 := lt_of_le_of_ne (not_lt.mp hcon') (Ne.symm (hnzm x' hx'))
          have := hconst _ hZmconn hZmO hnzm x' hx' x hx hx'pos
          linarith
        rcases hclass xp hxp (by rw [hxpval]; intro hz; linarith) with hin | hin
        · have h := hallp xp hin
          rw [hxpval] at h
          linarith
        · have h := hm xp hin
          rw [hxpval] at h
          linarith
      exact ⟨-1, by norm_num, fun x hx => by have := hallp x hx; linarith,
        fun x hx => by have := hallm x hx; linarith⟩
  refine ⟨interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), σ, hσ0, isOpen_interior, haZ,
    interior_subset.trans hZsub, ?_⟩
  intro x hx
  obtain ⟨⟨w, s⟩, hws, rfl⟩ := interior_subset hx
  have hwJ : w ∈ J := hJaJ hws.1
  have hsIcc : s ∈ Icc (-1 : ℝ) 1 := hIooIcc hws.2
  have hRHS : (∃ s' ∈ Ioc (0 : ℝ) 1, ∃ w' ∈ J, ρ (w, s) = ρ (w', s')) ↔ 0 < s := by
    constructor
    · rintro ⟨s', hs', w', hw', heq⟩
      have hpair := hρpl.bijOn.injOn ⟨hwJ, hsIcc⟩
        (⟨hw', ⟨by linarith [hs'.1], hs'.2⟩⟩ :
          ((w', s') : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1) heq
      have hss : s = s' := congrArg Prod.snd hpair
      linarith [hs'.1]
    · intro hpos
      exact ⟨s, ⟨hpos, le_of_lt (lt_of_lt_of_le hws.2.2 hδ1)⟩, w, hwJ, rfl⟩
  rw [hRHS]
  rcases lt_trichotomy s 0 with hlt | heq | hgt
  · have hneg := hσm _ ⟨(w, s), ⟨hws.1, hws.2.1, hlt⟩, rfl⟩
    exact ⟨fun hcon => absurd hcon (by linarith), fun hcon => absurd hcon (by linarith)⟩
  · have hz : (G (ρ (w, s))).2 = 0 := by
      refine (hsign _ ⟨(w, s), hws, rfl⟩).mpr ?_
      rw [heq, hρ0 w hwJ]
      exact hwJ
    rw [hz, mul_zero]
    exact ⟨fun hcon => absurd hcon (lt_irrefl 0), fun hcon => absurd hcon (by linarith)⟩
  · exact ⟨fun _ => hgt, fun _ => hσp _ ⟨(w, s), ⟨hws.1, hgt, hws.2.2⟩, rfl⟩⟩

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

private theorem exists_marked_chart_pl_of_sheets (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c J τ) (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J)
    {e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hye : ⇑D a ∈ e₀.source)
    {A Bs : Set (EuclideanSpace ℝ (Fin 2))} (haA : a ∈ A) (hbB : τ a ∈ Bs)
    (hAP : A ⊆ D.domain ∩ ⇑D ⁻¹' e₀.source) (hBP : Bs ⊆ D.domain ∩ ⇑D ⁻¹' e₀.source)
    (hdisj : Disjoint A Bs) (hAn : A ∈ 𝓝[D.domain ∩ ⇑D ⁻¹' e₀.source] a)
    (hBn : Bs ∈ 𝓝[D.domain ∩ ⇑D ⁻¹' e₀.source] (τ a))
    (hplA : IsPLHomeomorphOn (⇑e₀ ∘ ⇑D) A ((⇑e₀ ∘ ⇑D) '' A))
    (hplB : IsPLHomeomorphOn (⇑e₀ ∘ ⇑D) Bs ((⇑e₀ ∘ ⇑D) '' Bs))
    (hcr : HasPLTwoSidedCrossingAt ((⇑e₀ ∘ ⇑D) '' A) ((⇑e₀ ∘ ⇑D) '' Bs) (e₀ (⇑D a)))
    (hfibnear : ∀ᶠ z in 𝓝 (e₀ (⇑D a)),
      (D.domain ∩ ⇑D ⁻¹' e₀.source) ∩ (⇑e₀ ∘ ⇑D) ⁻¹' {z} ⊆ A ∪ Bs) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ), hD.IsMarkedCrossingChartAt c J τ ρ a e ∧
      ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ),
        IsPLHomeomorphOn g g.source g.target ∧ e = e₀.trans g := by
  classical
  obtain ⟨hpre, hCpoly, hCint, hJC, hCnhds, hρpl, hρ0, hdpp, -, -, -, -, -⟩ := hρ
  obtain ⟨-, -, -, hτmaps, -, hτne, -, hτD, -⟩ := hτ
  have haC : a ∈ C := hJC ha
  have hτaJ : τ a ∈ J := hτmaps ha
  have hτaC : τ a ∈ C := hJC hτaJ
  have haD : a ∈ D.domain := interior_subset (hCint haC)
  have hDτ : ⇑D (τ a) = ⇑D a := hτD a ha
  have hDcontA : ContinuousAt (⇑D) a :=
    (D.continuousOn a haD).continuousAt (mem_interior_iff_mem_nhds.mp (hCint haC))
  have hDcontB : ContinuousAt (⇑D) (τ a) :=
    (D.continuousOn (τ a) (interior_subset (hCint hτaC))).continuousAt
      (mem_interior_iff_mem_nhds.mp (hCint hτaC))
  have hPnhdsA : (D.domain ∩ ⇑D ⁻¹' e₀.source) ∈ 𝓝 a :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hCint haC))
      (hDcontA (e₀.open_source.mem_nhds hye))
  have hPnhdsB : (D.domain ∩ ⇑D ⁻¹' e₀.source) ∈ 𝓝 (τ a) :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hCint hτaC))
      (hDcontB (by rw [hDτ]; exact e₀.open_source.mem_nhds hye))
  have hAnhds : A ∈ 𝓝 a := by
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hAn
    exact Filter.mem_of_superset (Filter.inter_mem hV hPnhdsA) hVsub
  have hBnhds : Bs ∈ 𝓝 (τ a) := by
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hBn
    exact Filter.mem_of_superset (Filter.inter_mem hV hPnhdsB) hVsub
  have hDinjA : InjOn (⇑D) A := fun x hx x' hx' hxx =>
    hplA.bijOn.injOn hx hx' (congrArg (⇑e₀) hxx)
  have hDinjB : InjOn (⇑D) Bs := fun x hx x' hx' hxx =>
    hplB.bijOn.injOn hx hx' (congrArg (⇑e₀) hxx)
  obtain ⟨U, V, hmap, L, hU, hV, hyU, hh, hhy, hnear⟩ := hcr.exists_linearEquiv_normalForm
  have hN : {z | z ∈ U ∧ ((z ∈ (⇑e₀ ∘ ⇑D) '' A ↔ (L (hmap z)).2.2 = 0) ∧
      (z ∈ (⇑e₀ ∘ ⇑D) '' Bs ↔ (L (hmap z)).2.1 = 0)) ∧
      (D.domain ∩ ⇑D ⁻¹' e₀.source) ∩ (⇑e₀ ∘ ⇑D) ⁻¹' {z} ⊆ A ∪ Bs} ∈ 𝓝 (e₀ (⇑D a)) := by
    filter_upwards [hU.mem_nhds hyU, hnear, hfibnear] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨O₁, hO₁sub, hO₁open, hyO₁⟩ := mem_nhds_iff.mp hN
  have hO₁U : O₁ ⊆ U := fun z hz => (hO₁sub hz).1
  have hOzopen : IsOpen (e₀.source ∩ ⇑e₀ ⁻¹' O₁) :=
    e₀.continuousOn.isOpen_inter_preimage e₀.open_source hO₁open
  have hyOz : ⇑D a ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := ⟨hye, hyO₁⟩
  have himA : ∀ z ∈ e₀.source, (z ∈ ⇑D '' A ↔ ⇑e₀ z ∈ (⇑e₀ ∘ ⇑D) '' A) := by
    intro z hz
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x, hx, e₀.injOn (hAP hx).2 hz hxz⟩
  have himB : ∀ z ∈ e₀.source, (z ∈ ⇑D '' Bs ↔ ⇑e₀ z ∈ (⇑e₀ ∘ ⇑D) '' Bs) := by
    intro z hz
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x, hx, e₀.injOn (hBP hx).2 hz hxz⟩
  have hsheetA : ∀ z ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁,
      (z ∈ ⇑D '' A ↔ (L (hmap (⇑e₀ z))).2.2 = 0) := fun z hz =>
    (himA z hz.1).trans (hO₁sub hz.2).2.1.1
  have hsheetB : ∀ z ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁,
      (z ∈ ⇑D '' Bs ↔ (L (hmap (⇑e₀ z))).2.1 = 0) := fun z hz =>
    (himB z hz.1).trans (hO₁sub hz.2).2.1.2
  have hfibz : ∀ z ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁, ∀ x ∈ D.domain, ⇑D x = z → x ∈ A ∪ Bs := by
    intro z hz x hx hxz
    refine (hO₁sub hz.2).2.2 ⟨⟨hx, ?_⟩, ?_⟩
    · change ⇑D x ∈ e₀.source
      rw [hxz]
      exact hz.1
    · change ⇑e₀ (⇑D x) = ⇑e₀ z
      rw [hxz]
  have hφ₀ : IsPLHomeomorphOn ((fun w => L w) ∘ hmap) U ((fun w => L w) '' V) :=
    hh.trans (isPLHomeomorphOn_linearEquiv L hV)
  have hOaN : A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁) ∈ 𝓝 a :=
    Filter.inter_mem hAnhds (hDcontA (hOzopen.mem_nhds hyOz))
  have hObN : Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁) ∈ 𝓝 (τ a) :=
    Filter.inter_mem hBnhds (hDcontB (by rw [hDτ]; exact hOzopen.mem_nhds hyOz))
  have hOaA : interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)) ⊆ A := fun x hx =>
    (interior_subset hx).1
  have hObB : interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)) ⊆ Bs := fun x hx =>
    (interior_subset hx).1
  have hOaZ : ∀ x ∈ interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)),
      ⇑D x ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := fun x hx => (interior_subset hx).2
  have hObZ : ∀ x ∈ interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)),
      ⇑D x ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := fun x hx => (interior_subset hx).2
  have hcompA : ContinuousOn (fun x => L (hmap (⇑e₀ (⇑D x))))
      (interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) := by
    have h1 : ContinuousOn (⇑D) (interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) :=
      D.continuousOn.mono fun x hx => (hAP (hOaA hx)).1
    have h2 : ContinuousOn (fun x => ⇑e₀ (⇑D x))
        (interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) :=
      e₀.continuousOn.comp h1 fun x hx => (hOaZ x hx).1
    exact hφ₀.isPiecewiseAffineOn.continuousOn.comp h2 fun x hx => hO₁U (hOaZ x hx).2
  have hcompB : ContinuousOn (fun x => L (hmap (⇑e₀ (⇑D x))))
      (interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) := by
    have h1 : ContinuousOn (⇑D) (interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) :=
      D.continuousOn.mono fun x hx => (hBP (hObB hx)).1
    have h2 : ContinuousOn (fun x => ⇑e₀ (⇑D x))
        (interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) :=
      e₀.continuousOn.comp h1 fun x hx => (hObZ x hx).1
    exact hφ₀.isPiecewiseAffineOn.continuousOn.comp h2 fun x hx => hO₁U (hObZ x hx).2
  have hinjcore : ∀ x x' : EuclideanSpace ℝ (Fin 2), ⇑D x ∈ e₀.source → ⇑D x' ∈ e₀.source →
      ⇑e₀ (⇑D x) ∈ U → ⇑e₀ (⇑D x') ∈ U →
      L (hmap (⇑e₀ (⇑D x))) = L (hmap (⇑e₀ (⇑D x'))) → ⇑D x = ⇑D x' := by
    intro x x' hx hx' hxU hx'U heq
    exact e₀.injOn hx hx' (hh.bijOn.injOn hxU hx'U (L.injective heq))
  have hGinjA : InjOn (fun x => ((L (hmap (⇑e₀ (⇑D x)))).1, (L (hmap (⇑e₀ (⇑D x)))).2.1))
      (interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) := by
    intro x hx x' hx' hGeq
    have h22 : (L (hmap (⇑e₀ (⇑D x)))).2.2 = 0 := (hsheetA _ (hOaZ x hx)).mp ⟨x, hOaA hx, rfl⟩
    have h22' : (L (hmap (⇑e₀ (⇑D x')))).2.2 = 0 :=
      (hsheetA _ (hOaZ x' hx')).mp ⟨x', hOaA hx', rfl⟩
    have hGeq' : ((L (hmap (⇑e₀ (⇑D x)))).1, (L (hmap (⇑e₀ (⇑D x)))).2.1) =
        ((L (hmap (⇑e₀ (⇑D x')))).1, (L (hmap (⇑e₀ (⇑D x')))).2.1) := hGeq
    rw [Prod.mk.injEq] at hGeq'
    have heq : L (hmap (⇑e₀ (⇑D x))) = L (hmap (⇑e₀ (⇑D x'))) := by
      simp only [Prod.ext_iff]
      exact ⟨hGeq'.1, hGeq'.2, h22.trans h22'.symm⟩
    exact hDinjA (hOaA hx) (hOaA hx') (hinjcore x x' (hOaZ x hx).1 (hOaZ x' hx').1
      (hO₁U (hOaZ x hx).2) (hO₁U (hOaZ x' hx').2) heq)
  have hGinjB : InjOn (fun x => ((L (hmap (⇑e₀ (⇑D x)))).1, (L (hmap (⇑e₀ (⇑D x)))).2.2))
      (interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁))) := by
    intro x hx x' hx' hGeq
    have h21 : (L (hmap (⇑e₀ (⇑D x)))).2.1 = 0 := (hsheetB _ (hObZ x hx)).mp ⟨x, hObB hx, rfl⟩
    have h21' : (L (hmap (⇑e₀ (⇑D x')))).2.1 = 0 :=
      (hsheetB _ (hObZ x' hx')).mp ⟨x', hObB hx', rfl⟩
    have hGeq' : ((L (hmap (⇑e₀ (⇑D x)))).1, (L (hmap (⇑e₀ (⇑D x)))).2.2) =
        ((L (hmap (⇑e₀ (⇑D x')))).1, (L (hmap (⇑e₀ (⇑D x')))).2.2) := hGeq
    rw [Prod.mk.injEq] at hGeq'
    have heq : L (hmap (⇑e₀ (⇑D x))) = L (hmap (⇑e₀ (⇑D x'))) := by
      simp only [Prod.ext_iff]
      exact ⟨hGeq'.1, h21.trans h21'.symm, hGeq'.2⟩
    exact hDinjB (hObB hx) (hObB hx') (hinjcore x x' (hObZ x hx).1 (hObZ x' hx').1
      (hO₁U (hObZ x hx).2) (hO₁U (hObZ x' hx').2) heq)
  have hGzeroA : ∀ x ∈ C ∩ interior (A ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)),
      ((L (hmap (⇑e₀ (⇑D x)))).2.1 = 0 ↔ x ∈ J) := by
    intro x hx
    have hxA : x ∈ A := hOaA hx.2
    have hxz : ⇑D x ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := hOaZ x hx.2
    constructor
    · intro hzero
      obtain ⟨x', hx'B, hx'eq⟩ := (hsheetB _ hxz).mpr hzero
      have hne : x ≠ x' := fun hxx => Set.disjoint_left.mp hdisj hxA (hxx ▸ hx'B)
      have hdp : x ∈ doublePointPreimage (⇑D) D.domain :=
        ⟨(hAP hxA).1, x, (hAP hxA).1, x', (hBP hx'B).1, hne, rfl, hx'eq⟩
      exact hdpp.subset ⟨hdp, hx.1⟩
    · intro hxJ
      have hτx : τ x ∈ J := hτmaps hxJ
      have hτxD : τ x ∈ D.domain := interior_subset (hCint (hJC hτx))
      have hτxeq : ⇑D (τ x) = ⇑D x := hτD x hxJ
      rcases hfibz (⇑D x) hxz (τ x) hτxD hτxeq with hin | hin
      · exact absurd (hDinjA hin hxA hτxeq) (hτne x hxJ)
      · exact (hsheetB _ hxz).mp ⟨τ x, hin, hτxeq⟩
  have hGzeroB : ∀ x ∈ C ∩ interior (Bs ∩ ⇑D ⁻¹' (e₀.source ∩ ⇑e₀ ⁻¹' O₁)),
      ((L (hmap (⇑e₀ (⇑D x)))).2.2 = 0 ↔ x ∈ J) := by
    intro x hx
    have hxB : x ∈ Bs := hObB hx.2
    have hxz : ⇑D x ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := hObZ x hx.2
    constructor
    · intro hzero
      obtain ⟨x', hx'A, hx'eq⟩ := (hsheetA _ hxz).mpr hzero
      have hne : x ≠ x' := fun hxx => Set.disjoint_left.mp hdisj (hxx ▸ hx'A) hxB
      have hdp : x ∈ doublePointPreimage (⇑D) D.domain :=
        ⟨(hBP hxB).1, x, (hBP hxB).1, x', (hAP hx'A).1, hne, rfl, hx'eq⟩
      exact hdpp.subset ⟨hdp, hx.1⟩
    · intro hxJ
      have hτx : τ x ∈ J := hτmaps hxJ
      have hτxD : τ x ∈ D.domain := interior_subset (hCint (hJC hτx))
      have hτxeq : ⇑D (τ x) = ⇑D x := hτD x hxJ
      rcases hfibz (⇑D x) hxz (τ x) hτxD hτxeq with hin | hin
      · exact (hsheetA _ hxz).mp ⟨τ x, hin, hτxeq⟩
      · exact absurd (hDinjB hin hxB hτxeq) (hτne x hxJ)
  obtain ⟨Pa, σa, hσa, hPaopen, haPa, hPasub, hPasign⟩ :=
    exists_collar_half_sign hCpoly hρpl hρ0 ha (hCnhds a ha) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hOaN) (hcompA.fst.prodMk hcompA.snd.fst) hGinjA hGzeroA
  obtain ⟨Pb, σb, hσb, hPbopen, hbPb, hPbsub, hPbsign⟩ :=
    exists_collar_half_sign hCpoly hρpl hρ0 hτaJ (hCnhds (τ a) hτaJ) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hObN) (hcompB.fst.prodMk hcompB.snd.snd) hGinjB hGzeroB
  have hPaA : Pa ⊆ A := fun x hx => hOaA (hPasub hx).2
  have hPbB : Pb ⊆ Bs := fun x hx => hObB (hPbsub hx).2
  obtain ⟨L', hL'eq⟩ : ∃ L' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × ℝ × ℝ,
      ∀ w, L' w = ((L w).1, σa * (L w).2.1, σb * (L w).2.2) :=
    ⟨L.trans (signScale σa σb hσa hσb), fun w => by
      rw [LinearEquiv.trans_apply, signScale_apply]⟩
  have hL'21 : ∀ w, (L' w).2.1 = σa * (L w).2.1 := fun w => by rw [hL'eq]
  have hL'22 : ∀ w, (L' w).2.2 = σb * (L w).2.2 := fun w => by rw [hL'eq]
  have hφ' : IsPLHomeomorphOn ((fun w => L' w) ∘ hmap) U ((fun w => L' w) '' V) :=
    hh.trans (isPLHomeomorphOn_linearEquiv L' hV)
  have hL'V : IsOpen ((fun w => L' w) '' V) :=
    L'.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have himgopen : IsOpen (((fun w => L' w) ∘ hmap) '' O₁) :=
    hφ'.isOpen_image_of_isOpen hL'V hO₁open hO₁U
  let g := (hφ'.restrict_isOpen hO₁open hO₁U himgopen).toOpenPartialHomeomorph
    hO₁open himgopen
  have hg : IsPLHomeomorphOn g g.source g.target :=
    hφ'.restrict_isOpen hO₁open hO₁U himgopen
  let e := e₀.trans g
  have hesrc : e.source = e₀.source ∩ ⇑e₀ ⁻¹' O₁ := OpenPartialHomeomorph.trans_source e₀ g
  have heapp : ∀ z, e z = L' (hmap (⇑e₀ z)) := fun _ => rfl
  have hyE : ⇑D a ∈ e.source := by
    rw [hesrc]
    exact hyOz
  have hzeroE : e (⇑D a) = 0 := by
    rw [heapp, hhy, map_zero]
  have hsheetA' : ∀ z ∈ e.source, (z ∈ ⇑D '' A ↔ (e z).2.2 = 0) := by
    intro z hz
    rw [hesrc] at hz
    rw [heapp, hL'22, mul_eq_zero]
    simp only [hσb, false_or]
    exact hsheetA z hz
  have hsheetB' : ∀ z ∈ e.source, (z ∈ ⇑D '' Bs ↔ (e z).2.1 = 0) := by
    intro z hz
    rw [hesrc] at hz
    rw [heapp, hL'21, mul_eq_zero]
    simp only [hσa, false_or]
    exact hsheetB z hz
  have hpair : ∀ z : M, ((e z).2 = 0 ↔ ((e z).2.1 = 0 ∧ (e z).2.2 = 0)) := by
    intro z
    constructor
    · intro hz
      exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    · rintro ⟨h1, h2⟩
      have hh2 : ((e z).2.1, (e z).2.2) = ((0 : ℝ), (0 : ℝ)) := by rw [h1, h2]
      exact hh2
  obtain ⟨O₂, hO₂open, hO₂mem, hO₂sub⟩ := exists_isOpen_image_inter_subset_image
    hplA.bijOn.injOn hplA.isPiecewiseAffineOn_invFunOn.continuousOn haA
    (hPaopen.mem_nhds haPa)
  obtain ⟨O₃, hO₃open, hO₃mem, hO₃sub⟩ := exists_isOpen_image_inter_subset_image
    hplB.bijOn.injOn hplB.isPiecewiseAffineOn_invFunOn.continuousOn hbB
    (hPbopen.mem_nhds hbPb)
  have hO₃mem' : ⇑e₀ (⇑D a) ∈ O₃ := by
    have h := hO₃mem
    rw [Function.comp_apply, hDτ] at h
    exact h
  have hNopen : IsOpen (e.source ∩ (e₀.source ∩ ⇑e₀ ⁻¹' (O₂ ∩ O₃))) :=
    e.open_source.inter
      (e₀.continuousOn.isOpen_inter_preimage e₀.open_source (hO₂open.inter hO₃open))
  have hNmem : ⇑D a ∈ e.source ∩ (e₀.source ∩ ⇑e₀ ⁻¹' (O₂ ∩ O₃)) :=
    ⟨hyE, hye, hO₂mem, hO₃mem'⟩
  have hshrinkA : ∀ z ∈ e.source ∩ (e₀.source ∩ ⇑e₀ ⁻¹' (O₂ ∩ O₃)),
      z ∈ ⇑D '' A → z ∈ ⇑D '' Pa := by
    rintro z hz ⟨x, hxA, rfl⟩
    obtain ⟨x', hx'Pa, hx'eq⟩ := hO₂sub ⟨⟨x, hxA, rfl⟩, hz.2.2.1⟩
    exact ⟨x', hx'Pa, e₀.injOn (hAP (hPaA hx'Pa)).2 (hAP hxA).2 hx'eq⟩
  have hshrinkB : ∀ z ∈ e.source ∩ (e₀.source ∩ ⇑e₀ ⁻¹' (O₂ ∩ O₃)),
      z ∈ ⇑D '' Bs → z ∈ ⇑D '' Pb := by
    rintro z hz ⟨x, hxB, rfl⟩
    obtain ⟨x', hx'Pb, hx'eq⟩ := hO₃sub ⟨⟨x, hxB, rfl⟩, hz.2.2.2⟩
    exact ⟨x', hx'Pb, e₀.injOn (hBP (hPbB hx'Pb)).2 (hBP hxB).2 hx'eq⟩
  have hevA : ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' Pa ↔ (e z).2.2 = 0 := by
    filter_upwards [hNopen.mem_nhds hNmem] with z hz
    rw [← hsheetA' z hz.1]
    exact ⟨fun hzz => image_mono hPaA hzz, hshrinkA z hz⟩
  have hevB : ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' Pb ↔ (e z).2.1 = 0 := by
    filter_upwards [hNopen.mem_nhds hNmem] with z hz
    rw [← hsheetB' z hz.1]
    exact ⟨fun hzz => image_mono hPbB hzz, hshrinkB z hz⟩
  have hevC : ∀ᶠ z in 𝓝 (⇑D a), z ∈ hD.singularSet.branchCarrier c ↔ (e z).2 = 0 := by
    filter_upwards [hNopen.mem_nhds hNmem] with z hz
    rw [hpair z, ← hsheetB' z hz.1, ← hsheetA' z hz.1]
    have hzsrc : z ∈ e₀.source ∩ ⇑e₀ ⁻¹' O₁ := by
      rw [← hesrc]
      exact hz.1
    constructor
    · intro hzc
      obtain ⟨x, hxdom, x', hx'dom, hne, hxz, hx'z⟩ :=
        hD.singularSet.branchCarrier_subset_doublePointSet c hzc
      rcases hfibz z hzsrc x hxdom hxz with h1 | h1
      · rcases hfibz z hzsrc x' hx'dom hx'z with h2 | h2
        · exact absurd (hDinjA h1 h2 (hxz.trans hx'z.symm)) hne
        · exact ⟨⟨x', h2, hx'z⟩, ⟨x, h1, hxz⟩⟩
      · rcases hfibz z hzsrc x' hx'dom hx'z with h2 | h2
        · exact ⟨⟨x, h1, hxz⟩, ⟨x', h2, hx'z⟩⟩
        · exact absurd (hDinjB h1 h2 (hxz.trans hx'z.symm)) hne
    · rintro ⟨hzB, hzA⟩
      obtain ⟨x, hxPa, hxz⟩ := hshrinkA z hz hzA
      obtain ⟨x', hx'Pb, hx'z⟩ := hshrinkB z hz hzB
      have hne : x ≠ x' := fun hxx =>
        Set.disjoint_left.mp (hdisj.mono hPaA hPbB) hxPa (hxx ▸ hx'Pb)
      have hxdom : x ∈ D.domain := (hAP (hPaA hxPa)).1
      have hx'dom : x' ∈ D.domain := (hBP (hPbB hx'Pb)).1
      have hdp : x ∈ doublePointPreimage (⇑D) D.domain :=
        ⟨hxdom, x, hxdom, x', hx'dom, hne, rfl, hx'z.trans hxz.symm⟩
      have hxJ : x ∈ J := hdpp.subset ⟨hdp, (hPasub hxPa).1⟩
      have hxpre : x ∈ hD.branchPreimage c := by
        rw [hpre]
        exact hxJ
      rw [← hxz]
      exact hxpre.2
  refine ⟨e, ?_, g, hg, rfl⟩
  refine ⟨ha, hyE, hzeroE, Pa, Pb, haPa, hbPb, hdisj.mono hPaA hPbB,
    fun x hx => (hAP (hPaA hx)).1, fun x hx => (hBP (hPbB hx)).1,
    hPaopen.mem_nhds haPa, hPbopen.mem_nhds hbPb, hDinjA.mono hPaA, hDinjB.mono hPbB,
    fun x hx => ?_, fun x hx => ?_, hevA, hevB, hevC, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hesrc]
    exact hOaZ x (hPasub hx).2
  · rw [hesrc]
    exact hObZ x (hPbsub hx).2
  · rw [heapp, hL'21]
    exact hPasign x hx
  · rw [heapp, hL'22]
    exact hPbsign x hx

theorem exists_markedCrossingChartAt_with_pl_transition (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c J τ) (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ), hD.IsMarkedCrossingChartAt c J τ ρ a e ∧
      ∃ e₀ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M,
        ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ),
          IsPLHomeomorphOn g g.source g.target ∧ e = e₀.trans g := by
  classical
  obtain ⟨hpre, -, hCint, hJC, -, -, -, -, -, -, -, -, -⟩ := id hρ
  obtain ⟨-, -, -, hτmaps, -, hτne, -, hτD, -⟩ := id hτ
  have haD : a ∈ D.domain := interior_subset (hCint (hJC ha))
  have hτaD : τ a ∈ D.domain := interior_subset (hCint (hJC (hτmaps ha)))
  have hapre : a ∈ hD.branchPreimage c := by
    rw [hpre]
    exact ha
  have hyBd : ⇑D a ∉ BdM := Set.disjoint_left.mp
    (hD.singularSet.branchCarrier_disjoint_boundary_of_not_isBoundaryBranch hc) hapre.2
  have hyDouble : ⇑D a ∈ doublePointSet (⇑D) D.domain :=
    hD.singularSet.branchCarrier_subset_doublePointSet c hapre.2
  obtain ⟨e₀, he₀, hye, hcross⟩ :=
    hD.hasPLTwoSidedDoubleCrossingAt_of_notMem_boundary hyDouble hyBd
  suffices ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ),
      hD.IsMarkedCrossingChartAt c J τ ρ a e ∧
        ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ),
          IsPLHomeomorphOn g g.source g.target ∧ e = e₀.trans g by
    obtain ⟨e, he, g, hg, heq⟩ := this
    exact ⟨e, he, e₀, he₀, g, hg, heq⟩
  obtain ⟨p, q, A, Bs, hpA, hqB, hfp, hfq, hAP, hBP, hdisj, hAn, hBn, hplA, hplB, hcr,
    hfibn⟩ := hcross
  have hfib : D.domain ∩ ⇑D ⁻¹' {⇑D a} = {a, τ a} := by
    refine ((Set.toFinite ({a, τ a} : Set (EuclideanSpace ℝ (Fin 2)))).eq_of_subset_of_encard_le
      ?_ ?_).symm
    · rintro x (rfl | rfl)
      · exact ⟨haD, rfl⟩
      · exact ⟨hτaD, hτD a ha⟩
    · rw [Set.encard_pair (Ne.symm (hτne a ha))]
      exact hD.fiber_le_two _
  have hDp : ⇑D p = ⇑D a := e₀.injOn (hAP hpA).2 hye hfp
  have hDq : ⇑D q = ⇑D a := e₀.injOn (hBP hqB).2 hye hfq
  have hpmem : p ∈ ({a, τ a} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hfib]
    exact ⟨(hAP hpA).1, hDp⟩
  have hqmem : q ∈ ({a, τ a} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hfib]
    exact ⟨(hBP hqB).1, hDq⟩
  have hpq : p ≠ q := fun hh => Set.disjoint_left.mp hdisj hpA (hh ▸ hqB)
  rcases hpmem with hp | hp
  · subst hp
    rcases hqmem with hq | hq
    · exact absurd hq.symm hpq
    · subst hq
      exact hD.exists_marked_chart_pl_of_sheets hτ hρ ha hye hpA hqB hAP hBP hdisj
        hAn hBn hplA hplB hcr hfibn
  · subst hp
    rcases hqmem with hq | hq
    · subst hq
      refine hD.exists_marked_chart_pl_of_sheets hτ hρ ha hye hqB hpA hBP hAP
        hdisj.symm hBn hAn hplB hplA (hasPLTwoSidedCrossingAt_comm hcr) ?_
      filter_upwards [hfibn] with z hz
      rw [Set.union_comm]
      exact hz
    · exact absurd hq.symm hpq

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchChartPL.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartTransitionRealisation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.restrict_preimage_isOpen {f : E → F} {P : Set E} {Q O : Set F}
    (hf : IsPLHomeomorphOn f P Q) (hP : IsOpen P) (hO : IsOpen O) :
    IsPLHomeomorphOn f (P ∩ f ⁻¹' O) (Q ∩ O) := by
  have hsub : P ∩ f ⁻¹' O ⊆ P := inter_subset_left
  have hP' : IsOpen (P ∩ f ⁻¹' O) :=
    hf.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hP hO
  have hbij : BijOn f (P ∩ f ⁻¹' O) (Q ∩ O) := by
    refine ⟨fun x hx => ⟨hf.bijOn.mapsTo hx.1, hx.2⟩, hf.bijOn.injOn.mono hsub, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hf.bijOn.surjOn hy.1
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    change f x ∈ O
    rw [hxy]
    exact hy.2
  have hpa : IsPiecewiseAffineOn (Function.invFunOn f P) (Q ∩ O) :=
    fun y hy => (hf.isPiecewiseAffineOn_invFunOn y hy.1).inter_of_mem_nhds (hO.mem_nhds hy.2)
  refine ⟨hbij, hf.isPiecewiseAffineOn.mono hP' hsub, hpa.congr fun y hy => ?_⟩
  exact hf.bijOn.injOn (hbij.surjOn.mapsTo_invFunOn hy).1
    (hf.bijOn.surjOn.mapsTo_invFunOn hy.1)
    ((hbij.invOn_invFunOn.2 hy).trans (hf.bijOn.invOn_invFunOn.2 hy.1).symm)

open Classical in
theorem exists_isPLHomeomorphOn_val_symm_of_pl_transition
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {e : OpenPartialHomeomorph L.space (EuclideanSpace ℝ (Fin 3))},
      e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space →
      ∀ (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) F),
        IsPLHomeomorphOn g g.source g.target →
        ∃ Ω : Set E, IsOpen Ω ∧ Subtype.val ⁻¹' Ω = (e.trans g).source ∧
          IsPLHomeomorphOn (fun x => ((e.trans g).symm x : E)) (e.trans g).target
            (L.space ∩ Ω) := by
  let _ := combinatorialChartedSpace L hL
  have _ : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro e he g hg
  have hemax : e ∈ (plGroupoid 3).maximalAtlas L.space :=
    StructureGroupoid.subset_maximalAtlas _ he
  let U := e.target ∩ g.source
  have hU : IsOpen U := e.open_target.inter g.open_source
  obtain ⟨Ω, hΩ, hΩeq, heU⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_mem_maximalAtlas L hL hemax hU inter_subset_left
  have hginv : IsPLHomeomorphOn g.symm g.target g.source := by
    apply hg.symm.congr
    intro x hx
    exact g.injOn (g.map_target hx) (hg.bijOn.surjOn.mapsTo_invFunOn hx)
      ((g.right_inv hx).trans (hg.bijOn.invOn_invFunOn.2 hx).symm)
  have htarget : (e.trans g).target ⊆ g.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_subset_left
  have himage : g.symm '' (e.trans g).target = U := by
    rw [OpenPartialHomeomorph.trans_target]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.2, g.map_target hy.1⟩
    · intro hx
      refine ⟨g x, ⟨g.map_source hx.2, ?_⟩, g.left_inv hx.2⟩
      change g.symm (g x) ∈ e.target
      rw [g.left_inv hx.2]
      exact hx.1
  have hgU : IsPLHomeomorphOn g.symm (e.trans g).target U := by
    have h := hginv.restrict_isOpen (e.trans g).open_target htarget
      (by rw [himage]; exact hU)
    rwa [himage] at h
  refine ⟨Ω, hΩ, ?_, ?_⟩
  · rw [hΩeq, OpenPartialHomeomorph.trans_source]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_target hy.1, ?_⟩
      change e (e.symm y) ∈ g.source
      rw [e.right_inv hy.1]
      exact hy.2
    · intro hx
      exact ⟨e x, ⟨e.map_source hx.1, hx.2⟩, e.left_inv hx.1⟩
  · exact hgU.trans heU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartTransitionRealisation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceCharts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_marked_branchSurface_disks
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}
      (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch},
      ¬hD.singularSet.IsBoundaryBranch c →
      ∀ {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
        {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)},
        hD.IsBranchDeckInvolution c J τ → hD.IsTwoSidedBranchCollar c J Q C ρ →
        ∀ a ∈ J,
          ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω W : Set E)
            (A : Bool → Set (EuclideanSpace ℝ (Fin 2)))
            (P : Fin 4 → Set E) (q : Fin 4 → (Fin 3 → ℝ) → E),
            IsOpen V ∧ IsOpen Ω ∧ IsOpen W ∧ ((D a : L.space) : E) ∈ W ∧ W ⊆ Ω ∧
            IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧
            (∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
            (∀ p ∈ V,
              ψ p ∈ Subtype.val '' hD.singularSet.branchCarrier c ↔ p.1 = 0) ∧
            (∀ b, IsCompact (A b) ∧ A b ⊆ C ∧ InjOn D (A b)) ∧ Disjoint (A false) (A true) ∧
            a ∈ A false ∧ τ a ∈ A true ∧
            (∀ x ∈ D.domain, ((D x : L.space) : E) ∈ W → x ∈ A false ∪ A true) ∧
            (∀ b, ∀ y ∈ hD.singularSet.branchCarrier c,
              (y : E) ∈ W → y ∈ D '' (A b ∩ J)) ∧
            (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i) ∧
              P i ⊆ L.space ∩ Subtype.val '' (D '' D.domain)) ∧
            (∀ x ∈ L.space ∩ W, ∀ i,
              x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i) ∧
            (∀ x ∈ L.space ∩ W, ∀ i,
              x ∈ P i ↔ x ∈ (Subtype.val ∘ D) ''
                (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) ∧
            ∀ x ∈ L.space ∩ W, ∀ i,
              x ∈ q i '' stdSimplexBoundary 2 ↔
                x ∈ Subtype.val '' hD.singularSet.branchCarrier c := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B hD c hc J Q C τ ρ hτ hρ a ha
  obtain ⟨e, he, e₀, he₀, g, hg, heq⟩ :=
    hD.exists_markedCrossingChartAt_with_pl_transition hc hτ hρ ha
  obtain ⟨Ω₀, hΩ₀, hΩ₀eq, hφ⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_pl_transition L hL he₀ g hg
  rw [← heq] at hΩ₀eq hφ
  obtain ⟨A₀, A₁, U, hA₀, hA₁, hA₀C, hA₁C, hAA, haA₀, hτaA₁, hinj₀, hinj₁,
    hU, haU, hUe, hpre, hread₀, hread₁, hreadΓ, hpos₀, hpos₁⟩ :=
      hD.exists_compact_source_sheets_of_markedCrossingChart hτ hρ he
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  let A : Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun b => if b then A₁ else A₀
  have hAC : ∀ b, A b ⊆ C := by intro b; cases b <;> assumption
  have hAdom : ∀ b, A b ⊆ D.domain := fun b => (hAC b).trans (hρ.2.2.1.trans interior_subset)
  let Z := e.target ∩ (fun z => (e.symm z : E)) ⁻¹' O
  have hZ : IsOpen Z :=
    hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage e.open_target hO
  have hφZ : IsPLHomeomorphOn (fun z => (e.symm z : E)) Z (L.space ∩ (Ω₀ ∩ O)) := by
    simpa only [inter_assoc] using hφ.restrict_preimage_isOpen e.open_target hO
  obtain ⟨hV, hnormal⟩ := isPLHomeomorphOn_linearEquiv_image crossNormalFormEquiv hZ
  let V := crossNormalFormEquiv '' Z
  have hninv : IsPLHomeomorphOn crossNormalFormEquiv.symm V Z := by
    apply hnormal.symm.congr
    intro p hp
    apply crossNormalFormEquiv.injective
    exact (crossNormalFormEquiv.apply_symm_apply p).trans
      (hnormal.bijOn.invOn_invFunOn.2 hp).symm
  let ψ : (ℝ × ℝ) × ℝ → E := fun p => (e.symm (crossNormalFormEquiv.symm p) : E)
  have hψ : IsPLHomeomorphOn ψ V (L.space ∩ (Ω₀ ∩ O)) := hninv.trans hφZ
  have hpZ : ∀ p ∈ V, crossNormalFormEquiv.symm p ∈ Z := fun p hp => hninv.bijOn.mapsTo hp
  have hyU : ∀ p ∈ V, e.symm (crossNormalFormEquiv.symm p) ∈ U := by
    intro p hp
    rw [← hOU]
    exact (hpZ p hp).2
  have hnormalE : ∀ p ∈ V, crossNormalFormEquiv (e (e.symm (crossNormalFormEquiv.symm p))) = p := by
    intro p hp
    rw [e.right_inv (hpZ p hp).1, crossNormalFormEquiv.apply_symm_apply]
  have hF : ∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes := by
    intro p hp
    change (e.symm (crossNormalFormEquiv.symm p) : E) ∈ Subtype.val '' (D '' D.domain) ↔ _
    rw [Subtype.val_injective.mem_set_image]
    have hunion : ∀ y ∈ U, y ∈ D '' D.domain ↔ y ∈ D '' A₀ ∪ D '' A₁ := by
      intro y hy
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hpre x hx hy with hxA | hxA
        · exact Or.inl ⟨x, interior_subset hxA, rfl⟩
        · exact Or.inr ⟨x, interior_subset hxA, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, hAdom false hx, rfl⟩
        · exact ⟨x, hAdom true hx, rfl⟩
    rw [hunion _ (hyU p hp), mem_union, hread₀ _ (hyU p hp), hread₁ _ (hyU p hp),
      e.right_inv (hpZ p hp).1]
    exact or_comm
  have hΓ : ∀ p ∈ V, ψ p ∈ Subtype.val '' hD.singularSet.branchCarrier c ↔ p.1 = 0 := by
    intro p hp
    change (e.symm (crossNormalFormEquiv.symm p) : E) ∈ Subtype.val '' _ ↔ _
    rw [Subtype.val_injective.mem_set_image, hreadΓ _ (hyU p hp), e.right_inv (hpZ p hp).1]
    rfl
  have haΩ : ((D a : L.space) : E) ∈ L.space ∩ (Ω₀ ∩ O) := by
    refine ⟨(D a).2, ?_, ?_⟩
    · change D a ∈ Subtype.val ⁻¹' Ω₀
      rw [hΩ₀eq]
      exact he.2.1
    · change D a ∈ Subtype.val ⁻¹' O
      rwa [hOU]
  have haΓ : ((D a : L.space) : E) ∈ Subtype.val '' hD.singularSet.branchCarrier c :=
    ⟨D a, (show a ∈ hD.branchPreimage c from hτ.1.symm ▸ ha).2, rfl⟩
  obtain ⟨W, P, q, hW, haW, hWΩ, hq, hP, hread, hbd⟩ :=
    hψ.exists_crossHalfPlane_disks hV (hΩ₀.inter hO) hF hΓ haΩ haΓ
  have hWU : ∀ y : L.space, (y : E) ∈ W → y ∈ U := by
    intro y hy
    rw [← hOU]
    exact (hWΩ hy).2
  refine ⟨ψ, V, Ω₀ ∩ O, W, A, P, q, hV, hΩ₀.inter hO, hW, haW, hWΩ, hψ, hF, hΓ,
    ?_, hAA, interior_subset haA₀, interior_subset hτaA₁, ?_, ?_,
    fun i => ⟨hq i, hP i⟩, hread, ?_, hbd⟩
  · intro b
    cases b
    · exact ⟨hA₀, hA₀C, hinj₀⟩
    · exact ⟨hA₁, hA₁C, hinj₁⟩
  · intro x hx hxW
    exact (hpre x hx (hWU _ hxW)).elim (fun h => Or.inl (interior_subset h))
      (fun h => Or.inr (interior_subset h))
  · intro b y hy hyW
    have hey : (e y).2 = 0 := (hreadΓ y (hWU y hyW)).mp hy
    have hyA : y ∈ D '' A b := by
      cases b
      · exact (hread₀ y (hWU y hyW)).mpr (congrArg Prod.snd hey)
      · exact (hread₁ y (hWU y hyW)).mpr (congrArg Prod.fst hey)
    obtain ⟨x, hx, hxy⟩ := hyA
    refine ⟨x, ⟨hx, hτ.1 ▸ (show x ∈ hD.branchPreimage c from ⟨hAdom b hx, ?_⟩)⟩, hxy⟩
    change D x ∈ hD.singularSet.branchCarrier c
    rwa [hxy]
  · intro x hx i
    obtain ⟨p, hp, hpx⟩ := hψ.bijOn.surjOn ⟨hx.1, hWΩ hx.2⟩
    have hquarter := hD.mem_source_quarter_iff_crossHalfPlane hρ hAC
      (fun b y hy => by cases b <;> first | exact hread₀ y hy | exact hread₁ y hy)
      hreadΓ (fun b y hy => by cases b <;> first | exact hpos₀ y hy | exact hpos₁ y hy)
      i (hyU p hp)
    rw [hnormalE p hp] at hquarter
    rw [hread x hx i, ← hpx, hψ.bijOn.invOn_invFunOn.1 hp]
    have himage : ψ p ∈ (Subtype.val ∘ D) ''
        (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) ↔
        e.symm (crossNormalFormEquiv.symm p) ∈ D ''
          (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) := by
      rw [image_comp, Subtype.val_injective.mem_set_image]
    exact hquarter.symm.trans himage.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_subdivision_marked_branchSurface_disks
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}
      (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch},
      ¬hD.singularSet.IsBoundaryBranch c →
      ∀ {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
        {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)},
        hD.IsBranchDeckInvolution c J τ → hD.IsTwoSidedBranchCollar c J Q C ρ →
        ∀ R₀ : Geometry.SimplicialComplex ℝ E, Finite R₀.faces → IsSubdivision R₀ L →
          ∃ (t : Finset J) (R : Geometry.SimplicialComplex ℝ E)
            (ψ : t → (ℝ × ℝ) × ℝ → E) (V : t → Set ((ℝ × ℝ) × ℝ))
            (Ω W : t → Set E) (A : t → Bool → Set (EuclideanSpace ℝ (Fin 2)))
            (P : t → Fin 4 → Set E) (q : t → Fin 4 → (Fin 3 → ℝ) → E),
            IsSubdivision R R₀ ∧ R.faces.Finite ∧
            (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space =
              Subtype.val '' hD.singularSet.branchCarrier c ∧
            (∀ j, IsOpen (V j) ∧ IsOpen (Ω j) ∧ IsOpen (W j) ∧ W j ⊆ Ω j ∧
              IsPLHomeomorphOn (ψ j) (V j) (L.space ∩ Ω j) ∧
              (∀ p ∈ V j, ψ j p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
              (∀ p ∈ V j,
                ψ j p ∈ Subtype.val '' hD.singularSet.branchCarrier c ↔ p.1 = 0) ∧
              (∀ b, IsCompact (A j b) ∧ A j b ⊆ C ∧ InjOn D (A j b)) ∧
              Disjoint (A j false) (A j true) ∧
              (∀ x ∈ D.domain, ((D x : L.space) : E) ∈ W j →
                x ∈ A j false ∪ A j true) ∧
              (∀ b, ∀ y ∈ hD.singularSet.branchCarrier c,
                (y : E) ∈ W j → y ∈ D '' (A j b ∩ J)) ∧
              ∀ i, IsPLHomeomorphOn (q j i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P j i) ∧
                P j i ⊆ L.space ∩ Subtype.val '' (D '' D.domain) ∧
                (PiecewiseLinear.restrict R (P j i)).space = P j i ∧
                ∀ x ∈ L.space ∩ W j,
                  (x ∈ P j i ↔ Function.invFunOn (ψ j) (V j) x ∈ crossHalfPlane i) ∧
                  (x ∈ P j i ↔ x ∈ (Subtype.val ∘ D) ''
                    (A j (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) ∧
                  (x ∈ q j i '' stdSimplexBoundary 2 ↔
                    x ∈ Subtype.val '' hD.singularSet.branchCarrier c)) ∧
            ∀ s ∈ (PiecewiseLinear.restrict R
                (Subtype.val '' hD.singularSet.branchCarrier c)).faces,
              ∃ j, (⋃ v ∈ s, closedStar R v) ⊆ W j ∧
                (derivedNeighborhoodCell R s).space ⊆ W j := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B hD c hc J Q C τ ρ hτ hρ R₀ hR₀fin hR₀L
  let _ : Finite R₀.faces := hR₀fin
  choose ψ V Ω W A P q hV hΩ hW haW hWΩ hψ hF hΓ hA hAA haA hτaA hpre hcore hq
    hread hsource hbd using
      (fun a : J => exists_marked_branchSurface_disks L hL hD hc hτ hρ a.1 a.2)
  let Y := hD.singularSet.branchCarrier c
  have hcover : Y ⊆ ⋃ a : J, Subtype.val ⁻¹' W a := by
    intro y hy
    obtain ⟨a, haD, b, hbD, hab, hay, hby⟩ :=
      hD.singularSet.branchCarrier_subset_doublePointSet c hy
    have haJ : a ∈ J := hτ.1 ▸ (show a ∈ hD.branchPreimage c from ⟨haD, by
      change D a ∈ hD.singularSet.branchCarrier c
      rwa [hay]⟩)
    refine mem_iUnion.mpr ⟨⟨a, haJ⟩, ?_⟩
    change (y : E) ∈ W ⟨a, haJ⟩
    exact congrArg Subtype.val hay ▸ haW ⟨a, haJ⟩
  obtain ⟨t, ht⟩ := (hD.singularSet.branchCarrier_isCompact c).elim_finite_subcover
    (fun a : J => Subtype.val ⁻¹' W a) (fun a => (hW a).preimage continuous_subtype_val) hcover
  have hcoverE : ∀ x ∈ Subtype.val '' Y, ∃ j : t, x ∈ W j.1 := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨j, hjt, hyj⟩ := mem_iUnion₂.mp (ht hy)
    exact ⟨⟨j, hjt⟩, hyj⟩
  have hΓpoly : IsPolyhedron (Subtype.val '' Y) :=
    (isPLSphere_one_val_image_branchCarrier L hL D BdM hD.singularSet c hc).isPolyhedron
  have hΓR₀ : Subtype.val '' Y ⊆ R₀.space := by
    rintro x ⟨y, -, rfl⟩
    exact hR₀L.space_eq.symm ▸ y.2
  have hPpoly : ∀ j : t × Fin 4, IsPolyhedron (P j.1.1 j.2) := fun j =>
    (show IsPLBall 2 (P j.1.1 j.2) from ⟨q j.1.1 j.2, (hq j.1.1 j.2).1⟩).isPolyhedron
  have hPR₀ : ∀ j : t × Fin 4, P j.1.1 j.2 ⊆ R₀.space := by
    intro j x hx
    exact hR₀L.space_eq.symm ▸ ((hq j.1.1 j.2).2 hx).1
  obtain ⟨R, hRR₀, hRfin, hΓR, hPR, hcells⟩ :=
    exists_isSubdivision_derivedCells_subset_cover R₀ hΓpoly hΓR₀
      (fun j : t × Fin 4 => P j.1.1 j.2) hPpoly hPR₀
      (fun j : t => W j.1) (fun j => hW j.1) hcoverE
  refine ⟨t, R, fun j => ψ j.1, fun j => V j.1, fun j => Ω j.1, fun j => W j.1,
    fun j => A j.1, fun j => P j.1, fun j => q j.1, hRR₀, hRfin, hΓR, ?_, hcells⟩
  intro j
  refine ⟨hV j.1, hΩ j.1, hW j.1, hWΩ j.1, hψ j.1, hF j.1, hΓ j.1,
    hA j.1, hAA j.1, hpre j.1, hcore j.1, fun i => ?_⟩
  exact ⟨(hq j.1 i).1, (hq j.1 i).2, hPR (j, i), fun x hx =>
    ⟨hread j.1 x hx i, hsource j.1 x hx i, hbd j.1 x hx i⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MarkedBranchSurfaceSubdivision.lean ======
