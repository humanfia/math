-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CellAttachmentKernel.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryGeneration.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Piecewise
import Submission.DG.Topology.FundamentalGroup.Circle
import Submission.DG.Topology.Homotopy.ClosedCell
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.BasedCircle
import Submission.DG.Topology.VanKampen.AmalgamatedProduct
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.List.FinRange
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Cell.Coordinates
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Submission.DG.Topology.PiecewiseLinear.SphereSchoenflies

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CellAttachmentKernel.lean ======
section


open CategoryTheory Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

universe u

theorem ker_eq_normalClosure_range_of_isPushout_of_subsingleton
    {A G T P : Type u} [Group A] [Group G] [Group T] [Group P]
    (f : A →* G) (g : A →* T) (i : G →* P) (j : T →* P)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom i) (GrpCat.ofHom j)) [Subsingleton T] :
    MonoidHom.ker i = Subgroup.normalClosure (Set.range f) := by
  let N : Subgroup G := Subgroup.normalClosure (Set.range f)
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let k : T →* G ⧸ N := 1
  have hcompat : (GrpCat.ofHom f) ≫ (GrpCat.ofHom q) =
      (GrpCat.ofHom g) ≫ (GrpCat.ofHom k) := by
    apply GrpCat.ext
    intro x
    change q (f x) = k (g x)
    rw [show k (g x) = 1 by rfl]
    exact (QuotientGroup.eq_one_iff (f x)).2
      (Subgroup.subset_normalClosure ⟨x, rfl⟩)
  let d : GrpCat.of P ⟶ GrpCat.of (G ⧸ N) :=
    h.desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat
  apply le_antisymm
  · intro x hx
    have hix : i x = 1 := MonoidHom.mem_ker.mp hx
    have hdi := congrArg (fun m : G →* G ⧸ N => m x)
      (congrArg GrpCat.Hom.hom
        (h.inl_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
    change d.hom (i x) = q x at hdi
    rw [hix, map_one] at hdi
    exact (QuotientGroup.eq_one_iff x).1 hdi.symm
  · apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hw := congrArg (fun m : A →* P => m a)
      (congrArg GrpCat.Hom.hom h.w)
    change i (f a) = j (g a) at hw
    rw [hw, Subsingleton.elim (g a) 1, map_one]

theorem surjective_of_isPushout_of_subsingleton
    {A G T P : Type u} [Group A] [Group G] [Group T] [Group P]
    (f : A →* G) (g : A →* T) (i : G →* P) (j : T →* P)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom i) (GrpCat.ofHom j)) [Subsingleton T] :
    Function.Surjective i := by
  let N : Subgroup G := Subgroup.normalClosure (Set.range f)
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let k : T →* G ⧸ N := 1
  have hNker : N ≤ MonoidHom.ker i := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hw := congrArg (fun m : A →* P => m a)
      (congrArg GrpCat.Hom.hom h.w)
    change i (f a) = j (g a) at hw
    rw [hw, Subsingleton.elim (g a) 1, map_one]
  let e : G ⧸ N →* P := QuotientGroup.lift N i hNker
  have hcompat : (GrpCat.ofHom f) ≫ (GrpCat.ofHom q) =
      (GrpCat.ofHom g) ≫ (GrpCat.ofHom k) := by
    apply GrpCat.ext
    intro x
    change q (f x) = k (g x)
    rw [show k (g x) = 1 by rfl]
    exact (QuotientGroup.eq_one_iff (f x)).2
      (Subgroup.subset_normalClosure ⟨x, rfl⟩)
  let d : GrpCat.of P ⟶ GrpCat.of (G ⧸ N) :=
    h.desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat
  have hed : d ≫ GrpCat.ofHom e = 𝟙 (GrpCat.of P) := by
    apply h.hom_ext
    · apply GrpCat.ext
      intro x
      have hinl := congrArg (fun m : G →* G ⧸ N => m x)
        (congrArg GrpCat.Hom.hom
          (h.inl_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
      change d.hom (i x) = q x at hinl
      change e (d.hom (i x)) = i x
      rw [hinl]
      rfl
    · apply GrpCat.ext
      intro x
      have hinr := congrArg (fun m : T →* G ⧸ N => m x)
        (congrArg GrpCat.Hom.hom
          (h.inr_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
      change d.hom (j x) = k x at hinr
      change e (d.hom (j x)) = j x
      rw [hinr, Subsingleton.elim x 1, map_one, map_one]
      exact (map_one j).symm
  intro p
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N (d.hom p)
  refine ⟨x, ?_⟩
  have hp := congrArg (fun m : P →* P => m p)
    (congrArg GrpCat.Hom.hom hed)
  change e (d.hom p) = p at hp
  rw [← hx] at hp
  exact hp

theorem normalClosure_range_eq_normalClosure_singleton_of_zpowers
    {A G : Type*} [Group A] [Group G] (f : A →* G) (z : A)
    (hz : ∀ a : A, a ∈ Subgroup.zpowers z) :
    Subgroup.normalClosure (Set.range f) =
      Subgroup.normalClosure ({f z} : Set G) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz a)
    rw [map_zpow]
    exact Subgroup.zpow_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton (f z))) m
  · apply Subgroup.normalClosure_mono
    rintro _ rfl
    exact ⟨z, rfl⟩

namespace VanKampen

theorem ker_fundamentalGroupLeftToAmbient_eq_normalClosure_range
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] :
    MonoidHom.ker (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom =
      Subgroup.normalClosure
        (Set.range (fundamentalGroupInterToLeft U V x₀ hx₀).hom) := by
  exact ker_eq_normalClosure_range_of_isPushout_of_subsingleton
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀)

theorem surjective_fundamentalGroupLeftToAmbient
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] :
    Function.Surjective (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom := by
  exact surjective_of_isPushout_of_subsingleton
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀)

theorem ker_fundamentalGroupLeftToAmbient_eq_normalClosure_singleton
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (z : FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀))
    (hz : ∀ a, a ∈ Subgroup.zpowers z) :
    MonoidHom.ker (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom =
      Subgroup.normalClosure
        ({(fundamentalGroupInterToLeft U V x₀ hx₀).hom z} :
          Set (FundamentalGroup U (leftBasepoint U x₀ hx₀.1))) := by
  rw [ker_fundamentalGroupLeftToAmbient_eq_normalClosure_range
    U V hU hV hcover x₀ hx₀]
  exact normalClosure_range_eq_normalClosure_singleton_of_zpowers
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom z hz

end VanKampen

abbrev PuncturedClosedCell (n : ℕ) :=
  {x : ClosedCell n // x ≠ closedCellCenter n}

def puncturedClosedCellBoundary (n : ℕ) : Set (PuncturedClosedCell n) :=
  {x | ‖(x.1 : EuclideanSpace ℝ (Fin n))‖ = 1}

noncomputable def puncturedClosedCellRadialScale (t : unitInterval) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) * r⁻¹

theorem puncturedClosedCellRadialScale_nonneg (t : unitInterval) {r : ℝ}
    (hr : 0 < r) : 0 ≤ puncturedClosedCellRadialScale t r := by
  exact add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 (inv_nonneg.mpr hr.le))

theorem puncturedClosedCellRadialScale_mul (t : unitInterval) {r : ℝ}
    (hr : 0 < r) : puncturedClosedCellRadialScale t r * r =
      (1 - (t : ℝ)) * r + (t : ℝ) := by
  unfold puncturedClosedCellRadialScale
  rw [add_mul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

noncomputable def puncturedClosedCellRadialExpansion (n : ℕ)
    (t : unitInterval) (x : PuncturedClosedCell n) : PuncturedClosedCell n := by
  let r := ‖(x.1 : EuclideanSpace ℝ (Fin n))‖
  have hr : 0 < r := norm_pos_iff.mpr fun hx => x.2 (Subtype.ext hx)
  have hnorm : ‖puncturedClosedCellRadialScale t r •
      (x.1 : EuclideanSpace ℝ (Fin n))‖ =
      (1 - (t : ℝ)) * r + (t : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (puncturedClosedCellRadialScale_nonneg t hr),
      puncturedClosedCellRadialScale_mul t hr]
  have hle : (1 - (t : ℝ)) * r + (t : ℝ) ≤ 1 := by
    have hrle : r ≤ 1 := x.1.2
    nlinarith [t.2.1, t.2.2]
  have hpos : 0 < (1 - (t : ℝ)) * r + (t : ℝ) := by
    by_cases ht : (t : ℝ) = 1
    · simp [ht]
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht)) hr) t.2.1
  have hne : (⟨puncturedClosedCellRadialScale t r •
      (x.1 : EuclideanSpace ℝ (Fin n)), hnorm.trans_le hle⟩ : ClosedCell n) ≠
      closedCellCenter n := by
    intro hx
    have hzero : ‖puncturedClosedCellRadialScale t r •
        (x.1 : EuclideanSpace ℝ (Fin n))‖ = 0 := by
      simpa [closedCellCenter] using congrArg norm (congrArg Subtype.val hx)
    exact (ne_of_gt hpos) (hnorm.symm.trans hzero)
  exact ⟨⟨puncturedClosedCellRadialScale t r •
    (x.1 : EuclideanSpace ℝ (Fin n)), hnorm.trans_le hle⟩,
      hne⟩

@[simp]
theorem puncturedClosedCellRadialExpansion_zero (n : ℕ)
    (x : PuncturedClosedCell n) :
    puncturedClosedCellRadialExpansion n 0 x = x := by
  apply Subtype.ext
  apply Subtype.ext
  simp [puncturedClosedCellRadialExpansion, puncturedClosedCellRadialScale]

theorem puncturedClosedCellRadialExpansion_boundary (n : ℕ)
    (t : unitInterval) {x : PuncturedClosedCell n}
    (hx : x ∈ puncturedClosedCellBoundary n) :
    puncturedClosedCellRadialExpansion n t x = x := by
  apply Subtype.ext
  apply Subtype.ext
  change puncturedClosedCellRadialScale t
      ‖(x.1 : EuclideanSpace ℝ (Fin n))‖ •
        (x.1 : EuclideanSpace ℝ (Fin n)) = x.1
  rw [hx]
  simp [puncturedClosedCellRadialScale]

theorem puncturedClosedCellRadialExpansion_one_mem_boundary (n : ℕ)
    (x : PuncturedClosedCell n) :
    puncturedClosedCellRadialExpansion n 1 x ∈
      puncturedClosedCellBoundary n := by
  let r := ‖(x.1 : EuclideanSpace ℝ (Fin n))‖
  have hr : 0 < r := norm_pos_iff.mpr fun hx => x.2 (Subtype.ext hx)
  change ‖puncturedClosedCellRadialScale 1 r •
      (x.1 : EuclideanSpace ℝ (Fin n))‖ = 1
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (puncturedClosedCellRadialScale_nonneg 1 hr),
    puncturedClosedCellRadialScale_mul 1 hr]
  norm_num

theorem continuous_puncturedClosedCellRadialExpansion (n : ℕ) :
    Continuous (fun p : unitInterval × PuncturedClosedCell n =>
      puncturedClosedCellRadialExpansion n p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hval : Continuous (fun p : unitInterval × PuncturedClosedCell n =>
      (p.2.1 : EuclideanSpace ℝ (Fin n))) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hnorm : Continuous (fun p : unitInterval × PuncturedClosedCell n =>
      ‖(p.2.1 : EuclideanSpace ℝ (Fin n))‖) := continuous_norm.comp hval
  have hnorm_ne : ∀ p : unitInterval × PuncturedClosedCell n,
      ‖(p.2.1 : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := fun p =>
    norm_ne_zero_iff.mpr fun hx => p.2.2 (Subtype.ext hx)
  have hscale : Continuous (fun p : unitInterval × PuncturedClosedCell n =>
      puncturedClosedCellRadialScale p.1
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n))‖) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hnorm.inv₀ hnorm_ne))
  exact hscale.smul hval

noncomputable def puncturedClosedCellStrongDeformationRetract (n : ℕ) :
    Homotopy.StrongDeformationRetract (puncturedClosedCellBoundary n) where
  retraction := ⟨fun x => ⟨puncturedClosedCellRadialExpansion n 1 x,
    puncturedClosedCellRadialExpansion_one_mem_boundary n x⟩,
      Continuous.subtype_mk
        ((continuous_puncturedClosedCellRadialExpansion n).comp
          (continuous_const.prodMk continuous_id)) _⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨fun p => puncturedClosedCellRadialExpansion n p.1 p.2,
        continuous_puncturedClosedCellRadialExpansion n⟩
      map_zero_left := puncturedClosedCellRadialExpansion_zero n
      map_one_left := by
        intro x
        rfl
    }
    prop' := by
      intro t x hx
      exact puncturedClosedCellRadialExpansion_boundary n t hx
  }

noncomputable def puncturedClosedCellBoundaryHomeomorph (n : ℕ) :
    puncturedClosedCellBoundary n ≃ₜ CellBoundary n where
  toFun x := ⟨(x.1.1 : EuclideanSpace ℝ (Fin n)), x.2⟩
  invFun x := ⟨⟨⟨x, x.2.le⟩, by
    intro h
    have hzero : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 0 := by
      simpa [closedCellCenter] using congrArg norm (congrArg Subtype.val h)
    exact one_ne_zero (x.2.symm.trans hzero)⟩, x.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtype_val _) _) _

noncomputable def cellBoundaryTwoHomeomorphCircle : CellBoundary 2 ≃ₜ Circle := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  exact {
    toFun := fun x => ⟨e x, by
      change dist (e x) 0 = 1
      rw [dist_zero_right, e.norm_map, x.2]⟩
    invFun := fun x => ⟨e.symm x, by
      exact (e.symm.norm_map x).trans (Circle.norm_coe x)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
    continuous_toFun := Continuous.subtype_mk
      (e.continuous.comp continuous_subtype_val) (fun x => by
        change dist (e x) 0 = 1
        rw [dist_zero_right, e.norm_map, x.2])
    continuous_invFun := Continuous.subtype_mk
      (e.symm.continuous.comp continuous_subtype_val) (fun x => by
        exact (e.symm.norm_map x).trans (Circle.norm_coe x))
  }

noncomputable def puncturedClosedCellTwoHomotopyEquivCircle :
    PuncturedClosedCell 2 ≃ₕ Circle :=
  (puncturedClosedCellStrongDeformationRetract 2).toHomotopyEquiv |>.trans
    (puncturedClosedCellBoundaryHomeomorph 2).toHomotopyEquiv |>.trans
      cellBoundaryTwoHomeomorphCircle.toHomotopyEquiv

noncomputable def puncturedClosedCellTwoFundamentalGroupEquivInt
    (x : PuncturedClosedCell 2) :
    FundamentalGroup (PuncturedClosedCell 2) x ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivOfHomotopyEquiv
      puncturedClosedCellTwoHomotopyEquivCircle x
      (puncturedClosedCellTwoHomotopyEquivCircle x) rfl).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (puncturedClosedCellTwoHomotopyEquivCircle x) (1 : Circle)) |>.trans
      fundamentalGroupCircleEquivInt

noncomputable def puncturedClosedCellTwoFundamentalGroupGenerator
    (x : PuncturedClosedCell 2) : FundamentalGroup (PuncturedClosedCell 2) x :=
  (puncturedClosedCellTwoFundamentalGroupEquivInt x).symm
    (Multiplicative.ofAdd (1 : ℤ))

theorem fundamentalGroup_puncturedClosedCell_two_mem_zpowers
    (x : PuncturedClosedCell 2)
    (a : FundamentalGroup (PuncturedClosedCell 2) x) :
    a ∈ Subgroup.zpowers
      (puncturedClosedCellTwoFundamentalGroupGenerator x) := by
  let e := puncturedClosedCellTwoFundamentalGroupEquivInt x
  refine Subgroup.mem_zpowers_iff.mpr
    ⟨Multiplicative.toAdd (e a), ?_⟩
  apply e.injective
  rw [map_zpow]
  have hgenerator : e (puncturedClosedCellTwoFundamentalGroupGenerator x) =
      Multiplicative.ofAdd (1 : ℤ) := by
    exact e.apply_symm_apply _
  rw [hgenerator]
  exact Multiplicative.toAdd.injective (by simp)

abbrev PuncturedCellInterior (n : ℕ) :=
  {x : CellInterior n // (x.1 : EuclideanSpace ℝ (Fin n)) ≠ 0}

abbrev cellRadiusInterval := Set.Ioo (0 : ℝ) 1

noncomputable def puncturedCellInteriorToBoundaryRadius (n : ℕ) :
    PuncturedCellInterior n → CellBoundary n × cellRadiusInterval :=
  fun x => (Homotopy.boundaryNormalize
    (x.1 : EuclideanSpace ℝ (Fin n)) x.2,
      ⟨‖(x.1 : EuclideanSpace ℝ (Fin n))‖,
        norm_pos_iff.mpr x.2, x.1.2⟩)

theorem continuous_puncturedCellInteriorToBoundaryRadius (n : ℕ) :
    Continuous (puncturedCellInteriorToBoundaryRadius n) := by
  have hval : Continuous (fun x : PuncturedCellInterior n =>
      (x.1 : EuclideanSpace ℝ (Fin n))) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hnorm : Continuous (fun x : PuncturedCellInterior n =>
      ‖(x.1 : EuclideanSpace ℝ (Fin n))‖) := continuous_norm.comp hval
  have hnormalize : Continuous (fun x : PuncturedCellInterior n =>
      Homotopy.boundaryNormalize
        (x.1 : EuclideanSpace ℝ (Fin n)) x.2) := by
    apply Continuous.subtype_mk
    exact (Continuous.inv₀ hnorm (fun x => norm_ne_zero_iff.mpr x.2)).smul hval
  exact hnormalize.prodMk (Continuous.subtype_mk hnorm _)

noncomputable def boundaryRadiusToPuncturedCellInterior (n : ℕ) :
    CellBoundary n × cellRadiusInterval → PuncturedCellInterior n :=
  fun p => ⟨⟨(p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n)), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2.1, p.1.2, mul_one]
    exact p.2.2.2⟩, by
      rw [smul_ne_zero_iff]
      exact ⟨p.2.2.1.ne', fun h => one_ne_zero (p.1.2.symm.trans (by
        simpa using congrArg norm h))⟩⟩

theorem continuous_boundaryRadiusToPuncturedCellInterior (n : ℕ) :
    Continuous (boundaryRadiusToPuncturedCellInterior n) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)

theorem boundaryRadiusToPuncturedCellInterior_leftInverse (n : ℕ) :
    Function.LeftInverse (boundaryRadiusToPuncturedCellInterior n)
      (puncturedCellInteriorToBoundaryRadius n) := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact Homotopy.smul_boundaryNormalize _ x.2

theorem boundaryRadiusToPuncturedCellInterior_rightInverse (n : ℕ) :
    Function.RightInverse (boundaryRadiusToPuncturedCellInterior n)
      (puncturedCellInteriorToBoundaryRadius n) := by
  intro p
  apply Prod.ext
  · apply Subtype.ext
    change ‖(p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))) = p.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2.1, p.1.2,
      mul_one, smul_smul, inv_mul_cancel₀ p.2.2.1.ne', one_smul]
  · apply Subtype.ext
    change ‖(p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))‖ = p.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2.1, p.1.2, mul_one]

noncomputable def puncturedCellInteriorHomeomorphBoundaryRadius (n : ℕ) :
    PuncturedCellInterior n ≃ₜ CellBoundary n × cellRadiusInterval where
  toFun := puncturedCellInteriorToBoundaryRadius n
  invFun := boundaryRadiusToPuncturedCellInterior n
  left_inv := boundaryRadiusToPuncturedCellInterior_leftInverse n
  right_inv := boundaryRadiusToPuncturedCellInterior_rightInverse n
  continuous_toFun := continuous_puncturedCellInteriorToBoundaryRadius n
  continuous_invFun := continuous_boundaryRadiusToPuncturedCellInterior n

noncomputable def prodHomotopyEquivLeftOfContractible
    (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] [ContractibleSpace B] :
    A × B ≃ₕ A :=
  ((ContinuousMap.HomotopyEquiv.refl A).prodCongr
      (ContractibleSpace.hequiv_unit B).some).trans
    (Homeomorph.prodUnique A Unit).toHomotopyEquiv

noncomputable def puncturedCellInteriorTwoHomotopyEquivCircle :
    PuncturedCellInterior 2 ≃ₕ Circle := by
  let _ : ContractibleSpace cellRadiusInterval :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace
      ⟨(1 / 2 : ℝ), by norm_num⟩
  exact (puncturedCellInteriorHomeomorphBoundaryRadius 2).toHomotopyEquiv |>.trans
    (prodHomotopyEquivLeftOfContractible (CellBoundary 2) cellRadiusInterval) |>.trans
      cellBoundaryTwoHomeomorphCircle.toHomotopyEquiv

noncomputable def puncturedCellInteriorTwoFundamentalGroupEquivInt
    (x : PuncturedCellInterior 2) :
    FundamentalGroup (PuncturedCellInterior 2) x ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivOfHomotopyEquiv
      puncturedCellInteriorTwoHomotopyEquivCircle x
      (puncturedCellInteriorTwoHomotopyEquivCircle x) rfl).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (puncturedCellInteriorTwoHomotopyEquivCircle x) (1 : Circle)) |>.trans
      fundamentalGroupCircleEquivInt

noncomputable def puncturedCellInteriorTwoFundamentalGroupGenerator
    (x : PuncturedCellInterior 2) : FundamentalGroup (PuncturedCellInterior 2) x :=
  (puncturedCellInteriorTwoFundamentalGroupEquivInt x).symm
    (Multiplicative.ofAdd (1 : ℤ))

theorem fundamentalGroup_puncturedCellInterior_two_mem_zpowers
    (x : PuncturedCellInterior 2)
    (a : FundamentalGroup (PuncturedCellInterior 2) x) :
    a ∈ Subgroup.zpowers
      (puncturedCellInteriorTwoFundamentalGroupGenerator x) := by
  let e := puncturedCellInteriorTwoFundamentalGroupEquivInt x
  refine Subgroup.mem_zpowers_iff.mpr
    ⟨Multiplicative.toAdd (e a), ?_⟩
  apply e.injective
  rw [map_zpow]
  have hgenerator : e (puncturedCellInteriorTwoFundamentalGroupGenerator x) =
      Multiplicative.ofAdd (1 : ℤ) := by
    exact e.apply_symm_apply _
  rw [hgenerator]
  exact Multiplicative.toAdd.injective (by simp)

abbrev AttachedCellUnion {Y : Type*} (X D : Set Y) := ↑(X ∪ D)

def attachedCellCenter {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) : AttachedCellUnion X D :=
  ⟨e (closedCellCenter n), Or.inr (e (closedCellCenter n)).2⟩

def attachedCellOuter {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) : Set (AttachedCellUnion X D) :=
  {y | y ≠ attachedCellCenter e}

def attachedCellInner {Y : Type*} (X D : Set Y) :
    Set (AttachedCellUnion X D) :=
  {y | (y : Y) ∉ X}

theorem isOpen_attachedCellOuter {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} {n : ℕ} (e : ClosedCell n ≃ₜ D) :
    IsOpen (attachedCellOuter (X := X) e) := by
  change IsOpen ({attachedCellCenter (X := X) e}ᶜ : Set (AttachedCellUnion X D))
  exact isOpen_compl_singleton

theorem isOpen_attachedCellInner {Y : Type*} [TopologicalSpace Y]
    {X D : Set Y} (hX : IsClosed X) : IsOpen (attachedCellInner X D) := by
  change IsOpen (Subtype.val ⁻¹' Xᶜ)
  exact hX.isOpen_compl.preimage continuous_subtype_val

noncomputable def attachedCellInnerHomeomorphCellInterior
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    attachedCellInner X D ≃ₜ CellInterior n where
  toFun y := by
    have hyD : (y.1 : Y) ∈ D := y.1.2.resolve_left y.2
    let d : ClosedCell n := e.symm ⟨y.1, hyD⟩
    have hdne : ‖(d : EuclideanSpace ℝ (Fin n))‖ ≠ 1 := by
      intro hd
      have hdX : (e d : Y) ∈ X := (hboundary d).2 hd
      have heq : (e d : Y) = y.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hyD⟩)
      exact y.2 (heq ▸ hdX)
    exact ⟨d, lt_of_le_of_ne d.2 hdne⟩
  invFun d := by
    let c : ClosedCell n := ⟨d, d.2.le⟩
    have hcX : (e c : Y) ∉ X := by
      intro h
      have hnorm := (hboundary c).1 h
      exact (ne_of_lt d.2) hnorm
    exact ⟨⟨e c, Or.inr (e c).2⟩, hcX⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    exact congrArg Subtype.val (e.apply_symm_apply
      ⟨y.1, y.1.2.resolve_left y.2⟩)
  right_inv d := by
    apply Subtype.ext
    dsimp
    let c : ClosedCell n := ⟨d, d.2.le⟩
    have harg : (⟨(e c : Y), (e c).2⟩ : D) = e c := Subtype.ext rfl
    rw [harg, e.symm_apply_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))

theorem contractibleSpace_attachedCellInner
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    ContractibleSpace (attachedCellInner X D) := by
  let hball : ContractibleSpace (Metric.ball
      (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.contractibleSpace_ball (by norm_num)
  let _ := hball
  let hcell : CellInterior n ≃ₜ Metric.ball
      (0 : EuclideanSpace ℝ (Fin n)) 1 := Homeomorph.setCongr
      (s := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < 1}) (by
    ext x
    change ‖x‖ < 1 ↔ dist x 0 < 1
    rw [dist_zero_right])
  let _ : ContractibleSpace (CellInterior n) := hcell.contractibleSpace
  exact (attachedCellInnerHomeomorphCellInterior e hboundary).contractibleSpace

noncomputable def attachedCellOverlapHomeomorphPuncturedCellInterior
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) ≃ₜ
      PuncturedCellInterior n where
  toFun y := by
    let h := attachedCellInnerHomeomorphCellInterior e hboundary
    let y' : attachedCellInner X D := ⟨y.1, y.2.2⟩
    refine ⟨h y', ?_⟩
    have hyD : (y.1 : Y) ∈ D := y.1.2.resolve_left y.2.2
    let d : ClosedCell n := e.symm ⟨y.1, hyD⟩
    change (d : EuclideanSpace ℝ (Fin n)) ≠ 0
    intro hd
    have hdcenter : d = closedCellCenter n := Subtype.ext hd
    apply y.2.1
    apply Subtype.ext
    calc
      (y.1 : Y) = e d :=
        (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hyD⟩)).symm
      _ = e (closedCellCenter n) := congrArg (fun z => (e z : Y)) hdcenter
  invFun z := by
    let h := attachedCellInnerHomeomorphCellInterior e hboundary
    let y : attachedCellInner X D := h.symm z.1
    have hyouter : y.1 ∈ attachedCellOuter (X := X) e := by
      intro hy
      have heq : (e (⟨z.1, z.1.2.le⟩ : ClosedCell n) : Y) =
          e (closedCellCenter n) := by
        simpa [h, y, attachedCellInnerHomeomorphCellInterior,
          attachedCellCenter] using congrArg Subtype.val hy
      have hc : (⟨z.1, z.1.2.le⟩ : ClosedCell n) = closedCellCenter n := by
        apply e.injective
        exact Subtype.ext heq
      exact z.2 (congrArg Subtype.val hc)
    exact ⟨y.1, ⟨hyouter, y.2⟩⟩
  left_inv y := by
    apply Subtype.ext
    let h := attachedCellInnerHomeomorphCellInterior e hboundary
    have hh := h.symm_apply_apply (⟨y.1, y.2.2⟩ : attachedCellInner X D)
    exact congrArg (fun z : attachedCellInner X D => z.1) hh
  right_inv z := by
    apply Subtype.ext
    let h := attachedCellInnerHomeomorphCellInterior e hboundary
    dsimp
    have harg : (⟨(h.symm z.1).1, (h.symm z.1).2⟩ : attachedCellInner X D) =
        h.symm z.1 := Subtype.ext rfl
    rw [harg, h.apply_symm_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (attachedCellInnerHomeomorphCellInterior e hboundary).continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((attachedCellInnerHomeomorphCellInterior e hboundary).symm.continuous.comp
        continuous_subtype_val)

theorem pathConnectedSpace_of_homotopyEquiv
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (e : A ≃ₕ B) : PathConnectedSpace B := by
  constructor
  · exact ⟨e (Classical.choice (inferInstance : Nonempty A))⟩
  · intro y₀ y₁
    obtain ⟨H⟩ := e.right_inv
    have h₀ : Joined y₀ (e (e.symm y₀)) := ⟨(H.evalAt y₀).symm⟩
    have hmid : Joined (e (e.symm y₀)) (e (e.symm y₁)) :=
      (PathConnectedSpace.joined (e.symm y₀) (e.symm y₁)).map e.continuous
    have h₁ : Joined (e (e.symm y₁)) y₁ := ⟨H.evalAt y₁⟩
    exact h₀.trans (hmid.trans h₁)

noncomputable def attachedCellOverlapTwoHomotopyEquivCircle
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) ≃ₕ Circle :=
  (attachedCellOverlapHomeomorphPuncturedCellInterior e hboundary).toHomotopyEquiv |>.trans
    puncturedCellInteriorTwoHomotopyEquivCircle

theorem pathConnectedSpace_attachedCellOverlap_two
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    PathConnectedSpace
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) :=
  pathConnectedSpace_of_homotopyEquiv
    (attachedCellOverlapTwoHomotopyEquivCircle e hboundary).symm

noncomputable def attachedCellOverlapTwoFundamentalGroupEquivInt
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x : ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D)) :
    FundamentalGroup
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) x ≃*
        Multiplicative ℤ := by
  let _ : PathConnectedSpace Circle := inferInstance
  exact (fundamentalGroupMulEquivOfHomotopyEquiv
      (attachedCellOverlapTwoHomotopyEquivCircle e hboundary) x
      (attachedCellOverlapTwoHomotopyEquivCircle e hboundary x) rfl).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (attachedCellOverlapTwoHomotopyEquivCircle e hboundary x) (1 : Circle)) |>.trans
      fundamentalGroupCircleEquivInt

noncomputable def attachedCellOverlapTwoFundamentalGroupGenerator
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x : ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D)) :
    FundamentalGroup
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) x :=
  (attachedCellOverlapTwoFundamentalGroupEquivInt e hboundary x).symm
    (Multiplicative.ofAdd (1 : ℤ))

theorem fundamentalGroup_attachedCellOverlap_two_mem_zpowers
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x : ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D))
    (a : FundamentalGroup
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) x) :
    a ∈ Subgroup.zpowers
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary x) := by
  let q := attachedCellOverlapTwoFundamentalGroupEquivInt e hboundary x
  refine Subgroup.mem_zpowers_iff.mpr
    ⟨Multiplicative.toAdd (q a), ?_⟩
  apply q.injective
  rw [map_zpow]
  have hgenerator : q (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary x) =
      Multiplicative.ofAdd (1 : ℤ) := by
    exact q.apply_symm_apply _
  rw [hgenerator]
  exact Multiplicative.toAdd.injective (by simp)

abbrev AttachedCellOuterDisk {Y : Type*} [TopologicalSpace Y]
    {X D : Set Y} {n : ℕ} (e : ClosedCell n ≃ₜ D) :=
  {y : attachedCellOuter (X := X) e // (y.1 : Y) ∈ D}

noncomputable def attachedCellOuterDiskHomeomorphPuncturedClosedCell
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) :
    AttachedCellOuterDisk (X := X) e ≃ₜ PuncturedClosedCell n where
  toFun y := by
    let d : ClosedCell n := e.symm ⟨y.1.1, y.2⟩
    refine ⟨d, ?_⟩
    intro hd
    apply y.1.2
    apply Subtype.ext
    calc
      (y.1.1 : Y) = e d :=
        (congrArg Subtype.val (e.apply_symm_apply ⟨y.1.1, y.2⟩)).symm
      _ = e (closedCellCenter n) := congrArg (fun z => (e z : Y)) hd
  invFun d := by
    have houter : (⟨e d.1, Or.inr (e d.1).2⟩ : AttachedCellUnion X D) ∈
        attachedCellOuter (X := X) e := by
      intro h
      have heq : (e d.1 : Y) = e (closedCellCenter n) :=
        congrArg (fun z : AttachedCellUnion X D => (z : Y)) h
      exact d.2 (e.injective (Subtype.ext heq))
    exact ⟨⟨⟨e d.1, Or.inr (e d.1).2⟩, houter⟩, (e d.1).2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1.1, y.2⟩)
  right_inv d := by
    apply Subtype.ext
    dsimp
    have harg : (⟨(e d.1 : Y), (e d.1).2⟩ : D) = e d.1 := Subtype.ext rfl
    rw [harg, e.symm_apply_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (e.continuous.comp continuous_subtype_val)

noncomputable def attachedCellOuterDiskRadialExpansion
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) :
    unitInterval × AttachedCellOuterDisk (X := X) e →
      AttachedCellOuterDisk (X := X) e :=
  fun p => (attachedCellOuterDiskHomeomorphPuncturedClosedCell e).symm
    (puncturedClosedCellRadialExpansion n p.1
      (attachedCellOuterDiskHomeomorphPuncturedClosedCell e p.2))

theorem continuous_attachedCellOuterDiskRadialExpansion
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) :
    Continuous (attachedCellOuterDiskRadialExpansion (X := X) e) := by
  exact ((attachedCellOuterDiskHomeomorphPuncturedClosedCell e).symm.continuous.comp
    ((continuous_puncturedClosedCellRadialExpansion n).comp
      (continuous_fst.prodMk
        ((attachedCellOuterDiskHomeomorphPuncturedClosedCell e).continuous.comp
          continuous_snd))) :)

theorem attachedCellOuterDisk_parametrization
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (y : AttachedCellOuterDisk (X := X) e) :
    (y.1.1 : Y) = e
      (attachedCellOuterDiskHomeomorphPuncturedClosedCell e y).1 := by
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨y.1.1, y.2⟩)).symm

theorem attachedCellOuterDiskRadialExpansion_eq_of_mem_base
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1)
    (t : unitInterval) (y : AttachedCellOuterDisk (X := X) e)
    (hy : (y.1.1 : Y) ∈ X) :
    attachedCellOuterDiskRadialExpansion (X := X) e (t, y) = y := by
  let h := attachedCellOuterDiskHomeomorphPuncturedClosedCell (X := X) e
  apply h.injective
  dsimp [attachedCellOuterDiskRadialExpansion]
  rw [h.apply_symm_apply]
  apply puncturedClosedCellRadialExpansion_boundary
  change ‖((h y).1 : EuclideanSpace ℝ (Fin n))‖ = 1
  apply (hboundary (h y).1).1
  rw [← attachedCellOuterDisk_parametrization e y]
  exact hy

theorem attachedCellOuterDiskRadialExpansion_one_mem_base
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1)
    (y : AttachedCellOuterDisk (X := X) e) :
    ((attachedCellOuterDiskRadialExpansion (X := X) e (1, y)).1.1 : Y) ∈ X := by
  let h := attachedCellOuterDiskHomeomorphPuncturedClosedCell (X := X) e
  let d := puncturedClosedCellRadialExpansion n 1 (h y)
  have hd : ‖(d.1 : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    puncturedClosedCellRadialExpansion_one_mem_boundary n (h y)
  have hdX : (e d.1 : Y) ∈ X := (hboundary d.1).2 hd
  have hparam := attachedCellOuterDisk_parametrization e
    (attachedCellOuterDiskRadialExpansion (X := X) e (1, y))
  change ((attachedCellOuterDiskRadialExpansion (X := X) e (1, y)).1.1 : Y) ∈ X
  rw [hparam]
  have hcoord : h (attachedCellOuterDiskRadialExpansion (X := X) e (1, y)) = d := by
    exact h.apply_symm_apply d
  rw [hcoord]
  exact hdX

open Classical in
noncomputable def attachedCellOuterRadialExpansion
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) :
    unitInterval × ↑(attachedCellOuter (X := X) e) →
      ↑(attachedCellOuter (X := X) e) :=
  fun p => if hp : (p.2.1 : Y) ∈ X then p.2 else
    (attachedCellOuterDiskRadialExpansion (X := X) e
      (p.1, ⟨p.2, p.2.1.2.resolve_left hp⟩)).1

theorem attachedCellOuterRadialExpansion_of_mem_base
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (t : unitInterval)
    (y : ↑(attachedCellOuter (X := X) e)) (hy : (y.1 : Y) ∈ X) :
    attachedCellOuterRadialExpansion (X := X) e (t, y) = y := by
  rw [attachedCellOuterRadialExpansion, dite_eq_left hy]

theorem attachedCellOuterRadialExpansion_of_mem_disk
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1)
    (t : unitInterval) (y : ↑(attachedCellOuter (X := X) e))
    (hyD : (y.1 : Y) ∈ D) :
    attachedCellOuterRadialExpansion (X := X) e (t, y) =
      (attachedCellOuterDiskRadialExpansion (X := X) e (t, ⟨y, hyD⟩)).1 := by
  by_cases hyX : (y.1 : Y) ∈ X
  · rw [attachedCellOuterRadialExpansion_of_mem_base e t y hyX,
      attachedCellOuterDiskRadialExpansion_eq_of_mem_base e hboundary t ⟨y, hyD⟩ hyX]
  · rw [attachedCellOuterRadialExpansion, dite_eq_right hyX]

theorem continuous_attachedCellOuterRadialExpansion
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    Continuous (attachedCellOuterRadialExpansion (X := X) e) := by
  let A : Set (unitInterval × ↑(attachedCellOuter (X := X) e)) :=
    {p | (p.2.1 : Y) ∈ X}
  let B : Set (unitInterval × ↑(attachedCellOuter (X := X) e)) :=
    {p | (p.2.1 : Y) ∈ D}
  have hA : IsClosed A := hX.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hB : IsClosed B := hD.preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hAB : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact p.2.1.2
  have hleft : ContinuousOn (attachedCellOuterRadialExpansion (X := X) e) A :=
    continuous_snd.continuousOn.congr fun p hp =>
      attachedCellOuterRadialExpansion_of_mem_base e p.1 p.2 hp
  have hright : ContinuousOn (attachedCellOuterRadialExpansion (X := X) e) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : B → unitInterval × AttachedCellOuterDisk (X := X) e :=
      fun p => (p.1.1, ⟨p.1.2, p.2⟩)
    have hj : Continuous j := continuous_fst.comp continuous_subtype_val |>.prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    let g : B → ↑(attachedCellOuter (X := X) e) := fun p =>
      (attachedCellOuterDiskRadialExpansion (X := X) e (j p)).1
    have hg : Continuous g := continuous_subtype_val.comp
      ((continuous_attachedCellOuterDiskRadialExpansion (X := X) e).comp hj)
    apply hg.congr
    intro p
    exact (attachedCellOuterRadialExpansion_of_mem_disk e hboundary
      p.1.1 p.1.2 p.2).symm
  rw [← continuousOn_univ, ← hAB]
  exact hleft.union_of_isClosed hright hA hB

theorem attachedCellOuterDiskRadialExpansion_zero
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (y : AttachedCellOuterDisk (X := X) e) :
    attachedCellOuterDiskRadialExpansion (X := X) e (0, y) = y := by
  let h := attachedCellOuterDiskHomeomorphPuncturedClosedCell (X := X) e
  apply h.injective
  dsimp [attachedCellOuterDiskRadialExpansion]
  rw [h.apply_symm_apply, puncturedClosedCellRadialExpansion_zero]

@[simp]
theorem attachedCellOuterRadialExpansion_zero
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (y : ↑(attachedCellOuter (X := X) e)) :
    attachedCellOuterRadialExpansion (X := X) e (0, y) = y := by
  by_cases hy : (y.1 : Y) ∈ X
  · exact attachedCellOuterRadialExpansion_of_mem_base e 0 y hy
  · rw [attachedCellOuterRadialExpansion, dite_eq_right hy]
    exact congrArg Subtype.val
      (attachedCellOuterDiskRadialExpansion_zero e
        (⟨y, y.1.2.resolve_left hy⟩ : AttachedCellOuterDisk (X := X) e))

def attachedCellOuterBase {Y : Type*} [TopologicalSpace Y]
    {X D : Set Y} {n : ℕ} (e : ClosedCell n ≃ₜ D) :
    Set ↑(attachedCellOuter (X := X) e) :=
  {y | (y.1 : Y) ∈ X}

theorem attachedCellOuterRadialExpansion_one_mem_base
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1)
    (y : ↑(attachedCellOuter (X := X) e)) :
    attachedCellOuterRadialExpansion (X := X) e (1, y) ∈
      attachedCellOuterBase e := by
  by_cases hy : (y.1 : Y) ∈ X
  · rw [attachedCellOuterRadialExpansion_of_mem_base e 1 y hy]
    exact hy
  · rw [attachedCellOuterRadialExpansion_of_mem_disk e hboundary 1 y
      (y.1.2.resolve_left hy)]
    exact attachedCellOuterDiskRadialExpansion_one_mem_base e hboundary
      ⟨y, y.1.2.resolve_left hy⟩

noncomputable def attachedCellOuterStrongDeformationRetract
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    Homotopy.StrongDeformationRetract (attachedCellOuterBase (X := X) e) where
  retraction := ⟨fun y => ⟨attachedCellOuterRadialExpansion (X := X) e (1, y),
    attachedCellOuterRadialExpansion_one_mem_base e hboundary y⟩,
      Continuous.subtype_mk
        ((continuous_attachedCellOuterRadialExpansion e hX hD hboundary).comp
          (continuous_const.prodMk continuous_id)) _⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨attachedCellOuterRadialExpansion (X := X) e,
        continuous_attachedCellOuterRadialExpansion e hX hD hboundary⟩
      map_zero_left := attachedCellOuterRadialExpansion_zero e
      map_one_left := by
        intro y
        rfl
    }
    prop' := by
      intro t y hy
      exact attachedCellOuterRadialExpansion_of_mem_base e t y hy
  }

noncomputable def attachedCellOuterBaseHomeomorph
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    attachedCellOuterBase (X := X) e ≃ₜ X where
  toFun y := ⟨y.1.1, y.2⟩
  invFun x := by
    have hxcenter : (⟨x, Or.inl x.2⟩ : AttachedCellUnion X D) ≠
        attachedCellCenter e := by
      intro h
      have hcenterX : (e (closedCellCenter n) : Y) ∈ X := by
        have heq : (x : Y) = e (closedCellCenter n) :=
          congrArg (fun z : AttachedCellUnion X D => (z : Y)) h
        simpa [heq] using x.2
      have hnorm := (hboundary (closedCellCenter n)).1 hcenterX
      norm_num [closedCellCenter] at hnorm
    exact ⟨⟨⟨x, Or.inl x.2⟩, hxcenter⟩, x.2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

noncomputable def attachedCellOuterHomotopyEquivBase
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    ↑(attachedCellOuter (X := X) e) ≃ₕ X :=
  (attachedCellOuterStrongDeformationRetract e hX hD hboundary).toHomotopyEquiv |>.trans
    (attachedCellOuterBaseHomeomorph e hboundary).toHomotopyEquiv

theorem pathConnectedSpace_attachedCellOuter
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    [PathConnectedSpace X]
    (e : ClosedCell n ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    PathConnectedSpace ↑(attachedCellOuter (X := X) e) :=
  pathConnectedSpace_of_homotopyEquiv
    (attachedCellOuterHomotopyEquivBase e hX hD hboundary).symm

open Classical in
noncomputable def fundamentalGroupPathRepresentative
    {Z : Type*} [TopologicalSpace Z] {z : Z} (g : FundamentalGroup Z z) : Path z z :=
  Classical.choose (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g))

theorem fundamentalGroupPathRepresentative_mk
    {Z : Type*} [TopologicalSpace Z] {z : Z} (g : FundamentalGroup Z z) :
    Path.Homotopic.Quotient.mk (fundamentalGroupPathRepresentative g) =
      FundamentalGroup.toPath g :=
  Classical.choose_spec
    (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g))

open Classical in
noncomputable def fundamentalGroupBasedCircleRepresentative
    {Z : Type*} [TopologicalSpace Z] {z : Z} (g : FundamentalGroup Z z) :
    basedCircleLoop z :=
  basedPathCircleHomeomorph z (fundamentalGroupPathRepresentative g)

theorem fundamentalGroupBasedCircleRepresentative_mk
    {Z : Type*} [TopologicalSpace Z] {z : Z} (g : FundamentalGroup Z z) :
    Path.Homotopic.Quotient.mk
        (circleToPath (fundamentalGroupBasedCircleRepresentative g)) =
      FundamentalGroup.toPath g := by
  rw [show circleToPath (fundamentalGroupBasedCircleRepresentative g) =
      fundamentalGroupPathRepresentative g from
    (basedPathCircleHomeomorph z).left_inv _]
  exact fundamentalGroupPathRepresentative_mk g

open Classical in
noncomputable def attachedTwoCellKernelGeneratorLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    basedCircleLoop
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) :=
  fundamentalGroupBasedCircleRepresentative
    ((VanKampen.fundamentalGroupInterToLeft
      (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀)))

theorem attachedTwoCellKernelGeneratorLoop_mk
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Path.Homotopic.Quotient.mk
        (circleToPath (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀)) =
      FundamentalGroup.toPath ((VanKampen.fundamentalGroupInterToLeft
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
        (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
          (VanKampen.overlapBasepoint
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))) := by
  exact fundamentalGroupBasedCircleRepresentative_mk _

open Classical in
noncomputable def attachedTwoCellGeometricGeneratorLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    basedCircleLoop
      ((VanKampen.interToLeft
        (attachedCellOuter (X := X) e) (attachedCellInner X D))
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀)) where
  val := (VanKampen.interToLeft
    (attachedCellOuter (X := X) e) (attachedCellInner X D)).comp
      (fundamentalGroupBasedCircleRepresentative
        (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
          (VanKampen.overlapBasepoint
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))).1
  property := by
    change (VanKampen.interToLeft
      (attachedCellOuter (X := X) e) (attachedCellInner X D))
        ((fundamentalGroupBasedCircleRepresentative
          (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
            (VanKampen.overlapBasepoint
              (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))).1 0) = _
    rw [(fundamentalGroupBasedCircleRepresentative
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))).2]

theorem attachedTwoCellGeometricGeneratorLoop_mk_heq
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Path.Homotopic.Quotient.mk
        (circleToPath (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀)) ≍
      FundamentalGroup.toPath ((VanKampen.fundamentalGroupInterToLeft
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
        (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
          (VanKampen.overlapBasepoint
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))) := by
  let z := attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
    (VanKampen.overlapBasepoint
      (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀)
  let f := VanKampen.interToLeft
    (attachedCellOuter (X := X) e) (attachedCellInner X D)
  have hcircle :
      circleToPath (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀) =
        (fundamentalGroupPathRepresentative z).map f.continuous := by
    apply Path.ext
    funext t
    change f (pathToCircle (fundamentalGroupPathRepresentative z)
      ((t : unitInterval).val : loopCircle)) = f (fundamentalGroupPathRepresentative z t)
    exact congrArg f (pathToCircle_coe (fundamentalGroupPathRepresentative z) t)
  have hmap : Path.Homotopic.Quotient.mk
        (circleToPath (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀)) =
      FundamentalGroup.toPath (FundamentalGroup.map f
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀) z) := by
    rw [hcircle, Path.Homotopic.Quotient.mk_map,
      fundamentalGroupPathRepresentative_mk]
    rfl
  exact (heq_of_eq hmap).trans
    ((VanKampen.end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk
      (VanKampen.interToLeft_overlapBasepoint
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).symm)).1
    (VanKampen.fundamentalGroup_mapOfEq_heq_map f
      (VanKampen.overlapBasepoint
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀)
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1)
      (VanKampen.interToLeft_overlapBasepoint
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀) z)).symm

open Classical in
noncomputable def attachedTwoCellRadialBoundaryLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    freeLoop ↑(attachedCellOuter (X := X) e) where
  toFun θ := attachedCellOuterRadialExpansion (X := X) e
    (1, (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 θ)
  continuous_toFun :=
    (continuous_attachedCellOuterRadialExpansion e hX hD hboundary).comp
      (continuous_const.prodMk
        (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1.continuous)

theorem attachedTwoCellGeometricGeneratorLoop_homotopic_radialBoundary
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1.Homotopic
      (attachedTwoCellRadialBoundaryLoop e hX hD hboundary x₀ hx₀) := by
  refine ⟨⟨⟨fun z : unitInterval × loopCircle =>
    attachedCellOuterRadialExpansion (X := X) e
      (z.1, (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 z.2),
    (continuous_attachedCellOuterRadialExpansion e hX hD hboundary).comp
      (continuous_fst.prodMk
        ((attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1.continuous.comp
          continuous_snd))⟩, ?_, ?_⟩⟩
  · intro θ
    exact attachedCellOuterRadialExpansion_zero e _
  · intro θ
    rfl

open Classical in
noncomputable def attachedTwoCellRadialBoundaryLoopInBase
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    freeLoop (attachedCellOuterBase (X := X) e) where
  toFun θ := ⟨attachedTwoCellRadialBoundaryLoop e hX hD hboundary x₀ hx₀ θ,
    attachedCellOuterRadialExpansion_one_mem_base e hboundary _⟩
  continuous_toFun := Continuous.subtype_mk
    (attachedTwoCellRadialBoundaryLoop e hX hD hboundary x₀ hx₀).continuous _

open Classical in
noncomputable def attachedTwoCellBoundaryLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    freeLoop X :=
  FreeLoop.postcompose
    ⟨attachedCellOuterBaseHomeomorph e hboundary,
      (attachedCellOuterBaseHomeomorph e hboundary).continuous⟩
    (attachedTwoCellRadialBoundaryLoopInBase e hX hD hboundary x₀ hx₀)

open Classical in
noncomputable def attachedCellBaseToOuter
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    C(X, ↑(attachedCellOuter (X := X) e)) :=
  ⟨fun x => ((attachedCellOuterBaseHomeomorph e hboundary).symm x).1,
    continuous_subtype_val.comp
      (attachedCellOuterBaseHomeomorph e hboundary).symm.continuous⟩

theorem attachedTwoCellBoundaryLoop_postcompose_baseToOuter
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
        (attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀) =
      attachedTwoCellRadialBoundaryLoop e hX hD hboundary x₀ hx₀ := by
  ext θ
  exact congrArg
    (fun y : attachedCellOuterBase (X := X) e => ((y.1.1 : AttachedCellUnion X D) : Y))
    ((attachedCellOuterBaseHomeomorph e hboundary).symm_apply_apply
      ((attachedTwoCellRadialBoundaryLoopInBase e hX hD hboundary x₀ hx₀) θ))

theorem attachedTwoCellGeometricGeneratorLoop_homotopic_boundaryLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1.Homotopic
      (FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
        (attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀)) := by
  rw [attachedTwoCellBoundaryLoop_postcompose_baseToOuter]
  exact attachedTwoCellGeometricGeneratorLoop_homotopic_radialBoundary
    e hX hD hboundary x₀ hx₀

theorem attachedTwoCellBoundaryLoop_mem_attached_cell
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D)
    (θ : loopCircle) :
    ((attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀ θ : X) : Y) ∈ D := by
  change ((attachedCellOuterRadialExpansion (X := X) e
    (1, (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 θ)).1 :
      AttachedCellUnion X D).1 ∈ D
  have hyD :
      (((attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 θ).1 :
        AttachedCellUnion X D).1 ∈ D := by
    let y := (fundamentalGroupBasedCircleRepresentative
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))).1 θ
    exact y.1.2.resolve_left y.2.2
  by_cases hy :
      (((attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 θ).1 :
        AttachedCellUnion X D).1 ∈ X
  · rw [attachedCellOuterRadialExpansion_of_mem_base e 1 _ hy]
    exact hyD
  · rw [attachedCellOuterRadialExpansion_of_mem_disk e hboundary 1 _ hyD]
    exact (e _).2

theorem attachedCellOuter_union_inner
    {Y : Type*} [TopologicalSpace Y] {X D : Set Y} {n : ℕ}
    (e : ClosedCell n ≃ₜ D)
    (hboundary : ∀ d : ClosedCell n, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1) :
    attachedCellOuter (X := X) e ∪ attachedCellInner X D = Set.univ := by
  ext y
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hy : y = attachedCellCenter e
  · right
    change (y : Y) ∉ X
    rw [hy]
    intro hcenter
    have hnorm := (hboundary (closedCellCenter n)).1 hcenter
    norm_num [closedCellCenter] at hnorm
  · left
    change y ≠ attachedCellCenter e
    exact hy

open Classical in
theorem ker_fundamentalGroup_attachedCellOuterToUnion_eq_normalClosure
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    MonoidHom.ker
        (VanKampen.fundamentalGroupLeftToAmbient
          (attachedCellOuter (X := X) e) x₀ hx₀.1).hom =
      Subgroup.normalClosure
        ({(VanKampen.fundamentalGroupInterToLeft
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
            (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
              (VanKampen.overlapBasepoint
                (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))} :
          Set (FundamentalGroup (attachedCellOuter (X := X) e)
            (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1))) := by
  let _ : PathConnectedSpace ↑(attachedCellOuter (X := X) e) :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let _ : ContractibleSpace (attachedCellInner X D) :=
    contractibleSpace_attachedCellInner e hboundary
  let _ : SimplyConnectedSpace (attachedCellInner X D) := inferInstance
  let _ : PathConnectedSpace
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) :=
    pathConnectedSpace_attachedCellOverlap_two e hboundary
  exact VanKampen.ker_fundamentalGroupLeftToAmbient_eq_normalClosure_singleton
    (attachedCellOuter (X := X) e) (attachedCellInner X D)
    (isOpen_attachedCellOuter e) (isOpen_attachedCellInner hX)
    (attachedCellOuter_union_inner e hboundary) x₀ hx₀
    (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
      (VanKampen.overlapBasepoint
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))
    (fundamentalGroup_attachedCellOverlap_two_mem_zpowers e hboundary _)

open Classical in
theorem surjective_fundamentalGroup_attachedCellOuterToUnion
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Function.Surjective
      (VanKampen.fundamentalGroupLeftToAmbient
        (attachedCellOuter (X := X) e) x₀ hx₀.1).hom := by
  let _ : PathConnectedSpace ↑(attachedCellOuter (X := X) e) :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let _ : ContractibleSpace (attachedCellInner X D) :=
    contractibleSpace_attachedCellInner e hboundary
  let _ : SimplyConnectedSpace (attachedCellInner X D) := inferInstance
  let _ : PathConnectedSpace
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) :=
    pathConnectedSpace_attachedCellOverlap_two e hboundary
  exact VanKampen.surjective_fundamentalGroupLeftToAmbient
    (attachedCellOuter (X := X) e) (attachedCellInner X D)
    (isOpen_attachedCellOuter e) (isOpen_attachedCellInner hX)
    (attachedCellOuter_union_inner e hboundary) x₀ hx₀

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CellAttachmentKernel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryGeneration.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

universe u

open Classical in
noncomputable def attachedTwoCellGeometricGeneratorLoopAtLeft
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    basedCircleLoop
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) where
  val := (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1
  property := (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).2.trans
    (VanKampen.interToLeft_overlapBasepoint
      (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀)

theorem attachedTwoCellGeometricGeneratorLoopAtLeft_mk
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Path.Homotopic.Quotient.mk
        (circleToPath (attachedTwoCellGeometricGeneratorLoopAtLeft e hboundary x₀ hx₀)) =
      FundamentalGroup.toPath ((VanKampen.fundamentalGroupInterToLeft
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
        (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
          (VanKampen.overlapBasepoint
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))) := by
  exact eq_of_heq
    (attachedTwoCellGeometricGeneratorLoop_mk_heq e hboundary x₀ hx₀)

theorem attachedTwoCellKernelGeneratorLoop_homotopic_boundaryLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀).1.Homotopic
      (FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
        (attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀)) := by
  have hclasses : Path.Homotopic.Quotient.mk
        (circleToPath (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀)) =
      Path.Homotopic.Quotient.mk
        (circleToPath
          (attachedTwoCellGeometricGeneratorLoopAtLeft e hboundary x₀ hx₀)) :=
    (attachedTwoCellKernelGeneratorLoop_mk e hboundary x₀ hx₀).trans
      (attachedTwoCellGeometricGeneratorLoopAtLeft_mk e hboundary x₀ hx₀).symm
  have hpaths := Path.Homotopic.Quotient.eq.mp hclasses
  have hloops := pathToCircle_homotopic hpaths
  have hkernel := congrArg Subtype.val
    ((basedPathCircleHomeomorph _).right_inv
      (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀))
  have hgeometric := congrArg Subtype.val
    ((basedPathCircleHomeomorph _).right_inv
      (attachedTwoCellGeometricGeneratorLoopAtLeft e hboundary x₀ hx₀))
  change pathToCircle
      (circleToPath (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀)) =
    (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀).1 at hkernel
  change pathToCircle
      (circleToPath
        (attachedTwoCellGeometricGeneratorLoopAtLeft e hboundary x₀ hx₀)) =
    (attachedTwoCellGeometricGeneratorLoopAtLeft e hboundary x₀ hx₀).1 at hgeometric
  rw [hkernel, hgeometric] at hloops
  exact hloops.trans
    (attachedTwoCellGeometricGeneratorLoop_homotopic_boundaryLoop
      e hX hD hboundary x₀ hx₀)

open Classical in
theorem ker_fundamentalGroupMap_attachedCellOuter_eq_normalClosure
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    MonoidHom.ker (FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1)) =
      Subgroup.normalClosure
        ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (circleToPath (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀)))} :
          Set (FundamentalGroup (attachedCellOuter (X := X) e)
            (VanKampen.leftBasepoint
              (attachedCellOuter (X := X) e) x₀ hx₀.1))) := by
  have hmaps :
      (VanKampen.fundamentalGroupLeftToAmbient
        (attachedCellOuter (X := X) e) x₀ hx₀.1).hom =
      FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) := by
    ext1 g
    exact eq_of_heq
      (VanKampen.fundamentalGroup_mapOfEq_heq_map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) x₀
        (VanKampen.leftBasepoint_toAmbient
          (attachedCellOuter (X := X) e) x₀ hx₀.1) g)
  calc
    MonoidHom.ker (FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1)) =
        MonoidHom.ker
          (VanKampen.fundamentalGroupLeftToAmbient
            (attachedCellOuter (X := X) e) x₀ hx₀.1).hom :=
      congrArg MonoidHom.ker hmaps.symm
    _ = Subgroup.normalClosure
        ({(VanKampen.fundamentalGroupInterToLeft
            (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀).hom
            (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
              (VanKampen.overlapBasepoint
                (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))} :
          Set (FundamentalGroup (attachedCellOuter (X := X) e)
            (VanKampen.leftBasepoint
              (attachedCellOuter (X := X) e) x₀ hx₀.1))) :=
      ker_fundamentalGroup_attachedCellOuterToUnion_eq_normalClosure
        e hX hD hboundary x₀ hx₀
    _ = Subgroup.normalClosure
        ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (circleToPath (attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀)))} :
          Set (FundamentalGroup (attachedCellOuter (X := X) e)
            (VanKampen.leftBasepoint
              (attachedCellOuter (X := X) e) x₀ hx₀.1))) := by
      rw [attachedTwoCellKernelGeneratorLoop_mk]

open Classical in
theorem surjective_fundamentalGroupMap_attachedCellOuter
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Function.Surjective (FundamentalGroup.map
      (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1)) := by
  have hmaps :
      (VanKampen.fundamentalGroupLeftToAmbient
        (attachedCellOuter (X := X) e) x₀ hx₀.1).hom =
      FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) := by
    ext1 g
    exact eq_of_heq
      (VanKampen.fundamentalGroup_mapOfEq_heq_map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1) x₀
        (VanKampen.leftBasepoint_toAmbient
          (attachedCellOuter (X := X) e) x₀ hx₀.1) g)
  rw [← hmaps]
  exact surjective_fundamentalGroup_attachedCellOuterToUnion
    e hX hD hboundary x₀ hx₀

theorem pathHomotopicQuotient_map_trans
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ a₂ : A} (p : Path.Homotopic.Quotient a₀ a₁)
    (q : Path.Homotopic.Quotient a₁ a₂) (f : C(A, C)) :
    Path.Homotopic.Quotient.map (p.trans q) f =
      (Path.Homotopic.Quotient.map p f).trans
        (Path.Homotopic.Quotient.map q f) := by
  induction p, q using Path.Homotopic.Quotient.ind₂ with
  | mk p q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

theorem pathHomotopicQuotient_map_symm
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ : A} (p : Path.Homotopic.Quotient a₀ a₁) (f : C(A, C)) :
    Path.Homotopic.Quotient.map p.symm f =
      (Path.Homotopic.Quotient.map p f).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem fundamentalGroupChangeBasepoint_map
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ : A} (f : C(A, C)) (q : Path a₀ a₁)
    (g : FundamentalGroup A a₁) :
    fundamentalGroupChangeBasepoint (q.map f.continuous)
        (FundamentalGroup.map f a₁ g) =
      FundamentalGroup.map f a₀ (fundamentalGroupChangeBasepoint q g) := by
  rw [fundamentalGroupChangeBasepoint_apply, fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (q.map f.continuous))
      (FundamentalGroup.map f a₁ g).asHom).trans
        (Path.Homotopic.Quotient.symm
          (Path.Homotopic.Quotient.mk (q.map f.continuous))) = _
  change ((Path.Homotopic.Quotient.mk (q.map f.continuous)).trans
      (Path.Homotopic.Quotient.map g.asHom f)).trans
        (Path.Homotopic.Quotient.mk (q.map f.continuous)).symm =
    Path.Homotopic.Quotient.map
      (((Path.Homotopic.Quotient.mk q).trans g.asHom).trans
        (Path.Homotopic.Quotient.mk q).symm) f
  rw [pathHomotopicQuotient_map_trans, pathHomotopicQuotient_map_trans,
    pathHomotopicQuotient_map_symm, Path.Homotopic.Quotient.mk_map]

open Classical in
theorem FreeLoop.conjugacyClass_postcompose
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    [PathConnectedSpace A] [PathConnectedSpace C]
    (f : C(A, C)) (γ : freeLoop A) (a : A) :
    FreeLoop.conjugacyClass (FreeLoop.postcompose f γ) (f a) =
      ConjClasses.map (FundamentalGroup.map f a)
        (FreeLoop.conjugacyClass γ a) := by
  let δ := FreeLoop.basedRepresentative γ a
  let δf : basedCircleLoop (f a) := ⟨f.comp δ.1, by
    change f (δ.1 0) = f a
    rw [δ.2]⟩
  have hδf : δf.1.Homotopic (FreeLoop.postcompose f γ) :=
    (ContinuousMap.Homotopic.refl f).comp
      (FreeLoop.basedRepresentative_homotopic γ a)
  have hsource := FreeLoop.conjugacyClass_eq_mk_circleToPath γ a δ
    (FreeLoop.basedRepresentative_homotopic γ a)
  calc
    FreeLoop.conjugacyClass (FreeLoop.postcompose f γ) (f a) =
        ConjClasses.mk (basedCircleFundamentalGroupClass δf) :=
      FreeLoop.conjugacyClass_eq_mk_circleToPath _ _ δf hδf
    _ = ConjClasses.map (FundamentalGroup.map f a)
        (ConjClasses.mk (basedCircleFundamentalGroupClass δ)) := by
      change ConjClasses.mk (basedCircleFundamentalGroupClass δf) =
        ConjClasses.mk (FundamentalGroup.map f a (basedCircleFundamentalGroupClass δ))
      congr 1
    _ = ConjClasses.map (FundamentalGroup.map f a)
        (FreeLoop.conjugacyClass γ a) := congrArg _ hsource.symm

open Classical in
theorem loopClassMeets_postcompose_map
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    [PathConnectedSpace A] [PathConnectedSpace C]
    (f : C(A, C)) (γ : freeLoop A) (a : A)
    (N : Subgroup (FundamentalGroup A a))
    (hγ : loopClassMeets γ a N) :
    loopClassMeets (FreeLoop.postcompose f γ) (f a)
      (N.map (FundamentalGroup.map f a)) := by
  obtain ⟨g, hgC, hgN⟩ := hγ
  refine ⟨FundamentalGroup.map f a g, ?_, ⟨g, hgN, rfl⟩⟩
  rw [FreeLoop.conjugacyClass_postcompose]
  apply ConjClasses.mem_carrier_iff_mk_eq.mpr
  change ConjClasses.map (FundamentalGroup.map f a) (ConjClasses.mk g) =
    ConjClasses.map (FundamentalGroup.map f a) (FreeLoop.conjugacyClass γ a)
  rw [ConjClasses.mem_carrier_iff_mk_eq.mp hgC]

open Classical in
noncomputable def attachedTwoCellOverlapPoint
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) := by
  let _ : PathConnectedSpace
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) :=
    pathConnectedSpace_attachedCellOverlap_two e hboundary
  exact Classical.choice inferInstance

open Classical in
theorem attachedCellOverlapTwoGeneratorCircle_surjective
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x : ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D)) :
    Function.Surjective (fun θ : loopCircle =>
      attachedCellOverlapTwoHomotopyEquivCircle e hboundary
        ((fundamentalGroupBasedCircleRepresentative
          (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary x)).1 θ)) := by
  let h := attachedCellOverlapTwoHomotopyEquivCircle e hboundary
  let g := attachedCellOverlapTwoFundamentalGroupGenerator e hboundary x
  let γ := fundamentalGroupBasedCircleRepresentative g
  let F := fundamentalGroupMulEquivOfHomotopyEquiv h x (h x) rfl
  let q := attachedCellOverlapTwoFundamentalGroupEquivInt e hboundary x
  have hqg : q g = Multiplicative.ofAdd (1 : ℤ) := q.apply_symm_apply _
  have hg_ne : g ≠ 1 := by
    intro hg
    rw [hg, map_one] at hqg
    have hz : (0 : ℤ) = 1 := congrArg
      (fun z : Multiplicative ℤ => Multiplicative.toAdd z) hqg
    norm_num at hz
  by_contra hsurj
  rw [Function.Surjective] at hsurj
  simp only [not_forall] at hsurj
  obtain ⟨y, hy⟩ := hsurj
  simp only [not_exists] at hy
  have hxy : h x ≠ y := by
    intro hxy
    apply hy 0
    change h (γ.1 0) = y
    rw [γ.property, hxy]
  let U : Set Circle := {y}ᶜ
  let _ : SimplyConnectedSpace U := by
    exact simplyConnectedSpace_sphere_compl_point (y : ℂ) (Circle.norm_coe y)
  let γU : basedCircleLoop (⟨h x, hxy⟩ : U) := {
    val := {
      toFun θ := ⟨h (γ.1 θ), hy θ⟩
      continuous_toFun := Continuous.subtype_mk
        (h.continuous.comp γ.1.continuous) _
    }
    property := by
      apply Subtype.ext
      exact congrArg h γ.property
  }
  let j : C(U, Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  have hγU : basedCircleFundamentalGroupClass γU = 1 := Subsingleton.elim _ _
  have hmaps : F (basedCircleFundamentalGroupClass γ) =
      FundamentalGroup.map j (⟨h x, hxy⟩ : U)
        (basedCircleFundamentalGroupClass γU) := by
    change (↑F : FundamentalGroup _ x →* FundamentalGroup Circle (h x))
        (basedCircleFundamentalGroupClass γ) = _
    rw [show (↑F : FundamentalGroup _ x →* FundamentalGroup Circle (h x)) =
        FundamentalGroup.mapOfEq h.toFun rfl from
      fundamentalGroupMulEquivOfHomotopyEquiv_toMonoidHom h x (h x) rfl]
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk (circleToPath γ)) h.toFun =
      Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk (circleToPath γU)) j
    rw [← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    congr 1
  have hF : F (basedCircleFundamentalGroupClass γ) = 1 := by
    rw [hmaps, hγU, map_one]
  apply hg_ne
  have hγ : basedCircleFundamentalGroupClass γ = g :=
    CategoryTheory.End.ext (fundamentalGroupBasedCircleRepresentative_mk g)
  rw [hγ] at hF
  exact F.injective (hF.trans (map_one F).symm)

theorem attachedCellOuterRadialExpansion_one_overlap
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (z : ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D)) :
    ((attachedCellOuterRadialExpansion (X := X) e
      (1, VanKampen.interToLeft
        (attachedCellOuter (X := X) e) (attachedCellInner X D) z)).1 : Y) =
      e (cellBoundaryInclusion 2
        (cellBoundaryTwoHomeomorphCircle.symm
          (attachedCellOverlapTwoHomotopyEquivCircle e hboundary z))) := by
  let y := VanKampen.interToLeft
    (attachedCellOuter (X := X) e) (attachedCellInner X D) z
  have hyD : (y.1 : Y) ∈ D := z.1.2.resolve_left z.2.2
  have hcoord :
      ((e.symm ⟨y.1, hyD⟩ : ClosedCell 2) : EuclideanSpace ℝ (Fin 2)) =
        ((attachedCellInnerHomeomorphCellInterior e hboundary
          (⟨z.1, z.2.2⟩ : attachedCellInner X D) : CellInterior 2) :
            EuclideanSpace ℝ (Fin 2)) := by
    rfl
  rw [attachedCellOuterRadialExpansion_of_mem_disk e hboundary 1 y hyD]
  rw [attachedCellOuterDisk_parametrization]
  apply congrArg Subtype.val
  apply congrArg e
  apply Subtype.ext
  rw [show (attachedCellOuterDiskHomeomorphPuncturedClosedCell e)
      (attachedCellOuterDiskRadialExpansion (X := X) e (1, ⟨y, hyD⟩)) =
        puncturedClosedCellRadialExpansion 2 1
          (attachedCellOuterDiskHomeomorphPuncturedClosedCell e ⟨y, hyD⟩) from
    (attachedCellOuterDiskHomeomorphPuncturedClosedCell e).apply_symm_apply _]
  rw [show attachedCellOverlapTwoHomotopyEquivCircle e hboundary z =
      cellBoundaryTwoHomeomorphCircle
        (Homotopy.boundaryNormalize
          ((attachedCellOverlapHomeomorphPuncturedCellInterior e hboundary z).1 :
            EuclideanSpace ℝ (Fin 2))
          (attachedCellOverlapHomeomorphPuncturedCellInterior e hboundary z).2) from rfl]
  rw [cellBoundaryTwoHomeomorphCircle.symm_apply_apply]
  simp [puncturedClosedCellRadialExpansion, puncturedClosedCellRadialScale,
    Homotopy.boundaryNormalize, attachedCellOuterDiskHomeomorphPuncturedClosedCell,
    attachedCellOverlapHomeomorphPuncturedCellInterior, cellBoundaryInclusion, y, hcoord]

theorem attachedTwoCellBoundaryLoop_apply
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D)
    (θ : loopCircle) :
    ((attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀ θ : X) : Y) =
      e (cellBoundaryInclusion 2
        (cellBoundaryTwoHomeomorphCircle.symm
          (attachedCellOverlapTwoHomotopyEquivCircle e hboundary
            ((fundamentalGroupBasedCircleRepresentative
              (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
                (VanKampen.overlapBasepoint
                  (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀))).1 θ)))) := by
  change ((attachedCellOuterRadialExpansion (X := X) e
    (1, (attachedTwoCellGeometricGeneratorLoop e hboundary x₀ hx₀).1 θ)).1 : Y) = _
  exact attachedCellOuterRadialExpansion_one_overlap e hboundary _

open Classical in
theorem attachedTwoCellBoundaryLoop_range_eq_inter
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x₀ : AttachedCellUnion X D)
    (hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    Set.range (fun θ =>
      ((attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀ θ : X) : Y)) =
        X ∩ D := by
  apply Set.Subset.antisymm
  · rintro y ⟨θ, rfl⟩
    exact ⟨(attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀ θ).2,
      attachedTwoCellBoundaryLoop_mem_attached_cell
        e hX hD hboundary x₀ hx₀ θ⟩
  · intro y hy
    let d : ClosedCell 2 := e.symm ⟨y, hy.2⟩
    have hedy : (e d : Y) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.2⟩)
    have hd : ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      (hboundary d).1 (hedy.symm ▸ hy.1)
    let b : CellBoundary 2 := ⟨d, hd⟩
    let z := VanKampen.overlapBasepoint
      (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀ hx₀
    obtain ⟨θ, hθ⟩ :=
      attachedCellOverlapTwoGeneratorCircle_surjective e hboundary z
        (cellBoundaryTwoHomeomorphCircle b)
    refine ⟨θ, ?_⟩
    change ((attachedTwoCellBoundaryLoop e hX hD hboundary x₀ hx₀ θ : X) : Y) = y
    rw [attachedTwoCellBoundaryLoop_apply]
    dsimp [z] at hθ
    rw [hθ, cellBoundaryTwoHomeomorphCircle.symm_apply_apply]
    change (e d : Y) = y
    exact hedy

open Classical in
noncomputable def attachedTwoCellFundamentalGroupHom
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    FundamentalGroup X p →*
      FundamentalGroup (AttachedCellUnion X D)
        ((VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
          (attachedCellBaseToOuter e hboundary p)) :=
  (FundamentalGroup.map
      (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
      (attachedCellBaseToOuter e hboundary p)).comp
    (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p)

open Classical in
noncomputable def attachedCellBaseToOuterHomotopyEquiv
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    X ≃ₕ ↑(attachedCellOuter (X := X) e) := by
  let h := (attachedCellOuterHomotopyEquivBase e hX hD hboundary).symm
  have hfun : h.toFun = attachedCellBaseToOuter e hboundary := by
    ext x
    rfl
  exact {
    toFun := attachedCellBaseToOuter e hboundary
    invFun := h.invFun
    left_inv := by simpa [← hfun] using h.left_inv
    right_inv := by simpa [← hfun] using h.right_inv
  }

open Classical in
theorem bijective_fundamentalGroupMap_attachedCellBaseToOuter
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    Function.Bijective (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p) := by
  let hbase : attachedCellBaseToOuter e hboundary p =
      attachedCellBaseToOuter e hboundary p := rfl
  have hbij := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (attachedCellBaseToOuterHomotopyEquiv e hX hD hboundary) p
    (attachedCellBaseToOuter e hboundary p) hbase
  change Function.Bijective
    (FundamentalGroup.mapOfEq (attachedCellBaseToOuter e hboundary) hbase) at hbij
  have hmaps :
      FundamentalGroup.mapOfEq (attachedCellBaseToOuter e hboundary) hbase =
        FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply]
    rw [show hbase = rfl from Subsingleton.elim _ _,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hbij
  exact hbij

open Classical in
theorem surjective_fundamentalGroupMap_attachedCellOuter_at
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (p : X) :
    Function.Surjective (FundamentalGroup.map
      (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
      (attachedCellBaseToOuter e hboundary p)) := by
  let _ : PathConnectedSpace ↑(attachedCellOuter (X := X) e) :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let x := attachedTwoCellOverlapPoint e hboundary
  let x₀ : AttachedCellUnion X D := x.1
  have hx₀ : x₀ ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D := x.2
  let pU := attachedCellBaseToOuter e hboundary p
  let xU := VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀ hx₀.1
  let q : Path pU xU := PathConnectedSpace.somePath pU xU
  let j := VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)
  let qA := q.map j.continuous
  have hsurj := surjective_fundamentalGroupMap_attachedCellOuter
    e hX hD hboundary x₀ hx₀
  intro y
  obtain ⟨g, hg⟩ := hsurj ((fundamentalGroupChangeBasepoint qA).symm y)
  refine ⟨fundamentalGroupChangeBasepoint q g, ?_⟩
  calc
    FundamentalGroup.map j pU (fundamentalGroupChangeBasepoint q g) =
        fundamentalGroupChangeBasepoint qA (FundamentalGroup.map j xU g) :=
      (fundamentalGroupChangeBasepoint_map j q g).symm
    _ = fundamentalGroupChangeBasepoint qA ((fundamentalGroupChangeBasepoint qA).symm y) :=
      congrArg (fundamentalGroupChangeBasepoint qA) hg
    _ = y := (fundamentalGroupChangeBasepoint qA).apply_symm_apply y

open Classical in
theorem surjective_attachedTwoCellFundamentalGroupHom
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (p : X) : Function.Surjective (attachedTwoCellFundamentalGroupHom e hboundary p) :=
  (surjective_fundamentalGroupMap_attachedCellOuter_at e hX hD hboundary p).comp
    (bijective_fundamentalGroupMap_attachedCellBaseToOuter e hX hD hboundary p).2

open Classical in
noncomputable def attachedTwoCellBoundaryFreeLoop
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    freeLoop X :=
  attachedTwoCellBoundaryLoop e hX hD hboundary
    (attachedTwoCellOverlapPoint e hboundary).1
    (attachedTwoCellOverlapPoint e hboundary).2

theorem attachedTwoCellBoundaryFreeLoop_mem_attached_cell
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (θ : loopCircle) :
    ((attachedTwoCellBoundaryFreeLoop e hX hD hboundary θ : X) : Y) ∈ D :=
  attachedTwoCellBoundaryLoop_mem_attached_cell e hX hD hboundary
    (attachedTwoCellOverlapPoint e hboundary).1
    (attachedTwoCellOverlapPoint e hboundary).2 θ

open Classical in
theorem ker_attachedTwoCellFundamentalGroupHom_le_of_loopClassMeets
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (p : X) (N : Subgroup (FundamentalGroup X p)) [N.Normal]
    (hN : loopClassMeets (attachedTwoCellBoundaryFreeLoop e hX hD hboundary) p N) :
    MonoidHom.ker (attachedTwoCellFundamentalGroupHom e hboundary p) ≤ N := by
  let U := attachedCellOuter (X := X) e
  let A := AttachedCellUnion X D
  let a := FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p
  let pU := attachedCellBaseToOuter e hboundary p
  let j := VanKampen.subsetToAmbient U
  let i := FundamentalGroup.map j pU
  let x := attachedTwoCellOverlapPoint e hboundary
  let x₀ : A := x.1
  have hx₀ : x₀ ∈ U ∩ attachedCellInner X D := x.2
  let xU := VanKampen.leftBasepoint U x₀ hx₀.1
  let q : Path pU xU := by
    let _ : PathConnectedSpace U :=
      pathConnectedSpace_attachedCellOuter e hX hD hboundary
    exact PathConnectedSpace.somePath pU xU
  let qA := q.map j.continuous
  let γ := attachedTwoCellKernelGeneratorLoop e hboundary x₀ hx₀
  let Nouter := N.map a
  have ha := bijective_fundamentalGroupMap_attachedCellBaseToOuter
    e hX hD hboundary p
  let _ : PathConnectedSpace U :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let _ : Nouter.Normal := Subgroup.Normal.map (inferInstance : N.Normal) a ha.2
  have hmeet : loopClassMeets
      (FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
        (attachedTwoCellBoundaryFreeLoop e hX hD hboundary)) pU Nouter :=
    loopClassMeets_postcompose_map (attachedCellBaseToOuter e hboundary)
      (attachedTwoCellBoundaryFreeLoop e hX hD hboundary) p N hN
  have hcarrier := (loopClassMeets_iff_carrier_subset
    (FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
      (attachedTwoCellBoundaryFreeLoop e hX hD hboundary)) pU Nouter).mp hmeet
  have hhom : γ.1.Homotopic
      (FreeLoop.postcompose (attachedCellBaseToOuter e hboundary)
        (attachedTwoCellBoundaryFreeLoop e hX hD hboundary)) :=
    attachedTwoCellKernelGeneratorLoop_homotopic_boundaryLoop
      e hX hD hboundary x₀ hx₀
  have hclass := FreeLoop.conjugacyClass_eq_of_homotopic hhom pU
  have halong := FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q γ
  have hrepresentative : loopRepresentativeAlong q γ ∈ Nouter := by
    apply hcarrier
    apply ConjClasses.mem_carrier_iff_mk_eq.mpr
    exact halong.symm.trans hclass
  let N₀ := Nouter.comap (fundamentalGroupChangeBasepoint q).toMonoidHom
  let _ : N₀.Normal := Subgroup.Normal.comap (inferInstance : Nouter.Normal)
    (fundamentalGroupChangeBasepoint q).toMonoidHom
  have hgenerator :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToPath γ)) ∈ N₀ := by
    change fundamentalGroupChangeBasepoint q
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToPath γ))) ∈ Nouter
    exact hrepresentative
  have hclosure : Subgroup.normalClosure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToPath γ))} :
        Set (FundamentalGroup U xU)) ≤ N₀ := by
    apply Subgroup.normalClosure_le_normal
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hgenerator
  intro g hg
  have hfg := MonoidHom.mem_ker.mp hg
  change i (a g) = 1 at hfg
  let g₀ := (fundamentalGroupChangeBasepoint q).symm (a g)
  have hag : fundamentalGroupChangeBasepoint q g₀ = a g :=
    (fundamentalGroupChangeBasepoint q).apply_symm_apply (a g)
  have hi₀ : FundamentalGroup.map j xU g₀ = 1 := by
    apply (fundamentalGroupChangeBasepoint qA).injective
    rw [fundamentalGroupChangeBasepoint_map]
    rw [hag, hfg, map_one]
  have hg₀closure : g₀ ∈ Subgroup.normalClosure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToPath γ))} :
        Set (FundamentalGroup U xU)) := by
    rw [← ker_fundamentalGroupMap_attachedCellOuter_eq_normalClosure
      e hX hD hboundary x₀ hx₀]
    exact MonoidHom.mem_ker.mpr hi₀
  have hg₀N : g₀ ∈ N₀ := hclosure hg₀closure
  have hagN : a g ∈ Nouter := by
    rw [← hag]
    exact hg₀N
  obtain ⟨n, hn, hng⟩ := hagN
  rw [← ha.1 hng]
  exact hn

def attachedCellUnionInclusion
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} :
    C(X, AttachedCellUnion X D) :=
  ContinuousMap.inclusion subset_union_left

theorem attachedCellBaseToUnion
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)).comp
        (attachedCellBaseToOuter e hboundary) =
      attachedCellUnionInclusion := by
  ext x
  rfl

open Classical in
theorem bijective_fundamentalGroupMap_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (e : C(X, Y)) x) := by
  let h : e x = e x := rfl
  have hbij := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) h
  change Function.Bijective (FundamentalGroup.mapOfEq (e : C(X, Y)) h) at hbij
  have hmaps : FundamentalGroup.mapOfEq (e : C(X, Y)) h =
      FundamentalGroup.map (e : C(X, Y)) x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply]
    rw [show h = rfl from Subsingleton.elim _ _, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hbij
  exact hbij

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sphereWithDiskInteriorsRemoved {k : ℕ} (B : Set E) (D : Fin k → Set E) : Set E :=
  B ∩ ⋂ i, closure (B \ D i)

def diskAttachmentStage {k : ℕ} (B : Set E) (D : Fin k → Set E) :
    List (Fin k) → Set E
  | [] => sphereWithDiskInteriorsRemoved B D
  | i :: l => diskAttachmentStage B D l ∪ D i

omit [NormedSpace ℝ E] in
theorem mem_diskAttachmentStage_iff {k : ℕ} (B : Set E) (D : Fin k → Set E)
    (l : List (Fin k)) (x : E) :
    x ∈ diskAttachmentStage B D l ↔
      x ∈ sphereWithDiskInteriorsRemoved B D ∨ ∃ i ∈ l, x ∈ D i := by
  induction l with
  | nil => simp [diskAttachmentStage]
  | cons i l ih =>
      simp only [diskAttachmentStage, mem_union, ih, List.mem_cons]
      constructor
      · rintro ((hx | ⟨j, hjl, hxj⟩) | hxi)
        · exact Or.inl hx
        · exact Or.inr ⟨j, Or.inr hjl, hxj⟩
        · exact Or.inr ⟨i, Or.inl rfl, hxi⟩
      · rintro (hx | ⟨j, hj | hjl, hxj⟩)
        · exact Or.inl (Or.inl hx)
        · subst j
          exact Or.inr hxj
        · exact Or.inl (Or.inr ⟨j, hjl, hxj⟩)

omit [NormedSpace ℝ E] in
theorem sphereWithDiskInteriorsRemoved_subset {k : ℕ} (B : Set E)
    (D : Fin k → Set E) : sphereWithDiskInteriorsRemoved B D ⊆ B :=
  inter_subset_left

omit [NormedSpace ℝ E] in
theorem diskAttachmentStage_subset {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (hDB : ∀ i, D i ⊆ B) (l : List (Fin k)) : diskAttachmentStage B D l ⊆ B := by
  intro x hx
  rw [mem_diskAttachmentStage_iff] at hx
  rcases hx with hx | ⟨i, -, hxi⟩
  · exact sphereWithDiskInteriorsRemoved_subset B D hx
  · exact hDB i hxi

theorem isClosed_sphereWithDiskInteriorsRemoved [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} (D : Fin k → Set E) (hB : IsPLSphere 2 B) :
    IsClosed (sphereWithDiskInteriorsRemoved B D) :=
  hB.isPolyhedron.isClosed.inter (isClosed_iInter fun _ => isClosed_closure)

theorem isClosed_diskAttachmentStage [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (hB : IsPLSphere 2 B)
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (l : List (Fin k)) : IsClosed (diskAttachmentStage B D l) := by
  induction l with
  | nil => exact isClosed_sphereWithDiskInteriorsRemoved D hB
  | cons i l ih =>
      exact ih.union
        (show IsClosed (D i) from (show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed)

open Classical in
theorem disk_inter_sphereWithDiskInteriorsRemoved [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D)) (i : Fin k) :
    D i ∩ sphereWithDiskInteriorsRemoved B D = q i '' stdSimplexBoundary 2 := by
  have hcommon : D i ∩ closure (B \ D i) = q i '' stdSimplexBoundary 2 :=
    hB.inter_closure_sdiff_eq_image_stdSimplexBoundary (hq i) (hDB i)
  apply Subset.antisymm
  · intro x hx
    rw [← hcommon]
    exact ⟨hx.1, Set.mem_iInter.mp hx.2.2 i⟩
  · intro x hx
    have hxcommon : x ∈ D i ∩ closure (B \ D i) := by
      rw [hcommon]
      exact hx
    refine ⟨hxcommon.1, hDB i hxcommon.1, Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hij : i = j
    · simpa [hij] using hxcommon.2
    · apply subset_closure
      refine ⟨hDB i hxcommon.1, ?_⟩
      intro hxj
      exact Set.disjoint_left.mp (hdisj hij) hxcommon.1 hxj

open Classical in
theorem disk_inter_diskAttachmentStage [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) :
    D i ∩ diskAttachmentStage B D l = q i '' stdSimplexBoundary 2 := by
  apply Subset.antisymm
  · intro x hx
    have hxstage := (mem_diskAttachmentStage_iff B D l x).mp hx.2
    rcases hxstage with hxcore | ⟨j, hjl, hxj⟩
    · rw [← disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i]
      exact ⟨hx.1, hxcore⟩
    · have hij : i ≠ j := by
        intro h
        exact hil (h ▸ hjl)
      exact (Set.disjoint_left.mp (hdisj hij) hx.1 hxj).elim
  · intro x hx
    have hxcore : x ∈ D i ∩ sphereWithDiskInteriorsRemoved B D := by
      rw [disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i]
      exact hx
    exact ⟨hxcore.1, (mem_diskAttachmentStage_iff B D l x).mpr (Or.inl hxcore.2)⟩

noncomputable def diskClosedCellHomeomorph [FiniteDimensional ℝ E]
    {k : ℕ} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (i : Fin k) : ClosedCell 2 ≃ₜ D i :=
  (DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2).symm.trans
    (hq i).homeomorph

theorem stdSimplexClosedCellHomeomorph_norm_eq_one_iff
    (s : Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :
    ‖((DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2 s : ClosedCell 2) :
      EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) := by
  change ‖(DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).symm s).1‖ = 1 ↔ _
  simpa only [mem_sphere_zero_iff_norm, Nat.reduceAdd] using
    (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (EuclideanSpace.equiv (Fin 2) ℝ).symm s)

open Classical in
theorem diskClosedCellHomeomorph_mem_stage_iff [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) (d : ClosedCell 2) :
    ((diskClosedCellHomeomorph q hq i d : D i) : E) ∈ diskAttachmentStage B D l ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let s := (DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2).symm d
  have hinter := disk_inter_diskAttachmentStage q hB hq hDB hdisj hil
  change q i s ∈ diskAttachmentStage B D l ↔ _
  constructor
  · intro hs
    have himage : q i s ∈ q i '' stdSimplexBoundary 2 := by
      rw [← hinter]
      exact ⟨(hq i).bijOn.mapsTo s.2, hs⟩
    obtain ⟨t, ht, hts⟩ := himage
    have hst : s.1 = t := (hq i).bijOn.injOn s.2 ht.1 hts.symm
    have hsboundary : s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) := by
      change ∃ j : Fin 3, s.1 j = 0
      rw [hst]
      exact ht.2
    have hnorm := (stdSimplexClosedCellHomeomorph_norm_eq_one_iff s).mpr hsboundary
    rw [show DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2 s = d from
      (DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2).apply_symm_apply d] at hnorm
    exact hnorm
  · intro hd
    have hnorm :
        ‖((DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2 s).1 :
          EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [show DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2 s = d from
        (DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2).apply_symm_apply d]
      exact hd
    have hsboundary : s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) :=
      (stdSimplexClosedCellHomeomorph_norm_eq_one_iff s).mp hnorm
    have himage : q i s ∈ q i '' stdSimplexBoundary 2 :=
      ⟨s, ⟨s.2, hsboundary⟩, rfl⟩
    rw [← hinter] at himage
    exact himage.2

theorem stdSimplexBoundary_two_nonempty : (stdSimplexBoundary 2).Nonempty := by
  refine ⟨Pi.single (0 : Fin 3) 1, Convexity.StdSimplex.single_mem_coordinateSet ℝ 0, 1, ?_⟩
  simp

open Classical in
theorem pathConnectedSpace_diskAttachmentStage [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (l : List (Fin k)) : PathConnectedSpace (diskAttachmentStage B D l) := by
  induction l with
  | nil =>
      change PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)
      exact inferInstance
  | cons i l ih =>
      let _ : PathConnectedSpace (diskAttachmentStage B D l) := ih
      let _ : PathConnectedSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
        isPathConnected_iff_pathConnectedSpace.mp
          ((Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3)).isPathConnected
            ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin 3)⟩)
      let _ : PathConnectedSpace (D i) :=
        (hq i).homeomorph.surjective.pathConnectedSpace (hq i).homeomorph.continuous
      apply isPathConnected_iff_pathConnectedSpace.mp
      apply (isPathConnected_iff_pathConnectedSpace.mpr
        (inferInstance : PathConnectedSpace (diskAttachmentStage B D l))).union
        (isPathConnected_iff_pathConnectedSpace.mpr
          (inferInstance : PathConnectedSpace (D i)))
      obtain ⟨s, hs⟩ := stdSimplexBoundary_two_nonempty
      have himage : q i s ∈ q i '' stdSimplexBoundary 2 := ⟨s, hs, rfl⟩
      have hxcore : q i s ∈ sphereWithDiskInteriorsRemoved B D := by
        rw [← disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i] at himage
        exact himage.2
      exact ⟨q i s, (mem_diskAttachmentStage_iff B D l (q i s)).mpr (Or.inl hxcore),
        (hq i).bijOn.mapsTo hs.1⟩

omit [NormedSpace ℝ E] in
open Classical in
theorem diskAttachmentStage_eq_sphere
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (hDB : ∀ i, D i ⊆ B) {l : List (Fin k)} (hl : ∀ i, i ∈ l) :
    diskAttachmentStage B D l = B := by
  apply Subset.antisymm (diskAttachmentStage_subset hDB l)
  intro x hxB
  rw [mem_diskAttachmentStage_iff]
  by_cases hxD : ∃ i, x ∈ D i
  · obtain ⟨i, hxi⟩ := hxD
    exact Or.inr ⟨i, hl i, hxi⟩
  · left
    refine ⟨hxB, Set.mem_iInter.mpr ?_⟩
    intro i
    apply subset_closure
    exact ⟨hxB, fun hxi => hxD ⟨i, hxi⟩⟩

omit [NormedSpace ℝ E] in
open Classical in
theorem diskAttachmentStage_finRange_eq_sphere
    {k : ℕ} {B : Set E} {D : Fin k → Set E} (hDB : ∀ i, D i ⊆ B) :
    diskAttachmentStage B D (List.finRange k) = B :=
  diskAttachmentStage_eq_sphere hDB (fun i => List.mem_finRange i)

open Classical in
noncomputable def diskAttachmentStepMap [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) :
    C(diskAttachmentStage B D l, diskAttachmentStage B D (i :: l)) := by
  let X := diskAttachmentStage B D l
  let e := diskClosedCellHomeomorph q hq i
  have hboundary : ∀ d : ClosedCell 2, (e d : E) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil
  change C(X, AttachedCellUnion X (D i))
  exact (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)).comp
    (attachedCellBaseToOuter e hboundary)

open Classical in
theorem diskAttachmentStepMap_coe [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l)
    (x : diskAttachmentStage B D l) :
    ((diskAttachmentStepMap q hB hq hDB hdisj hil x :
      diskAttachmentStage B D (i :: l)) : E) = x := by
  let X := diskAttachmentStage B D l
  let e := diskClosedCellHomeomorph q hq i
  have hboundary : ∀ d : ClosedCell 2, (e d : E) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil
  have hmaps := congrArg
    (fun f : C(X, AttachedCellUnion X (D i)) => ((f x : AttachedCellUnion X (D i)) : E))
    (attachedCellBaseToUnion e hboundary)
  exact hmaps

open Classical in
theorem fundamentalGroupMap_diskAttachmentStepMap [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l)
    (p : diskAttachmentStage B D l) :
    FundamentalGroup.map (diskAttachmentStepMap q hB hq hDB hdisj hil) p =
      attachedTwoCellFundamentalGroupHom
        (diskClosedCellHomeomorph q hq i)
        (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil) p := by
  ext g
  exact Path.Homotopic.Quotient.map_comp

open Classical in
noncomputable def diskAttachmentMapForList [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D)) :
    (l : List (Fin k)) → l.Nodup →
      C(sphereWithDiskInteriorsRemoved B D, diskAttachmentStage B D l)
  | [], _ => ContinuousMap.id _
  | _i :: l, hl =>
      (diskAttachmentStepMap q hB hq hDB hdisj (List.nodup_cons.mp hl).1).comp
        (diskAttachmentMapForList q hB hq hDB hdisj l (List.nodup_cons.mp hl).2)

open Classical in
theorem diskAttachmentMapForList_coe [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (l : List (Fin k)) (hl : l.Nodup)
    (x : sphereWithDiskInteriorsRemoved B D) :
    ((diskAttachmentMapForList q hB hq hDB hdisj l hl x :
      diskAttachmentStage B D l) : E) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      rw [diskAttachmentMapForList]
      exact (diskAttachmentStepMap_coe q hB hq hDB hdisj
        (List.nodup_cons.mp hl).1 _).trans (ih (List.nodup_cons.mp hl).2)

open Classical in
noncomputable def diskBoundaryLoopInRemovedSphere [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) :
    freeLoop (sphereWithDiskInteriorsRemoved B D) := by
  let X := diskAttachmentStage B D l
  let e := diskClosedCellHomeomorph q hq i
  have hX : IsClosed X := isClosed_diskAttachmentStage hB q hq l
  have hD : IsClosed (D i) :=
    (show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed
  have hboundary : ∀ d : ClosedCell 2, (e d : E) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil
  let γ := attachedTwoCellBoundaryFreeLoop e hX hD hboundary
  have hmem (θ : loopCircle) : ((γ θ : X) : E) ∈
      sphereWithDiskInteriorsRemoved B D := by
    have hxD : ((γ θ : X) : E) ∈ D i :=
      attachedTwoCellBoundaryFreeLoop_mem_attached_cell e hX hD hboundary θ
    have hximage : ((γ θ : X) : E) ∈ q i '' stdSimplexBoundary 2 := by
      rw [← disk_inter_diskAttachmentStage q hB hq hDB hdisj hil]
      exact ⟨hxD, (γ θ).2⟩
    have hxcore : ((γ θ : X) : E) ∈
        D i ∩ sphereWithDiskInteriorsRemoved B D := by
      rw [disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i]
      exact hximage
    exact hxcore.2
  exact {
    toFun := fun θ => ⟨(γ θ : X), hmem θ⟩
    continuous_toFun :=
      (continuous_subtype_val.comp γ.continuous).subtype_mk hmem
  }

open Classical in
theorem diskBoundaryLoopInRemovedSphere_range [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) :
    Set.range (fun θ =>
      ((diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj hil θ :
        sphereWithDiskInteriorsRemoved B D) : E)) =
      q i '' stdSimplexBoundary 2 := by
  let X := diskAttachmentStage B D l
  let e := diskClosedCellHomeomorph q hq i
  let hX : IsClosed X := isClosed_diskAttachmentStage hB q hq l
  let hD : IsClosed (D i) :=
    (show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed
  let hboundary : ∀ d : ClosedCell 2, (e d : E) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil
  let x := attachedTwoCellOverlapPoint e hboundary
  calc
    Set.range (fun θ =>
        ((diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj hil θ :
          sphereWithDiskInteriorsRemoved B D) : E)) =
        Set.range (fun θ =>
          ((attachedTwoCellBoundaryLoop e hX hD hboundary x.1 x.2 θ : X) : E)) := rfl
    _ = X ∩ D i :=
      attachedTwoCellBoundaryLoop_range_eq_inter e hX hD hboundary x.1 x.2
    _ = D i ∩ X := inter_comm X (D i)
    _ = q i '' stdSimplexBoundary 2 :=
      disk_inter_diskAttachmentStage q hB hq hDB hdisj hil

open Classical in
theorem diskBoundaryLoopInRemovedSphere_postcompose [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l) (hl : l.Nodup) :
    FreeLoop.postcompose (diskAttachmentMapForList q hB hq hDB hdisj l hl)
        (diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj hil) =
      attachedTwoCellBoundaryFreeLoop
        (diskClosedCellHomeomorph q hq i)
        (isClosed_diskAttachmentStage hB q hq l)
        ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed)
        (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil) := by
  ext θ
  exact diskAttachmentMapForList_coe q hB hq hDB hdisj l hl _

open Classical in
theorem surjective_fundamentalGroupMap_diskAttachmentStepMap [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l)
    [PathConnectedSpace (diskAttachmentStage B D l)]
    (p : diskAttachmentStage B D l) :
    Function.Surjective
      (FundamentalGroup.map (diskAttachmentStepMap q hB hq hDB hdisj hil) p) := by
  rw [fundamentalGroupMap_diskAttachmentStepMap q hB hq hDB hdisj hil p]
  exact surjective_attachedTwoCellFundamentalGroupHom
    (diskClosedCellHomeomorph q hq i)
    (isClosed_diskAttachmentStage hB q hq l)
    ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed)
    (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil) p

open Classical in
theorem ker_fundamentalGroupMap_diskAttachmentStepMap_le_of_loopClassMeets
    [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    {i : Fin k} {l : List (Fin k)} (hil : i ∉ l)
    [PathConnectedSpace (diskAttachmentStage B D l)]
    (p : diskAttachmentStage B D l)
    (N : Subgroup (FundamentalGroup (diskAttachmentStage B D l) p)) [N.Normal]
    (hN : loopClassMeets
      (attachedTwoCellBoundaryFreeLoop
        (diskClosedCellHomeomorph q hq i)
        (isClosed_diskAttachmentStage hB q hq l)
        ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed)
        (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil)) p N) :
    MonoidHom.ker
        (FundamentalGroup.map (diskAttachmentStepMap q hB hq hDB hdisj hil) p) ≤ N := by
  rw [fundamentalGroupMap_diskAttachmentStepMap q hB hq hDB hdisj hil p]
  exact ker_attachedTwoCellFundamentalGroupHom_le_of_loopClassMeets
    (diskClosedCellHomeomorph q hq i)
    (isClosed_diskAttachmentStage hB q hq l)
    ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed)
    (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hil) p N hN

theorem ker_comp_le_of_ker_le_of_ker_le_map
    {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) (N : Subgroup G)
    (hf : MonoidHom.ker f ≤ N) (hg : MonoidHom.ker g ≤ N.map f) :
    MonoidHom.ker (g.comp f) ≤ N := by
  intro x hx
  have hfx : f x ∈ MonoidHom.ker g :=
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx)
  have hxcomap : x ∈ (N.map f).comap f := hg hfx
  rw [Subgroup.comap_map_eq_self hf] at hxcomap
  exact hxcomap

open Classical in
noncomputable def diskBoundaryLoopForList [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D)) :
    (l : List (Fin k)) → l.Nodup → (i : Fin k) → i ∈ l →
      freeLoop (sphereWithDiskInteriorsRemoved B D)
  | [], _, _, hi => (List.not_mem_nil hi).elim
  | a :: l, hl, i, hi =>
      if hia : i = a then
        diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj (List.nodup_cons.mp hl).1
      else
        diskBoundaryLoopForList q hB hq hDB hdisj l (List.nodup_cons.mp hl).2 i (by
          simpa [hia] using hi)

open Classical in
theorem diskBoundaryLoopForList_range [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (l : List (Fin k)) (hl : l.Nodup) (i : Fin k) (hi : i ∈ l) :
    Set.range (fun θ =>
      ((diskBoundaryLoopForList q hB hq hDB hdisj l hl i hi θ :
        sphereWithDiskInteriorsRemoved B D) : E)) =
      q i '' stdSimplexBoundary 2 := by
  induction l with
  | nil => exact (List.not_mem_nil hi).elim
  | cons a l ih =>
      by_cases hia : i = a
      · subst i
        simpa [diskBoundaryLoopForList] using
          diskBoundaryLoopInRemovedSphere_range q hB hq hDB hdisj
            (List.nodup_cons.mp hl).1
      · have hi' : i ∈ l := by simpa [hia] using hi
        simpa [diskBoundaryLoopForList, hia] using
          ih (List.nodup_cons.mp hl).2 hi'

open Classical in
noncomputable def sphereBoundaryLoop [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (i : Fin k) : freeLoop (sphereWithDiskInteriorsRemoved B D) :=
  diskBoundaryLoopForList q hB hq hDB hdisj (List.finRange k)
    (List.nodup_finRange k) i (List.mem_finRange i)

open Classical in
theorem sphereBoundaryLoop_range [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    (i : Fin k) :
    Set.range (fun θ =>
      ((sphereBoundaryLoop q hB hq hDB hdisj i θ :
        sphereWithDiskInteriorsRemoved B D) : E)) =
      q i '' stdSimplexBoundary 2 := by
  exact diskBoundaryLoopForList_range q hB hq hDB hdisj
    (List.finRange k) (List.nodup_finRange k) i (List.mem_finRange i)

open Classical in
theorem surjective_and_ker_le_fundamentalGroupMap_diskAttachmentMapForList
    [FiniteDimensional ℝ E]
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E)
    (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀)) [N.Normal]
    (l : List (Fin k)) (hl : l.Nodup)
    (hN : ∀ i (hi : i ∈ l),
      loopClassMeets (diskBoundaryLoopForList q hB hq hDB hdisj l hl i hi) P₀ N) :
    Function.Surjective
        (FundamentalGroup.map (diskAttachmentMapForList q hB hq hDB hdisj l hl) P₀) ∧
      MonoidHom.ker
          (FundamentalGroup.map (diskAttachmentMapForList q hB hq hDB hdisj l hl) P₀) ≤ N := by
  induction l with
  | nil =>
      have hbij := bijective_fundamentalGroupMap_homeomorph
        (Homeomorph.refl (sphereWithDiskInteriorsRemoved B D)) P₀
      change Function.Bijective
        (FundamentalGroup.map
          (diskAttachmentMapForList q hB hq hDB hdisj [] hl) P₀) at hbij
      refine ⟨hbij.2, ?_⟩
      intro g hg
      have hg1 : g = 1 := hbij.1 (by
        calc
          FundamentalGroup.map
              (diskAttachmentMapForList q hB hq hDB hdisj [] hl) P₀ g = 1 :=
            MonoidHom.mem_ker.mp hg
          _ = FundamentalGroup.map
              (diskAttachmentMapForList q hB hq hDB hdisj [] hl) P₀ 1 :=
            (map_one _).symm)
      rw [hg1]
      exact N.one_mem
  | cons a l ih =>
      have hal : a ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hNtail : ∀ i (hi : i ∈ l),
          loopClassMeets (diskBoundaryLoopForList q hB hq hDB hdisj l hl' i hi) P₀ N := by
        intro i hi
        have hia : i ≠ a := by
          intro h
          exact hal (h ▸ hi)
        have h := hN i (by simp [hi])
        simpa [diskBoundaryLoopForList, hia] using h
      obtain ⟨hprevSurj, hprevKer⟩ := ih hl' hNtail
      let prev := diskAttachmentMapForList q hB hq hDB hdisj l hl'
      let step := diskAttachmentStepMap q hB hq hDB hdisj hal
      let F := FundamentalGroup.map prev P₀
      let G := FundamentalGroup.map step (prev P₀)
      let Nstage := N.map F
      let _ : PathConnectedSpace (diskAttachmentStage B D l) :=
        pathConnectedSpace_diskAttachmentStage q hB hq hDB hdisj l
      let _ : Nstage.Normal := Subgroup.Normal.map (inferInstance : N.Normal) F hprevSurj
      have hNhead : loopClassMeets
          (diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj hal) P₀ N := by
        have h := hN a (by simp)
        simpa [diskBoundaryLoopForList] using h
      have hNstage : loopClassMeets
          (attachedTwoCellBoundaryFreeLoop
            (diskClosedCellHomeomorph q hq a)
            (isClosed_diskAttachmentStage hB q hq l)
            ((show IsPLBall 2 (D a) from ⟨q a, hq a⟩).isPolyhedron.isClosed)
            (diskClosedCellHomeomorph_mem_stage_iff q hB hq hDB hdisj hal))
          (prev P₀) Nstage := by
        have h := loopClassMeets_postcompose_map prev
          (diskBoundaryLoopInRemovedSphere q hB hq hDB hdisj hal) P₀ N hNhead
        rw [diskBoundaryLoopInRemovedSphere_postcompose q hB hq hDB hdisj hal hl'] at h
        exact h
      have hstepSurj : Function.Surjective G :=
        surjective_fundamentalGroupMap_diskAttachmentStepMap
          q hB hq hDB hdisj hal (prev P₀)
      have hstepKer : MonoidHom.ker G ≤ Nstage :=
        ker_fundamentalGroupMap_diskAttachmentStepMap_le_of_loopClassMeets
          q hB hq hDB hdisj hal (prev P₀) Nstage hNstage
      have hmap :
          FundamentalGroup.map
              (diskAttachmentMapForList q hB hq hDB hdisj (a :: l) hl) P₀ =
            G.comp F := by
        ext g
        exact Path.Homotopic.Quotient.map_comp
      rw [hmap]
      exact ⟨hstepSurj.comp hprevSurj,
        ker_comp_le_of_ker_le_of_ker_le_map F G N hprevKer hstepKer⟩

def stdSimplexBoundaryHomeomorphSimplexBoundary (n : ℕ) :
    stdSimplexBoundary n ≃ₜ DifferentialGeometry.Simplex.boundary (Fin (n + 1)) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

open Classical in
theorem IsPLSphere.twoSimplyConnectedSpace [FiniteDimensional ℝ E]
    {B : Set E} (hB : IsPLSphere 2 B) : SimplyConnectedSpace B := by
  obtain ⟨f, hf⟩ := hB
  let e : stdSimplexBoundary 3 ≃ₜ SphereTwo :=
    (stdSimplexBoundaryHomeomorphSimplexBoundary 3).trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)
  let _ : SimplyConnectedSpace (stdSimplexBoundary 3) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  exact hf.homeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

open Classical in
theorem eq_top_of_boundaryLoops_mem_normal [FiniteDimensional ℝ E]
    {B : Set E} (hB : IsPLSphere 2 B) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀)) [N.Normal]
    (hN : ∀ i, loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N) :
    N = ⊤ := by
  let l := List.finRange k
  have hl : l.Nodup := List.nodup_finRange k
  have hNl : ∀ i (hi : i ∈ l),
      loopClassMeets (diskBoundaryLoopForList q hB hq hDB hdisj l hl i hi) P₀ N := by
    intro i hi
    simpa [sphereBoundaryLoop, l] using hN i
  have hresult := surjective_and_ker_le_fundamentalGroupMap_diskAttachmentMapForList
    q hB hq hDB hdisj P₀ N l hl hNl
  let _ : SimplyConnectedSpace B := hB.twoSimplyConnectedSpace
  have hstage : diskAttachmentStage B D l = B := by
    simpa [l] using diskAttachmentStage_finRange_eq_sphere (D := D) hDB
  let _ : SimplyConnectedSpace (diskAttachmentStage B D l) :=
    (Homeomorph.setCongr hstage).toHomotopyEquiv.simplyConnectedSpace
  apply top_unique
  intro g _
  apply hresult.2
  apply MonoidHom.mem_ker.mpr
  exact Subsingleton.elim _ _

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryGeneration.lean ======
