-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Ehresmann/SphereBoundary.lean, DifferentialGeometry/Topology/ThreeManifold/CapBoundaryCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Topology.ThreeManifold.CapAttachingOrientation
import Submission.DG.Topology.Manifold.SphereDiffeomorphDegree

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Ehresmann/SphereBoundary.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Ehresmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {HF : Type*} [TopologicalSpace HF]
variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
variable {IF : ModelWithCorners ℝ E HF}

def isotopyTrackDiffeomorph
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1)) :
    Diffeomorph (IF.prod (𝓡∂ 1)) (IF.prod (𝓡∂ 1))
      (F × Set.Icc (0 : ℝ) 1) (F × Set.Icc (0 : ℝ) 1)
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) where
  toEquiv :=
    { toFun := fun p ↦ (A p.2 p.1, p.2)
      invFun := fun p ↦ (Ainv p.2 p.1, p.2)
      left_inv := by
        intro p
        exact Prod.ext (hleft p.2 p.1) rfl
      right_inv := by
        intro p
        exact Prod.ext (hright p.2 p.1) rfl }
  contMDiff_toFun :=
    hA.prodMk (contMDiff_snd (I := IF) (J := 𝓡∂ 1)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)))
  contMDiff_invFun :=
    hAinv.prodMk (contMDiff_snd (I := IF) (J := 𝓡∂ 1)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)))

@[simp]
theorem isotopyTrackDiffeomorph_apply
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1))
    (p : F × Set.Icc (0 : ℝ) 1) :
    isotopyTrackDiffeomorph A Ainv hleft hright hA hAinv p = (A p.2 p.1, p.2) :=
  rfl

@[simp]
theorem isotopyTrackDiffeomorph_symm_apply
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1))
    (p : F × Set.Icc (0 : ℝ) 1) :
    (isotopyTrackDiffeomorph A Ainv hleft hright hA hAinv).symm p =
      (Ainv p.2 p.1, p.2) :=
  rfl

def endpointCorrectedProduct
    {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    {HW : Type*} [TopologicalSpace HW]
    {W : Type*} [TopologicalSpace W] [ChartedSpace HW W]
    {IW : ModelWithCorners ℝ EW HW}
    (Hprod : Diffeomorph (IF.prod (𝓡∂ 1)) IW
      (F × Set.Icc (0 : ℝ) 1) W (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1)) :
    Diffeomorph (IF.prod (𝓡∂ 1)) IW (F × Set.Icc (0 : ℝ) 1) W
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
  (isotopyTrackDiffeomorph A Ainv hleft hright hA hAinv).trans Hprod

theorem endpointCorrectedProduct_lower
    {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    {HW : Type*} [TopologicalSpace HW]
    {W : Type*} [TopologicalSpace W] [ChartedSpace HW W]
    {IW : ModelWithCorners ℝ EW HW}
    (Hprod : Diffeomorph (IF.prod (𝓡∂ 1)) IW
      (F × Set.Icc (0 : ℝ) 1) W (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1))
    (hzero : ∀ x, A ⟨0, by norm_num⟩ x = x)
    (x : F) :
    endpointCorrectedProduct Hprod A Ainv hleft hright hA hAinv
      (x, ⟨0, by norm_num⟩) = Hprod (x, ⟨0, by norm_num⟩) := by
  change Hprod (A ⟨0, by norm_num⟩ x, ⟨0, by norm_num⟩) = _
  rw [hzero]

theorem endpointCorrectedProduct_upper
    {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    {HW : Type*} [TopologicalSpace HW]
    {W : Type*} [TopologicalSpace W] [ChartedSpace HW W]
    {IW : ModelWithCorners ℝ EW HW}
    (Hprod : Diffeomorph (IF.prod (𝓡∂ 1)) IW
      (F × Set.Icc (0 : ℝ) 1) W (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1))
    (x : F) :
    endpointCorrectedProduct Hprod A Ainv hleft hright hA hAinv
      (x, ⟨1, by norm_num⟩) = Hprod (A ⟨1, by norm_num⟩ x, ⟨1, by norm_num⟩) :=
  rfl

theorem isotopyTrackDiffeomorph_identity :
    isotopyTrackDiffeomorph
      (fun (_ : Set.Icc (0 : ℝ) 1) (x : F) ↦ x)
      (fun (_ : Set.Icc (0 : ℝ) 1) (x : F) ↦ x)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (contMDiff_fst (I := IF) (J := 𝓡∂ 1)
        (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)))
      (contMDiff_fst (I := IF) (J := 𝓡∂ 1)
        (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))) =
    Diffeomorph.refl (IF.prod (𝓡∂ 1)) (F × Set.Icc (0 : ℝ) 1)
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
  apply Diffeomorph.ext
  intro p
  rfl

private def flattenParameter (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition (3 * t.1 - 1), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

private theorem contMDiff_flattenParameter :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ flattenParameter := by
  have hreal : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (3 * t - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun t : Set.Icc (0 : ℝ) 1 ↦ Real.smoothTransition (3 * t.1 - 1)) :=
    hreal.contMDiff.comp contMDiff_subtypeVal_Icc
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  exact ⟨h.continuous.subtype_mk _, h⟩

private theorem flattenParameter_lower (t : Set.Icc (0 : ℝ) 1) (ht : t.1 ≤ 1 / 3) :
    flattenParameter t = ⟨0, by norm_num⟩ := by
  apply Subtype.ext
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem flattenParameter_upper (t : Set.Icc (0 : ℝ) 1) (ht : 2 / 3 ≤ t.1) :
    flattenParameter t = ⟨1, by norm_num⟩ := by
  apply Subtype.ext
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem exists_endpoint_flat_corrected_product
    {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    {HW : Type*} [TopologicalSpace HW]
    {W : Type*} [TopologicalSpace W] [ChartedSpace HW W]
    {IW : ModelWithCorners ℝ EW HW}
    (Hprod : Diffeomorph (IF.prod (𝓡∂ 1)) IW (F × Set.Icc (0 : ℝ) 1) W ∞)
    (A Ainv : Set.Icc (0 : ℝ) 1 → F → F)
    (hleft : ∀ t x, Ainv t (A t x) = x)
    (hright : ∀ t x, A t (Ainv t x) = x)
    (hA : ContMDiff (IF.prod (𝓡∂ 1)) IF ∞
      (fun p : F × Set.Icc (0 : ℝ) 1 ↦ A p.2 p.1))
    (hAinv : ContMDiff (IF.prod (𝓡∂ 1)) IF ∞
      (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Ainv p.2 p.1))
    (hzero : ∀ x, A ⟨0, by norm_num⟩ x = x) :
    ∃ Ψ : Diffeomorph (IF.prod (𝓡∂ 1)) IW (F × Set.Icc (0 : ℝ) 1) W ∞,
      (∀ p, (Hprod.symm (Ψ p)).2 = p.2) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 3 → ∀ x, Ψ (x, t) = Hprod (x, t)) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, 2 / 3 ≤ t.1 → ∀ x,
        Ψ (x, t) = Hprod (A ⟨1, by norm_num⟩ x, t) := by
  let B := fun t x ↦ A (flattenParameter t) x
  let Binv := fun t x ↦ Ainv (flattenParameter t) x
  have hB : ContMDiff (IF.prod (𝓡∂ 1)) IF ∞
      (fun p : F × Set.Icc (0 : ℝ) 1 ↦ B p.2 p.1) :=
    hA.comp (contMDiff_fst.prodMk (contMDiff_flattenParameter.comp contMDiff_snd))
  have hBinv : ContMDiff (IF.prod (𝓡∂ 1)) IF ∞
      (fun p : F × Set.Icc (0 : ℝ) 1 ↦ Binv p.2 p.1) :=
    hAinv.comp (contMDiff_fst.prodMk (contMDiff_flattenParameter.comp contMDiff_snd))
  let Ψ := endpointCorrectedProduct Hprod B Binv
    (fun t ↦ hleft (flattenParameter t)) (fun t ↦ hright (flattenParameter t)) hB hBinv
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro p
    change (Hprod.symm (Hprod (B p.2 p.1, p.2))).2 = p.2
    rw [Hprod.symm_apply_apply]
  · intro t ht x
    change Hprod (A (flattenParameter t) x, t) = Hprod (x, t)
    rw [flattenParameter_lower t ht, hzero]
  · intro t ht x
    change Hprod (A (flattenParameter t) x, t) = _
    rw [flattenParameter_upper t ht]

end DifferentialGeometry.Topology.Ehresmann
end
end
-- ====== end DifferentialGeometry/Topology/Ehresmann/SphereBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapBoundaryCylinder.lean ======
section


noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => S2 × unitInterval
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_cylinder_diffeomorph_attaching (a : T.Index) :
    ∃ Ψ : Cylinder ≃ₘ⟮CI, CI⟯ Cylinder,
      (∀ p, (Ψ p).2 = p.2) ∧
      (∀ t : unitInterval, t.val ≤ 1 / 3 → ∀ z,
        Ψ (z, t) = (C.attaching (a, false) z, t)) ∧
      ∀ t : unitInterval, 2 / 3 ≤ t.val → ∀ z,
        Ψ (z, t) = (C.attaching (a, true) z, t) := by
  let R₀ := C.attaching (a, false)
  let R₁ := C.attaching (a, true)
  let δ := (R₀.trans R₁.symm).symm
  have hδ : δ.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)) :=
    Diffeomorph.preservesOrientation_symm (C.attaching_trans_symm_preservesOrientation a)
  have hdegree := Manifold.sphereDiffeomorphDegree_eq_one_of_preservesOrientation δ hδ
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ :=
    (Manifold.sphereDiffeomorphDegree_eq_one_iff_isotopy δ).mp hdegree
  let A (t : unitInterval) (z : S2) := J (1 - t.val) z
  let Ai (t : unitInterval) (z : S2) := (J (1 - t.val)).symm z
  have ht : ContMDiff CI 𝓘(ℝ) ∞ (fun q : Cylinder => 1 - q.2.val) :=
    contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hA : ContMDiff CI (𝓡 2) ∞ (fun q : Cylinder => A q.2 q.1) :=
    hJ.comp (ht.prodMk contMDiff_fst)
  have hAi : ContMDiff CI (𝓡 2) ∞ (fun q : Cylinder => Ai q.2 q.1) :=
    hJi.comp (ht.prodMk contMDiff_fst)
  have hzero (z : S2) : A ⟨0, by norm_num⟩ z = z := by
    change J (1 - 0) z = z
    rw [sub_zero, hJ1]
    rfl
  let H := R₀.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
  obtain ⟨Ψ, hp, hlo, hhi⟩ := Ehresmann.exists_endpoint_flat_corrected_product H A Ai
    (fun t z => (J (1 - t.val)).symm_apply_apply z)
    (fun t z => (J (1 - t.val)).apply_symm_apply z) hA hAi hzero
  refine ⟨Ψ, hp, ?_, ?_⟩
  · intro t ht z
    exact hlo t ht z
  · intro t ht z
    rw [hhi t ht z]
    change (R₀ (J (1 - 1) z), t) = (R₁ z, t)
    rw [sub_self, hJ0]
    exact Prod.ext (R₀.apply_symm_apply (R₁ z)) rfl

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapBoundaryCylinder.lean ======
