-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialComplex/FaceShellEulerCharacteristic.lean, DifferentialGeometry/Topology/SimplicialComplex/FaceLinkLocalEuler.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldFaceLinks.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Nat.Choose.Sum
import Submission.DG.Topology.SimplicialComplex.FaceStarContractible
import Submission.DG.Topology.SimplicialComplex.EulerCharacteristic
import Submission.DG.Topology.SimplicialComplex.GeometricEulerCharacteristic
import Submission.DG.Topology.Homology.Local.Manifold
import Submission.DG.Topology.Homotopy.ConvexProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/FaceShellEulerCharacteristic.lean ======
section


set_option autoImplicit false
noncomputable section
open Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
  (s : Finset ι) (hs : s ∈ K)

include hs in
private theorem augmented_shell_membership (t : Finset ι) :
    (t = ∅ ∨ t ∈ faceShell K s) ↔
      t ∩ s ⊂ s ∧ (t \ s = ∅ ∨ t \ s ∈ link K s) := by
  have hsne := (K.isRelLowerSet_faces hs).1
  constructor
  · intro ht
    rcases ht with rfl | ht
    · simp only [empty_inter, empty_sdiff, true_or, and_true]
      exact Finset.empty_ssubset.mpr hsne
    · refine ⟨lt_iff_le_not_ge.mpr ⟨Finset.inter_subset_right, ?_⟩, ?_⟩
      · exact fun h ↦ ht.2.2 (h.trans Finset.inter_subset_left)
      · by_cases he : t \ s = ∅
        · exact Or.inl he
        · refine Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr he,
            disjoint_sdiff_self_right, ?_⟩
          simpa only [Finset.union_sdiff_self_eq_union, Finset.union_comm] using ht.2.1
  · rintro ⟨hproper, hlink⟩
    by_cases ht : t = ∅
    · exact Or.inl ht
    · have hcoface : t ∪ s ∈ K := by
        rcases hlink with hb | hb
        · have hts : t ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp hb
          simpa only [Finset.union_eq_right.mpr hts] using hs
        · simpa only [Finset.union_sdiff_self_eq_union, Finset.union_comm] using hb.2.2
      refine Or.inr ⟨(K.isRelLowerSet_faces hcoface).2 Finset.subset_union_left
        (Finset.nonempty_iff_ne_empty.mpr ht), hcoface, ?_⟩
      intro hst
      exact (lt_iff_le_not_ge.mp hproper).2 (Finset.subset_inter hst (Finset.Subset.refl _))

private theorem augmented_link_disjoint {t : Finset ι} (ht : t = ∅ ∨ t ∈ link K s) :
    Disjoint s t := by
  rcases ht with rfl | ht
  · exact Finset.disjoint_empty_right _
  · exact ht.2.1

private theorem shell_components_union {a b : Finset ι} (ha : a ⊂ s)
    (hb : b = ∅ ∨ b ∈ link K s) :
    (a ∪ b) ∩ s = a ∧ (a ∪ b) \ s = b := by
  have hd := augmented_link_disjoint K s hb
  constructor
  · ext p
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hps⟩
      · exact hp
      · exact (Finset.disjoint_left.mp hd hps hp).elim
    · intro hp
      exact ⟨Or.inl hp, ha.le hp⟩
  · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr ha.le,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr hd.symm]

def augmentedFaceShellEquiv :
    {t : Finset ι // t = ∅ ∨ t ∈ faceShell K s} ≃
      {a : Finset ι // a ⊂ s} × {b : Finset ι // b = ∅ ∨ b ∈ link K s} where
  toFun t :=
    (⟨t.val ∩ s, ((augmented_shell_membership K s hs t.val).mp t.prop).1⟩,
      ⟨t.val \ s, ((augmented_shell_membership K s hs t.val).mp t.prop).2⟩)
  invFun z := ⟨z.1.val ∪ z.2.val, (augmented_shell_membership K s hs _).mpr
    (by rw [(shell_components_union K s z.1.prop z.2.prop).1,
      (shell_components_union K s z.1.prop z.2.prop).2]; exact ⟨z.1.prop, z.2.prop⟩)⟩
  left_inv t := Subtype.ext (by
    change t.val ∩ s ∪ t.val \ s = t.val
    rw [Finset.union_comm, Finset.sdiff_union_inter])
  right_inv z := Prod.ext (Subtype.ext (shell_components_union K s z.1.prop z.2.prop).1)
    (Subtype.ext (shell_components_union K s z.1.prop z.2.prop).2)


@[simp]
theorem augmentedFaceShellEquiv_fst_val
    (t : {t : Finset ι // t = ∅ ∨ t ∈ faceShell K s}) :
    (augmentedFaceShellEquiv K s hs t).1.val = t.val ∩ s := rfl


@[simp]
theorem augmentedFaceShellEquiv_snd_val
    (t : {t : Finset ι // t = ∅ ∨ t ∈ faceShell K s}) :
    (augmentedFaceShellEquiv K s hs t).2.val = t.val \ s := rfl


@[simp]
theorem augmentedFaceShellEquiv_symm_val
    (z : {a : Finset ι // a ⊂ s} × {b : Finset ι // b = ∅ ∨ b ∈ link K s}) :
    ((augmentedFaceShellEquiv K s hs).symm z).val = z.1.val ∪ z.2.val := rfl


theorem augmentedFaceShellEquiv_card
    (t : {t : Finset ι // t = ∅ ∨ t ∈ faceShell K s}) :
    t.val.card = (augmentedFaceShellEquiv K s hs t).1.val.card +
      (augmentedFaceShellEquiv K s hs t).2.val.card := by
  change t.val.card = (t.val ∩ s).card + (t.val \ s).card
  simpa only [Finset.inter_comm] using (Finset.card_inter_add_card_sdiff t.val s).symm

private theorem sum_augmented_faces (L : PreAbstractSimplicialComplex ι) [Finite L.faces] :
    (∑ t ∈ insert ∅ (Set.toFinite L.faces).toFinset, (-1 : ℤ) ^ t.card) =
      1 - faceEulerChar L := by
  have hnot : ∅ ∉ (Set.toFinite L.faces).toFinset := by
    intro h
    exact (L.isRelLowerSet_faces ((Set.toFinite L.faces).mem_toFinset.mp h)).1.ne_empty rfl
  rw [Finset.sum_insert hnot, Finset.card_empty, pow_zero, faceEulerChar,
    Finset.sum_neg_distrib, sub_neg_eq_add]

include hs in
private theorem shell_sum_product [Finite K.faces] :
    (∑ t ∈ insert ∅ (Set.toFinite (faceShell K s).faces).toFinset, (-1 : ℤ) ^ t.card) =
      (∑ a ∈ s.powerset.erase s, (-1 : ℤ) ^ a.card) *
        ∑ b ∈ insert ∅ (Set.toFinite (link K s).faces).toFinset, (-1 : ℤ) ^ b.card := by
  let T := insert ∅ (Set.toFinite (faceShell K s).faces).toFinset
  let A := s.powerset.erase s
  let B := insert ∅ (Set.toFinite (link K s).faces).toFinset
  have hT (t : Finset ι) : t ∈ T ↔ t = ∅ ∨ t ∈ faceShell K s := by
    simp only [T, Finset.mem_insert, Set.Finite.mem_toFinset]
    rfl
  have hA (a : Finset ι) : a ∈ A ↔ a ⊂ s := by
    simp only [A, Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]
  have hB (b : Finset ι) : b ∈ B ↔ b = ∅ ∨ b ∈ link K s := by
    simp only [B, Finset.mem_insert, Set.Finite.mem_toFinset]
    rfl
  let e := augmentedFaceShellEquiv K s hs
  change (∑ t ∈ T, (-1 : ℤ) ^ t.card) =
    (∑ a ∈ A, (-1 : ℤ) ^ a.card) * ∑ b ∈ B, (-1 : ℤ) ^ b.card
  calc
    _ = ∑ z ∈ A ×ˢ B, (-1 : ℤ) ^ z.1.card * (-1 : ℤ) ^ z.2.card := by
      apply Finset.sum_bij
        (fun t ht ↦ ((e ⟨t, (hT t).mp ht⟩).1.val, (e ⟨t, (hT t).mp ht⟩).2.val))
      · intro t ht
        exact Finset.mem_product.mpr
          ⟨(hA _).mpr (e ⟨t, (hT t).mp ht⟩).1.prop,
            (hB _).mpr (e ⟨t, (hT t).mp ht⟩).2.prop⟩
      · intro t ht u hu he
        have he' : e ⟨t, (hT t).mp ht⟩ = e ⟨u, (hT u).mp hu⟩ :=
          Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
        exact congrArg Subtype.val (e.injective he')
      · intro z hz
        let zz : {a : Finset ι // a ⊂ s} × {b : Finset ι // b = ∅ ∨ b ∈ link K s} :=
          (⟨z.1, (hA _).mp (Finset.mem_product.mp hz).1⟩,
            ⟨z.2, (hB _).mp (Finset.mem_product.mp hz).2⟩)
        refine ⟨(e.symm zz).val, (hT _).mpr (e.symm zz).prop, ?_⟩
        exact congrArg (fun w ↦ (w.1.val, w.2.val)) (e.apply_symm_apply zz)
      · intro t ht
        rw [augmentedFaceShellEquiv_card K s hs ⟨t, (hT t).mp ht⟩, pow_add]
    _ = _ := by
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

include hs in
theorem faceEulerChar_faceShell [Finite K.faces] :
    faceEulerChar (faceShell K s) =
      1 + (-1 : ℤ) ^ s.card * (1 - faceEulerChar (link K s)) := by
  have hsum := Finset.sum_erase_add (s := s.powerset)
    (f := fun a : Finset ι ↦ (-1 : ℤ) ^ a.card)
    (Finset.mem_powerset.mpr (Finset.Subset.refl s))
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty (K.isRelLowerSet_faces hs).1] at hsum
  have hprod := shell_sum_product K s hs
  rw [sum_augmented_faces, sum_augmented_faces] at hprod
  have hA : (∑ a ∈ s.powerset.erase s, (-1 : ℤ) ^ a.card) = -(-1 : ℤ) ^ s.card := by
    linarith
  rw [hA] at hprod
  linarith

include hs in
theorem one_sub_faceEulerChar_faceShell [Finite K.faces] :
    1 - faceEulerChar (faceShell K s) =
      (-1 : ℤ) ^ (s.card - 1) * (1 - faceEulerChar (link K s)) := by
  have hc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel
    (Finset.card_pos.mpr (K.isRelLowerSet_faces hs).1)
  have hp : (-1 : ℤ) ^ s.card = -(-1 : ℤ) ^ (s.card - 1) := by
    conv_lhs => rw [← hc, pow_succ]
    ring
  rw [faceEulerChar_faceShell K s hs, hp]
  ring

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/FaceShellEulerCharacteristic.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/FaceLinkLocalEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open Set CategoryTheory ContinuousMap DifferentialGeometry.Homology
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (s : Finset E)


def faceStarNeighborhoodHomeomorphism :
    ((Subtype.val : K.space → E) ⁻¹' faceOpenStar K s) ≃ₜ faceOpenStar K s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable (hs : s ∈ K.faces)
include hs


def puncturedFaceOpenStarHomeomorphism :
    ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set (faceOpenStar K s)) ≃ₜ
      puncturedFaceOpenStar K s where
  toFun x := ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem neighborhood_puncture_iff
    (y : (Subtype.val : K.space → E) ⁻¹' faceOpenStar K s) :
    y ∈ ({(⟨geometricFaceBarycenter K s hs,
        geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ :
          (Subtype.val : K.space → E) ⁻¹' faceOpenStar K s)}ᶜ : Set _) ↔
      faceStarNeighborhoodHomeomorphism K s y ∈
        ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _) :=
  not_congr (faceStarNeighborhoodHomeomorphism K s).injective.eq_iff.symm


def puncturedFaceStarHomotopyEquiv :
    puncturedFaceOpenStar K s ≃ₕ (geometricFaceShell K s).space :=
  (puncturedFaceStarHomeomorphism K s hs).toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex _ (convex_Ioo (0 : ℝ) 1)
      ⟨1 / 2, by constructor <;> norm_num⟩)


@[simp]
theorem puncturedFaceStarHomotopyEquiv_symm_apply (y : (geometricFaceShell K s).space) :
    ((puncturedFaceStarHomotopyEquiv K s hs).symm y).val =
      (1 / 2 : ℝ) • s.centroid ℝ id + (1 / 2 : ℝ) • y.val := by
  change (1 / 2 : ℝ) • s.centroid ℝ id + (1 - 1 / 2 : ℝ) • y.val = _
  norm_num


theorem finiteHomologyType_puncturedFaceStar (k : Type u) [Field k] :
    finiteHomologyType k (TopCat.of (puncturedFaceOpenStar K s)) :=
  (finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (puncturedFaceOpenStar K s))
    (Y := TopCat.of (geometricFaceShell K s).space)
    (puncturedFaceStarHomotopyEquiv K s hs)).mpr
      (finiteHomologyType_geometricSpace (geometricFaceShell K s) k)


theorem eulerChar_puncturedFaceStar (k : Type u) [Field k] :
    eulerChar k (TopCat.of (puncturedFaceOpenStar K s)) =
      eulerChar k (TopCat.of (geometricFaceShell K s).space) :=
  eulerChar_eq_of_homotopyEquiv k
    (X := TopCat.of (puncturedFaceOpenStar K s))
    (Y := TopCat.of (geometricFaceShell K s).space)
    (puncturedFaceStarHomotopyEquiv K s hs)


theorem finiteHomologyType_localGeometricFace (k : Type u) [Field k] :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of K.space)
        ({(geometricFaceBarycenter K s hs : K.space)}ᶜ : Set K.space)
        (ModuleCat.of k k)) := by
  let U : Set K.space := (Subtype.val : K.space → E) ⁻¹' faceOpenStar K s
  let x : K.space := geometricFaceBarycenter K s hs
  have hx : x ∈ U := geometricFaceBarycenter_mem_faceOpenStar K s hs
  have hf := (finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _))
    (Y := TopCat.of (puncturedFaceOpenStar K s))
    (puncturedFaceOpenStarHomeomorphism K s hs)).mpr
      (finiteHomologyType_puncturedFaceStar K s hs k)
  have hrel := finiteHomologyType_relativeChainComplex (TopCat.of (faceOpenStar K s))
    ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _) k hf
    (finiteHomologyType_faceOpenStar K s hs k)
  let e := relativeChainIso (X := TopCat.of U) (Y := TopCat.of (faceOpenStar K s))
    (ModuleCat.of k k) (faceStarNeighborhoodHomeomorphism K s)
    (neighborhood_puncture_iff K s hs)
  have hn := (DifferentialGeometry.HomologicalComplex.finiteHomologyType_iff_of_quasiIso e.hom).mpr hrel
  exact (finiteHomologyType_puncturedNeighborhood_iff (TopCat.of K.space) U x hx k
    (isOpen_faceOpenStar K s)).mp hn


theorem relativeEulerChar_face_eq_one_sub_shell (k : Type u) [Field k] :
    relativeEulerChar (TopCat.of K.space)
      ({(geometricFaceBarycenter K s hs : K.space)}ᶜ : Set K.space) k =
        1 - eulerChar k (TopCat.of (geometricFaceShell K s).space) := by
  let U : Set K.space := (Subtype.val : K.space → E) ⁻¹' faceOpenStar K s
  let x : K.space := geometricFaceBarycenter K s hs
  have hx : x ∈ U := geometricFaceBarycenter_mem_faceOpenStar K s hs
  have he : ∀ y : U,
      y ∈ ({(⟨x, hx⟩ : U)}ᶜ : Set U) ↔
        faceStarNeighborhoodHomeomorphism K s y ∈
          ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set (faceOpenStar K s)) :=
    neighborhood_puncture_iff K s hs
  have hf := (finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _))
    (Y := TopCat.of (puncturedFaceOpenStar K s))
    (puncturedFaceOpenStarHomeomorphism K s hs)).mpr
      (finiteHomologyType_puncturedFaceStar K s hs k)
  calc
    _ = relativeEulerChar (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) k :=
      (relativeEulerChar_puncturedNeighborhood (TopCat.of K.space) U x hx k
        (isOpen_faceOpenStar K s)).symm
    _ = relativeEulerChar (TopCat.of (faceOpenStar K s))
        ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _) k :=
      relativeEulerChar_eq_of_homeomorph (X := TopCat.of U)
        (Y := TopCat.of (faceOpenStar K s)) k (faceStarNeighborhoodHomeomorphism K s) he
    _ = 1 - eulerChar k (TopCat.of (geometricFaceShell K s).space) := by
      rw [relativeEulerChar_eq_sub (TopCat.of (faceOpenStar K s))
        ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _) k hf (finiteHomologyType_faceOpenStar K s hs k),
        eulerChar_faceOpenStar K s hs k,
        eulerChar_eq_of_homeomorph k
          (X := TopCat.of ({(⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩ : faceOpenStar K s)}ᶜ : Set _))
          (Y := TopCat.of (puncturedFaceOpenStar K s)) (puncturedFaceOpenStarHomeomorphism K s hs),
        eulerChar_puncturedFaceStar K s hs k]


theorem faceEulerChar_faceShell_eq_one_sub_local (k : Type u) [Field k] :
    faceEulerChar (faceShell K.toPreAbstractSimplicialComplex s) =
      1 - relativeEulerChar (TopCat.of K.space)
        ({(geometricFaceBarycenter K s hs : K.space)}ᶜ : Set K.space) k := by
  have h := relativeEulerChar_face_eq_one_sub_shell K s hs k
  rw [eulerChar_geometricSpace_eq_faceEulerChar] at h
  change _ = 1 - faceEulerChar (faceShell K.toPreAbstractSimplicialComplex s) at h
  omega


theorem faceEulerChar_link_eq_one_sub_signed_local (k : Type u) [Field k] :
    faceEulerChar (link K.toPreAbstractSimplicialComplex s) =
      1 - (-1 : ℤ) ^ (s.card - 1) * relativeEulerChar (TopCat.of K.space)
        ({geometricFaceBarycenter K s hs}ᶜ : Set K.space) k := by
  have h := relativeEulerChar_face_eq_one_sub_shell K s hs k
  rw [eulerChar_geometricSpace_eq_faceEulerChar] at h
  have hfactor := one_sub_faceEulerChar_faceShell K.toPreAbstractSimplicialComplex s hs
  change _ = 1 - faceEulerChar (faceShell K.toPreAbstractSimplicialComplex s) at h
  have hsq : ((-1 : ℤ) ^ (s.card - 1)) * ((-1 : ℤ) ^ (s.card - 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h, hfactor, ← mul_assoc, hsq, one_mul]
  ring

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/FaceLinkLocalEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldFaceLinks.lean ======
section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Homology
open scoped Manifold
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [d : DecidableEq E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (s : Finset E) (hs : s ∈ K.faces)
  {M : Type} [TopologicalSpace M] [T1Space M] (e : K.space ≃ₜ M)


theorem faceEulerChar_faceLink_of_interior {n : ℕ} {H : Type} [TopologicalSpace H]
    [ChartedSpace H M] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (hx : I.IsInteriorPoint (e (geometricFaceBarycenter K s hs))) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex s) = 1 - (-1 : ℤ) ^ (s.card - 1) * (-1 : ℤ) ^ n := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let x : K.space := geometricFaceBarycenter K s hs
  have hlink := faceEulerChar_link_eq_one_sub_signed_local K s hs ℚ
  have hmap := relativeEulerChar_chart (X := TopCat.of K.space) (Y := TopCat.of M)
    e.toOpenPartialHomeomorph x (mem_univ x) ℚ
  change relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ =
    relativeEulerChar (TopCat.of M) ({e x}ᶜ : Set M) ℚ at hmap
  have hlocal := relativeEulerChar_localManifold_interior ℚ I (e x) hx
  change _ = 1 - (-1 : ℤ) ^ (s.card - 1) * relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ at hlink
  rw [hmap, hlocal] at hlink
  have hd : (fun a b : E => LinearOrder.toDecidableEq a b) = d := Subsingleton.elim _ _
  exact (congrArg (fun d' : DecidableEq E =>
    faceEulerChar (@link E d' K.toPreAbstractSimplicialComplex s)) hd).symm.trans hlink


theorem faceEulerChar_faceLink_of_boundary {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M]
    (hx : (𝓡∂ n).IsBoundaryPoint (e (geometricFaceBarycenter K s hs))) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex s) = 1 := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let x : K.space := geometricFaceBarycenter K s hs
  have hlink := faceEulerChar_link_eq_one_sub_signed_local K s hs ℚ
  have hmap := relativeEulerChar_chart (X := TopCat.of K.space) (Y := TopCat.of M)
    e.toOpenPartialHomeomorph x (mem_univ x) ℚ
  change relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ =
    relativeEulerChar (TopCat.of M) ({e x}ᶜ : Set M) ℚ at hmap
  have hlocal := relativeEulerChar_localManifold_boundary ℚ (e x) hx
  change _ = 1 - (-1 : ℤ) ^ (s.card - 1) * relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ at hlink
  rw [hmap, hlocal, mul_zero, sub_zero] at hlink
  have hd : (fun a b : E => LinearOrder.toDecidableEq a b) = d := Subsingleton.elim _ _
  exact (congrArg (fun d' : DecidableEq E =>
    faceEulerChar (@link E d' K.toPreAbstractSimplicialComplex s)) hd).symm.trans hlink


theorem faceEulerChar_edgeLink_three_interior
    [ChartedSpace (EuclideanHalfSpace 3) M] (hcard : s.card = 2)
    (hx : (𝓡∂ 3).IsInteriorPoint (e (geometricFaceBarycenter K s hs))) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex s) = 0 := by
  have h := faceEulerChar_faceLink_of_interior K s hs e (𝓡∂ 3) hx
  norm_num [hcard] at h ⊢
  exact h


theorem faceEulerChar_triangleLink_three_interior
    [ChartedSpace (EuclideanHalfSpace 3) M] (hcard : s.card = 3)
    (hx : (𝓡∂ 3).IsInteriorPoint (e (geometricFaceBarycenter K s hs))) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex s) = 2 := by
  have h := faceEulerChar_faceLink_of_interior K s hs e (𝓡∂ 3) hx
  norm_num [hcard] at h ⊢
  exact h

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldFaceLinks.lean ======
