-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/TwoPointCover.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.SphereCohomology

/-! The actual connecting quotient for a cover whose intersection is two points. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- Degree-zero classes as actual locally constant functions on the support. -/
def H0SupportSectionLinearEquiv (Z : Set X) :
    (H 0 X).obj (L Z) ≃ₗ[ℝ] LocallyConstant (Pre Z ⊤) ℝ :=
  (H0GlobalSectionLinearEquiv (L Z)).symm

@[simp] theorem H0SupportSectionLinearEquiv_apply (Z : Set X) (s : sec (L Z) ⊤) :
    H0SupportSectionLinearEquiv Z ((H0GlobalSectionLinearEquiv (L Z)) s) = lc s :=
  LinearEquiv.symm_apply_apply _ _

/-- Difference of the actual degree-zero section values at two points. -/
def twoPointDifference {Z : Set X} (p q : Z) : (H 0 X).obj (L Z) →ₗ[ℝ] ℝ :=
  ((LocallyConstant.evalₗ ℝ (⟨p, trivial⟩ : Pre Z ⊤) :
      LocallyConstant (Pre Z ⊤) ℝ →ₗ[ℝ] ℝ) -
    LocallyConstant.evalₗ ℝ (⟨q, trivial⟩ : Pre Z ⊤)).comp
      (H0SupportSectionLinearEquiv Z).toLinearMap

/-- Restriction of a constant-on-components class from a preconnected set
has equal values at the two points. -/
theorem twoPointDifference_res_zero {Z A : Set X} (hZA : Z ⊆ A)
    (hA : _root_.IsPreconnected A) (p q : Z) (c : (H 0 X).obj (L A)) :
    twoPointDifference p q ((H 0 X).map (res hZA) c) = 0 := by
  obtain ⟨s, rfl⟩ := H0_eq_ε (L A) c
  rw [← ε_apply_naturality, secPt_naturality]
  change (H0SupportSectionLinearEquiv Z)
      ((H0GlobalSectionLinearEquiv (L Z)) (secMap (res hZA) ⊤ s)) ⟨p, trivial⟩ -
    (H0SupportSectionLinearEquiv Z)
      ((H0GlobalSectionLinearEquiv (L Z)) (secMap (res hZA) ⊤ s)) ⟨q, trivial⟩ = 0
  rw [H0SupportSectionLinearEquiv_apply]
  change lc s ⟨⟨p.val, hZA p.property⟩, trivial⟩ -
    lc s ⟨⟨q.val, hZA q.property⟩, trivial⟩ = 0
  letI : PreconnectedSpace (Pre A ⊤) := preconnected_pre_top hA
  exact sub_eq_zero.mpr ((lc s).isLocallyConstant.apply_eq_of_preconnectedSpace _ _)

/-- A function on a two-point space with equal values is constant. -/
theorem twoPointDifference_zero_iff {Z : Set X} (p q : Z)
    (hcover : ∀ z : Z, z = p ∨ z = q) (c : (H 0 X).obj (L Z)) :
    twoPointDifference p q c = 0 ↔
      ∃ r : ℝ, ∀ w : Pre Z ⊤, (H0SupportSectionLinearEquiv Z) c w = r := by
  let f := (H0SupportSectionLinearEquiv Z) c
  change f ⟨p, trivial⟩ - f ⟨q, trivial⟩ = 0 ↔ ∃ r : ℝ, ∀ w : Pre Z ⊤, f w = r
  constructor
  · intro h
    refine ⟨f ⟨p, trivial⟩, ?_⟩
    intro w
    rcases hcover w.val with hw | hw
    · exact congrArg f (Subtype.ext hw)
    · rw [show w = (⟨q, trivial⟩ : Pre Z ⊤) from Subtype.ext hw]
      exact (sub_eq_zero.mp h).symm
  · rintro ⟨r, h⟩
    rw [h, h, sub_self]

/-- Every value difference occurs on a Hausdorff two-point subspace. -/
theorem twoPointDifference_surjective {Z : Set X} (p q : Z) (hpq : p ≠ q)
    (hcover : ∀ z : Z, z = p ∨ z = q) : Function.Surjective (twoPointDifference p q) := by
  classical
  letI : Finite Z := Finite.of_surjective (fun b : Bool => if b then p else q) (by
    intro z
    rcases hcover z with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  letI : Finite (Pre Z ⊤) := Finite.of_injective (fun w : Pre Z ⊤ => w.val)
    Subtype.val_injective
  intro r
  let f : LocallyConstant (Pre Z ⊤) ℝ :=
    ⟨fun w => if w.val = p then r else 0, IsLocallyConstant.of_discrete _⟩
  refine ⟨(H0GlobalSectionLinearEquiv (L Z)) (ofLC f), ?_⟩
  change (H0SupportSectionLinearEquiv Z)
      ((H0GlobalSectionLinearEquiv (L Z)) (ofLC f)) ⟨p, trivial⟩ -
    (H0SupportSectionLinearEquiv Z)
      ((H0GlobalSectionLinearEquiv (L Z)) (ofLC f)) ⟨q, trivial⟩ = r
  rw [H0SupportSectionLinearEquiv_apply]
  simp [f, Ne.symm hpq]

/-- A degree-zero class with constant two-point values is the restriction
of a global constant class on any containing support. -/
theorem exists_H0_res_of_twoPointDifference_zero {Z A : Set X} (hZA : Z ⊆ A)
    (p q : Z) (hcover : ∀ z : Z, z = p ∨ z = q) (c : (H 0 X).obj (L Z))
    (hc : twoPointDifference p q c = 0) :
    ∃ y : (H 0 X).obj (L A), (H 0 X).map (res hZA) y = c := by
  obtain ⟨r, hr⟩ := (twoPointDifference_zero_iff p q hcover c).mp hc
  let t : sec (L A) ⊤ := ofLC (LocallyConstant.const (Pre A ⊤) r)
  refine ⟨(H0GlobalSectionLinearEquiv (L A)) t, ?_⟩
  apply (H0SupportSectionLinearEquiv Z).injective
  change (H0SupportSectionLinearEquiv Z)
    ((H 0 X).map (res hZA) (ε (L A) (secPt (L A) t))) = _
  rw [← ε_apply_naturality, secPt_naturality]
  change (H0SupportSectionLinearEquiv Z)
    ((H0GlobalSectionLinearEquiv (L Z)) (secMap (res hZA) ⊤ t)) = _
  rw [H0SupportSectionLinearEquiv_apply]
  apply LocallyConstant.ext
  intro w
  exact (hr w).symm

/-- The kernel of the connecting map is precisely the constant functions,
measured by the two-point value difference. -/
theorem twoPointCover_connecting_zero_iff {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcA : _root_.IsPreconnected A) (hcB : _root_.IsPreconnected B)
    (p q : ↥(A ∩ B)) (hcover : ∀ z : ↥(A ∩ B), z = p ∨ z = q)
    (c : (H 0 X).obj (L (A ∩ B))) :
    Hδ (mv_shortExact hA hB) 0 1 (by norm_num) c = 0 ↔ twoPointDifference p q c = 0 := by
  constructor
  · intro hc
    let πA : L A ⊞ L B ⟶ L A := biprod.fst
    let πB : L A ⊞ L B ⟶ L B := biprod.snd
    obtain ⟨y, rfl⟩ := H_exact₃ (mv_shortExact hA hB) 0 1 (by norm_num) c hc
    change twoPointDifference p q ((H 0 X).map (mvG A B) y) = 0
    have he : mvG A B = πA ≫ (res (Set.inter_subset_left : A ∩ B ⊆ A)) +
        πB ≫ (-res (Set.inter_subset_right : A ∩ B ⊆ B)) := biprod.desc_eq
    rw [he, Functor.map_add]
    change twoPointDifference p q
      ((H 0 X).map (πA ≫ res (Set.inter_subset_left : A ∩ B ⊆ A)) y +
        (H 0 X).map (πB ≫ (-res (Set.inter_subset_right : A ∩ B ⊆ B))) y) = 0
    rw [map_add, ← map_comp_apply', ← map_comp_apply', Functor.map_neg]
    change twoPointDifference p q
      ((H 0 X).map (res (Set.inter_subset_left : A ∩ B ⊆ A)) ((H 0 X).map πA y)) +
      twoPointDifference p q
        (-((H 0 X).map (res (Set.inter_subset_right : A ∩ B ⊆ B)) ((H 0 X).map πB y))) = 0
    rw [map_neg, twoPointDifference_res_zero Set.inter_subset_left hcA,
      twoPointDifference_res_zero Set.inter_subset_right hcB]
    simp
  · intro hc
    obtain ⟨r, hr⟩ := (twoPointDifference_zero_iff p q hcover c).mp hc
    let t : sec (L A) ⊤ := ofLC (LocallyConstant.const (Pre A ⊤) r)
    let y := (H0GlobalSectionLinearEquiv (L A)) t
    have hy : (H 0 X).map (res (Set.inter_subset_left : A ∩ B ⊆ A)) y = c := by
      apply (H0SupportSectionLinearEquiv (A ∩ B)).injective
      change (H0SupportSectionLinearEquiv (A ∩ B))
        ((H 0 X).map (res Set.inter_subset_left) (ε (L A) (secPt (L A) t))) = _
      rw [← ε_apply_naturality, secPt_naturality]
      change (H0SupportSectionLinearEquiv (A ∩ B))
        ((H0GlobalSectionLinearEquiv (L (A ∩ B)))
          (secMap (res Set.inter_subset_left) ⊤ t)) = _
      rw [H0SupportSectionLinearEquiv_apply]
      apply LocallyConstant.ext
      intro w
      exact (hr w).symm
    rw [← hy]
    have he : biprod.inl ≫ mvG A B = res (Set.inter_subset_left : A ∩ B ⊆ A) := by
      simp only [mvG, biprod.inl_desc]
    rw [← he, ← map_comp_apply']
    exact H_comp_δ (mv_shortExact hA hB) 0 1 (by norm_num)
      ((H 0 X).map (biprod.inl : L A ⟶ L A ⊞ L B) y)

/-- The two-point connecting quotient is canonically a real line. Its
coordinate is the difference of the actual global section values. -/
def twoPointCoverH1Iso {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcA : _root_.IsPreconnected A) (hcB : _root_.IsPreconnected B)
    (p q : ↥(A ∩ B)) (hpq : p ≠ q) (hcover : ∀ z : ↥(A ∩ B), z = p ∨ z = q)
    (hzA : IsZero ((H 1 X).obj (L A))) (hzB : IsZero ((H 1 X).obj (L B))) :
    (H 1 X).obj (L (A ∪ B)) ≅ ModuleCat.of ℝ ℝ := by
  let δ := (Hδ (mv_shortExact hA hB) 0 1 (by norm_num)).hom
  let d := twoPointDifference p q
  have hδ : Function.Surjective δ := by
    intro v
    exact H_exact₁ (mv_shortExact hA hB) 0 1 (by norm_num) v
      ((ModuleCat.isZero_iff_subsingleton.mp (H_biprod_isZero 1 _ _ hzA hzB)).elim _ _)
  have hd : Function.Surjective d := twoPointDifference_surjective p q hpq hcover
  have hker : LinearMap.ker δ = LinearMap.ker d := by
    ext c
    exact twoPointCover_connecting_zero_iff hA hB hcA hcB p q hcover c
  exact ((δ.quotKerEquivOfSurjective hδ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (d.quotKerEquivOfSurjective hd))).toModuleIso

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
