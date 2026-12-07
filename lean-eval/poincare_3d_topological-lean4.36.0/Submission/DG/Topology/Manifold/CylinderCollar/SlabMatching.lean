-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/ProductBand.lean, DifferentialGeometry/Topology/Manifold/CylinderCollar/SlabMatching.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.Manifold.CylinderCollar.CoorientedExtension
import Submission.DG.Topology.Diffeomorph.FiberwiseAffine

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/ProductBand.lean ======
section


noncomputable section

open Set

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

private theorem snd_pos_of_zero_fixed (F : X × ℝ ≃ₜ X × ℝ)
    (hzero : ∀ x, F (x, 0) = (x, 0)) (u : ℝ)
    (hfix : ∀ q : X × ℝ, u ≤ q.2 → F q = q)
    (q : X × ℝ) (hq : 0 < q.2) : 0 < (F q).2 := by
  by_contra hn
  let b := max q.2 u + 1
  have hqb : q.2 ≤ b := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hub : u ≤ b := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hb : 0 < b := hq.trans_le hqb
  have hc : Continuous (fun t : ℝ => (F (q.1, t)).2) :=
    continuous_snd.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hfb : (F (q.1, b)).2 = b := congrArg Prod.snd (hfix _ hub)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hqb hc.continuousOn
    (show (0 : ℝ) ∈ Icc (F (q.1, q.2)).2 (F (q.1, b)).2 from
      ⟨le_of_not_gt hn, hfb.symm ▸ hb.le⟩)
  have hz : F (q.1,t) = F ((F (q.1,t)).1,0) := by
    rw [hzero]
    exact Prod.ext rfl heq
  have ht0 : t = 0 := congrArg Prod.snd (F.injective hz)
  linarith [ht.1]

theorem snd_pos_iff_of_zero_fixed (F : X × ℝ ≃ₜ X × ℝ)
    (hzero : ∀ x, F (x, 0) = (x, 0)) (u : ℝ)
    (hfix : ∀ q : X × ℝ, u ≤ q.2 → F q = q) (q : X × ℝ) :
    0 < (F q).2 ↔ 0 < q.2 := by
  have hizero : ∀ x, F.symm (x,0) = (x,0) := fun x =>
    F.injective ((F.apply_symm_apply _).trans (hzero x).symm)
  have hifix : ∀ q : X × ℝ, u ≤ q.2 → F.symm q = q := fun q hq =>
    F.injective ((F.apply_symm_apply _).trans (hfix q hq).symm)
  constructor
  · intro h
    simpa only [F.symm_apply_apply] using snd_pos_of_zero_fixed F.symm hizero u hifix (F q) h
  · exact snd_pos_of_zero_fixed F hzero u hfix q

theorem snd_eq_zero_iff_of_zero_fixed (F : X × ℝ ≃ₜ X × ℝ)
    (hzero : ∀ x, F (x, 0) = (x, 0)) (q : X × ℝ) : (F q).2 = 0 ↔ q.2 = 0 := by
  constructor
  · intro h
    have heq : F q = F ((F q).1,0) := by
      rw [hzero]
      exact Prod.ext rfl h
    exact congrArg Prod.snd (F.injective heq)
  · intro h
    have hq : q = (q.1,0) := Prod.ext rfl h
    rw [hq,hzero]

theorem mapsTo_closed_band_of_zero_fixed (F : X × ℝ ≃ₜ X × ℝ)
    (hzero : ∀ x, F (x, 0) = (x, 0)) {u b : ℝ} (hub : u ≤ b)
    (hfix : ∀ q : X × ℝ, u ≤ q.2 → F q = q) :
    MapsTo F (univ ×ˢ Icc 0 b) (univ ×ˢ Icc 0 b) := by
  rintro q ⟨_,h0,hb⟩
  refine ⟨mem_univ _,?_,?_⟩
  · rcases h0.eq_or_lt with h | h
    · exact le_of_eq ((F.snd_eq_zero_iff_of_zero_fixed hzero q).mpr h.symm).symm
    · exact ((F.snd_pos_iff_of_zero_fixed hzero u hfix q).mpr h).le
  · by_contra hn
    have hfb : b < (F q).2 := lt_of_not_ge hn
    have heq : F q = q := F.injective (hfix (F q) (hub.trans hfb.le))
    rw [heq] at hfb
    exact not_lt_of_ge hb hfb

theorem image_closed_band_of_zero_fixed (F : X × ℝ ≃ₜ X × ℝ)
    (hzero : ∀ x, F (x, 0) = (x, 0)) {u b : ℝ} (hub : u ≤ b)
    (hfix : ∀ q : X × ℝ, u ≤ q.2 → F q = q) :
    F '' (univ ×ˢ Icc 0 b) = univ ×ˢ Icc 0 b := by
  apply Subset.antisymm (F.mapsTo_closed_band_of_zero_fixed hzero hub hfix).image_subset
  intro q hq
  have hizero : ∀ x, F.symm (x,0) = (x,0) := fun x =>
    F.injective ((F.apply_symm_apply _).trans (hzero x).symm)
  have hifix : ∀ q : X × ℝ, u ≤ q.2 → F.symm q = q := fun q hq =>
    F.injective ((F.apply_symm_apply _).trans (hfix q hq).symm)
  exact ⟨F.symm q,F.symm.mapsTo_closed_band_of_zero_fixed hizero hub hifix hq,F.apply_symm_apply q⟩

end Homeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/ProductBand.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CylinderCollar/SlabMatching.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private def cylinderShift (a : ℝ) :
    SphereCylinder ≃ₘ⟮SphereCylinderModel,SphereCylinderModel⟯ SphereCylinder :=
  Diffeomorph.fiberwiseAffine (fun _ => a) (fun _ => (1 : ℝ))
    contMDiff_const contMDiff_const (fun _ => one_ne_zero)

private theorem cylinderShift_apply (a : ℝ) (q : SphereCylinder) :
    cylinderShift a q = (q.1,a + q.2) := by
  change (q.1,a + 1 * q.2) = _
  rw [one_mul]

theorem exists_slab_collar_matching_of_boundary_intersection
    (P Q : PartialDiffeomorph SphereCylinderModel I SphereCylinder M ∞)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hQ : univ ×ˢ Icc (0 : ℝ) 1 ⊆ Q.source)
    (hzero : ∀ z : S2, Q (z,0) = P (z,1))
    (hmeet : P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ Q '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ))) :
    ∃ r : ℝ, 0 < r ∧
      ∃ F : SphereCylinder ≃ₘ⟮SphereCylinderModel,SphereCylinderModel⟯ SphereCylinder,
        (∀ q : SphereCylinder, |q.2| ≤ r → F q ∈ Q.source ∧ Q (F q) = P (q.1,1 + q.2)) ∧
        (∀ z : S2, F (z,0) = (z,0)) ∧
        (∀ q : SphereCylinder, (1 / 2 : ℝ) ≤ q.2 → F q = q) ∧
        F '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
  let A := ((cylinderShift 1).toPartialDiffeomorph.trans P).trans Q.symm
  have hAs (z : S2) : (z,(0:ℝ)) ∈ A.source := by
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · change cylinderShift 1 (z,0) ∈ P.source
      rw [cylinderShift_apply]
      exact hP ⟨mem_univ _,by constructor <;> norm_num⟩
    · change P (cylinderShift 1 (z,0)) ∈ Q.target
      rw [cylinderShift_apply,add_zero,← hzero]
      exact Q.map_source (hQ ⟨mem_univ _,by constructor <;> norm_num⟩)
  have hA0 (z : S2) : A (z,0) = (z,0) := by
    change Q.symm (P (cylinderShift 1 (z,0))) = _
    rw [cylinderShift_apply,add_zero,← hzero]
    exact Q.left_inv (hQ ⟨mem_univ _,by constructor <;> norm_num⟩)
  obtain ⟨σ,hσ,r,hr,F,hF,hF0,K,hK,hKU,hfix,_⟩ :=
    exists_signed_supported_collar_extension A (Diffeomorph.refl (𝓡 2) S2 ∞)
      (sphereDiffeomorphDegree_eq_one_of_preservesOrientation _
        (Diffeomorph.preservesOrientation_refl _)) hAs hA0 (-(1 / 2)) (1 / 2) (by norm_num) (by norm_num)
  have hfixed (q : SphereCylinder) (hq : (1 / 2 : ℝ) ≤ q.2) : F q = q := by
    apply hfix
    intro hqK
    exact not_lt_of_ge hq (hKU hqK).2.2
  have hFband : F '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 :=
    F.toHomeomorph.image_closed_band_of_zero_fixed hF0 (by norm_num : (1 / 2 : ℝ) ≤ 1) hfixed
  have hσone : σ = 1 := by
    rcases hσ with h | h
    · exact h
    · let z : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
      let t := min r (1 / 2 : ℝ) / 2
      have ht : 0 < t := div_pos (lt_min hr (by norm_num)) (by norm_num)
      have htr : t ≤ r := by dsimp [t]; linarith [min_le_left r (1 / 2 : ℝ)]
      have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right r (1 / 2 : ℝ)]
      have hFt := hF (z,t) (by rw [abs_of_pos ht]; exact htr)
      rw [h,neg_one_mul] at hFt
      have hPsrc : (z,1-t) ∈ P.source := hP ⟨mem_univ _,by constructor <;> linarith⟩
      have hPQ : Q (F (z,t)) = P (z,1-t) := by
        rw [hFt.2]
        change Q (Q.symm (P (cylinderShift 1 (z,-t)))) = _
        erw [Q.right_inv hFt.1.2]
        change P (cylinderShift 1 (z,-t)) = P (z,1-t)
        rw [cylinderShift_apply]
        rfl
      have hmem : P (z,1-t) ∈ P '' (univ ×ˢ Icc (0:ℝ) 1) ∩ Q '' (univ ×ˢ Icc (0:ℝ) 1) := by
        refine ⟨⟨(z,1-t),⟨mem_univ _,by constructor <;> linarith⟩,rfl⟩,F (z,t),?_,hPQ⟩
        rw [← hFband]
        exact ⟨(z,t),⟨mem_univ _,ht.le,ht1.le⟩,rfl⟩
      rcases hmeet hmem with ⟨q,hq,heq⟩ | ⟨q,hq,heq⟩
      · have hqsrc : q ∈ P.source := hP ⟨mem_univ _,by rw [hq.2]; constructor <;> norm_num⟩
        have he := congrArg Prod.snd (P.injOn hqsrc hPsrc heq)
        have hqt : q.2 = 0 := hq.2
        have hbad : (0 : ℝ) = 1-t := hqt.symm.trans he
        linarith
      · have hqsrc : q ∈ P.source := hP ⟨mem_univ _,by rw [hq.2]; constructor <;> norm_num⟩
        have he := congrArg Prod.snd (P.injOn hqsrc hPsrc heq)
        have hqt : q.2 = 1 := hq.2
        have hbad : (1 : ℝ) = 1-t := hqt.symm.trans he
        linarith
  refine ⟨r,hr,F,?_,hF0,hfixed,hFband⟩
  intro q hq
  have hh := hF q hq
  rw [hσone,one_mul] at hh
  have htarget : P (cylinderShift 1 q) ∈ Q.target := hh.1.2
  refine ⟨?_,?_⟩
  · rw [hh.2]
    exact Q.map_target htarget
  · rw [hh.2]
    change Q (Q.symm (P (cylinderShift 1 q))) = _
    erw [Q.right_inv htarget,cylinderShift_apply]

theorem exists_slab_collar_matching
    (P Q : PartialDiffeomorph SphereCylinderModel I SphereCylinder M ∞)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hQ : univ ×ˢ Icc (0 : ℝ) 1 ⊆ Q.source)
    (hzero : ∀ z : S2, Q (z,0) = P (z,1))
    (hmeet : P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ Q '' (univ ×ˢ Icc (0 : ℝ) 1) =
      P '' (univ ×ˢ ({1} : Set ℝ))) :
    ∃ r : ℝ, 0 < r ∧
      ∃ F : SphereCylinder ≃ₘ⟮SphereCylinderModel,SphereCylinderModel⟯ SphereCylinder,
        (∀ q : SphereCylinder, |q.2| ≤ r → F q ∈ Q.source ∧ Q (F q) = P (q.1,1 + q.2)) ∧
        (∀ z : S2, F (z,0) = (z,0)) ∧
        (∀ q : SphereCylinder, (1 / 2 : ℝ) ≤ q.2 → F q = q) ∧
        F '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
  apply exists_slab_collar_matching_of_boundary_intersection P Q hP hQ hzero
  rw [hmeet]
  exact subset_union_right

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CylinderCollar/SlabMatching.lean ======
