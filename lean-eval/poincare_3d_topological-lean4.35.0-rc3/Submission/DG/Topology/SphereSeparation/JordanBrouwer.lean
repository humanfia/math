-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/ReducedH0.lean, DifferentialGeometry/Topology/SphereSeparation/Incidence.lean, DifferentialGeometry/Topology/SphereSeparation/LocalTwoSided.lean, DifferentialGeometry/Topology/SphereSeparation/EuclideanComponents.lean, DifferentialGeometry/Topology/SphereSeparation/JordanBrouwer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Topology.SphereSeparation.ComplementPair
import Submission.DG.Topology.SphereSeparation.LocalNormalForm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.ProperSpace
import Submission.DG.Topology.SphereSeparation.StandardSphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.SphereSeparation.Sides

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/ReducedH0.lean ======
section


set_option autoImplicit false

open CategoryTheory Cardinal Function
open CategoryTheory.Limits

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def reducedSingularH0 (X : TopCat) : ModuleCat ℤ :=
  kernel (X.singularHomology₀ε (ModuleCat.of ℤ ℤ))

noncomputable def finsuppAugmentation (ι : Type*) : (ι →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

@[simp]
theorem finsuppAugmentation_single {ι : Type*} (i : ι) (z : ℤ) :
    finsuppAugmentation ι (Finsupp.single i z) = z := by
  simp [finsuppAugmentation]

theorem finsuppAugmentation_surjective {ι : Type*} [Nonempty ι] :
    Surjective (finsuppAugmentation ι) := by
  classical
  intro z
  exact ⟨Finsupp.single (Classical.arbitrary ι) z, by simp⟩

noncomputable def singularH0FinsuppIso (X : TopCat) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).obj X ≅
      ModuleCat.of ℤ (ZerothHomotopy X →₀ ℤ) := by
  classical
  exact X.singularHomology₀Iso (ModuleCat.of ℤ ℤ) ≪≫
    ModuleCat.coprodIsoDirectSum
      (fun _ : ZerothHomotopy X => ModuleCat.of ℤ ℤ) ≪≫
    (finsuppLEquivDirectSum ℤ ℤ (ZerothHomotopy X)).symm.toModuleIso

theorem singularH0FinsuppIso_hom_comp_augmentation (X : TopCat) :
    (singularH0FinsuppIso X).hom ≫
        ModuleCat.ofHom (finsuppAugmentation (ZerothHomotopy X)) =
      X.singularHomology₀ε (ModuleCat.of ℤ ℤ) := by
  classical
  rw [← X.singularHomology₀Iso_sigma_desc_id (ModuleCat.of ℤ ℤ)]
  simp only [singularH0FinsuppIso, Iso.trans_hom, Category.assoc]
  apply (cancel_epi (X.singularHomology₀Iso (ModuleCat.of ℤ ℤ)).hom).mpr
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  ext
  simp [finsuppAugmentation]

noncomputable def reducedSingularH0IsoAugmentedFinsuppKernel (X : TopCat) :
    reducedSingularH0 X ≅
      ModuleCat.of ℤ
        (LinearMap.ker (finsuppAugmentation (ZerothHomotopy X))) :=
  kernel.mapIso
      (X.singularHomology₀ε (ModuleCat.of ℤ ℤ))
      (ModuleCat.ofHom (finsuppAugmentation (ZerothHomotopy X)))
      (singularH0FinsuppIso X) (Iso.refl _)
      (by simpa using (singularH0FinsuppIso_hom_comp_augmentation X).symm) ≪≫
    ModuleCat.kernelIsoKer
      (ModuleCat.ofHom (finsuppAugmentation (ZerothHomotopy X)))

theorem nonempty_equiv_fin_two_of_augmentedFinsuppKernel_equiv_int
    {ι : Type*} [Nonempty ι]
    (h : Nonempty (LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ)) :
    Nonempty (ι ≃ Fin 2) := by
  classical
  let e : LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ := Classical.choice h
  have hrankKer : Module.rank ℤ (LinearMap.ker (finsuppAugmentation ι)) = 1 := by
    simpa [CommSemiring.rank_self] using e.lift_rank_eq
  have hrank :=
    (finsuppAugmentation ι).lift_rank_eq_of_surjective
      (finsuppAugmentation_surjective (ι := ι))
  have hrankSource : Module.rank ℤ (ι →₀ ℤ) = #ι := by
    simp
  have hrankLift : Cardinal.lift.{0} (Module.rank ℤ (ι →₀ ℤ)) = 2 := by
    simpa [CommSemiring.rank_self, hrankKer, one_add_one_eq_two] using hrank
  have hcard : #ι = 2 := by
    calc
      #ι = Module.rank ℤ (ι →₀ ℤ) := hrankSource.symm
      _ = 2 := by simpa using hrankLift
  exact Cardinal.mk_eq_nat_iff.mp hcard

theorem zerothHomotopy_equiv_fin_two_of_reducedSingularH0_iso_int
    (X : TopCat) [Nonempty (ZerothHomotopy X)]
    (h : Nonempty (reducedSingularH0 X ≅ ModuleCat.of ℤ ℤ)) :
    Nonempty (ZerothHomotopy X ≃ Fin 2) := by
  let e : reducedSingularH0 X ≅ ModuleCat.of ℤ ℤ := Classical.choice h
  let e' := (reducedSingularH0IsoAugmentedFinsuppKernel X).symm ≪≫ e
  apply nonempty_equiv_fin_two_of_augmentedFinsuppKernel_equiv_int
  exact ⟨e'.toLinearEquiv⟩

theorem connectedComponents_equiv_fin_two_of_reducedSingularH0_iso_int
    (X : TopCat) [Nonempty X] [LocallyPathConnectedSpace X]
    (h : Nonempty (reducedSingularH0 X ≅ ModuleCat.of ℤ ℤ)) :
    Nonempty (ConnectedComponents X ≃ Fin 2) := by
  let _ : Nonempty (ZerothHomotopy X) :=
    Nonempty.map ZerothHomotopy.mk (inferInstance : Nonempty X)
  obtain ⟨e⟩ :=
    zerothHomotopy_equiv_fin_two_of_reducedSingularH0_iso_int X h
  exact ⟨connectedComponentsEquivZerothHomotopy.trans e⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/ReducedH0.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/Incidence.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology.SphereSeparation

structure LocalTwoSidedAt {X : Type*} [TopologicalSpace X]
    (S : Set X) (x : X) where
  neighborhood : Set X
  negative : Set X
  positive : Set X
  isOpen_neighborhood : IsOpen neighborhood
  mem_neighborhood : x ∈ neighborhood
  isConnected_negative : IsConnected negative
  isConnected_positive : IsConnected positive
  disjoint : Disjoint negative positive
  punctured_eq : neighborhood \ S = negative ∪ positive
  central_subset_closure_negative :
    neighborhood ∩ S ⊆ closure negative
  central_subset_closure_positive :
    neighborhood ∩ S ⊆ closure positive


def LocallyTwoSided {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ x ∈ S, Nonempty (LocalTwoSidedAt S x)

namespace ComplementPair

variable {X : Type*} [TopologicalSpace X] {S : Set X}

private theorem closure_subset_union_separator (p : ComplementPair S) :
    closure p.left ⊆ p.left ∪ S := by
  apply closure_minimal subset_union_left
  have hcompl : (p.left ∪ S)ᶜ = p.right := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxCompl : x ∈ Sᶜ := fun hxS => hx (Or.inr hxS)
      rw [← p.union_eq_compl] at hxCompl
      rcases hxCompl with hxL | hxR
      · exact False.elim (hx (Or.inl hxL))
      · exact hxR
    · intro x hxR hx
      rcases hx with hxL | hxS
      · exact Set.disjoint_left.1 p.disjoint hxL hxR
      · exact p.right_subset_compl hxR hxS
  rw [← isOpen_compl_iff, hcompl]
  exact p.isOpen_right

private theorem closure_right_subset_union_separator (p : ComplementPair S) :
    closure p.right ⊆ p.right ∪ S :=
  p.swap.closure_subset_union_separator

private theorem separator_inter_closure_left_nonempty
    [ConnectedSpace X] (p : ComplementPair S) :
    (S ∩ closure p.left).Nonempty := by
  by_contra hEmpty
  have hClosureSubset : closure p.left ⊆ p.left := by
    intro x hx
    rcases p.closure_subset_union_separator hx with hxL | hxS
    · exact hxL
    · exact False.elim (hEmpty ⟨x, hxS, hx⟩)
  have hClosed : IsClosed p.left :=
    closure_subset_iff_isClosed.1 hClosureSubset
  have hUniv : p.left = Set.univ :=
    IsClopen.eq_univ ⟨hClosed, p.isOpen_left⟩ p.isConnected_left.nonempty
  obtain ⟨x, hxR⟩ := p.isConnected_right.nonempty
  exact Set.disjoint_left.1 p.disjoint (hUniv ▸ Set.mem_univ x) hxR

private theorem separator_inter_closure_right_nonempty
    [ConnectedSpace X] (p : ComplementPair S) :
    (S ∩ closure p.right).Nonempty :=
  p.swap.separator_inter_closure_left_nonempty

private theorem incident_isOpen
    (p : ComplementPair S) (hlocal : LocallyTwoSided S) :
    IsOpen {x : S | (x : X) ∈ closure p.left} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨q⟩ := hlocal x x.2
  have hMeet : (p.left ∩ q.neighborhood).Nonempty := by
    exact (closure_inter_open_nonempty_iff q.isOpen_neighborhood).mp
      ⟨x, hx, q.mem_neighborhood⟩
  obtain ⟨y, hyL, hyU⟩ := hMeet
  have hyPunctured : y ∈ q.neighborhood \ S :=
    ⟨hyU, p.left_subset_compl hyL⟩
  rw [q.punctured_eq] at hyPunctured
  have hHalfSubset :
      q.negative ⊆ p.left ∨ q.positive ⊆ p.left := by
    rcases hyPunctured with hyNeg | hyPos
    · rcases p.subset_left_or_subset_right
          q.isConnected_negative.isPreconnected
          (by
            intro z hz
            have hzPunctured : z ∈ q.neighborhood \ S := by
              rw [q.punctured_eq]
              exact Or.inl hz
            exact hzPunctured.2) with hNeg | hNeg
      · exact Or.inl hNeg
      · exact False.elim (Set.disjoint_left.1 p.disjoint hyL (hNeg hyNeg))
    · rcases p.subset_left_or_subset_right
          q.isConnected_positive.isPreconnected
          (by
            intro z hz
            have hzPunctured : z ∈ q.neighborhood \ S := by
              rw [q.punctured_eq]
              exact Or.inr hz
            exact hzPunctured.2) with hPos | hPos
      · exact Or.inr hPos
      · exact False.elim (Set.disjoint_left.1 p.disjoint hyL (hPos hyPos))
  refine ⟨Subtype.val ⁻¹' q.neighborhood, ?_,
    q.isOpen_neighborhood.preimage continuous_subtype_val, q.mem_neighborhood⟩
  intro z hzU
  have hzCentral : (z : X) ∈ q.neighborhood ∩ S := ⟨hzU, z.2⟩
  rcases hHalfSubset with hNeg | hPos
  · exact closure_mono hNeg (q.central_subset_closure_negative hzCentral)
  · exact closure_mono hPos (q.central_subset_closure_positive hzCentral)

private theorem incident_isClosed (p : ComplementPair S) :
    IsClosed {x : S | (x : X) ∈ closure p.left} :=
  isClosed_closure.preimage continuous_subtype_val

theorem both_components_approach_of_locallyTwoSided
    [ConnectedSpace X] (p : ComplementPair S) (hS : IsConnected S)
    (hlocal : LocallyTwoSided S) :
    S ⊆ closure p.left ∧ S ⊆ closure p.right := by
  let _ : ConnectedSpace S := Subtype.connectedSpace hS
  have hLeftNonempty :
      ({x : S | (x : X) ∈ closure p.left} : Set S).Nonempty := by
    obtain ⟨x, hxS, hxCl⟩ := p.separator_inter_closure_left_nonempty
    exact ⟨⟨x, hxS⟩, hxCl⟩
  have hLeftUniv : {x : S | (x : X) ∈ closure p.left} = Set.univ :=
    IsClopen.eq_univ
      ⟨p.incident_isClosed, p.incident_isOpen hlocal⟩ hLeftNonempty
  have hRightNonempty :
      ({x : S | (x : X) ∈ closure p.right} : Set S).Nonempty := by
    obtain ⟨x, hxS, hxCl⟩ := p.separator_inter_closure_right_nonempty
    exact ⟨⟨x, hxS⟩, hxCl⟩
  have hRightUniv : {x : S | (x : X) ∈ closure p.right} = Set.univ :=
    IsClopen.eq_univ
      ⟨p.swap.incident_isClosed, p.swap.incident_isOpen hlocal⟩ hRightNonempty
  constructor
  · intro x hxS
    have hx : (⟨x, hxS⟩ : S) ∈
        ({y : S | (y : X) ∈ closure p.left} : Set S) := by
      rw [hLeftUniv]
      exact Set.mem_univ _
    exact hx
  · intro x hxS
    have hx : (⟨x, hxS⟩ : S) ∈
        ({y : S | (y : X) ∈ closure p.right} : Set S) := by
      rw [hRightUniv]
      exact Set.mem_univ _
    exact hx

end ComplementPair

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/Incidence.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/LocalTwoSided.lean ======
section


set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

namespace EmbeddedSphereNormalChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
  {e : SphereTwo → N} {x : SphereTwo}

private theorem central_subset_closure_half
    (c : EmbeddedSphereNormalChart e x) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) :
    c.neighborhood ∩ Set.range e ⊆
      closure (c.neighborhood ∩
        {y | 0 < sign * c.normalCoordinate y}) := by
  intro y hy
  rw [mem_closure_iff]
  intro U hU hyU
  let h := c.normalForm
  let W : Set N := U ∩ c.neighborhood
  have hWopen : IsOpen W := hU.inter c.isOpen_neighborhood
  have hWsource : W ⊆ h.codChart.source := by
    intro q hq
    exact c.neighborhood_subset_codChart_source hq.2
  let D : Set EuclideanThree := h.codChart '' W
  have hDopen : IsOpen D :=
    h.codChart.isOpen_image_of_subset_source hWopen hWsource
  have hyW : y ∈ W := ⟨hyU, hy.1⟩
  have hyD : h.codChart y ∈ D := ⟨y, hyW, rfl⟩
  obtain ⟨ε, hε, hballD⟩ := (Metric.isOpen_iff.1 hDopen) _ hyD
  let v : EuclideanThree := h.equiv (0, (sign : ℝ))
  have hvne : v ≠ 0 := by
    intro hv
    have hv' : ((0 : EuclideanSpace ℝ (Fin 2)), sign) = 0 :=
      h.equiv.map_eq_zero_iff.mp hv
    have hs0 : sign = 0 := congrArg Prod.snd hv'
    rcases hsign with rfl | rfl <;> norm_num at hs0
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let δ : ℝ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hvnorm)
  let z : EuclideanThree := h.codChart y + δ • v
  have hzball : z ∈ Metric.ball (h.codChart y) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - h.codChart y = δ • v := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    change δ * ‖v‖ < ε
    rw [show δ * ‖v‖ = ε / 2 by
      dsimp [δ]
      field_simp]
    linarith
  obtain ⟨q, hqW, hqz⟩ := hballD hzball
  have hyzero : (h.equiv.symm (h.codChart y)).2 = 0 := by
    exact (c.normalCoordinate_eq_zero_iff hy.1).2 hy.2
  have hqsign : 0 < sign * c.normalCoordinate q := by
    change 0 < sign * (h.equiv.symm (h.codChart q)).2
    rw [hqz]
    simp only [z, map_add, map_smul, v, h.equiv.symm_apply_apply,
      Prod.smul_mk, smul_eq_mul, Prod.snd_add]
    rw [hyzero]
    rcases hsign with rfl | rfl
    · simpa using hδ
    · simpa using hδ
  exact ⟨q, hqW.1, hqW.2, hqsign⟩

theorem central_subset_closure_positiveHalf
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.positiveHalf := by
  simpa only [positiveHalf, one_mul] using
    c.central_subset_closure_half 1 (Or.inl rfl)

theorem central_subset_closure_negativeHalf
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.negativeHalf := by
  have h := c.central_subset_closure_half (-1) (Or.inr rfl)
  simpa only [negativeHalf, neg_mul, one_mul, neg_pos] using h

end EmbeddedSphereNormalChart

theorem locallyTwoSided_range_of_isSmoothEmbedding
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    LocallyTwoSided (Set.range e) := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  obtain ⟨c, hpos, hneg⟩ :=
    exists_embeddedSphereNormalChart_connected_halves he x
  exact ⟨{
    neighborhood := c.neighborhood
    negative := c.negativeHalf
    positive := c.positiveHalf
    isOpen_neighborhood := c.isOpen_neighborhood
    mem_neighborhood := c.image_mem_neighborhood
    isConnected_negative := hneg
    isConnected_positive := hpos
    disjoint := c.disjoint_positiveHalf_negativeHalf.symm
    punctured_eq := c.neighborhood_diff_range_eq_halves.trans
      (union_comm _ _)
    central_subset_closure_negative :=
      c.central_subset_closure_negativeHalf
    central_subset_closure_positive :=
      c.central_subset_closure_positiveHalf
  }⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/LocalTwoSided.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/EuclideanComponents.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Topology.SphereSeparation

open Set
open Metric

private theorem outside_closedBall_connected (R : ℝ) (hR : 0 < R) :
    IsConnected ((closedBall (0 : EuclideanThree) R)ᶜ) := by
  let f : EuclideanThree × ℝ → EuclideanThree := fun p => p.2 • p.1
  have hSphere : IsConnected (sphere (0 : EuclideanThree) 1) := by
    apply isConnected_sphere
    · rw [← Module.finrank_eq_rank']
      norm_num [EuclideanThree, Module.finrank_fin_fun]
    · positivity
  have hSource :
      IsConnected (sphere (0 : EuclideanThree) 1 ×ˢ Ioi R) :=
    hSphere.prod isConnected_Ioi
  have hImage :
      f '' (sphere (0 : EuclideanThree) 1 ×ˢ Ioi R) =
        (closedBall (0 : EuclideanThree) R)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans hR hr)]
      rw [mem_sphere_zero_iff_norm] at hu
      change R < r at hr
      simpa only [hu, mul_one] using hr
    · intro hx
      have hxNorm : R < ‖x‖ := by
        simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hx
      have hxne : ‖x‖ ≠ 0 := ne_of_gt (lt_trans hR hxNorm)
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ?_, ?_⟩
      · constructor
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
          exact inv_mul_cancel₀ hxne
        · exact hxNorm
      · dsimp [f]
        rw [smul_smul, mul_inv_cancel₀ hxne, one_smul]
  rw [← hImage]
  exact hSource.image f (by fun_prop)

private theorem closure_compact_of_subset_closedBall {C : Set EuclideanThree} {R : ℝ}
    (hC : C ⊆ closedBall 0 R) : IsCompact (closure C) := by
  exact (isCompact_closedBall (0 : EuclideanThree) R).of_isClosed_subset
    isClosed_closure (closure_minimal hC isClosed_closedBall)

private theorem closure_noncompact_of_outside_subset {C : Set EuclideanThree} {R : ℝ}
    (hR : 0 < R) (hOutside : (closedBall 0 R)ᶜ ⊆ C) :
    ¬ IsCompact (closure C) := by
  intro hCompact
  have hBounded := hCompact.isBounded
  rw [Metric.isBounded_iff_subset_closedBall 0] at hBounded
  obtain ⟨r, hr⟩ := hBounded
  let q : ℝ := max (R + 1) (r + 1)
  let x : EuclideanThree := EuclideanSpace.single 0 q
  have hqNonneg : 0 ≤ q := by
    have hRone : 0 < R + 1 := by linarith
    exact hRone.le.trans (le_max_left _ _)
  have hxNorm : ‖x‖ = q := by
    simp [x, q, Real.norm_eq_abs, abs_of_nonneg hqNonneg]
  have hxOutside : x ∈ (closedBall (0 : EuclideanThree) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hxNorm]
    exact lt_of_lt_of_le (lt_add_one R) (le_max_left _ _)
  have hxClosure : x ∈ closure C := subset_closure (hOutside hxOutside)
  have hxBound := hr hxClosure
  rw [mem_closedBall_zero_iff, hxNorm] at hxBound
  exact (not_lt_of_ge hxBound)
    (lt_of_lt_of_le (lt_add_one r) (le_max_right _ _))

private theorem subset_closedBall_of_outside_subset_other
    {L Rgt : Set EuclideanThree} {R : ℝ}
    (hDisjoint : Disjoint L Rgt) (hOutside : (closedBall 0 R)ᶜ ⊆ L) :
    Rgt ⊆ closedBall 0 R := by
  intro x hxRight
  by_contra hxBall
  exact Set.disjoint_left.1 hDisjoint (hOutside hxBall) hxRight

private theorem sphereSidesOfComplementPair_nonempty {S : Set EuclideanThree}
    (hSCompact : IsCompact S) (p : ComplementPair S)
    (hSleft : S ⊆ closure p.left) (hSright : S ⊆ closure p.right) :
    Nonempty (SphereSides S) := by
  have hSBounded := hSCompact.isBounded
  rw [Metric.isBounded_iff_subset_closedBall 0] at hSBounded
  let r : ℝ := Classical.choose hSBounded
  have hr : S ⊆ closedBall (0 : EuclideanThree) r := Classical.choose_spec hSBounded
  let R : ℝ := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSBall : S ⊆ closedBall (0 : EuclideanThree) R := by
    intro x hxS
    have hx := hr hxS
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact hx.trans (le_max_right _ _)
  have hOutsideS : (closedBall (0 : EuclideanThree) R)ᶜ ⊆ Sᶜ := by
    intro x hxOutside hxS
    exact hxOutside (hSBall hxS)
  rcases p.subset_left_or_subset_right
      (outside_closedBall_connected R hR).isPreconnected hOutsideS with
    hOutsideLeft | hOutsideRight
  · have hRightBall : p.right ⊆ closedBall (0 : EuclideanThree) R :=
      subset_closedBall_of_outside_subset_other p.disjoint hOutsideLeft
    exact ⟨p.swap.toSphereSides
      (closure_compact_of_subset_closedBall hRightBall)
      (closure_noncompact_of_outside_subset hR hOutsideLeft)
      hSright hSleft⟩
  · have hLeftBall : p.left ⊆ closedBall (0 : EuclideanThree) R :=
      subset_closedBall_of_outside_subset_other p.disjoint.symm hOutsideRight
    exact ⟨p.toSphereSides
      (closure_compact_of_subset_closedBall hLeftBall)
      (closure_noncompact_of_outside_subset hR hOutsideRight)
      hSleft hSright⟩

noncomputable def sphereSidesOfComplementPair {S : Set EuclideanThree}
    (hSCompact : IsCompact S) (p : ComplementPair S)
    (hSleft : S ⊆ closure p.left) (hSright : S ⊆ closure p.right) :
    SphereSides S :=
  Classical.choice (sphereSidesOfComplementPair_nonempty hSCompact p hSleft hSright)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/EuclideanComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/JordanBrouwer.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

def HasTwoComplementComponents (e : SphereTwo → EuclideanThree) : Prop :=
  Nonempty
    (ConnectedComponents
      ({x : EuclideanThree | x ∉ Set.range e} : Set EuclideanThree) ≃ Fin 2)

def HasAlexanderDualityH0Certificate
    (e : SphereTwo → EuclideanThree) : Prop :=
  Nonempty
    (reducedSingularH0
        (TopCat.of {x : EuclideanThree | x ∉ Set.range e}) ≅
      ModuleCat.of ℤ ℤ)

theorem hasTwoComplementComponents_of_isCompact_of_alexanderDualityH0Certificate
    (e : SphereTwo → EuclideanThree) (hcompact : IsCompact (Set.range e))
    (hAD : HasAlexanderDualityH0Certificate e) :
    HasTwoComplementComponents e := by
  have hne : Set.range e ≠ (Set.univ : Set EuclideanThree) := by
    intro hrange
    have huniv : IsCompact (Set.univ : Set EuclideanThree) := by
      rw [← hrange]
      exact hcompact
    exact (not_compactSpace_iff.mpr
      (inferInstance : NoncompactSpace EuclideanThree))
      (isCompact_univ_iff.mp huniv)
  let X := ({x : EuclideanThree | x ∉ Set.range e} : Set EuclideanThree)
  let _ : Nonempty X :=
    Set.Nonempty.to_subtype (Set.nonempty_compl.mpr hne)
  let _ : LocallyPathConnectedSpace X :=
    hcompact.isClosed.isOpen_compl.locallyPathConnectedSpace
  exact connectedComponents_equiv_fin_two_of_reducedSingularH0_iso_int
    (TopCat.of X) hAD

theorem hasTwoComplementComponents_of_alexanderDualityH0Certificate
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hAD : HasAlexanderDualityH0Certificate e) :
    HasTwoComplementComponents e := by
  have hcompact : IsCompact (Set.range e) :=
    isCompact_range he.contMDiff.continuous
  have hne : Set.range e ≠ (Set.univ : Set EuclideanThree) := by
    intro hrange
    have huniv : IsCompact (Set.univ : Set EuclideanThree) := by
      rw [← hrange]
      exact hcompact
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace EuclideanThree))
      (isCompact_univ_iff.mp huniv)
  let X := ({x : EuclideanThree | x ∉ Set.range e} : Set EuclideanThree)
  let _ : Nonempty X :=
    Set.Nonempty.to_subtype (Set.nonempty_compl.mpr hne)
  let _ : LocallyPathConnectedSpace X :=
    hcompact.isClosed.isOpen_compl.locallyPathConnectedSpace
  exact connectedComponents_equiv_fin_two_of_reducedSingularH0_iso_int
    (TopCat.of X) hAD

noncomputable def BothComponentsApproachSphere
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hcount : HasTwoComplementComponents e) : Prop :=
  let p := complementPairOfComponentCount
    ((isCompact_range he.contMDiff.continuous).isClosed.isOpen_compl)
    hcount
  Set.range e ⊆ closure p.left ∧ Set.range e ⊆ closure p.right

noncomputable def topologicalSphereSidesOfComponentCount
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hcount : HasTwoComplementComponents e)
    (happroach : BothComponentsApproachSphere e he hcount) :
    SphereSides (Set.range e) := by
  have hcompact : IsCompact (Set.range e) :=
    isCompact_range he.contMDiff.continuous
  let p : ComplementPair (Set.range e) :=
    complementPairOfComponentCount hcompact.isClosed.isOpen_compl hcount
  exact sphereSidesOfComplementPair hcompact p happroach.1 happroach.2

noncomputable def topologicalSphereSidesOfComponentCountOfLocallyTwoSided
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hcount : HasTwoComplementComponents e)
    (hlocal : LocallyTwoSided (Set.range e)) :
    SphereSides (Set.range e) := by
  have hcompact : IsCompact (Set.range e) :=
    isCompact_range he.contMDiff.continuous
  let p : ComplementPair (Set.range e) :=
    complementPairOfComponentCount hcompact.isClosed.isOpen_compl hcount
  have hconnected : IsConnected (Set.range e) :=
    by simpa only [image_univ] using
      isConnected_sphereTwo.image e he.contMDiff.continuous.continuousOn
  have happroach :
      Set.range e ⊆ closure p.left ∧ Set.range e ⊆ closure p.right :=
    p.both_components_approach_of_locallyTwoSided hconnected hlocal
  exact sphereSidesOfComplementPair hcompact p happroach.1 happroach.2

noncomputable def topologicalSphereSidesOfAlexanderDualityData
    (e : SphereTwo → EuclideanThree)
    (hcompact : IsCompact (Set.range e))
    (hconnected : IsConnected (Set.range e))
    (hlocal : LocallyTwoSided (Set.range e))
    (hAD : HasAlexanderDualityH0Certificate e) :
    SphereSides (Set.range e) := by
  let hcount : HasTwoComplementComponents e :=
    hasTwoComplementComponents_of_isCompact_of_alexanderDualityH0Certificate
      e hcompact hAD
  let p : ComplementPair (Set.range e) :=
    complementPairOfComponentCount hcompact.isClosed.isOpen_compl hcount
  have happroach :
      Set.range e ⊆ closure p.left ∧ Set.range e ⊆ closure p.right :=
    p.both_components_approach_of_locallyTwoSided hconnected hlocal
  exact sphereSidesOfComplementPair hcompact p happroach.1 happroach.2

noncomputable def topologicalSphereSidesOfAlexanderDuality
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hAD : HasAlexanderDualityH0Certificate e) :
    SphereSides (Set.range e) :=
  topologicalSphereSidesOfComponentCountOfLocallyTwoSided e he
    (hasTwoComplementComponents_of_alexanderDualityH0Certificate e he hAD)
    (locallyTwoSided_range_of_isSmoothEmbedding he)

theorem topologicalSphereSidesOfComponentCount_unique
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hcount : HasTwoComplementComponents e)
    (happroach : BothComponentsApproachSphere e he hcount)
    (d : SphereSides (Set.range e)) :
    d = topologicalSphereSidesOfComponentCount e he hcount happroach :=
  SphereSides.unique _ _

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/JordanBrouwer.lean ======
