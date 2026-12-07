-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/IntervalReflection.lean, DifferentialGeometry/Topology/Manifold/BoundaryExtrema.lean, DifferentialGeometry/Topology/Ehresmann/BoundaryCompletion.lean, DifferentialGeometry/Topology/Ehresmann/ProductHeight.lean, DifferentialGeometry/Topology/Ehresmann/ProductEnds.lean, DifferentialGeometry/Topology/Manifold/SphereAnnulusBoundaryMatching.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Geometry.Operator.Laplacian.Minimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Topology.Morse.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Connected.TwoComponentPartition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.Manifold.ProductHalfSpaceBoundary
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Geometry.Boundary.EmbeddingFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/IntervalReflection.lean ======
section


noncomputable section
open Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

def unitIntervalReflection : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) unitInterval unitInterval ∞ where
  toEquiv := unitInterval.symmHomeomorph.toEquiv
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨unitInterval.continuous_symm, contMDiff_const.sub contMDiff_subtypeVal_Icc⟩
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨unitInterval.continuous_symm, contMDiff_const.sub contMDiff_subtypeVal_Icc⟩

@[simp] theorem unitIntervalReflection_apply (t : unitInterval) :
    unitIntervalReflection t = unitInterval.symm t := rfl

@[simp] theorem unitIntervalReflection_symm_apply (t : unitInterval) :
    unitIntervalReflection.symm t = unitInterval.symm t := rfl

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/IntervalReflection.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryExtrema.lean ======
section


noncomputable section
open scoped ContDiff Manifold Topology
open Set
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem differentiable_of_regular {f : M → ℝ} {x : M}
    (hreg : mfderiv I 𝓘(ℝ) f x ≠ 0) : MDifferentiableAt I 𝓘(ℝ) f x := by
  by_contra hf
  exact hreg (mfderiv_zero_of_not_mdifferentiableAt hf)

theorem isBoundaryPoint_of_isLocalMin_of_mfderiv_ne_zero
    {f : M → ℝ} {x : M} (hmin : IsLocalMin f x)
    (hreg : mfderiv I 𝓘(ℝ) f x ≠ 0) : I.IsBoundaryPoint x := by
  apply (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr
  intro hx
  exact hreg (mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint hmin hx
    (differentiable_of_regular hreg))

theorem isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero
    {f : M → ℝ} {x : M} (hmax : IsLocalMax f x)
    (hreg : mfderiv I 𝓘(ℝ) f x ≠ 0) : I.IsBoundaryPoint x := by
  apply isBoundaryPoint_of_isLocalMin_of_mfderiv_ne_zero (f := -f) hmax.neg
  rw [mfderiv_neg]
  exact neg_ne_zero.mpr hreg

theorem range_subset_Icc_of_boundary_values [CompactSpace M]
    {f : M → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x, mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hboundary : ∀ x, I.IsBoundaryPoint x → f x = a ∨ f x = b) :
    range f ⊆ Icc a b := by
  have hf : Continuous f := (show MDifferentiable I 𝓘(ℝ) f from
    fun x ↦ differentiable_of_regular (hreg x)).continuous
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ hf.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hf.continuousOn
  have hpB := isBoundaryPoint_of_isLocalMin_of_mfderiv_ne_zero
    (hp.isLocalMin Filter.univ_mem) (hreg p)
  have hqB := isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero
    (hq.isLocalMax Filter.univ_mem) (hreg q)
  have hpv : a ≤ f p := by rcases hboundary p hpB with h | h <;> simp [h, hab]
  have hqv : f q ≤ b := by rcases hboundary q hqB with h | h <;> simp [h, hab]
  exact ⟨hpv.trans (hp (mem_univ x)), (hq (mem_univ x)).trans hqv⟩

theorem boundary_eq_preimage_endpoints_of_boundary_values [CompactSpace M]
    {f : M → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x, mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hboundary : ∀ x, I.IsBoundaryPoint x → f x = a ∨ f x = b) :
    I.boundary M = f ⁻¹' ({a} : Set ℝ) ∪ f ⁻¹' ({b} : Set ℝ) := by
  have hb := fun x ↦ range_subset_Icc_of_boundary_values hab hreg hboundary (mem_range_self x)
  ext x
  change I.IsBoundaryPoint x ↔ f x = a ∨ f x = b
  refine ⟨hboundary x, ?_⟩
  rintro (hx | hx)
  · apply isBoundaryPoint_of_isLocalMin_of_mfderiv_ne_zero _ (hreg x)
    exact Filter.Eventually.of_forall (fun y ↦ by simpa only [hx] using (hb y).1)
  · apply isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero _ (hreg x)
    exact Filter.Eventually.of_forall (fun y ↦ by simpa only [hx] using (hb y).2)

theorem range_eq_Icc_of_boundary_values [CompactSpace M] [PreconnectedSpace M]
    {f : M → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x, mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hboundary : ∀ x, I.IsBoundaryPoint x → f x = a ∨ f x = b)
    (ha : a ∈ range f) (hb : b ∈ range f) : range f = Icc a b := by
  have hf : Continuous f := (show MDifferentiable I 𝓘(ℝ) f from
    fun x ↦ differentiable_of_regular (hreg x)).continuous
  exact Subset.antisymm (range_subset_Icc_of_boundary_values hab hreg hboundary)
    ((isPreconnected_range hf).Icc_subset ha hb)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryExtrema.lean ======

-- ====== begin DifferentialGeometry/Topology/Ehresmann/BoundaryCompletion.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.Ehresmann

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} [TopologicalSpace H]
variable {W : Type} [TopologicalSpace W] [ChartedSpace H W]

structure RegularIntervalDatum (I : ModelWithCorners ℝ E H)
    (u : W → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  smooth : ContMDiff I 𝓘(ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) u
  range_eq : Set.range u = Set.Icc a b
  boundary_eq :
    I.boundary W = u ⁻¹' ({a} : Set ℝ) ∪ u ⁻¹' ({b} : Set ℝ)
  boundary_disjoint :
    Disjoint (u ⁻¹' ({a} : Set ℝ)) (u ⁻¹' ({b} : Set ℝ))
  noncritical : ∀ x, ¬ IsCriticalPointAt I u x

theorem RegularIntervalDatum.boundary_values
    {I : ModelWithCorners ℝ E H} {u : W → ℝ} {a b : ℝ}
    (h : RegularIntervalDatum I u a b) (w : W) (hw : I.IsBoundaryPoint w) :
    u w = a ∨ u w = b := by
  change w ∈ I.boundary W at hw
  rw [h.boundary_eq] at hw
  exact hw

theorem RegularIntervalDatum.boundary_level_left
    {I : ModelWithCorners ℝ E H} {u : W → ℝ} {a b : ℝ}
    (h : RegularIntervalDatum I u a b) :
    {w : W | I.IsBoundaryPoint w ∧ u w = a} = u ⁻¹' {a} := by
  ext w
  refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨?_, hw⟩⟩
  change w ∈ I.boundary W
  rw [h.boundary_eq]
  exact Or.inl hw

theorem RegularIntervalDatum.boundary_level_right
    {I : ModelWithCorners ℝ E H} {u : W → ℝ} {a b : ℝ}
    (h : RegularIntervalDatum I u a b) :
    {w : W | I.IsBoundaryPoint w ∧ u w = b} = u ⁻¹' {b} := by
  ext w
  refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨?_, hw⟩⟩
  change w ∈ I.boundary W
  rw [h.boundary_eq]
  exact Or.inr hw

theorem regularIntervalDatum_of_boundary_values [CompactSpace W] [PreconnectedSpace W]
    {I : ModelWithCorners ℝ E H} {u : W → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hreg : ∀ x, mfderiv I 𝓘(ℝ) u x ≠ 0)
    (hboundary : ∀ x, I.IsBoundaryPoint x → u x = a ∨ u x = b)
    (ha : a ∈ Set.range u) (hb : b ∈ Set.range u) :
    RegularIntervalDatum I u a b where
  lt := hab
  smooth := hu
  range_eq := DifferentialGeometry.Topology.Manifold.range_eq_Icc_of_boundary_values hab.le hreg hboundary ha hb
  boundary_eq := DifferentialGeometry.Topology.Manifold.boundary_eq_preimage_endpoints_of_boundary_values
    hab.le hreg hboundary
  boundary_disjoint := by
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact hab.ne ((show u x = a from hxa).symm.trans (show u x = b from hxb))
  noncritical := hreg

private theorem one_mem_posTangentConeAt_Ici (x : ℝ) :
    (1 : ℝ) ∈ posTangentConeAt (Set.Ici x) x := by
  rw [one_mem_posTangentConeAt_iff_mem_closure]
  rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self, closure_Ioi]
  exact le_refl x

theorem hasDerivWithinAt_pos_of_localMinOn_Ici
    {g : ℝ → ℝ} {x d : ℝ}
    (hmin : IsLocalMinOn g (Set.Ici x) x)
    (hderiv : HasDerivWithinAt g d (Set.Ici x) x)
    (hne : d ≠ 0) :
    0 < d := by
  have hd : 0 ≤ d := by
    have h := hmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt
      (one_mem_posTangentConeAt_Ici x)
    simpa using h
  exact lt_of_le_of_ne hd hne.symm

theorem hasDerivWithinAt_neg_of_localMaxOn_Ici
    {g : ℝ → ℝ} {x d : ℝ}
    (hmax : IsLocalMaxOn g (Set.Ici x) x)
    (hderiv : HasDerivWithinAt g d (Set.Ici x) x)
    (hne : d ≠ 0) :
    d < 0 := by
  have hd : d ≤ 0 := by
    have h := hmax.hasFDerivWithinAt_nonpos hderiv.hasFDerivWithinAt
      (one_mem_posTangentConeAt_Ici x)
    simpa using h
  exact lt_of_le_of_ne hd hne

end DifferentialGeometry.Topology.Ehresmann
end
end
-- ====== end DifferentialGeometry/Topology/Ehresmann/BoundaryCompletion.lean ======

-- ====== begin DifferentialGeometry/Topology/Ehresmann/ProductHeight.lean ======
section


noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H G W B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace B] [ChartedSpace G B]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

def heightOfIntervalProduct (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) : W → ℝ :=
  fun w ↦ (D.symm w).2.val

theorem heightOfIntervalProduct_apply
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) (q : B × unitInterval) :
    heightOfIntervalProduct D (D q) = q.2.val := by
  simp only [heightOfIntervalProduct, D.symm_apply_apply]

theorem preimage_heightOfIntervalProduct_singleton
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) (t : unitInterval) :
    heightOfIntervalProduct D ⁻¹' {(t : ℝ)} = range (fun p : B ↦ D (p, t)) := by
  ext w
  constructor
  · intro hw
    have ht : (D.symm w).2 = t := Subtype.ext hw
    refine ⟨(D.symm w).1, ?_⟩
    rw [← ht]
    exact D.apply_symm_apply w
  · rintro ⟨p, rfl⟩
    exact heightOfIntervalProduct_apply D (p, t)

theorem isBoundaryPoint_iff_heightOfIntervalProduct
    [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) (w : W) :
    I.IsBoundaryPoint w ↔ heightOfIntervalProduct D w = 0 ∨ heightOfIntervalProduct D w = 1 := by
  rw [(D.symm.isLocalDiffeomorph w).isBoundaryPoint_iff (by decide)]
  change D.symm w ∈ (J.prod (𝓡∂ 1)).boundary (B × unitInterval) ↔ _
  rw [J.boundary_of_boundaryless_left, boundary_Icc]
  change (True ∧ ((D.symm w).2 = 0 ∨ (D.symm w).2 = 1)) ↔ _
  simp only [true_and, heightOfIntervalProduct, Subtype.ext_iff]
  rfl

theorem boundary_eq_range_intervalProduct_ends
    [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) :
    I.boundary W = range (fun p : B ↦ D (p, 0)) ∪ range (fun p : B ↦ D (p, 1)) := by
  rw [← preimage_heightOfIntervalProduct_singleton D 0,
    ← preimage_heightOfIntervalProduct_singleton D 1]
  ext w
  exact isBoundaryPoint_iff_heightOfIntervalProduct D w

private theorem intervalProjection_noncritical (q : B × unitInterval) :
    mfderiv (J.prod (𝓡∂ 1)) 𝓘(ℝ) (fun p : B × unitInterval ↦ p.2.val) q ≠ 0 := by
  have hc := mfderiv_comp (I := J.prod (𝓡∂ 1)) q
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by decide) q.2) mdifferentiableAt_snd
  change mfderiv (J.prod (𝓡∂ 1)) 𝓘(ℝ) (fun p : B × unitInterval ↦ p.2.val) q =
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2).comp
      (mfderiv (J.prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd q) at hc
  intro hz
  have he : (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2) 1 = 0 := by
    have h := congrArg (fun L : (TangentSpace J q.1 × TangentSpace (𝓡∂ 1) q.2) →L[ℝ] ℝ ↦
      L (0, (1 : TangentSpace (𝓡∂ 1) q.2))) hz
    rw [hc, mfderiv_snd] at h
    exact h
  rw [mfderiv_subtypeVal_Icc_one] at he
  change (1 : ℝ) = 0 at he
  exact one_ne_zero he

theorem regularIntervalDatum_heightOfIntervalProduct
    [CompactSpace W] [PreconnectedSpace W] [Nonempty B] [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞) :
    RegularIntervalDatum I (heightOfIntervalProduct D) 0 1 := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (heightOfIntervalProduct D) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp D.symm.contMDiff)
  have hreg : ∀ w, mfderiv I 𝓘(ℝ) (heightOfIntervalProduct D) w ≠ 0 := by
    intro w hw
    let q := D.symm w
    have heq : heightOfIntervalProduct D ∘ D = (fun p : B × unitInterval ↦ p.2.val) :=
      funext (heightOfIntervalProduct_apply D)
    have hc := mfderiv_comp q (hu.mdifferentiable (by decide) (D q))
      (D.contMDiff.mdifferentiable (by decide) q)
    rw [heq] at hc
    have hDq : D q = w := D.apply_symm_apply w
    have huq : mfderiv I 𝓘(ℝ) (heightOfIntervalProduct D) (D q) = 0 := by
      rw [hDq]
      exact hw
    rw [huq, ContinuousLinearMap.zero_comp] at hc
    exact intervalProjection_noncritical q hc
  have hbdy : ∀ w, I.IsBoundaryPoint w →
      heightOfIntervalProduct D w = 0 ∨ heightOfIntervalProduct D w = 1 := by
    intro w hw
    have hb := ((D.symm.isLocalDiffeomorph w).isBoundaryPoint_iff (by decide)).mp hw
    change D.symm w ∈ (J.prod (𝓡∂ 1)).boundary (B × unitInterval) at hb
    rw [J.boundary_of_boundaryless_left, boundary_Icc] at hb
    rcases hb.2 with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  let b := Classical.arbitrary B
  exact regularIntervalDatum_of_boundary_values zero_lt_one hu hreg hbdy
    ⟨D (b, 0), heightOfIntervalProduct_apply D (b, 0)⟩
    ⟨D (b, 1), heightOfIntervalProduct_apply D (b, 1)⟩

end DifferentialGeometry.Topology.Ehresmann
end
end
-- ====== end DifferentialGeometry/Topology/Ehresmann/ProductHeight.lean ======

-- ====== begin DifferentialGeometry/Topology/Ehresmann/ProductEnds.lean ======
section


noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

theorem exists_intervalProduct_with_labeled_ends
    {E F H G W B M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace B] [ChartedSpace G B] [CompactSpace B] [Nonempty B]
    [TopologicalSpace M] [T2Space M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞)
    (ι : W → M) (hι : Continuous ι) (hinj : Function.Injective ι)
    (S₀ S₁ : Set M) (hS₀ : IsPreconnected S₀) (hS₁ : IsPreconnected S₁)
    (hbdy : ι '' I.boundary W = S₀ ∪ S₁) :
    ∃ D' : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞,
      range (fun p : B ↦ ι (D' (p, 0))) = S₀ ∧
      range (fun p : B ↦ ι (D' (p, 1))) = S₁ := by
  let A₀ := range (fun p : B ↦ ι (D (p, 0)))
  let A₁ := range (fun p : B ↦ ι (D (p, 1)))
  have hc (t : unitInterval) : Continuous (fun p : B ↦ ι (D (p, t))) :=
    hι.comp (D.continuous.comp (continuous_id.prodMk continuous_const))
  have hclosed₀ : IsClosed A₀ := (isCompact_range (hc 0)).isClosed
  have hclosed₁ : IsClosed A₁ := (isCompact_range (hc 1)).isClosed
  have hnonempty₀ : A₀.Nonempty := range_nonempty _
  have hnonempty₁ : A₁.Nonempty := range_nonempty _
  have hd : Disjoint A₀ A₁ := by
    apply disjoint_left.mpr
    rintro _ ⟨p, hp⟩ ⟨q, hq⟩
    have h := congrArg Prod.snd (D.injective (hinj (hp.trans hq.symm)))
    exact zero_ne_one h
  have hcover : S₀ ∪ S₁ = A₀ ∪ A₁ := by
    rw [← hbdy, boundary_eq_range_intervalProduct_ends D, image_union,
      ← range_comp, ← range_comp]
    rfl
  rcases DifferentialGeometry.Topology.eq_or_eq_of_two_preconnected_closed_partitions
    hS₀ hS₁ hnonempty₀ hnonempty₁ hclosed₀ hclosed₁ hd hcover with h | h
  · exact ⟨D, h.1.symm, h.2.symm⟩
  · let R := (Diffeomorph.refl J B ∞).prodCongr DifferentialGeometry.Topology.Manifold.unitIntervalReflection
    refine ⟨R.trans D, ?_, ?_⟩
    · change range (fun p : B ↦ ι (D (p, unitInterval.symm 0))) = S₀
      simpa only [unitInterval.symm_zero] using h.1.symm
    · change range (fun p : B ↦ ι (D (p, unitInterval.symm 1))) = S₁
      simpa only [unitInterval.symm_one] using h.2.symm

end DifferentialGeometry.Topology.Ehresmann
end
end
-- ====== end DifferentialGeometry/Topology/Ehresmann/ProductEnds.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereAnnulusBoundaryMatching.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev CI := (𝓡 2).prod (𝓡∂ 1)

private local instance : DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.HasSmoothBoundary
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) CI :=
  productHalfSpaceBoundaryModel

private theorem injective_mfderiv_of_smooth_partial_equiv
    (e : PartialEquiv (S2 × unitInterval) E3) (hes : e.source = univ)
    (he : ContMDiff CI (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) CI ∞ e.symm e.target)
    (q : S2 × unitInterval) : Injective (mfderiv CI (𝓡 3) e q) := by
  have hcomp : e.symm ∘ e = id := funext (fun p => e.left_inv (hes ▸ mem_univ p))
  have hd := mfderivWithin_comp q
    (hei.mdifferentiableOn (by decide) (e q) (e.map_source (hes ▸ mem_univ q)))
    ((he.mdifferentiable (by decide) q).mdifferentiableWithinAt (s := univ))
    (fun p _ => e.map_source (hes ▸ mem_univ p)) (uniqueMDiffWithinAt_univ CI)
  rw [hcomp,mfderivWithin_univ,mfderiv_id,mfderivWithin_univ] at hd
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 3) CI e.symm e.target (e q)) hvw
  rw [← ContinuousLinearMap.comp_apply,← hd,← ContinuousLinearMap.comp_apply,← hd] at h
  exact h

theorem exists_parametrized_sphere_annulus_of_smooth_partial_equiv
    (e : PartialEquiv (S2 × unitInterval) E3) (hes : e.source = univ)
    (he : ContMDiff CI (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) CI ∞ e.symm e.target)
    (e₀ e₁ : S2 → E3)
    (he₀ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀)
    (he₁ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (hfront : frontier e.target = range e₀ ∪ range e₁) :
    ∃ Ψ : Diffeomorph CI CI (S2 × unitInterval) (S2 × unitInterval) ∞,
      ∃ η : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞,
        (∀ p : S2, e (Ψ (p,0)) = e₀ p) ∧
        ∀ p : S2, e (Ψ (η p,1)) = e₁ p := by
  let : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : E3) (by norm_num : (0 : ℝ) ≤ 1))
  have hinj := e.injective_of_source_eq_univ hes
  have hclosed := he.continuous.isClosedEmbedding hinj
  have hder := injective_mfderiv_of_smooth_partial_equiv e hes he hei
  have hrange : range e = e.target := by
    rw [← image_univ,← hes,e.image_source_eq_target]
  have hbdy : e '' CI.boundary (S2 × unitInterval) = range e₀ ∪ range e₁ := by
    rw [DifferentialGeometry.Geometry.Boundary.image_boundary_eq_frontier_of_fullRank_closedEmbedding
      e he hclosed hder (by simp),hrange,hfront]
  obtain ⟨D,h₀,h₁⟩ := Ehresmann.exists_intervalProduct_with_labeled_ends
    (Diffeomorph.refl CI (S2 × unitInterval) ∞) e he.continuous hinj
    (range e₀) (range e₁) (isPreconnected_range he₀.contMDiff.continuous)
    (isPreconnected_range he₁.contMDiff.continuous) hbdy
  have hsmooth (t : unitInterval) :
      ContMDiff (𝓡 2) (𝓡 3) ∞ (fun p : S2 => e (D (p,t))) :=
    he.comp (D.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hslice (t : unitInterval) :
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : S2 => e (D (p,t))) := by
    refine ⟨isImmersion_of_injective_mfderiv (by decide) (hsmooth t) ?_,
      (hsmooth t).continuous.isClosedEmbedding (fun p q h => congrArg Prod.fst (D.injective (hinj h)))
        |>.isEmbedding⟩
    intro p
    have hD : Injective (mfderiv CI CI D (p,t)) :=
      (D.isLocalDiffeomorph (p,t)).mfderivToContinuousLinearEquiv (by decide) |>.injective
    have hι : Injective (mfderiv (𝓡 2) CI (fun q : S2 => (q,t)) p) := by
      rw [mfderiv_prod_left]
      exact fun _ _ h => congrArg Prod.fst h
    have hinc : ContMDiff (𝓡 2) CI ∞ (fun q : S2 => (q,t)) :=
      contMDiff_id.prodMk contMDiff_const
    have hdiff : MDifferentiableAt (𝓡 2) CI (D ∘ fun q : S2 => (q,t)) p :=
      (D.contMDiff.comp hinc).mdifferentiableAt (by decide)
    have hde := mfderiv_comp p (he.mdifferentiableAt (by decide)) hdiff
    have hdD := mfderiv_comp p (D.contMDiff.mdifferentiableAt (by decide))
      (hinc.mdifferentiableAt (by decide))
    change Injective (mfderiv (𝓡 2) (𝓡 3) (e ∘ D ∘ fun q : S2 => (q,t)) p)
    rw [hde,hdD]
    exact (hder _).comp (hD.comp hι)
  let η₀ := he₀.diffeomorphOfRangeEq (hslice 0) h₀.symm
  let η₁ := he₁.diffeomorphOfRangeEq (hslice 1) h₁.symm
  let Ψ := (η₀.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)).trans D
  let η := η₁.trans η₀.symm
  refine ⟨Ψ,η,?_,?_⟩
  · intro p
    exact he₀.comp_diffeomorphOfRangeEq (hslice 0) h₀.symm p
  · intro p
    change e (D (η₀ (η₀.symm (η₁ p)),1)) = e₁ p
    rw [η₀.apply_symm_apply]
    exact he₁.comp_diffeomorphOfRangeEq (hslice 1) h₁.symm p

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereAnnulusBoundaryMatching.lean ======
