-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/Ball.lean, DifferentialGeometry/Topology/Manifold/AddCircle/DiffeomorphLift.lean, DifferentialGeometry/Topology/Circle/Extension.lean, DifferentialGeometry/Topology/Circle/GermExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Topology.LoopSpace.HomeomorphismOrientation
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Topology.Manifold.Quotient
import Submission.DG.Topology.Manifold.AddCircle.Circle
import Submission.DG.Topology.Embedding.PeriodicCurveIsotopy
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Manifold.SmoothEmbeddingCompositionBoundary
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.Diffeomorph.SphereGerm
import Submission.DG.Topology.Embedding.Factor

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/Ball.lean ======
section


open Set Metric

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mapsTo_ball_of_image_sphere_eq {F : Type*} [PseudoMetricSpace F]
    (D : E ≃ₜ F) {c : E} {d : F} {r s : ℝ}
    (hr : 0 < r) (hsphere : D '' sphere c r = sphere d s)
    (hc : D c ∈ ball d s) : MapsTo D (ball c r) (ball d s) := by
  intro x hx
  by_contra hn
  have hnx : s ≤ dist (D x) d := le_of_not_gt hn
  obtain ⟨y, hy, hyD⟩ := (convex_ball c r).isPreconnected.intermediate_value
    (mem_ball_self hr) hx (D.continuous.dist continuous_const).continuousOn
    (show s ∈ Icc (dist (D c) d) (dist (D x) d) from ⟨hc.le, hnx⟩)
  have hyS : D y ∈ sphere d s := hyD
  obtain ⟨z, hz, hzy⟩ := hsphere.symm.subset hyS
  have hzy' := D.injective hzy
  subst z
  exact (mem_ball.mp hy).ne (mem_sphere.mp hz)

theorem image_closedBall_of_image_sphere_eq_of_map_center
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E ≃ₜ F)
    {c : E} {d : F} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsphere : D '' sphere c r = sphere d s) (hc : D c = d) :
    D '' closedBall c r = closedBall d s := by
  have hball : D '' ball c r = ball d s := by
    apply Subset.antisymm
    · exact (D.mapsTo_ball_of_image_sphere_eq hr hsphere
        (by rw [hc]; exact mem_ball_self hs)).image_subset
    · intro y hy
      have hiS : D.symm '' sphere d s = sphere c r := by
        rw [← hsphere, image_image]
        simp only [D.symm_apply_apply, image_id']
      have hc' : D.symm d = c := by rw [← hc, D.symm_apply_apply]
      exact ⟨D.symm y,
        D.symm.mapsTo_ball_of_image_sphere_eq hs hiS (by rw [hc']; exact mem_ball_self hr) hy,
        D.apply_symm_apply y⟩
  rw [← closure_ball c hr.ne', D.image_closure, hball, closure_ball d hs.ne']

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/Ball.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AddCircle/DiffeomorphLift.lean ======
section


open scoped ContDiff Manifold
namespace AddCircle

theorem exists_real_diffeomorphism_lift
    (ψ : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) ∞) :
    ∃ F : ℝ ≃ₘ[ℝ] ℝ, ∀ t : ℝ, (F t : AddCircle (1 : ℝ)) = ψ (t : AddCircle (1 : ℝ)) := by
  obtain ⟨F, hF⟩ := DifferentialGeometry.Topology.exists_real_homeomorphism_lift ψ.toHomeomorph
  change ∀ t : ℝ, (F t : AddCircle (1 : ℝ)) = ψ (t : AddCircle (1 : ℝ)) at hF
  have hi (t : ℝ) : (F.symm t : AddCircle (1 : ℝ)) = ψ.symm (t : AddCircle (1 : ℝ)) := by
    apply ψ.injective
    change ψ (F.symm t : AddCircle (1 : ℝ)) = ψ (ψ.symm (t : AddCircle (1 : ℝ)))
    rw [← hF, F.apply_symm_apply, ψ.apply_symm_apply]
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F :=
    isLocalDiffeomorph_coe.contMDiff_of_continuous_of_comp F.continuous
      ((ψ.contMDiff.comp contMDiff_coe).congr hF) le_rfl
  have hsi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F.symm :=
    isLocalDiffeomorph_coe.contMDiff_of_continuous_of_comp F.symm.continuous
      ((ψ.symm.contMDiff.comp contMDiff_coe).congr hi) le_rfl
  exact ⟨{ toEquiv := F.toEquiv, contMDiff_toFun := hs, contMDiff_invFun := hsi }, hF⟩

theorem exists_increasing_diffeomorphism_lift_or_neg
    (ψ : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) ∞) :
    ∃ F : ℝ ≃ₘ[ℝ] ℝ, (∀ t : ℝ, F (t + 1) = F t + 1) ∧
      (∀ t : ℝ, 0 < deriv F t) ∧
      ((∀ t : ℝ, ψ (t : AddCircle (1 : ℝ)) = (F t : AddCircle (1 : ℝ))) ∨
        (∀ t : ℝ, ψ (t : AddCircle (1 : ℝ)) = -(F t : AddCircle (1 : ℝ)))) := by
  have hne (G : ℝ ≃ₘ[ℝ] ℝ) (x : ℝ) : deriv G x ≠ 0 := by
    have hd := (G.symm.contMDiff.contDiff.differentiable (by simp) (G x)).hasDerivAt.comp x
      (G.contMDiff.contDiff.differentiable (by simp) x).hasDerivAt
    have heq : G.symm ∘ G = (id : ℝ → ℝ) := funext G.symm_apply_apply
    rw [heq] at hd
    have h := hd.unique (hasDerivAt_id x)
    intro hzero
    rw [hzero, mul_zero] at h
    exact zero_ne_one h
  obtain ⟨F, hF⟩ := exists_real_diffeomorphism_lift ψ
  rcases F.toHomeomorph.continuous.strictMono_of_inj F.injective with hm | hm
  · have hp := DifferentialGeometry.Topology.increasing_homeomorphism_lift_affinePeriodic
      ψ.toHomeomorph F.toHomeomorph hF hm
    refine ⟨F, hp, fun t => lt_of_le_of_ne hm.monotone.deriv_nonneg
      (Ne.symm (hne F t)), Or.inl (fun t => (hF t).symm)⟩
  · let N : ℝ ≃ₘ[ℝ] ℝ :=
      { toEquiv := Equiv.neg ℝ
        contMDiff_toFun := contDiff_id.neg.contMDiff
        contMDiff_invFun := contDiff_id.neg.contMDiff }
    let G := F.trans N
    have hG (t : ℝ) : (G t : AddCircle (1 : ℝ)) =
        (ψ.toHomeomorph.trans (Homeomorph.neg (AddCircle (1 : ℝ)))) (t : AddCircle (1 : ℝ)) := by
      change ((-F t : ℝ) : AddCircle (1 : ℝ)) = -ψ (t : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_neg, hF]
    have hGm : StrictMono G := hm.neg
    have hp := DifferentialGeometry.Topology.increasing_homeomorphism_lift_affinePeriodic
      (ψ.toHomeomorph.trans (Homeomorph.neg (AddCircle (1 : ℝ)))) G.toHomeomorph hG hGm
    refine ⟨G, hp, fun t => lt_of_le_of_ne hGm.monotone.deriv_nonneg
      (Ne.symm (hne G t)), Or.inr ?_⟩
    intro t
    change ψ (t : AddCircle (1 : ℝ)) = -((-F t : ℝ) : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.mk_neg, neg_neg, hF]

end AddCircle
end
-- ====== end DifferentialGeometry/Topology/Manifold/AddCircle/DiffeomorphLift.lean ======

-- ====== begin DifferentialGeometry/Topology/Circle/Extension.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Circle

open DifferentialGeometry.Topology.PeriodicCurve
  (exists_compactly_supported_ambient_isotopy_of_increasing_lift) in
theorem exists_diffeomorph_extension
    (Q : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞) :
    ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ x : Circle, D x = Q x) ∧ D 0 = 0 ∧
      D '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let A := AddCircle.diffeomorphCircle
  let ψ := (A.trans Q).trans A.symm
  obtain ⟨g, hgp, hgd, hψ⟩ := AddCircle.exists_increasing_diffeomorphism_lift_or_neg ψ
  let f : AddCircle (1 : ℝ) → ℂ := fun θ => A θ
  have hA : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 1) ∞ A :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      A.isLocalDiffeomorph A.injective
  have hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ f := by
    exact (isSmoothEmbedding_coe_sphere (E := ℂ) (n := 1)).comp_of_boundarylessManifold hA (by simp)
  obtain ⟨Φ, _, _, _, htrack, K, _, hK, hfix⟩ :=
    exists_compactly_supported_ambient_isotopy_of_increasing_lift
      hf g.contMDiff.contDiff hgp hgd isOpen_compl_singleton
      (show range f ⊆ ({0} : Set ℂ)ᶜ from by
        rintro _ ⟨θ, rfl⟩
        exact ne_zero_of_mem_unit_sphere (A θ))
  have hΦzero (t : ℝ) : Φ t 0 = 0 := (hfix t).1 (by
    intro hz
    exact hK hz rfl)
  have htrack1 (x : ℝ) : Φ 1 (f (x : AddCircle (1 : ℝ))) = f (g x : AddCircle (1 : ℝ)) := by
    simpa only [sub_self, zero_mul, one_mul, zero_add] using htrack 1 ⟨zero_le_one, le_rfl⟩ x
  have hext : ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ x : Circle, D x = Q x) ∧ D 0 = 0 := by
    rcases hψ with hψ | hψ
    · refine ⟨Φ 1, ?_, hΦzero 1⟩
      intro x
      obtain ⟨θ, rfl⟩ := A.surjective x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have h := congrArg A (hψ t)
      change A (A.symm (Q (A (t : AddCircle (1 : ℝ)))) ) = A (g t : AddCircle (1 : ℝ)) at h
      rw [A.apply_symm_apply] at h
      exact (htrack1 t).trans (congrArg (Subtype.val : Circle → ℂ) h.symm)
    · refine ⟨(Φ 1).trans Complex.conjCLE.toDiffeomorph, ?_, ?_⟩
      rotate_left
      · change starRingEnd ℂ (Φ 1 0) = 0
        rw [hΦzero]
        simp
      intro x
      obtain ⟨θ, rfl⟩ := A.surjective x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have h := congrArg A (hψ t)
      change A (A.symm (Q (A (t : AddCircle (1 : ℝ))))) = A (-(g t : AddCircle (1 : ℝ))) at h
      rw [A.apply_symm_apply] at h
      change starRingEnd ℂ (Φ 1 (f (t : AddCircle (1 : ℝ)))) = (Q (A (t : AddCircle (1 : ℝ))) : ℂ)
      rw [htrack1, h]
      change starRingEnd ℂ (AddCircle.homeomorphCircle one_ne_zero (g t : AddCircle (1 : ℝ)) : ℂ) =
        (AddCircle.homeomorphCircle one_ne_zero (-(g t : AddCircle (1 : ℝ))) : ℂ)
      rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_neg]
      exact (Circle.coe_inv_eq_conj _).symm
  obtain ⟨D, hD, hD0⟩ := hext
  refine ⟨D, hD, hD0, ?_⟩
  apply D.toHomeomorph.image_closedBall_of_image_sphere_eq_of_map_center
    zero_lt_one zero_lt_one ?_ hD0
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change D x ∈ sphere 0 1
    rw [hD ⟨x, hx⟩]
    exact (Q ⟨x, hx⟩).property
  · intro hz
    obtain ⟨x, hx⟩ := Q.surjective ⟨z, hz⟩
    exact ⟨x.val, x.property, (hD x).trans (congrArg Subtype.val hx)⟩

end Circle

namespace EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 1 + 1)]

theorem exists_diffeomorph_extension_circle
    (Q : Diffeomorph (𝓡 1) (𝓡 1) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞) :
    ∃ D : E ≃ₘ[ℝ] E, (∀ x : sphere (0 : E) 1, D x = Q x) ∧ D 0 = 0 ∧
      D '' closedBall (0 : E) 1 = closedBall 0 1 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ 1
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let A : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal
    ((stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : Module.finrank ℝ E = 1 + 1)))
  let f : Circle → E := fun x => A x
  have hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ f :=
    ⟨(isSmoothEmbedding_coe_sphere (E := ℂ) (n :=
      1)).isImmersion.isLocalDiffeomorphOn_comp_of_ne_zero
      (fun y => A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph y.val) (by simp),
      A.toHomeomorph.isEmbedding.comp .subtypeVal⟩
  have hg := isSmoothEmbedding_coe_sphere (E := E) (n := 1)
  have hfg : range f = range (Subtype.val : sphere (0 : E) 1 → E) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A x, by rw [mem_sphere_zero_iff_norm, A.norm_map]; exact Circle.norm_coe x⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨A.symm x, ?_⟩, A.apply_symm_apply x⟩
      change A.symm x.val ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      rw [A.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.property
  let C := hf.diffeomorphOfRangeEq hg hfg
  have hC (x : Circle) : (C x).val = A x := hf.comp_diffeomorphOfRangeEq hg hfg x
  obtain ⟨D, hD, hD0, _⟩ := Circle.exists_diffeomorph_extension ((C.trans Q).trans C.symm)
  let AD := A.toContinuousLinearEquiv.toDiffeomorph
  let F := (AD.symm.trans D).trans AD
  have hF (x : sphere (0 : E) 1) : F x = (Q x).val := by
    obtain ⟨y, rfl⟩ := C.surjective x
    change A (D (A.symm (C y).val)) = (Q (C y)).val
    rw [hC, A.symm_apply_apply, hD y]
    change A (C.symm (Q (C y))).val = (Q (C y)).val
    rw [← hC, C.apply_symm_apply]
  have hF0 : F 0 = 0 := by
    change A (D (A.symm 0)) = 0
    rw [map_zero, hD0, map_zero]
  refine ⟨F, hF, hF0, ?_⟩
  apply F.toHomeomorph.image_closedBall_of_image_sphere_eq_of_map_center
    zero_lt_one zero_lt_one ?_ hF0
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change F x ∈ sphere 0 1
    rw [hF ⟨x, hx⟩]
    exact (Q ⟨x, hx⟩).property
  · intro hz
    obtain ⟨x, hx⟩ := Q.surjective ⟨z, hz⟩
    exact ⟨x.val, x.property, (hF x).trans (congrArg Subtype.val hx)⟩

end EuclideanGeometry
end
-- ====== end DifferentialGeometry/Topology/Circle/Extension.lean ======

-- ====== begin DifferentialGeometry/Topology/Circle/GermExtension.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 1 + 1)]

theorem exists_diffeomorph_eqOn_circle_neighborhood
    (F : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (hsource : sphere (0 : E) 1 ⊆ F.source)
    (hboundary : MapsTo F (sphere (0 : E) 1) (sphere (0 : E) 1))
    (hside : MapsTo F (closedBall (0 : E) 1 ∩ F.source) (closedBall (0 : E) 1)) :
    ∃ D : E ≃ₘ[ℝ] E, D '' closedBall (0 : E) 1 = closedBall 0 1 ∧
      ∃ V : Set E, IsOpen V ∧ sphere (0 : E) 1 ⊆ V ∧ V ⊆ F.source ∧ EqOn D F V := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ 1
  let S := sphere (0 : E) 1
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, (Fact.out : Module.finrank ℝ E = 1 + 1)]
    norm_num
  let _ : ConnectedSpace S := Subtype.connectedSpace (isConnected_sphere hrank (0 : E) zero_le_one)
  let f : S → E := fun x => F x.val
  have hfimm : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, E) ∞ f :=
    (isSmoothEmbedding_coe_sphere
      (E := E) (n := 1)).isImmersion.isLocalDiffeomorphOn_comp_of_ne_zero
      (fun x => F.isLocalDiffeomorphAt _ _ _ (hsource (by
        obtain ⟨y, hy⟩ := x.property
        exact hy ▸ y.property))) (by simp)
  have hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ f :=
    ⟨hfimm, (hfimm.contMDiff.continuous.isClosedEmbedding (fun x y h =>
      Subtype.ext (F.injOn (hsource x.property) (hsource y.property) h))).isEmbedding⟩
  let q : S → S := fun x => ⟨F x.val, hboundary x.property⟩
  have hq : ContMDiff (𝓡 1) (𝓡 1) ∞ q :=
    (ContMDiff.iff_comp_isImmersion
      (isSmoothEmbedding_coe_sphere (E := E) (n := 1)).isImmersion).mpr
      ⟨hf.contMDiff.continuous.subtype_mk _, hf.contMDiff⟩
  have hqemb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ q :=
    Manifold.IsSmoothEmbedding.of_comp (f := q) (g := Subtype.val) hf (by simp) hq
      (isSmoothEmbedding_coe_sphere (E := E) (n := 1)).contMDiff
  have hqrange : range q = univ := by
    apply IsClopen.eq_univ
    · exact ⟨(isCompact_range hq.continuous).isClosed,
        _root_.Manifold.isOpen_range_of_isSmoothEmbedding
          rfl hqemb⟩
    · exact range_nonempty q
  let Q := hqemb.diffeomorphOfSurjective (range_eq_univ.mp hqrange)
  obtain ⟨C, hC, _, hCball⟩ := EuclideanGeometry.exists_diffeomorph_extension_circle Q
  have hCF (x : E) (hx : x ∈ S) : C x = F x := hC ⟨x, hx⟩
  let G := F.trans C.symm.toPartialDiffeomorph
  have hGs : G.source = F.source := by
    ext x
    change (x ∈ F.source ∧ F x ∈ (univ : Set E)) ↔ x ∈ F.source
    simp only [mem_univ, and_true]
  have hG (x : E) : G x = C.symm (F x) := rfl
  have hSG : S ⊆ G.source := hGs.symm ▸ hsource
  have hGfix : EqOn G id S := by
    intro x hx
    rw [hG, ← hCF x hx, C.symm_apply_apply]
    rfl
  have hGside : MapsTo G (closedBall (0 : E) 1 ∩ G.source) (closedBall (0 : E) 1) := by
    intro x hx
    have hm : F x ∈ C '' closedBall 0 1 := hCball.symm ▸ hside ⟨hx.1, hGs ▸ hx.2⟩
    obtain ⟨y, hy, hyeq⟩ := hm
    rw [hG, ← hyeq, C.symm_apply_apply]
    exact hy
  obtain ⟨V, hV, hSV, hVG, Φ, _, _, _, hΦ, _, hΦball, _⟩ :=
    G.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood zero_lt_one hSG hGfix hGside
      isOpen_univ (subset_univ _)
  refine ⟨(Φ 1).trans C, ?_, V, hV, hSV, hGs ▸ hVG, ?_⟩
  · change (C ∘ Φ 1) '' closedBall 0 1 = closedBall 0 1
    rw [image_comp, hΦball 1 ⟨zero_le_one, le_rfl⟩, hCball]
  · intro x hx
    change C (Φ 1 x) = F x
    rw [hΦ hx, hG, C.apply_symm_apply]

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Circle/GermExtension.lean ======
