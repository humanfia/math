-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Interval/Immersion.lean, DifferentialGeometry/Topology/Embedding/Factor.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Topology.Embedding.Extension
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.SmoothEmbeddingCompositionBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Manifold.ImmersionRange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Interval/Immersion.lean ======
section


open Set
open scoped ContDiff Manifold Topology

namespace Manifold

theorem isImmersion_Icc_of_injective_mfderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a b : ℝ} [Fact (a < b)] {f : Icc a b → F}
    (hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, F) f x)) :
    IsImmersion (𝓡∂ 1) 𝓘(ℝ, F) ∞ f := by
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc a b))
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hi : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ) ∞ (fun x : Icc a b => (x : ℝ)) :=
    isSmoothEmbedding_subtypeVal_Icc
  have hlocal (x : Icc a b) : IsImmersionAt (𝓡∂ 1) 𝓘(ℝ, F) ∞ f x := by
    obtain ⟨U, hU, hxU, G, hG, hGf⟩ := hi.exists_contDiffOn_local_extension_halfspace (d := 0) hf x
    have heq : G ∘ (fun x : Icc a b => (x : ℝ)) =ᶠ[𝓝 x] f := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU.mem_nhds hxU)] with y hy
      exact hGf y hy
    have hGd := (hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hchain : mfderiv (𝓡∂ 1) 𝓘(ℝ, F) f x =
        (fderiv ℝ G (x : ℝ)).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun y : Icc a b => (y : ℝ)) x) := by
      have heq' :
          mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (G ∘ fun y : Icc a b => (y : ℝ)) x =
            mfderiv (𝓡∂ 1) 𝓘(ℝ, F) f x := heq.mfderiv_eq
      rw [← heq']
      rw [mfderiv_comp x hGd.mdifferentiableAt (hi.contMDiff.mdifferentiableAt (by simp))]
      rw [mfderiv_eq_fderiv]
      rfl
    have hicoe := (hi.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡∂ 1) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
    let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ) (x : ℝ)) :=
      inferInstanceAs (FiniteDimensional ℝ ℝ)
    have hdim : Module.finrank ℝ (TangentSpace (𝓡∂ 1) x) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ) (x : ℝ)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ
      simp
    have hisurj : Function.Surjective
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun y : Icc a b => (y : ℝ)) x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        hdim (f := (mfderiv (𝓡∂ 1) 𝓘(ℝ)
          (fun y : Icc a b => (y : ℝ)) x).toLinearMap)).mp hicoe
    have hGinj : Function.Injective (fderiv ℝ G (x : ℝ)) := by
      intro z w hzw
      obtain ⟨u, rfl⟩ := hisurj z
      obtain ⟨v, rfl⟩ := hisurj w
      apply congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun y : Icc a b => (y : ℝ)) x)
      apply hinj x
      rw [hchain]
      exact hzw
    let hGimm := DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_hasFDerivAt
      (by simp : (∞ : ℕ∞ω) ≠ 0) hU hxU hG hGd.hasFDerivAt hGinj
    let hinc := hi.isImmersion.isImmersionAt x
    let _ : CompleteSpace hinc.complement :=
      Manifold.completeSpace_of_continuousLinearEquiv_prod hinc.equiv
    let _ : CompleteSpace hGimm.complement :=
      Manifold.completeSpace_of_continuousLinearEquiv_prod hGimm.equiv
    have hcomp := IsImmersionAtOfComplement.comp_of_isInteriorPoint_map
      hinc.isImmersionAtOfComplement_complement hGimm.isImmersionAtOfComplement_complement
      (by simp) (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (x : ℝ)))
    exact hcomp.isImmersionAt.congr_of_eventuallyEq heq
  exact DifferentialGeometry.Topology.Manifold.isImmersion_of_isImmersionAt hlocal

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/Interval/Immersion.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/Factor.lean ======
section


open scoped ContDiff Manifold

namespace Manifold

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F V : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {H G P M N Q : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace P]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace Q] [ChartedSpace P Q]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {K : ModelWithCorners 𝕜 V P} [I.Boundaryless] [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {g : N → Q}

theorem IsImmersion.of_comp (h : IsImmersion I K n (g ∘ f)) (hn : n ≠ 0)
    (hf : ContMDiff I J n f) (hg : ContMDiff J K n g) : IsImmersion I J n f := by
  apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv hn hf
  intro x
  have hinj := (h.isImmersionAt x).mfderiv_injective hn
  rw [mfderiv_comp x (hg.mdifferentiableAt hn) (hf.mdifferentiableAt hn)] at hinj
  exact Function.Injective.of_comp hinj

theorem IsSmoothEmbedding.of_comp (h : IsSmoothEmbedding I K n (g ∘ f)) (hn : n ≠ 0)
    (hf : ContMDiff I J n f) (hg : ContMDiff J K n g) : IsSmoothEmbedding I J n f :=
  ⟨h.isImmersion.of_comp hn hf hg,
    _root_.Topology.IsEmbedding.of_comp hf.continuous hg.continuous h.isEmbedding⟩

theorem IsSmoothEmbedding.fst_of_snd_eq_const
    {f : M → F × V} {a : V} (h : IsSmoothEmbedding I 𝓘(𝕜, F × V) n f)
    (hn : n ≠ 0) (hsnd : ∀ x, (f x).2 = a) :
    IsSmoothEmbedding I 𝓘(𝕜, F) n (fun x => (f x).1) := by
  let p : M → F := fun x => (f x).1
  let j : F → F × V := fun y => (y, a)
  have hp : ContMDiff I 𝓘(𝕜, F) n p := contDiff_fst.contMDiff.comp h.contMDiff
  have hj : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, F × V) n j :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have heq : j ∘ p = f := by
    funext x
    exact Prod.ext rfl (hsnd x).symm
  have hh : IsSmoothEmbedding I 𝓘(𝕜, F × V) n (j ∘ p) := heq ▸ h
  exact hh.of_comp hn hp hj


theorem IsImmersion.isOpen_preimage_range_of_range_subset
    {e : M → Q} (he : IsImmersion I K n e) (hg : IsSmoothEmbedding J K n g)
    (hn : n ≠ 0) (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F)
    (hsub : Set.range e ⊆ Set.range g) : IsOpen (g ⁻¹' Set.range e) := by
  let q : M → N := fun x => hg.isEmbedding.toHomeomorph.symm
    ⟨e x, hsub (Set.mem_range_self x)⟩
  have heq (x : M) : g (q x) = e x :=
    congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨e x, hsub (Set.mem_range_self x)⟩)
  have hqcont : Continuous q := hg.isEmbedding.toHomeomorph.symm.continuous.comp
    (he.contMDiff.continuous.subtype_mk _)
  have hq : ContMDiff I J n q :=
    (ContMDiff.iff_comp_isImmersion hg.isImmersion).mpr
      ⟨hqcont, he.contMDiff.congr heq⟩
  have hcomp : IsImmersion I K n (g ∘ q) := by
    simpa only [Function.comp_def, heq] using he
  have hqi := hcomp.of_comp hn hq hg.contMDiff
  have hqo : IsOpen (Set.range q) :=
    _root_.Manifold.isOpen_range_of_isImmersion hdim hqi
  have hr : g ⁻¹' Set.range e = Set.range q := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hg.isEmbedding.injective ((heq x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (heq x).symm⟩
  rwa [hr]

end Manifold

namespace Manifold

theorem IsSmoothEmbedding.fst_Icc_of_snd_eq_const
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} [Fact (a < b)] {f : Set.Icc a b → F × V} {c : V}
    (h : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, F × V) ∞ f)
    (hsnd : ∀ x, (f x).2 = c) :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, F) ∞ (fun x => (f x).1) := by
  let p : Set.Icc a b → F := fun x => (f x).1
  let j : F → F × V := fun y => (y, c)
  have hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) ∞ p := contDiff_fst.contMDiff.comp h.contMDiff
  have hj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F × V) ∞ j :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have heq : j ∘ p = f := by
    funext x
    exact Prod.ext rfl (hsnd x).symm
  have hh : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, F × V) ∞ (j ∘ p) := heq ▸ h
  refine ⟨isImmersion_Icc_of_injective_mfderiv hp ?_,
    Topology.IsEmbedding.of_comp hp.continuous hj.continuous hh.isEmbedding⟩
  intro x
  have hinj := (hh.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  rw [mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))] at hinj
  exact Function.Injective.of_comp hinj

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/Factor.lean ======
