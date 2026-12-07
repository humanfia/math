-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/DiskChart.lean, DifferentialGeometry/Topology/Embedding/Replacement.lean, DifferentialGeometry/Topology/Embedding/CylinderCapReplacement.lean, DifferentialGeometry/Topology/Embedding/CylinderCapLift.lean, DifferentialGeometry/Topology/Embedding/CylinderCapChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Circle.GermExtension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.Embedding.CylinderCap
import Submission.DG.Topology.Embedding.LocalDiffeomorph
import Submission.DG.Topology.Embedding.Lift
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/DiskChart.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 1 + 1)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
theorem exists_disk_chart_eqOn_circle_neighborhood
    (φ ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hφ : closedBall (0 : E) 1 ⊆ φ.source) (hψ : sphere (0 : E) 1 ⊆ ψ.source)
    (hboundary : φ '' sphere (0 : E) 1 = ψ '' sphere (0 : E) 1)
    (hside : MapsTo ψ (closedBall (0 : E) 1 ∩ ψ.source) (φ '' closedBall (0 : E) 1)) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      closedBall (0 : E) 1 ⊆ χ.source ∧ χ '' closedBall (0 : E) 1 = φ '' closedBall (0 : E) 1 ∧
      ∃ V : Set E, IsOpen V ∧ sphere (0 : E) 1 ⊆ V ∧ V ⊆ ψ.source ∧ EqOn χ ψ V := by
  let G := ψ.trans φ.symm
  have hSG : sphere (0 : E) 1 ⊆ G.source := by
    intro x hx
    refine ⟨hψ hx, ?_⟩
    have hm : ψ x ∈ φ '' sphere (0 : E) 1 := hboundary.symm ▸ mem_image_of_mem ψ hx
    obtain ⟨y, hy, hyeq⟩ := hm
    change ψ x ∈ φ.target
    rw [← hyeq]
    exact φ.map_source (hφ (sphere_subset_closedBall hy))
  have hGboundary : MapsTo G (sphere (0 : E) 1) (sphere (0 : E) 1) := by
    intro x hx
    have hm : ψ x ∈ φ '' sphere (0 : E) 1 := hboundary.symm ▸ mem_image_of_mem ψ hx
    obtain ⟨y, hy, hyeq⟩ := hm
    change φ.symm (ψ x) ∈ sphere (0 : E) 1
    rw [← hyeq, show φ.symm (φ y) = y from φ.left_inv (hφ (sphere_subset_closedBall hy))]
    exact hy
  have hGside : MapsTo G (closedBall (0 : E) 1 ∩ G.source) (closedBall (0 : E) 1) := by
    intro x hx
    obtain ⟨y, hy, hyeq⟩ := hside ⟨hx.1, hx.2.1⟩
    change φ.symm (ψ x) ∈ closedBall (0 : E) 1
    rw [← hyeq, show φ.symm (φ y) = y from φ.left_inv (hφ hy)]
    exact hy
  obtain ⟨D, hDball, V, hV, hSV, hVG, hD⟩ :=
    G.exists_diffeomorph_eqOn_circle_neighborhood hSG hGboundary hGside
  let χ := D.toPartialDiffeomorph.trans φ
  refine ⟨χ, ?_, ?_, V, hV, hSV, fun x hx => (hVG hx).1, ?_⟩
  · intro x hx
    exact ⟨mem_univ _, hφ (hDball.subset ⟨x, hx, rfl⟩)⟩
  · rw [show (χ : E → M) = φ ∘ D from rfl, image_comp, hDball]
  · intro x hx
    change φ (D x) = ψ x
    rw [hD hx]
    exact φ.right_inv (hVG hx).2

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/DiskChart.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/Replacement.lean ======
section


open Set
open scoped ContDiff Manifold Topology

namespace Manifold

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {H G M N : Type*} [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [I.Boundaryless] [J.Boundaryless] {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

theorem IsSmoothEmbedding.exists_replacement_of_partialDiffeomorph
    {e : M → N} (he : IsSmoothEmbedding I J n e) (hn : n ≠ 0)
    (φ : PartialDiffeomorph 𝓘(𝕜, E) I E M n)
    {K : Set E} (hK : IsCompact K) (hKφ : K ⊆ φ.source)
    {g : E → N} (hg : IsSmoothEmbedding 𝓘(𝕜, E) J n g)
    (hcollar : ∀ x ∈ frontier K, g =ᶠ[nhds x] e ∘ φ)
    (hdisj : Disjoint (g '' K) (e '' (φ '' K)ᶜ)) :
    ∃ f : M → N, IsSmoothEmbedding I J n f ∧
      (∀ x ∈ K, f (φ x) = g x) ∧ EqOn f e (φ '' K)ᶜ ∧
      ∀ y ∈ φ '' K, f =ᶠ[nhds y] g ∘ φ.symm := by
  classical
  let _ : T2Space M := he.isEmbedding.t2Space
  let L : Set M := φ '' K
  let f : M → N := L.piecewise (g ∘ φ.symm) e
  have hLc : IsClosed L := (hK.image_of_continuousOn
    (φ.contMDiffOn.continuousOn.mono hKφ)).isClosed
  have hLφ : L ⊆ φ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact φ.map_source (hKφ hx)
  have hformula (x : E) (hx : x ∈ K) : f (φ x) = g x := by
    rw [show f (φ x) = g (φ.symm (φ x)) from
      piecewise_eq_of_mem L (g ∘ φ.symm) e (mem_image_of_mem φ hx)]
    exact congrArg g (φ.left_inv (hKφ hx))
  have hfix : EqOn f e Lᶜ := fun y hy => piecewise_eq_of_notMem L (g ∘ φ.symm) e hy
  have hnear (y : M) (hy : y ∈ L) : f =ᶠ[nhds y] g ∘ φ.symm := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hyT : φ x ∈ φ.target := φ.map_source (hKφ hx)
    have hi := φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hyT)
    have hback : φ.symm (φ x) = x := φ.left_inv (hKφ hx)
    by_cases hxi : x ∈ interior K
    · have hn : ∀ᶠ z in nhds (φ x), φ.symm z ∈ interior K := by
        apply hi.continuousAt.preimage_mem_nhds
        rw [hback]
        exact isOpen_interior.mem_nhds hxi
      filter_upwards [φ.open_target.mem_nhds hyT, hn] with z hz hzK
      apply piecewise_eq_of_mem
      exact ⟨φ.symm z, interior_subset hzK, φ.right_inv hz⟩
    · have hxfront : x ∈ frontier K := ⟨hK.isClosed.closure_eq.symm.subset hx, hxi⟩
      have hn : ∀ᶠ z in nhds (φ x), g (φ.symm z) = e (φ (φ.symm z)) := by
        have hh := hi.continuousAt.tendsto.eventually (hback.symm ▸ hcollar x hxfront)
        exact hh
      filter_upwards [φ.open_target.mem_nhds hyT, hn] with z hz hzg
      by_cases hzL : z ∈ L
      · exact piecewise_eq_of_mem L (g ∘ φ.symm) e hzL
      · rw [hfix hzL]
        exact (hzg.trans (congrArg e (φ.right_inv hz))).symm
  have hnear_compl (y : M) (hy : y ∉ L) : f =ᶠ[nhds y] e :=
    Filter.eventuallyEq_of_mem (hLc.isOpen_compl.mem_nhds hy) hfix
  have hglocal (y : M) (hy : y ∈ L) : ContMDiffAt I J n (g ∘ φ.symm) y :=
    hg.contMDiff.contMDiffAt.comp y
      (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds (hLφ hy)))
  have hf : ContMDiff I J n f := by
    intro y
    by_cases hy : y ∈ L
    · exact (hglocal y hy).congr_of_eventuallyEq (hnear y hy)
    · exact he.contMDiff.contMDiffAt.congr_of_eventuallyEq (hnear_compl y hy)
  have himm : IsImmersion I J n f := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv hn hf
    intro y
    by_cases hy : y ∈ L
    · rw [(hnear y hy).mfderiv_eq]
      have hi := φ.symm.isLocalDiffeomorphAt I 𝓘(𝕜, E) n (hLφ hy)
      rw [mfderiv_comp y (hg.contMDiff.mdifferentiableAt hn)
        (hi.mdifferentiableAt hn)]
      exact ((hg.isImmersion.isImmersionAt (φ.symm y)).mfderiv_injective hn).comp
        (hi.mfderivToContinuousLinearEquiv hn).injective
    · rw [(hnear_compl y hy).mfderiv_eq]
      exact (he.isImmersion.isImmersionAt y).mfderiv_injective hn
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ L
    · obtain ⟨u, hu, rfl⟩ := hx
      rw [hformula u hu] at hxy
      by_cases hy : y ∈ L
      · obtain ⟨v, hv, rfl⟩ := hy
        rw [hformula v hv] at hxy
        exact congrArg φ (hg.isEmbedding.injective hxy)
      · exact False.elim (Set.disjoint_left.mp hdisj (mem_image_of_mem g hu)
          ⟨y, hy, (hfix hy).symm.trans hxy.symm⟩)
    · by_cases hy : y ∈ L
      · obtain ⟨v, hv, rfl⟩ := hy
        rw [hformula v hv] at hxy
        exact False.elim (Set.disjoint_left.mp hdisj (mem_image_of_mem g hv)
          ⟨x, hx, (hfix hx).symm.trans hxy⟩)
      · exact he.isEmbedding.injective ((hfix hx).symm.trans (hxy.trans (hfix hy)))
  exact ⟨f, ⟨himm, (hf.continuous.isClosedEmbedding hinj).isEmbedding⟩, hformula, hfix, hnear⟩

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/Replacement.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/CylinderCapReplacement.lean ======
section


open Set Metric TopologicalSpace
open scoped ContDiff Manifold Topology

namespace EuclideanGeometry

variable {E B M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace F]

theorem disjoint_cylinderCap_image_of_cylinder_sides
    (e : M → F) (Ψ : (E × ℝ) ≃ₜ F) {ε a σ : ℝ}
    (ha : |a| < ε) (hσa : 0 ≤ σ * a)
    (V : Opens M) (C : (B × (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ)) ≃ₜ V)
    (q : B → E) {D : Set M}
    (hwall : ∀ x ∈ closedBall (0 : E) 1, ∀ t ∈ Ioo (-ε) ε,
      Ψ (x, t) ∈ range e → ‖x‖ = 1)
    (hV : (V : Set M) = e ⁻¹' (Ψ '' (sphere (0 : E) 1 ×ˢ Ioo (-ε) ε)))
    (hC : ∀ p, e (C p) = Ψ (q p.1, p.2.val))
    (hside : ∀ p, (C p : M) ∈ D ↔ σ * p.2.val ≤ 0) :
    Disjoint ((Ψ ∘ cylinderCap a) '' closedBall (0 : E) 1) (e '' Dᶜ) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hye⟩
  have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hsquare : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have htime : |(cylinderCap a x).2| < ε := by
    rw [cylinderCap_snd, abs_mul]
    have habs : |‖x‖ ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x‖], by linarith⟩
    exact (mul_le_mul_of_nonneg_left habs (abs_nonneg a)).trans_lt (by simpa using ha)
  have hfiber : Ψ ((cylinderCap a x).1, (cylinderCap a x).2) ∈ range e := ⟨y, hye⟩
  have hnorm := hwall (cylinderCap a x).1
    (mem_closedBall_zero_iff.mpr (norm_cylinderCap_fst_le_one a x))
    (cylinderCap a x).2 (abs_lt.mp htime) hfiber
  have hyV : y ∈ V := by
    change y ∈ (V : Set M)
    rw [hV]
    exact ⟨cylinderCap a x, ⟨mem_sphere_zero_iff_norm.mpr hnorm, abs_lt.mp htime⟩, hye.symm⟩
  let p := C.symm ⟨y, hyV⟩
  have hp : (C p : M) = y := congrArg Subtype.val (C.apply_symm_apply ⟨y, hyV⟩)
  have hpt : p.2.val = (cylinderCap a x).2 := by
    exact congrArg Prod.snd (Ψ.injective ((hC p).symm.trans ((congrArg e hp).trans hye)))
  apply hy
  rw [← hp, hside, hpt, cylinderCap_snd, ← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos hσa (sub_nonpos.mpr hsquare)

end EuclideanGeometry

namespace Manifold

variable {E F B M H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem IsSmoothEmbedding.exists_cylinderCap_replacement
    {e : M → F} (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e)
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) {ε a σ : ℝ}
    (ha : a ≠ 0) (haε : |a| < ε) (hσa : 0 ≤ σ * a)
    (V : Opens M) (C : (B × (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ)) ≃ₜ V)
    (q : B → E) {D : Set M}
    (hwall : ∀ x ∈ closedBall (0 : E) 1, ∀ t ∈ Ioo (-ε) ε,
      Ψ (x, t) ∈ range e → ‖x‖ = 1)
    (hV : (V : Set M) = e ⁻¹' (Ψ '' (sphere (0 : E) 1 ×ˢ Ioo (-ε) ε)))
    (hC : ∀ p, e (C p) = Ψ (q p.1, p.2.val))
    (hside : ∀ p, (C p : M) ∈ D ↔ σ * p.2.val ≤ 0)
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    (hφD : φ '' closedBall (0 : E) 1 = D)
    (hcollar : ∀ x ∈ sphere (0 : E) 1,
      Ψ ∘ EuclideanGeometry.cylinderCap a =ᶠ[nhds x] e ∘ φ) :
    ∃ f : M → F, IsSmoothEmbedding I 𝓘(ℝ, F) ∞ f ∧
      (∀ x ∈ closedBall (0 : E) 1, f (φ x) = Ψ (EuclideanGeometry.cylinderCap a x)) ∧
      EqOn f e Dᶜ ∧
      ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm := by
  let L : (E × ℝ) ≃L[ℝ] F := Ψ.mfderivToContinuousLinearEquiv (by simp) 0
  let _ : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective L.symm.toLinearMap L.symm.injective
  have hcap := (IsSmoothEmbedding.id (I := 𝓘(ℝ, E)) (M := E) (n := ∞)).cylinderCap ha
  have hg : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (Ψ ∘ EuclideanGeometry.cylinderCap a) :=
    ⟨hcap.isImmersion.isLocalDiffeomorphOn_comp_of_ne_zero
      (fun y => Ψ.isLocalDiffeomorph y.val) (by simp),
      Ψ.toHomeomorph.isEmbedding.comp hcap.isEmbedding⟩
  have hdisj := EuclideanGeometry.disjoint_cylinderCap_image_of_cylinder_sides
    e Ψ.toHomeomorph haε hσa V C q hwall hV hC hside
  have hfront : frontier (closedBall (0 : E) 1) = sphere 0 1 :=
    frontier_closedBall (0 : E) (by norm_num)
  obtain ⟨f, hf, hmap, hfix, hnear⟩ := he.exists_replacement_of_partialDiffeomorph (by simp)
    φ (isCompact_closedBall (0 : E) 1) hballφ hg
    (fun x hx => hcollar x (hfront.subset hx)) (hφD.symm ▸ hdisj)
  exact ⟨f, hf, hmap, hφD ▸ hfix, hφD ▸ hnear⟩

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/CylinderCapReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/CylinderCapLift.lean ======
section


open Set Metric TopologicalSpace
open scoped ContDiff Manifold

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem IsSmoothEmbedding.exists_partialDiffeomorph_cylinderCap
    {e : M → F} (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e)
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F)
    {ε a : ℝ} (hε : 0 < ε) (ha : a ≠ 0)
    (hwall : ∀ x ∈ sphere (0 : E) 1,
      ∀ t ∈ Ioo (-ε) ε, Ψ (x, t) ∈ range e) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ψ.source = {x | 3 / 4 < ‖x‖ ^ 2 ∧ |a * (‖x‖ ^ 2 - 1)| < ε} ∧
      sphere (0 : E) 1 ⊆ ψ.source ∧
      ψ.target = e ⁻¹' (Ψ '' (EuclideanGeometry.cylinderCap a '' ψ.source)) ∧
      ∀ x ∈ ψ.source, e (ψ x) = Ψ (EuclideanGeometry.cylinderCap a x) := by
  let U : Opens E := ⟨{x | 3 / 4 < ‖x‖ ^ 2 ∧ |a * (‖x‖ ^ 2 - 1)| < ε},
    (isOpen_lt (f := fun _ : E => (3 : ℝ) / 4) (g := fun x => ‖x‖ ^ 2)
      continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (f := fun x : E => |a * (‖x‖ ^ 2 - 1)|) (g := fun _ => ε)
        ((continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).abs)
        continuous_const)⟩
  have hSU : sphere (0 : E) 1 ⊆ U := by
    intro x hx
    have hn := mem_sphere_zero_iff_norm.mp hx
    change 3 / 4 < ‖x‖ ^ 2 ∧ |a * (‖x‖ ^ 2 - 1)| < ε
    simp only [hn, one_pow, sub_self, mul_zero, abs_zero]
    exact ⟨by norm_num, hε⟩
  obtain ⟨v, hvnorm⟩ := exists_norm_eq (E := E) (by norm_num : (0 : ℝ) ≤ 1)
  have hv : v ∈ U := hSU (mem_sphere_zero_iff_norm.mpr hvnorm)
  have hUne : Nonempty U := ⟨⟨v, hv⟩⟩
  let w : U → F := fun x => Ψ (EuclideanGeometry.cylinderCap a x.val)
  have hcap := (IsSmoothEmbedding.of_opens U).cylinderCap ha
  have hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w :=
    ⟨hcap.isImmersion.isLocalDiffeomorphOn_comp_of_ne_zero
      (fun y => Ψ.isLocalDiffeomorph y.val) (by simp),
      Ψ.toHomeomorph.isEmbedding.comp hcap.isEmbedding⟩
  have hwrange : range w ⊆ range e := by
    rintro z ⟨x, rfl⟩
    have hxpos : 0 < ‖x.val‖ := by nlinarith [x.property.1, norm_nonneg x.val]
    rw [show w x = Ψ (‖x.val‖⁻¹ • x.val, a * (‖x.val‖ ^ 2 - 1)) by
      dsimp [w]; rw [EuclideanGeometry.cylinderCap_of_norm_sq_ge a x.property.1.le]]
    apply hwall
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
    · exact abs_lt.mp x.property.2
  let c : U → M := he.lift w hwrange
  have hc : IsSmoothEmbedding 𝓘(ℝ, E) I ∞ c :=
    he.isSmoothEmbedding_lift hw (by simp) hwrange
  have hce (x : U) : e (c x) = w x := he.comp_lift hwrange x
  obtain ⟨V, C, hV, hC, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      c hc.contMDiff hc.isEmbedding.injective
      (fun x => (hc.isImmersion.isImmersionAt x).mfderiv_injective (by simp)) rfl
  have hVne : Nonempty V := ⟨C ⟨v, hv⟩⟩
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph 𝓘(ℝ, E) U hUne
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I V hVne
  let ψ := (iU.symm.trans C.toPartialDiffeomorph).trans iV
  have hsource : ψ.source = U := by
    ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      C (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ, and_true, iU,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  have htarget : ψ.target = V := by
    ext y
    change (y ∈ iV.target ∧ (iV.symm y ∈ (univ : Set V) ∧
      C.symm (iV.symm y) ∈ (univ : Set U))) ↔ y ∈ V
    simp only [mem_univ, and_self, and_true, iV,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  have hformula (x : E) (hx : x ∈ U) : e (ψ x) = Ψ (EuclideanGeometry.cylinderCap a x) := by
    change e (C (iU.symm x)) = _
    rw [show iU.symm x = ⟨x, hx⟩ from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply 𝓘(ℝ, E) U hUne hx,
      hC, hce]
  refine ⟨ψ, hsource, hsource ▸ hSU, ?_, ?_⟩
  · rw [htarget, hV, hsource]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨EuclideanGeometry.cylinderCap a p.val, ⟨p.val, p.property, rfl⟩, (hce p).symm⟩
    · rintro ⟨q, ⟨y, hy, rfl⟩, heq⟩
      refine ⟨⟨y, hy⟩, he.isEmbedding.injective ?_⟩
      exact (hce _).trans heq
  · intro x hx
    exact hformula x (hsource.subset hx)

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/CylinderCapLift.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/CylinderCapChart.lean ======
section


open Set Metric TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E F B H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 1 + 1)] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem IsSmoothEmbedding.exists_cylinderCap_chart
    {e : M → F} (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e)
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) {ε a σ : ℝ}
    (ha : a ≠ 0) (haε : |a| < ε) (hσa : 0 ≤ σ * a)
    (V : Opens M) (C : (B × (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ)) ≃ₜ V)
    (q : B → E) {D : Set M}
    (hwall : ∀ x ∈ closedBall (0 : E) 1, ∀ t ∈ Ioo (-ε) ε,
      Ψ (x, t) ∈ range e ↔ ‖x‖ = 1)
    (hV : (V : Set M) = e ⁻¹' (Ψ '' (sphere (0 : E) 1 ×ˢ Ioo (-ε) ε)))
    (hC : ∀ p, e (C p) = Ψ (q p.1, p.2.val))
    (hside : ∀ p, (C p : M) ∈ D ↔ σ * p.2.val ≤ 0)
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    (hφD : φ '' closedBall (0 : E) 1 = D)
    (hboundary : e '' (φ '' sphere (0 : E) 1) = Ψ '' (sphere (0 : E) 1 ×ˢ {0})) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      closedBall (0 : E) 1 ⊆ χ.source ∧ χ '' closedBall (0 : E) 1 = D ∧
      ∀ x ∈ sphere (0 : E) 1,
        Ψ ∘ EuclideanGeometry.cylinderCap a =ᶠ[nhds x] e ∘ χ := by
  have hε : 0 < ε := (abs_nonneg a).trans_lt haε
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ 1
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [show Module.finrank ℝ E = 1 + 1 from Fact.out]; norm_num : 0 < Module.finrank ℝ E)
  let _ : T2Space M := he.isEmbedding.t2Space
  obtain ⟨ψ, _, hψ, _, hψeq⟩ := he.exists_partialDiffeomorph_cylinderCap Ψ hε ha
    (fun x hx t ht => (hwall x (sphere_subset_closedBall hx) t ht).mpr
      (mem_sphere_zero_iff_norm.mp hx))
  have hψboundary : e '' (ψ '' sphere (0 : E) 1) = Ψ '' (sphere (0 : E) 1 ×ˢ {0}) := by
    rw [image_image, ← EuclideanGeometry.cylinderCap_image_sphere a, ← image_comp]
    exact image_congr fun x hx => hψeq x (hψ hx)
  have hboundary' : φ '' sphere (0 : E) 1 = ψ '' sphere (0 : E) 1 :=
    (Set.image_injective.mpr he.isEmbedding.injective) (hboundary.trans hψboundary.symm)
  have hdisj := EuclideanGeometry.disjoint_cylinderCap_image_of_cylinder_sides e Ψ.toHomeomorph
    haε hσa V C q (fun x hx t ht hh => (hwall x hx t ht).mp hh) hV hC hside
  have hside' : MapsTo ψ (closedBall (0 : E) 1 ∩ ψ.source) (φ '' closedBall (0 : E) 1) := by
    intro x hx
    rw [hφD]
    by_contra hh
    exact (Set.disjoint_left.mp hdisj) ⟨x, hx.1, (hψeq x hx.2).symm⟩ ⟨ψ x, hh, rfl⟩
  obtain ⟨χ, hχ, hχD, W, hW, hSW, hWψ, hχψ⟩ :=
    φ.exists_disk_chart_eqOn_circle_neighborhood ψ hballφ hψ hboundary' hside'
  refine ⟨χ, hχ, hχD.trans hφD, ?_⟩
  intro x hx
  filter_upwards [hW.mem_nhds (hSW hx)] with y hy
  change Ψ (EuclideanGeometry.cylinderCap a y) = e (χ y)
  rw [hχψ hy]
  exact (hψeq y (hWψ hy)).symm

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/CylinderCapChart.lean ======
