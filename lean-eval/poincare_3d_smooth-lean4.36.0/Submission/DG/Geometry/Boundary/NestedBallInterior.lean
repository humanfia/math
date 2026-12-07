-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/EmbeddedBallShell.lean, DifferentialGeometry/Topology/Manifold/NestedBallShell.lean, DifferentialGeometry/Topology/Manifold/ParametrizationDerivative.lean, DifferentialGeometry/Geometry/Boundary/ParametrizationInterior.lean, DifferentialGeometry/Geometry/Boundary/NestedBallInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.EmbeddedBallStraightening
import Submission.DG.Topology.Manifold.EllipsoidShell
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.PartialHomeomorph.Basic
import Submission.DG.Geometry.Boundary.EmbeddingFrontier
import Submission.DG.Geometry.Boundary.ProductHalfSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/EmbeddedBallShell.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem preimage_eq_of_equiv_fix_compl {X : Type*} (f : X ≃ X) {K S : Set X}
    (hKS : K ⊆ S) (hfix : ∀ x, x ∉ K → f x = x) : f ⁻¹' S = S := by
  ext x
  by_cases hxK : x ∈ K
  · have hfxK : f x ∈ K := by
      by_contra h
      have he : f x = x := f.injective (hfix _ h)
      exact h (he.symm ▸ hxK)
    exact iff_of_true (hKS hfxK) (hKS hxK)
  · simp only [mem_preimage, hfix x hxK]

theorem exists_smooth_embeddedBallShell_parametrization
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r R : ℝ} (hr : 0 < r) (hrs : closedBall (0 : E) r ⊆ φ.source)
    (hsub : φ '' closedBall 0 r ⊆ ball 0 R) (v : sphere (0 : E) 1) :
    ∃ e : PartialEquiv (sphere (0 : E) 1 × unitInterval) E,
      e.source = univ ∧ e.target = closedBall 0 R \ φ '' ball 0 r ∧
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ e ∧
      ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod (𝓡∂ 1)) ∞ e.symm e.target := by
  obtain ⟨A, ε, F, _, hε, _, hformula, K, hK, hKB, hfix⟩ :=
    exists_diffeomorph_straightening_embedded_closedBall φ hr hrs isOpen_ball hsub
  let B : E ≃L[ℝ] E := (Units.mk0 ε hε.ne') • A
  have hBe (x : E) : B x = ε • A x := rfl
  have hpre (S : Set E) (hKS : K ⊆ S) : F ⁻¹' S = S :=
    preimage_eq_of_equiv_fix_compl F.toEquiv hKS (fun x hx ↦ (hfix x hx).1)
  have hpreB : F ⁻¹' ball 0 R = ball 0 R := hpre _ hKB
  have hpreC : F ⁻¹' closedBall 0 R = closedBall 0 R := hpre _ (hKB.trans ball_subset_closedBall)
  have hsubB : (fun x ↦ B x + φ 0) '' closedBall 0 r ⊆ ball 0 R := by
    rintro y ⟨x, hx, rfl⟩
    change B x + φ 0 ∈ ball 0 R
    rw [hBe, ← hformula x hx]
    exact (show F (φ x) ∈ ball 0 R ↔ φ x ∈ ball 0 R from Set.ext_iff.mp hpreB (φ x)).mpr
      (hsub ⟨x, hx, rfl⟩)
  have hp : ‖φ 0‖ < R := mem_ball_zero_iff.mp (hsub ⟨0, mem_closedBall_self hr.le, rfl⟩)
  obtain ⟨e, hes, het, he, hei⟩ :=
    exists_smooth_ellipsoidShell_parametrization (n := n) B (φ 0) hr hp hsubB v
  have hpreinner : F ⁻¹' ((fun x ↦ B x + φ 0) '' ball 0 r) = φ '' ball 0 r := by
    ext y
    constructor
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, F.injective ?_⟩
      exact (hformula x (ball_subset_closedBall hx)).trans ((hBe x ▸ heq))
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact (hBe x ▸ hformula x (ball_subset_closedBall hx)).symm
  let d := e.transEquiv F.symm.toEquiv
  have hdt : d.target = closedBall 0 R \ φ '' ball 0 r := by
    change F ⁻¹' e.target = _
    rw [het, preimage_sdiff, hpreC, hpreinner]
  refine ⟨d, hes, hdt, F.symm.contMDiff.comp he, ?_⟩
  exact hei.comp F.contMDiff.contMDiffOn (fun _ hx ↦ hx)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/EmbeddedBallShell.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/NestedBallShell.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem transport_parametrization
    {G H P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
    {I : ModelWithCorners ℝ G H}
    (e : PartialEquiv P E) (hes : e.source = univ)
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e) (hei : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (hsub : e.target ⊆ φ.source) :
    ∃ d : PartialEquiv P E, d.source = univ ∧ d.target = φ '' e.target ∧
      ContMDiff I 𝓘(ℝ, E) ∞ d ∧ ContMDiffOn 𝓘(ℝ, E) I ∞ d.symm d.target := by
  let d := e.trans φ.toPartialEquiv
  have hds : d.source = univ := by
    ext p
    constructor
    · exact fun _ ↦ mem_univ _
    · intro _
      have hp : p ∈ e.source := hes ▸ mem_univ p
      exact ⟨hp, hsub (e.map_source hp)⟩
  have hdt : d.target = φ '' e.target := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨φ.symm x, hy, φ.right_inv hx⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨φ.map_source (hsub hy), ?_⟩
      change φ.symm.toPartialEquiv (φ.toPartialEquiv y) ∈ e.target
      have hid : φ.symm.toPartialEquiv (φ.toPartialEquiv y) = y := φ.left_inv (hsub hy)
      exact hid.symm ▸ hy
  refine ⟨d, hds, hdt, ?_, ?_⟩
  · apply contMDiffOn_univ.mp
    exact φ.contMDiffOn_toFun.comp he.contMDiffOn
      (fun p _ ↦ hsub (e.map_source (hes ▸ mem_univ p)))
  · exact hei.comp (φ.contMDiffOn_invFun.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)

theorem exists_smooth_nestedBallShell_parametrization
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (outer inner : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r R : ℝ} (hr : 0 < r)
    (houter : closedBall (0 : E) R ⊆ outer.source)
    (hinner : closedBall (0 : E) r ⊆ inner.source)
    (hnested : inner '' closedBall 0 r ⊆ outer '' ball 0 R)
    (v : sphere (0 : E) 1) :
    ∃ e : PartialEquiv (sphere (0 : E) 1 × unitInterval) E,
      e.source = univ ∧ e.target = outer '' closedBall 0 R \ inner '' ball 0 r ∧
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ e ∧
      ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod (𝓡∂ 1)) ∞ e.symm e.target := by
  let ψ := inner.trans outer.symm
  have himem (x : E) (hx : x ∈ closedBall 0 r) : inner x ∈ outer.target := by
    obtain ⟨y, hy, heq⟩ := hnested ⟨x, hx, rfl⟩
    exact heq ▸ outer.map_source (houter (ball_subset_closedBall hy))
  have hψs : closedBall (0 : E) r ⊆ ψ.source := fun x hx ↦ ⟨hinner hx, himem x hx⟩
  have hψsub : ψ '' closedBall 0 r ⊆ ball 0 R := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hnested ⟨x, hx, rfl⟩
    change outer.symm.toPartialEquiv (inner.toPartialEquiv x) ∈ ball 0 R
    have hi : outer.symm.toPartialEquiv (inner.toPartialEquiv x) = z := by
      rw [← heq]
      exact outer.left_inv (houter (ball_subset_closedBall hz))
    exact hi.symm ▸ hz
  have hcancel (x : E) (hx : x ∈ closedBall 0 r) :
      outer.toPartialEquiv (ψ.toPartialEquiv x) = inner.toPartialEquiv x :=
    outer.right_inv (himem x hx)
  obtain ⟨e, hes, het, he, hei⟩ :=
    exists_smooth_embeddedBallShell_parametrization (n := n) ψ hr hψs hψsub v
  have hesub : e.target ⊆ outer.source := by
    rw [het]
    exact fun _ hx ↦ houter hx.1
  obtain ⟨d, hds, hdt, hd, hdi⟩ := transport_parametrization e hes he hei outer hesub
  refine ⟨d, hds, ?_, hd, hdi⟩
  rw [hdt, het]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, hz, heq⟩
    apply hxn
    refine ⟨z, hz, ?_⟩
    apply outer.toPartialEquiv.injOn
      (ball_subset_closedBall (hψsub ⟨z, ball_subset_closedBall hz, rfl⟩) |> houter)
      (houter hx)
    exact (hcancel z (ball_subset_closedBall hz)).trans heq
  · rintro ⟨⟨x, hx, hxy⟩, hyn⟩
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    rintro ⟨z, hz, hzx⟩
    apply hyn
    refine ⟨z, hz, ?_⟩
    exact (hcancel z (ball_subset_closedBall hz)).symm.trans
      ((congrArg outer.toPartialEquiv hzx).trans hxy)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/NestedBallShell.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ParametrizationDerivative.lean ======
section


noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F H H' P M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace M] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

set_option backward.isDefEq.respectTransparency false in
theorem injective_mfderiv_of_leftInverseOn
    {f : P → M} (hf : ContMDiff I J ∞ f) {g : M → P} {S : Set M}
    (hg : ContMDiffOn J I ∞ g S) (hmap : ∀ p, f p ∈ S)
    (hleft : Function.LeftInverse g f) (p : P) :
    Function.Injective (mfderiv I J f p) := by
  have heq : g ∘ f = id := funext hleft
  have hcomp := mfderivWithin_comp p
    ((hg (f p) (hmap p)).mdifferentiableWithinAt (by simp))
    ((hf p).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (s := univ) (fun x _ ↦ hmap x) (uniqueMDiffWithinAt_univ I)
  have hBA : (mfderivWithin J I g S (f p)).comp (mfderiv I J f p) =
      ContinuousLinearMap.id ℝ E := by
    have hcomp' : (mfderivWithin J I g S (f p)).comp (mfderiv I J f p) =
        (mfderiv I I (g ∘ f) p : E →L[ℝ] E) := by
      simpa only [mfderivWithin_univ] using hcomp.symm
    rw [heq, mfderiv_id] at hcomp'
    exact hcomp'
  intro u v huv
  have h := congrArg (mfderivWithin J I g S (f p)) huv
  change ((mfderivWithin J I g S (f p)).comp (mfderiv I J f p)) u =
    ((mfderivWithin J I g S (f p)).comp (mfderiv I J f p)) v at h
  change (mfderivWithin J I g S (f p)).comp (mfderiv I J f p) u =
    (mfderivWithin J I g S (f p)).comp (mfderiv I J f p) v at h
  have h' : (ContinuousLinearMap.id ℝ E) u = (ContinuousLinearMap.id ℝ E) v := hBA ▸ h
  exact h'

theorem isEmbedding_and_injective_mfderiv_of_smooth_partialEquiv
    (e : PartialEquiv P M) (hes : e.source = univ)
    (he : ContMDiff I J ∞ e) (hei : ContMDiffOn J I ∞ e.symm e.target) :
    IsEmbedding e ∧ ∀ p, Function.Injective (mfderiv I J e p) := by
  let h : PartialHomeomorph P M :=
    { toPartialEquiv := e
      continuousOn_toFun := he.continuous.continuousOn
      continuousOn_invFun := hei.continuousOn }
  refine ⟨h.isEmbedding hes, ?_⟩
  exact injective_mfderiv_of_leftInverseOn he hei
    (fun p ↦ e.map_source (hes ▸ mem_univ p)) (fun p ↦ e.left_inv (hes ▸ mem_univ p))

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ParametrizationDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/ParametrizationInterior.lean ======
section


noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H P F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] [HasSmoothBoundary E H I] [IsManifold I ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [BoundarylessManifold J M]

theorem isPreconnected_interior_target_of_smooth_parametrization [PreconnectedSpace P]
    (e : PartialEquiv P M) (hes : e.source = univ)
    (he : ContMDiff I J ∞ e) (hei : ContMDiffOn J I ∞ e.symm e.target)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsPreconnected (interior e.target) := by
  obtain ⟨hemb, hinj⟩ :=
    DifferentialGeometry.Topology.Manifold.isEmbedding_and_injective_mfderiv_of_smooth_partialEquiv e hes he hei
  have hrange : range e = e.target := by
    rw [← image_univ, ← hes, e.image_source_eq_target]
  rw [← hrange]
  exact isPreconnected_interior_range_of_fullRank_embedding e he hemb hinj hdim

theorem closure_interior_target_of_smooth_parametrization [CompactSpace P] [T2Space M]
    (e : PartialEquiv P M) (hes : e.source = univ)
    (he : ContMDiff I J ∞ e) (hei : ContMDiffOn J I ∞ e.symm e.target)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    closure (interior e.target) = e.target := by
  obtain ⟨hemb, hinj⟩ :=
    DifferentialGeometry.Topology.Manifold.isEmbedding_and_injective_mfderiv_of_smooth_partialEquiv e hes he hei
  have hrange : range e = e.target := by
    rw [← image_univ, ← hes, e.image_source_eq_target]
  rw [← hrange]
  exact closure_interior_range_of_fullRank_closedEmbedding e he
    (he.continuous.isClosedEmbedding hemb.injective) hinj hdim

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ParametrizationInterior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/NestedBallInterior.lean ======
section


noncomputable section
open Set Metric Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem positive_dimension (v : sphere (0 : E) 1) : 0 < Module.finrank ℝ E := by
  have hv : (v : E) ≠ 0 := by
    intro h
    have := v.property
    simp [h] at this
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  exact Module.finrank_pos

theorem isPreconnected_interior_nestedBallShell [PreconnectedSpace (sphere (0 : E) 1)]
    (outer inner : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r R : ℝ} (hr : 0 < r)
    (houter : closedBall (0 : E) R ⊆ outer.source)
    (hinner : closedBall (0 : E) r ⊆ inner.source)
    (hnested : inner '' closedBall 0 r ⊆ outer '' ball 0 R)
    (v : sphere (0 : E) 1) :
    IsPreconnected (interior (outer '' closedBall 0 R \ inner '' ball 0 r)) := by
  let n := Module.finrank ℝ E - 1
  have : Fact (Module.finrank ℝ E = n + 1) :=
    ⟨(Nat.sub_add_cancel (positive_dimension v)).symm⟩
  obtain ⟨e, hes, het, he, hei⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_smooth_nestedBallShell_parametrization (n := n)
      outer inner hr houter hinner hnested v
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ E := by
    simpa only [Module.finrank_prod, finrank_euclideanSpace_fin] using
      (Fact.out : Module.finrank ℝ E = n + 1).symm
  have h := isPreconnected_interior_target_of_smooth_parametrization e hes he hei hdim
  rwa [het] at h

theorem closure_interior_nestedBallShell
    (outer inner : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r R : ℝ} (hr : 0 < r)
    (houter : closedBall (0 : E) R ⊆ outer.source)
    (hinner : closedBall (0 : E) r ⊆ inner.source)
    (hnested : inner '' closedBall 0 r ⊆ outer '' ball 0 R)
    (v : sphere (0 : E) 1) :
    closure (interior (outer '' closedBall 0 R \ inner '' ball 0 r)) =
      outer '' closedBall 0 R \ inner '' ball 0 r := by
  let n := Module.finrank ℝ E - 1
  have : Fact (Module.finrank ℝ E = n + 1) :=
    ⟨(Nat.sub_add_cancel (positive_dimension v)).symm⟩
  obtain ⟨e, hes, het, he, hei⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_smooth_nestedBallShell_parametrization (n := n)
      outer inner hr houter hinner hnested v
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ E := by
    simpa only [Module.finrank_prod, finrank_euclideanSpace_fin] using
      (Fact.out : Module.finrank ℝ E = n + 1).symm
  have h := closure_interior_target_of_smooth_parametrization e hes he hei hdim
  rwa [het] at h

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/NestedBallInterior.lean ======
