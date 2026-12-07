-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ProductChartCollar.lean, DifferentialGeometry/Topology/Manifold/ProductChartSection.lean, DifferentialGeometry/Topology/Manifold/ProductChartGraph.lean, DifferentialGeometry/Topology/Embedding/ProductChartCurve.lean, DifferentialGeometry/Geometry/Neck/InwardCurve.lean, DifferentialGeometry/Geometry/Neck/ChartAxis.lean, DifferentialGeometry/Geometry/Neck/CrossSectionGraph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.GraphBand
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Topology.Manifold.LocalDiffeomorphRange
import Submission.DG.Topology.Manifold.SmoothTwoSidedCollar
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Topology.Manifold.TransverseGraph
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Order.ProjIcc
import Submission.DG.Geometry.Neck.Chart
import Submission.DG.Geometry.Neck.LeastRicciField
import Submission.DG.Geometry.Metric.LengthPerturbation
import Mathlib.Analysis.Normed.Module.Connected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductChartCollar.lean ======
section


noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

theorem exists_smoothTwoSidedCollar_of_product_chart_graph [CompactSpace N]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : Diffeomorph (I.prod 𝓘(ℝ)) J O V ∞)
    (a : N → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hgraph : ∀ p, (p, a p) ∈ O) {r : ℝ} (hr : 0 < r) :
    ∃ c : SmoothTwoSidedCollar I J (fun p ↦ (Φ ⟨(p, a p), hgraph p⟩ : M)),
      c.radius < r ∧
      (∀ p t, t ∈ Icc (-c.radius) c.radius → (p, a p + t) ∈ O) ∧
      ∀ p : N × symmetricOpenInterval c.radius,
        ∃ hp : (p.1, a p.1 + (p.2 : ℝ)) ∈ O,
          c.toFun p = (Φ ⟨(p.1, a p.1 + (p.2 : ℝ)), hp⟩ : M) := by
  let IP := I.prod 𝓘(ℝ)
  let g : Diffeomorph IP IP (N × ℝ) (N × ℝ) ∞ :=
    graphBandDiffeomorph a (fun p ↦ a p + 1) ha (ha.add contMDiff_const)
      (fun p ↦ ne_of_lt (lt_add_one (a p)))
  have hg (p : N × ℝ) : g p = (p.1, a p.1 + p.2) := by
    simpa only [add_sub_cancel_left, one_mul] using
      graphBandDiffeomorph_apply a (fun p ↦ a p + 1) ha (ha.add contMDiff_const)
        (fun p ↦ ne_of_lt (lt_add_one (a p))) p
  have hzero : (univ : Set N) ×ˢ {(0 : ℝ)} ⊆ g ⁻¹' (O : Set (N × ℝ)) := by
    rintro ⟨p, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    simpa [hg, ht0] using hgraph p
  obtain ⟨U, W, _, hW, hU, hW0, hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (O.isOpen.preimage g.contMDiff.continuous) hzero
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (hW0 (mem_singleton 0)))
  let δ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδr : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hstrip (p : N) (t : ℝ) (ht : t ∈ Icc (-δ) δ) : (p, a p + t) ∈ O := by
    have htε : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [ht.1, ht.2]
    have : g (p, t) ∈ O := hUW ⟨hU (mem_univ p), hεW htε⟩
    simpa only [mem_preimage, hg] using this
  let Z : TopologicalSpace.Opens (N × ℝ) :=
    ⟨univ ×ˢ Ioo (-δ) δ, isOpen_univ.prod isOpen_Ioo⟩
  let d : Diffeomorph IP IP (N × symmetricOpenInterval δ) Z ∞ := {
    toEquiv := {
      toFun := fun p ↦ ⟨(p.1, p.2.val), mem_univ _, p.2.property⟩
      invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    contMDiff_toFun := by
      apply (ContMDiff.subtypeVal_comp_iff Z _).mp
      exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    contMDiff_invFun := by
      apply ContMDiff.prodMk
      · exact contMDiff_fst.comp contMDiff_subtype_val
      · apply (ContMDiff.subtypeVal_comp_iff (symmetricOpenInterval δ) _).mp
        exact contMDiff_snd.comp contMDiff_subtype_val }
  have hgO (p : Z) : g p.val ∈ O := by
    rw [hg]
    exact hstrip p.val.1 p.val.2 ⟨p.property.2.1.le, p.property.2.2.le⟩
  let gO : Z → O := fun p ↦ ⟨g p.val, hgO p⟩
  have hlocg : IsLocalDiffeomorph IP IP ∞ gO := by
    intro p
    apply isLocalDiffeomorphAt_subtypeCodRestrict hgO
    exact (isLocalDiffeomorph_restrict_open Z
      (g.isLocalDiffeomorph.isLocalDiffeomorphOn Z)) p
  let f : N × symmetricOpenInterval δ → M := fun p ↦ (Φ (gO (d p)) : M)
  have hlocf : IsLocalDiffeomorph IP J ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val V)
      (isLocalDiffeomorph_comp Φ.isLocalDiffeomorph
        (isLocalDiffeomorph_comp hlocg d.isLocalDiffeomorph))
  have hinjf : Function.Injective f := by
    intro p q hpq
    apply d.injective
    apply Subtype.ext
    apply g.injective
    exact congrArg Subtype.val (Φ.injective (Subtype.ext hpq))
  let c : SmoothTwoSidedCollar I J (fun p ↦ (Φ ⟨(p, a p), hgraph p⟩ : M)) := {
    radius := δ
    radius_pos := hδ
    neighborhood := hlocf.image
    toDiffeomorph := diffeomorphRangeOfInjective hlocf hinjf
    zero_eq := by
      intro p
      change (Φ (gO (d (p, ⟨0, neg_lt_zero.mpr hδ, hδ⟩))) : M) = _
      apply congrArg (fun z : O ↦ (Φ z : M))
      apply Subtype.ext
      change g (p, 0) = (p, a p)
      rw [hg]
      simp only [add_zero] }
  refine ⟨c, hδr, hstrip, ?_⟩
  intro p
  refine ⟨hstrip p.1 p.2 ⟨p.2.property.1.le, p.2.property.2.le⟩, ?_⟩
  change (Φ (gO (d p)) : M) = _
  apply congrArg (fun z : O ↦ (Φ z : M))
  apply Subtype.ext
  exact hg (p.1, p.2.val)

theorem exists_smoothTwoSidedCollar_of_reparametrized_product_chart_graph
    [CompactSpace N]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : Diffeomorph (I.prod 𝓘(ℝ)) J O V ∞)
    (a : N → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hgraph : ∀ p, (p, a p) ∈ O)
    (e : N₀ → M) (η : Diffeomorph I₀ I N₀ N ∞)
    (heq : ∀ p, e p = (Φ ⟨(η p, a (η p)), hgraph (η p)⟩ : M))
    {r : ℝ} (hr : 0 < r) :
    ∃ c : SmoothTwoSidedCollar I₀ J e,
      c.radius < r ∧
      (∀ p t, t ∈ Icc (-c.radius) c.radius → (η p, a (η p) + t) ∈ O) ∧
      ∀ p : N₀ × symmetricOpenInterval c.radius,
        ∃ hp : (η p.1, a (η p.1) + (p.2 : ℝ)) ∈ O,
          c.toFun p = (Φ ⟨(η p.1, a (η p.1) + (p.2 : ℝ)), hp⟩ : M) := by
  have he : e = fun p ↦ (Φ ⟨(η p, a (η p)), hgraph (η p)⟩ : M) := funext heq
  subst e
  obtain ⟨c, hcr, hstrip, hpoint⟩ :=
    exists_smoothTwoSidedCollar_of_product_chart_graph O V Φ a ha hgraph hr
  exact ⟨c.reparametrize η, hcr, (fun p t ht ↦ hstrip (η p) t ht),
    fun p ↦ hpoint (η p.1, p.2)⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductChartCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductChartSection.lean ======
section


noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem contMDiff_injective_and_injective_mfderiv_of_product_chart_section
    {E H N F H' P G H'' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace P] [ChartedSpace H' P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ G H''} [TopologicalSpace M] [ChartedSpace H'' M]
    (O : TopologicalSpace.Opens (N × P)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮I.prod J, K⟯ V) (t : P) (hsection : ∀ p : N, (p, t) ∈ O) :
    let e : N → M := fun p ↦ (Φ ⟨(p, t), hsection p⟩ : M)
    ContMDiff I K ∞ e ∧ Function.Injective e ∧
      ∀ p, Function.Injective (mfderiv I K e p) := by
  let s : N → O := fun p ↦ ⟨(p, t), hsection p⟩
  have hs : ContMDiff I (I.prod J) ∞ s :=
    (ContMDiff.subtypeVal_comp_iff O s).mp (contMDiff_id.prodMk contMDiff_const)
  let f : N → V := Φ ∘ s
  have hf : ContMDiff I K ∞ f := Φ.contMDiff.comp hs
  let back : V → N := fun y ↦ (Φ.symm y : N × P).1
  have hb : ContMDiff K I ∞ back :=
    contMDiff_fst.comp (contMDiff_subtype_val.comp Φ.symm.contMDiff)
  have hleft : Function.LeftInverse back f := fun p ↦ by
    change (Φ.symm (Φ (s p)) : N × P).1 = p
    rw [Φ.symm_apply_apply]
  have hd (p : N) : mfderiv I K (fun p ↦ (f p : M)) p = mfderiv I K f p := by
    change mfderiv I K (Subtype.val ∘ f) p = _
    rw [mfderiv_comp p ((contMDiff_subtype_val (I := K) (n := ∞)).mdifferentiable (by decide) (f p))
      (hf.mdifferentiable (by decide) p), mfderiv_subtype_val]
    change (ContinuousLinearMap.id ℝ G).comp (mfderiv I K f p : E →L[ℝ] G) = _
    exact ContinuousLinearMap.id_comp _
  refine ⟨contMDiff_subtype_val.comp hf, Subtype.val_injective.comp hleft.injective, ?_⟩
  intro p
  change Function.Injective (mfderiv I K (fun p ↦ (f p : M)) p)
  rw [hd]
  have hcomp : back ∘ f = id := funext hleft
  have hderiv := mfderiv_comp p (hb.mdifferentiable (by decide) (f p))
    (hf.mdifferentiable (by decide) p)
  rw [hcomp, mfderiv_id] at hderiv
  intro v w hvw
  have hv := DFunLike.congr_fun hderiv v
  have hw := DFunLike.congr_fun hderiv w
  change (mfderiv I K f p : E →L[ℝ] G) v = (mfderiv I K f p : E →L[ℝ] G) w at hvw
  change v = (mfderiv K I back (f p) : G →L[ℝ] E) (mfderiv I K f p v) at hv
  change w = (mfderiv K I back (f p) : G →L[ℝ] E) (mfderiv I K f p w) at hw
  exact hv.trans ((congrArg (mfderiv K I back (f p)) hvw).trans hw.symm)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductChartSection.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductChartGraph.lean ======
section


noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_diffeomorph_graph_of_product_chart_section
    {E₀ E₁ F H₀ H₁ H N₀ N₁ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {J : ModelWithCorners ℝ F H}
    [I₀.Boundaryless] [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [CompactSpace N₀] [PathConnectedSpace N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    [T2Space N₁] [ConnectedSpace N₁]
    [TopologicalSpace M] [ChartedSpace H M]
    (O₀ : TopologicalSpace.Opens (N₀ × ℝ)) (O₁ : TopologicalSpace.Opens (N₁ × ℝ))
    (V₀ V₁ : TopologicalSpace.Opens M)
    (Φ₀ : O₀ ≃ₘ⟮I₀.prod 𝓘(ℝ), J⟯ V₀) (Φ₁ : O₁ ≃ₘ⟮I₁.prod 𝓘(ℝ), J⟯ V₁)
    (t : ℝ) (hsection : ∀ p : N₀, (p, t) ∈ O₀)
    (htarget : ∀ p : N₀, (Φ₀ ⟨(p, t), hsection p⟩ : M) ∈ V₁)
    (htransverse : ∀ p, (0, 1) ∉ range
      (mfderiv I₀ (I₁.prod 𝓘(ℝ))
        (fun p : N₀ ↦ (Φ₁.symm ⟨(Φ₀ ⟨(p, t), hsection p⟩ : M), htarget p⟩ : N₁ × ℝ)) p)) :
    ∃ (η : N₁ ≃ₘ⟮I₁, I₀⟯ N₀) (h : N₁ → ℝ), ContMDiff I₁ 𝓘(ℝ) ∞ h ∧
      ∃ hmem : ∀ p, (p, h p) ∈ O₁,
        ∀ p, (Φ₁ ⟨(p, h p), hmem p⟩ : M) = (Φ₀ ⟨(η p, t), hsection (η p)⟩ : M) := by
  let e₀ : N₀ → M := fun p ↦ (Φ₀ ⟨(p, t), hsection p⟩ : M)
  obtain ⟨he₀, hi₀, hd₀⟩ :=
    contMDiff_injective_and_injective_mfderiv_of_product_chart_section O₀ V₀ Φ₀ t hsection
  let f : N₀ → V₁ := fun p ↦ ⟨e₀ p, htarget p⟩
  have hf : ContMDiff I₀ J ∞ f := (ContMDiff.subtypeVal_comp_iff V₁ f).mp he₀
  have hdf (p : N₀) : mfderiv I₀ J e₀ p = mfderiv I₀ J f p := by
    change mfderiv I₀ J (Subtype.val ∘ f) p = _
    rw [mfderiv_comp p ((contMDiff_subtype_val (I := J) (n := ∞)).mdifferentiable (by decide) (f p))
      (hf.mdifferentiable (by decide) p), mfderiv_subtype_val]
    change (ContinuousLinearMap.id ℝ F).comp (mfderiv I₀ J f p : E₀ →L[ℝ] F) = _
    exact ContinuousLinearMap.id_comp _
  let ψ : N₀ → O₁ := Φ₁.symm ∘ f
  have hψ : ContMDiff I₀ (I₁.prod 𝓘(ℝ)) ∞ ψ := Φ₁.symm.contMDiff.comp hf
  have hdψ (p : N₀) : Function.Injective (mfderiv I₀ (I₁.prod 𝓘(ℝ)) ψ p) := by
    change Function.Injective (mfderiv I₀ (I₁.prod 𝓘(ℝ)) (Φ₁.symm ∘ f) p)
    rw [mfderiv_comp p (Φ₁.symm.contMDiff.mdifferentiable (by decide) (f p))
      (hf.mdifferentiable (by decide) p), ← hdf]
    exact (Φ₁.symm.mfderivToContinuousLinearEquiv (by decide) (f p)).injective.comp (hd₀ p)
  let e : N₀ → N₁ × ℝ := fun p ↦ (ψ p : N₁ × ℝ)
  have he : ContMDiff I₀ (I₁.prod 𝓘(ℝ)) ∞ e := contMDiff_subtype_val.comp hψ
  have hei : Function.Injective e :=
    Subtype.val_injective.comp (Φ₁.symm.injective.comp
      (fun _ _ h ↦ hi₀ (congrArg (Subtype.val : V₁ → M) h)))
  have hde (p : N₀) : Function.Injective (mfderiv I₀ (I₁.prod 𝓘(ℝ)) e p) := by
    change Function.Injective (mfderiv I₀ (I₁.prod 𝓘(ℝ)) (Subtype.val ∘ ψ) p)
    rw [mfderiv_comp p
      ((contMDiff_subtype_val (I := I₁.prod 𝓘(ℝ)) (n := ∞)).mdifferentiable (by decide) (ψ p))
      (hψ.mdifferentiable (by decide) p), mfderiv_subtype_val]
    exact Function.injective_id.comp (hdψ p)
  have hdim : Module.finrank ℝ E₀ = Module.finrank ℝ E₁ := by
    let p : N₀ := Classical.choice inferInstance
    let A₀ : (E₀ × ℝ) ≃L[ℝ] F :=
      Φ₀.mfderivToContinuousLinearEquiv (by decide) ⟨(p, t), hsection p⟩
    let A₁ : F ≃L[ℝ] (E₁ × ℝ) :=
      Φ₁.symm.mfderivToContinuousLinearEquiv (by decide) (f p)
    have hd := (A₀.trans A₁).toLinearEquiv.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self] at hd
    exact Nat.add_right_cancel hd
  obtain ⟨η, h, hh, heq⟩ :=
    exists_diffeomorph_graph_of_transverse_embedding e he hei hde hdim htransverse
  have hmem (p : N₁) : (p, h p) ∈ O₁ := by
    rw [← heq p]
    exact (ψ (η p)).property
  refine ⟨η, h, hh, hmem, ?_⟩
  intro p
  have hz : (⟨(p, h p), hmem p⟩ : O₁) = ψ (η p) := Subtype.ext (heq p).symm
  rw [hz]
  change (Φ₁ (Φ₁.symm (f (η p))) : M) = e₀ (η p)
  rw [Φ₁.apply_symm_apply]

theorem exists_smoothTwoSidedCollar_of_transverse_product_chart_section
    {E₀ E₁ F H₀ H₁ H N₀ N₁ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {J : ModelWithCorners ℝ F H}
    [I₀.Boundaryless] [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [CompactSpace N₀] [PathConnectedSpace N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    [T2Space N₁] [ConnectedSpace N₁]
    [TopologicalSpace M] [ChartedSpace H M]
    (O₀ : TopologicalSpace.Opens (N₀ × ℝ)) (O₁ : TopologicalSpace.Opens (N₁ × ℝ))
    (V₀ V₁ : TopologicalSpace.Opens M)
    (Φ₀ : O₀ ≃ₘ⟮I₀.prod 𝓘(ℝ), J⟯ V₀) (Φ₁ : O₁ ≃ₘ⟮I₁.prod 𝓘(ℝ), J⟯ V₁)
    (t : ℝ) (hsection : ∀ p : N₀, (p, t) ∈ O₀)
    (htarget : ∀ p : N₀, (Φ₀ ⟨(p, t), hsection p⟩ : M) ∈ V₁)
    (htransverse : ∀ p, (0, 1) ∉ range
      (mfderiv I₀ (I₁.prod 𝓘(ℝ))
        (fun p : N₀ ↦ (Φ₁.symm ⟨(Φ₀ ⟨(p, t), hsection p⟩ : M), htarget p⟩ : N₁ × ℝ)) p))
    {r : ℝ} (hr : 0 < r) :
    ∃ (η : N₁ ≃ₘ⟮I₁, I₀⟯ N₀) (a : N₁ → ℝ), ContMDiff I₁ 𝓘(ℝ) ∞ a ∧
      ∃ hmem : ∀ p, (p, a p) ∈ O₁,
        (∀ p, (Φ₁ ⟨(p, a p), hmem p⟩ : M) =
          (Φ₀ ⟨(η p, t), hsection (η p)⟩ : M)) ∧
        ∃ c : DifferentialGeometry.Topology.SmoothTwoSidedCollar I₀ J
            (fun p ↦ (Φ₀ ⟨(p, t), hsection p⟩ : M)),
          c.radius < r ∧
          (∀ p s, s ∈ Icc (-c.radius) c.radius → (p, a p + s) ∈ O₁) ∧
          ∀ p : N₀ × DifferentialGeometry.Topology.symmetricOpenInterval c.radius,
            ∃ hp : (η.symm p.1, a (η.symm p.1) + (p.2 : ℝ)) ∈ O₁,
              c.toFun p = (Φ₁ ⟨(η.symm p.1, a (η.symm p.1) + (p.2 : ℝ)), hp⟩ : M) := by
  obtain ⟨η, a, ha, hmem, heq⟩ :=
    exists_diffeomorph_graph_of_product_chart_section O₀ O₁ V₀ V₁ Φ₀ Φ₁
      t hsection htarget htransverse
  let _ : CompactSpace N₁ := η.symm.toHomeomorph.compactSpace
  have heq' (p : N₀) : (Φ₀ ⟨(p, t), hsection p⟩ : M) =
      (Φ₁ ⟨(η.symm p, a (η.symm p)), hmem (η.symm p)⟩ : M) := by
    simpa only [η.apply_symm_apply] using (heq (η.symm p)).symm
  obtain ⟨c, hcr, hstrip, hpoint⟩ :=
    DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_reparametrized_product_chart_graph
      O₁ V₁ Φ₁ a ha hmem (fun p ↦ (Φ₀ ⟨(p, t), hsection p⟩ : M)) η.symm heq' hr
  refine ⟨η, a, ha, hmem, heq, c, hcr, ?_, hpoint⟩
  intro p s hs
  simpa only [η.symm_apply_apply] using hstrip (η p) s hs

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductChartGraph.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/ProductChartCurve.lean ======
section


noncomputable section
open Set Topology

namespace DifferentialGeometry.Topology.Embedding

theorem exists_curve_of_product_chart_segment
    {N M W : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace W]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (e : O ≃ₜ V) (ι : W → M) (hemb : IsEmbedding ι)
    (p : N) (t σ r : ℝ) (hr : 0 < r)
    (hsegment : ∀ s ∈ Icc 0 r, (p, t + σ * s) ∈ O)
    (himage : ∀ s (hs : s ∈ Icc 0 r), (e ⟨(p, t + σ * s), hsegment s hs⟩ : M) ∈ range ι) :
    ∃ γ : ℝ → W, Continuous γ ∧
      ∀ s (hs : s ∈ Icc 0 r), ι (γ s) = (e ⟨(p, t + σ * s), hsegment s hs⟩ : M) := by
  let clamp : ℝ → Icc 0 r := projIcc 0 r hr.le
  let q : ℝ → O := fun s ↦ ⟨(p, t + σ * (clamp s : ℝ)), hsegment _ (clamp s).property⟩
  have hclamp : Continuous (fun s ↦ (clamp s : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hq : Continuous q :=
    (continuous_const.prodMk (continuous_const.add (continuous_const.mul hclamp))).subtype_mk _
  have hpre : ∀ s, ∃ w : W, ι w = (e (q s) : M) :=
    fun s ↦ himage _ (clamp s).property
  choose γ hγeq using hpre
  have hγ : Continuous γ := by
    apply hemb.isInducing.continuous_iff.mpr
    have heq : ι ∘ γ = fun s ↦ (e (q s) : M) := funext hγeq
    rw [heq]
    exact continuous_subtype_val.comp (e.continuous.comp hq)
  refine ⟨γ, hγ, ?_⟩
  intro s hs
  rw [hγeq]
  congr 2
  apply Subtype.ext
  change (p, t + σ * (projIcc 0 r hr.le s : ℝ)) = (p, t + σ * s)
  rw [projIcc_of_mem hr.le hs]

end DifferentialGeometry.Topology.Embedding
end
end
-- ====== end DifferentialGeometry/Topology/Embedding/ProductChartCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/InwardCurve.lean ======
section


noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

variable {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H' M]

theorem cylindricalChart.axial_chart (C : cylindricalChart J (M := M)) (z : C.domain) :
    C.axial (C.chart z : M) = (Real.sqrt C.scale)⁻¹ * (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2 := by
  change Subtype.val.extend _ _ (C.chart z : M) = _
  rw [Subtype.val_injective.extend_apply _ _ (C.chart z), C.chart.symm_apply_apply]

theorem cylindricalChart.exists_inward_affine_curve
    {W : Type*} [TopologicalSpace W]
    (C : cylindricalChart J (M := M)) (ι : W → M) (hemb : IsEmbedding ι)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t τ b r : ℝ)
    (hτ : τ = 1 ∨ τ = -1) (hr : 0 < r)
    (hsegment : ∀ s ∈ Icc 0 r, (p, t + τ * s) ∈ C.domain)
    (himage : ∀ s (hs : s ∈ Icc 0 r),
      (C.chart ⟨(p, t + τ * s), hsegment s hs⟩ : M) ∈ range ι) :
    ∃ γ : ℝ → W, Continuous γ ∧
      (∀ s (hs : s ∈ Icc 0 r),
        ι (γ s) = (C.chart ⟨(p, t + τ * s), hsegment s hs⟩ : M)) ∧
      (∀ᶠ s in 𝓝[≥] (0 : ℝ),
        τ * C.axial (ι (γ s)) + b =
          (τ * (Real.sqrt C.scale)⁻¹ * t + b) + (Real.sqrt C.scale)⁻¹ * s) ∧
      0 < (Real.sqrt C.scale)⁻¹ := by
  obtain ⟨γ, hγ, hγeq⟩ := DifferentialGeometry.Topology.Embedding.exists_curve_of_product_chart_segment
    C.domain C.target C.chart.toHomeomorph ι hemb p t τ r hr hsegment himage
  change ∀ s (hs : s ∈ Icc 0 r),
    ι (γ s) = (C.chart ⟨(p, t + τ * s), hsegment s hs⟩ : M) at hγeq
  refine ⟨γ, hγ, hγeq, ?_, inv_pos.mpr (Real.sqrt_pos.mpr C.scale_pos)⟩
  filter_upwards [Icc_mem_nhdsGE hr] with s hs
  rw [hγeq s hs, C.axial_chart]
  rcases hτ with rfl | rfl <;> dsimp only [Prod.snd] <;> ring

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/InwardCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ChartAxis.lean ======
section


noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Gradient DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Neck

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

def cylindricalChart.axialVector (C : cylindricalChart J (M := M)) (x : C.domain) :
    TangentSpace J (C.chart x : M) :=
  mfderiv J J (Subtype.val : C.target → M) (C.chart x)
    (Real.sqrt C.scale • mfderiv ((𝓡 2).prod 𝓘(ℝ)) J C.chart x (0, 1))

theorem cylindricalChart.mvfderiv_axial_axialVector
    (C : cylindricalChart J (M := M)) (x : C.domain) :
    mvfderiv J C.axial (C.chart x : M) (C.axialVector x) = 1 := by
  let q : C.domain → ℝ := fun y ↦ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2
  have hq : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ q :=
    contMDiff_snd.comp contMDiff_subtype_val
  let u : C.target → ℝ := fun y ↦ (Real.sqrt C.scale)⁻¹ * q (C.chart.symm y)
  have hu : ContMDiff J 𝓘(ℝ) ∞ u := contMDiff_const.mul (hq.comp C.chart.symm.contMDiff)
  change mvfderiv J (Subtype.val.extend u (fun _ ↦ 0)) (C.chart x : M)
    (mfderiv J J (Subtype.val : C.target → M) (C.chart x)
      (Real.sqrt C.scale • mfderiv ((𝓡 2).prod 𝓘(ℝ)) J C.chart x (0, 1))) = 1
  rw [mvfderiv_extend_from_open C.target u _ hu]
  let gS := scaleMetric 2 (by norm_num)
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  exact (mvfderiv_scaled_chart_coordinate C.chart q hq C.scale C.scale_pos x (0, 1)).trans
    ((restrictedCylinderAxis_inner gS C.domain x (0, 1)).symm.trans
      (restrictedCylinderAxis_unit gS C.domain x))

variable [FiniteDimensional ℝ F] [IsManifold J ∞ M] [T2Space M]

theorem cylindricalChart.axialVector_length_le_of_metric_close
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} (ε : ℝ) (hε : ε < 1) (hsmall : C.metricCloseOn g ε U)
    (x : C.domain) (hx : x ∈ U) :
    Real.sqrt (g.inner (C.chart x : M) (C.axialVector x) (C.axialVector x)) ≤
      Real.sqrt (1 + ε) := by
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gC := Diffeomorph.pullbackMetricCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  let gS := scaleMetric 2 (by norm_num)
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  let gRef := (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain
  have hb := (sqrt_inner_comparison_of_metric_difference gC gRef x ε hε
    (hsmall x hx 0 (by decide)) (0, 1)).2
  have hunit : gRef.inner x (0, 1) (0, 1) = 1 := restrictedCylinderAxis_unit gS C.domain x
  rw [hunit, Real.sqrt_one, mul_one] at hb
  have heq : g.inner (C.chart x : M) (C.axialVector x) (C.axialVector x) =
      gC.inner x (0, 1) (0, 1) := by
    let v : TangentSpace J (C.chart x) := mfderiv IC J C.chart x (0, 1)
    have hval : mfderiv J J (Subtype.val : C.target → M) (C.chart x)
        (Real.sqrt C.scale • v) = Real.sqrt C.scale • v := by
      rw [mfderiv_subtype_val]
      rfl
    change g.inner (C.chart x : M)
      (mfderiv J J (Subtype.val : C.target → M) (C.chart x) (Real.sqrt C.scale • v))
      (mfderiv J J (Subtype.val : C.target → M) (C.chart x) (Real.sqrt C.scale • v)) = _
    rw [hval]
    change (g.restrictOpen C.target).inner (C.chart x)
      (Real.sqrt C.scale • v) (Real.sqrt C.scale • v) = _
    have hs : (g.restrictOpen C.target).inner (C.chart x)
        (Real.sqrt C.scale • v) (Real.sqrt C.scale • v) =
        C.scale * (g.restrictOpen C.target).inner (C.chart x) v v := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt C.scale_pos.le]
    exact hs.trans (Diffeomorph.pullbackMetricCross_inner
      (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart x (0, 1) (0, 1)).symm
  rwa [heq]

theorem cylindricalChart.mvfderiv_axialVector_ne_zero_of_gradient_close
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} (ε : ℝ) (hε : ε < 1) (hsmall : C.metricCloseOn g ε U)
    (q : M → ℝ) (σ δ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hδ : δ * Real.sqrt (1 + ε) < 1) (x : C.domain) (hx : x ∈ U)
    (hgrad : Real.sqrt (g.inner (C.chart x : M)
      (DifferentialGeometry.Geometry.Operator.gradFun g q (C.chart x : M) -
        σ • DifferentialGeometry.Geometry.Operator.gradFun g C.axial (C.chart x : M))
      (DifferentialGeometry.Geometry.Operator.gradFun g q (C.chart x : M) -
        σ • DifferentialGeometry.Geometry.Operator.gradFun g C.axial (C.chart x : M))) ≤ δ) :
    mvfderiv J q (C.chart x : M) (C.axialVector x) ≠ 0 := by
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hgrad
  have h := abs_mvfderiv_signed_difference_le_gradient_norm g q C.axial σ
    (C.chart x : M) (C.axialVector x)
  have hb := h.trans (mul_le_mul hgrad
    (C.axialVector_length_le_of_metric_close g ε hε hsmall x hx)
    (Real.sqrt_nonneg _) hδ0)
  rw [C.mvfderiv_axial_axialVector, mul_one] at hb
  intro hz
  rw [hz, zero_sub, abs_neg] at hb
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hσabs] at hb
  exact (not_lt_of_ge hb) hδ

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ChartAxis.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/CrossSectionGraph.lean ======
section


noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Neck

private abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private instance : PathConnectedSpace S :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank] :
      1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3))) _ zero_le_one)

theorem cylindricalChart.transverse_full_cross_section_of_axial_derivative_ne_zero
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M]
    (C₀ C₁ : cylindricalChart J (M := M)) (t : ℝ)
    (hsection : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (p, t) ∈ C₀.domain)
    (htarget : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (C₀.chart ⟨(p, t), hsection p⟩ : M) ∈ C₁.target)
    (haxial : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let x := C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩
      mvfderiv J C₀.axial (C₁.chart x : M) (C₁.axialVector x) ≠ 0) :
    ∀ p, (0, 1) ∉ range (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ))
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)) p) := by
  let e₀ : S → M := fun p ↦ C₀.chart ⟨(p, t), hsection p⟩
  obtain ⟨he₀, -, -⟩ := contMDiff_injective_and_injective_mfderiv_of_product_chart_section
    C₀.domain C₀.target C₀.chart t hsection
  let f : S → C₁.target := fun p ↦ ⟨e₀ p, htarget p⟩
  have hf : ContMDiff (𝓡 2) J ∞ f := (ContMDiff.subtypeVal_comp_iff C₁.target f).mp he₀
  let ψ : S → C₁.domain := C₁.chart.symm ∘ f
  have hψ : ContMDiff (𝓡 2) IC ∞ ψ := C₁.chart.symm.contMDiff.comp hf
  let e : S → S × ℝ := fun p ↦ (ψ p : S × ℝ)
  let Φ : C₁.domain → M := fun x ↦ (C₁.chart x : M)
  have hΦ : ContMDiff IC J ∞ Φ := contMDiff_subtype_val.comp C₁.chart.contMDiff
  have hpoint (p : S) : Φ (ψ p) = e₀ p := by
    change (C₁.chart (C₁.chart.symm (f p)) : M) = e₀ p
    rw [C₁.chart.apply_symm_apply]
  have hax (p : S) : ContMDiffAt J 𝓘(ℝ) ∞ C₀.axial (e₀ p) := by
    let y : C₀.target := C₀.chart ⟨(p, t), hsection p⟩
    have hs : ContMDiff J 𝓘(ℝ) ∞ (fun y : C₀.target ↦ C₀.axial (y : M)) := by
      change ContMDiff J 𝓘(ℝ) ∞ (C₀.axial ∘ Subtype.val)
      unfold cylindricalChart.axial
      rw [Function.extend_comp Subtype.val_injective]
      exact contMDiff_const.mul
        (contMDiff_snd.comp (contMDiff_subtype_val.comp C₀.chart.symm.contMDiff))
    exact (contMDiffAt_subtype_iff (x := y)).mp (hs.contMDiffAt)
  have htransverse (p : S) : (0, 1) ∉ range (mfderiv (𝓡 2) IC e p) := by
    rintro ⟨z, hz⟩
    let w : TangentSpace IC (ψ p) := (0, 1)
    have hdψ : mfderiv (𝓡 2) IC ψ p z = w := by
      have hd := mfderiv_comp p
        ((contMDiff_subtype_val (I := IC) (n := ∞)).mdifferentiable (by decide) (ψ p))
        (hψ.mdifferentiable (by decide) p)
      rw [mfderiv_subtype_val] at hd
      have hv := DFunLike.congr_fun hd z
      change mfderiv (𝓡 2) IC e p z = mfderiv (𝓡 2) IC ψ p z at hv
      exact hv.symm.trans hz
    have hax' : MDifferentiableAt J 𝓘(ℝ) C₀.axial (Φ (ψ p)) := by
      rw [hpoint]
      exact (hax p).mdifferentiableAt (by decide)
    let q : C₁.domain → ℝ := C₀.axial ∘ Φ
    have hq : MDifferentiableAt IC 𝓘(ℝ) q (ψ p) :=
      hax'.comp (ψ p) (hΦ.mdifferentiable (by decide) (ψ p))
    have hconst : q ∘ ψ = fun _ : S ↦ (Real.sqrt C₀.scale)⁻¹ * t := by
      funext p
      change C₀.axial (Φ (ψ p)) = _
      rw [hpoint]
      exact C₀.axial_chart ⟨(p, t), hsection p⟩
    have hzero := mvfderiv_comp_apply p hq (hψ.mdifferentiable (by decide) p) z
    rw [hconst, mvfderiv_const] at hzero
    have hqw : mvfderiv IC q (ψ p) w = 0 := by
      rw [← hdψ]
      exact hzero.symm
    have hchain := mvfderiv_comp_apply (ψ p) hax'
      (hΦ.mdifferentiable (by decide) (ψ p)) w
    have hv : C₁.axialVector (ψ p) =
        Real.sqrt C₁.scale • mfderiv IC J Φ (ψ p) w := by
      have hd := mfderiv_comp (ψ p)
        ((contMDiff_subtype_val (I := J) (n := ∞)).mdifferentiable (by decide) (C₁.chart (ψ p)))
        (C₁.chart.contMDiff.mdifferentiable (by decide) (ψ p))
      have hdw := DFunLike.congr_fun hd w
      change mfderiv IC J Φ (ψ p) w =
        mfderiv J J (Subtype.val : C₁.target → M) (C₁.chart (ψ p))
          (mfderiv IC J C₁.chart (ψ p) w) at hdw
      change mfderiv J J (Subtype.val : C₁.target → M) (C₁.chart (ψ p))
        (Real.sqrt C₁.scale • mfderiv IC J C₁.chart (ψ p) w) = _
      exact (map_smul _ _ _).trans (congrArg (fun v ↦ Real.sqrt C₁.scale • v) hdw.symm)
    have hn := haxial p
    apply hn
    change mvfderiv J C₀.axial (Φ (ψ p)) (C₁.axialVector (ψ p)) = 0
    rw [hv, map_smul, smul_eq_mul]
    rw [← hchain, hqw, mul_zero]
  exact htransverse

theorem cylindricalChart.exists_graph_of_full_cross_section_and_gradient_close
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    (C₀ C₁ : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    (t : ℝ)
    (hsection : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (p, t) ∈ C₀.domain)
    (htarget : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (C₀.chart ⟨(p, t), hsection p⟩ : M) ∈ C₁.target)
    {U : Set C₁.domain} (ε : ℝ) (hε : ε < 1) (hsmall : C₁.metricCloseOn g ε U)
    (hU : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩ ∈ U)
    (σ c δ B : ℝ) (hσ : σ = 1 ∨ σ = -1) (hδ : δ * Real.sqrt (1 + ε) < 1)
    (hgrad : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let y : M := C₀.chart ⟨(p, t), hsection p⟩
      Real.sqrt (g.inner y (gradFun g C₀.axial y - σ • gradFun g C₁.axial y)
        (gradFun g C₀.axial y - σ • gradFun g C₁.axial y)) ≤ δ)
    (hvalue : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let y : M := C₀.chart ⟨(p, t), hsection p⟩
      |C₀.axial y - σ * C₁.axial y - c| ≤ B) :
    ∃ (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h ∧
      ∃ hmem : ∀ p, (p, h p) ∈ C₁.domain,
        (∀ p, (C₁.chart ⟨(p, h p), hmem p⟩ : M) =
          (C₀.chart ⟨(η p, t), hsection (η p)⟩ : M)) ∧
        ∀ p, |(Real.sqrt C₀.scale)⁻¹ * t - σ * ((Real.sqrt C₁.scale)⁻¹ * h p) - c| ≤ B := by
  have haxial (p : S) :
      let x := C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩
      mvfderiv J C₀.axial (C₁.chart x : M) (C₁.axialVector x) ≠ 0 :=
    C₁.mvfderiv_axialVector_ne_zero_of_gradient_close g ε hε hsmall C₀.axial
      σ δ hσ hδ _ (hU p) (by
        have heq : (C₁.chart (C₁.chart.symm
            ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩) : M) =
            (C₀.chart ⟨(p, t), hsection p⟩ : M) :=
          congrArg Subtype.val (C₁.chart.apply_symm_apply _)
        rw [heq]
        exact hgrad p)
  have htransverse := C₀.transverse_full_cross_section_of_axial_derivative_ne_zero
    C₁ t hsection htarget haxial
  obtain ⟨η, h, hh, hmem, heq⟩ := exists_diffeomorph_graph_of_product_chart_section
    C₀.domain C₁.domain C₀.target C₁.target C₀.chart C₁.chart t hsection htarget htransverse
  refine ⟨η, h, hh, hmem, heq, ?_⟩
  intro p
  have hb := hvalue (η p)
  dsimp only at hb
  have h₀ := C₀.axial_chart ⟨(η p, t), hsection (η p)⟩
  have h₁ := C₁.axial_chart ⟨(p, h p), hmem p⟩
  rw [heq p] at h₁
  rwa [h₀, h₁] at hb

theorem cylindricalChart.exists_smoothTwoSidedCollar_of_full_cross_section_of_metric_close
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (C₀ C₁ : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M) (t : ℝ)
    (hsection : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (p, t) ∈ C₀.domain)
    (htarget : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (C₀.chart ⟨(p, t), hsection p⟩ : M) ∈ C₁.target)
    {U₀ : Set C₀.domain} {U₁ : Set C₁.domain} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (ε : ℝ) (hε : ε < 1 / 1000000)
    (hsmall₀ : C₀.metricCloseOn g ε U₀) (hsmall₁ : C₁.metricCloseOn g ε U₁)
    (hinside₀ : ∀ p, (⟨(p, t), hsection p⟩ : C₀.domain) ∈ U₀)
    (hinside₁ : ∀ p,
      C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩ ∈ U₁)
    {r : ℝ} (hr : 0 < r) :
    ∃ (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ) ∞ a ∧
      ∃ hmem : ∀ p, (p, a p) ∈ C₁.domain,
        (∀ p, (C₁.chart ⟨(p, a p), hmem p⟩ : M) =
          (C₀.chart ⟨(η p, t), hsection (η p)⟩ : M)) ∧
        ∃ c : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) J
            (fun p ↦ (C₀.chart ⟨(p, t), hsection p⟩ : M)),
          c.radius < r ∧
          (∀ p s, s ∈ Icc (-c.radius) c.radius → (p, a p + s) ∈ C₁.domain) ∧
          ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
              DifferentialGeometry.Topology.symmetricOpenInterval c.radius,
            ∃ hp : (η.symm p.1, a (η.symm p.1) + (p.2 : ℝ)) ∈ C₁.domain,
              c.toFun p =
                (C₁.chart ⟨(η.symm p.1, a (η.symm p.1) + (p.2 : ℝ)), hp⟩ : M) := by
  have haxial (p : S) :
      let x := C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩
      mvfderiv J C₀.axial (C₁.chart x : M) (C₁.axialVector x) ≠ 0 := by
    let x := C₁.chart.symm ⟨(C₀.chart ⟨(p, t), hsection p⟩ : M), htarget p⟩
    have hpoint : (C₁.chart x : M) = (C₀.chart ⟨(p, t), hsection p⟩ : M) := by
      simp only [x, C₁.chart.apply_symm_apply]
    have hx₀ : (C₁.chart x : M) ∈ C₀.region U₀ := by
      rw [hpoint]
      exact ⟨_, ⟨_, hinside₀ p, rfl⟩, rfl⟩
    have hx₁ : (C₁.chart x : M) ∈ C₁.region U₁ :=
      ⟨_, ⟨x, hinside₁ p, rfl⟩, rfl⟩
    obtain ⟨σ, hσ, hgrad⟩ := C₀.exists_sign_axial_gradient_bound C₁ g hU₀ hU₁ ε ε
      (by linarith) (by linarith) hsmall₀ hsmall₁ hx₀ hx₁
    have heq : 184712 * (ε + ε) = 369424 * ε := by ring
    rw [heq] at hgrad
    have hδ0 : 0 ≤ 369424 * ε := (Real.sqrt_nonneg _).trans hgrad
    have hsqrt : Real.sqrt (1 + ε) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hδ : (369424 * ε) * Real.sqrt (1 + ε) < 1 :=
      (mul_le_mul_of_nonneg_left hsqrt hδ0).trans_lt (by linarith)
    exact C₁.mvfderiv_axialVector_ne_zero_of_gradient_close g ε (by linarith) hsmall₁
      C₀.axial σ (369424 * ε) hσ hδ x (hinside₁ p) hgrad
  exact exists_smoothTwoSidedCollar_of_transverse_product_chart_section
    C₀.domain C₁.domain C₀.target C₁.target C₀.chart C₁.chart t hsection htarget
    (C₀.transverse_full_cross_section_of_axial_derivative_ne_zero C₁ t hsection htarget haxial) hr

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/CrossSectionGraph.lean ======
