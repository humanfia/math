-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Involution/LocalLift.lean, DifferentialGeometry/Topology/Manifold/Involution/QuotientManifold.lean, DifferentialGeometry/Topology/Manifold/Involution/QuotientProjection.lean, DifferentialGeometry/Topology/ProjectiveSpace/CylinderQuotientSmoothModels.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Submission.DG.Topology.ProjectiveSpace.CylinderDiagonalQuotient

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Involution/LocalLift.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open scoped Topology Manifold ContDiff

theorem isLocalHomeomorph_of_free_two_point_fibres
    {X Q : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Q]
    (tau : X → X) (htau : Continuous tau) (hfree : ∀ x : X, tau x ≠ x)
    (pi : X → Q) (hpi : Continuous pi) (hopen : IsOpenMap pi)
    (hfibres : ∀ x y : X, pi x = pi y ↔ y = x ∨ y = tau x) :
    IsLocalHomeomorph pi := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, V, hU, hV, hx, htaux, hdisjoint⟩ := t2_separation (hfree x).symm
  let W : Set X := U ∩ tau ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage htau)
  refine ⟨W, hW.mem_nhds ⟨hx, htaux⟩, ?_⟩
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hpi.comp continuous_subtype_val) _ (hopen.comp hW.isOpenMap_subtype_val)
  intro p q hpq
  apply Subtype.ext
  rcases (hfibres p q).mp hpq with heq | heq
  · exact heq.symm
  · have hqV : (q : X) ∈ V := heq.symm ▸ p.2.2
    exact False.elim (Set.disjoint_left.mp hdisjoint q.2.1 hqV)

theorem continuousOn_eventuallyEq_or_of_two_separated_branches
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {U : Set X} (hU : IsOpen U) {f g h : X → Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hseparated : ∀ x ∈ U, g x ≠ h x)
    (hbranches : ∀ x ∈ U, f x = g x ∨ f x = h x)
    {x : X} (hx : x ∈ U) :
    f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] h := by
  have hfx := (hf x hx).continuousAt (hU.mem_nhds hx)
  have hgx := (hg x hx).continuousAt (hU.mem_nhds hx)
  have hhx := (hh x hx).continuousAt (hU.mem_nhds hx)
  rcases hbranches x hx with heq | heq
  · have hne : f x ≠ h x := by
      rw [heq]
      exact hseparated x hx
    have hnear := (hfx.ne_iff_eventually_ne hhx).mp hne
    left
    filter_upwards [hU.mem_nhds hx, hnear] with y hy hyne
    exact (hbranches y hy).resolve_right hyne
  · have hne : f x ≠ g x := by
      rw [heq]
      exact (hseparated x hx).symm
    have hnear := (hfx.ne_iff_eventually_ne hgx).mp hne
    right
    filter_upwards [hU.mem_nhds hx, hnear] with y hy hyne
    exact (hbranches y hy).resolve_left hyne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]

theorem contMDiffOn_of_two_separated_branches
    {U : Set M} (hU : IsOpen U) {f g h : M → N}
    (hf : ContinuousOn f U) (hg : ContMDiffOn I J ∞ g U)
    (hh : ContMDiffOn I J ∞ h U)
    (hseparated : ∀ x ∈ U, g x ≠ h x)
    (hbranches : ∀ x ∈ U, f x = g x ∨ f x = h x) :
    ContMDiffOn I J ∞ f U := by
  intro x hx
  rcases continuousOn_eventuallyEq_or_of_two_separated_branches hU
      hf hg.continuousOn hh.continuousOn hseparated hbranches hx with heq | heq
  · have hs : ContMDiffAt I J ∞ f x :=
      ((hg x hx).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq heq
    exact hs.contMDiffWithinAt
  · have hs : ContMDiffAt I J ∞ f x :=
      ((hh x hx).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq heq
    exact hs.contMDiffWithinAt

variable [T2Space M]

theorem contMDiffOn_of_eq_self_or_free_diffeomorph
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    {U : Set M} (hU : IsOpen U) {f : M → M} (hf : ContinuousOn f U)
    (hbranches : ∀ x ∈ U, f x = x ∨ f x = tau x) :
    ContMDiffOn I I ∞ f U :=
  contMDiffOn_of_two_separated_branches hU hf contMDiff_id.contMDiffOn
    tau.contMDiff.contMDiffOn (fun x _ => (hfree x).symm) hbranches

theorem involution_inverseLift_contMDiffOn
    {Q : Type*} [TopologicalSpace Q]
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q) (hpi : Continuous pi)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (e : OpenPartialHomeomorph Q M)
    (hsection : ∀ y ∈ e.source, pi (e y) = y) :
    ContMDiffOn I I ∞ (e ∘ pi) (pi ⁻¹' e.source) := by
  apply contMDiffOn_of_eq_self_or_free_diffeomorph tau hfree (e.open_source.preimage hpi)
  · exact e.continuousOn.comp hpi.continuousOn (fun _ hx => hx)
  · intro x hx
    exact (hfibres x (e (pi x))).mp (hsection (pi x) hx).symm

theorem involution_lift_transition_contMDiffOn
    {Q : Type*} [TopologicalSpace Q]
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (e e' : OpenPartialHomeomorph Q M)
    (he : (e.symm : M → Q) = pi) (he' : (e'.symm : M → Q) = pi) :
    ContMDiffOn I I ∞ (e.symm.trans e') (e.symm.trans e').source := by
  apply contMDiffOn_of_eq_self_or_free_diffeomorph tau hfree
    (e.symm.trans e').open_source (e.symm.trans e').continuousOn
  intro x hx
  have hx' : e.symm x ∈ e'.source := hx.2
  have hprojection : pi ((e.symm.trans e') x) = pi x := by
    change pi (e' (e.symm x)) = pi x
    calc
      pi (e' (e.symm x)) = e'.symm (e' (e.symm x)) :=
        congrFun he'.symm (e' (e.symm x))
      _ = e.symm x := e'.left_inv hx'
      _ = pi x := congrFun he x
  exact (hfibres x ((e.symm.trans e') x)).mp hprojection.symm

theorem involution_lift_transition_exists_partialDiffeomorph
    {Q : Type*} [TopologicalSpace Q]
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (e e' : OpenPartialHomeomorph Q M)
    (he : (e.symm : M → Q) = pi) (he' : (e'.symm : M → Q) = pi) :
    ∃ d : PartialDiffeomorph I I M M ∞,
      d.toOpenPartialHomeomorph = e.symm.trans e' := by
  let d : PartialDiffeomorph I I M M ∞ := {
    toPartialEquiv := (e.symm.trans e').toPartialEquiv
    open_source := (e.symm.trans e').open_source
    open_target := (e.symm.trans e').open_target
    contMDiffOn_toFun := involution_lift_transition_contMDiffOn tau hfree pi hfibres
      e e' he he'
    contMDiffOn_invFun := involution_lift_transition_contMDiffOn tau hfree pi hfibres
      e' e he' he }
  exact ⟨d, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Involution/LocalLift.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Involution/QuotientManifold.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Q : Type*} [TopologicalSpace Q]

private theorem involutionQuotient_chart_transition
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (e e' : OpenPartialHomeomorph Q M)
    (he : (e.symm : M → Q) = pi) (he' : (e'.symm : M → Q) = pi)
    (a b : M) :
    ContMDiffOn I I ∞ ((e.trans (chartAt H a)).symm.trans (e'.trans (chartAt H b)))
      ((e.trans (chartAt H a)).symm.trans (e'.trans (chartAt H b))).source := by
  intro z hz
  change (z ∈ (chartAt H a).target ∧ (chartAt H a).symm z ∈ e.target) ∧
    (e.symm ((chartAt H a).symm z) ∈ e'.source ∧
      e' (e.symm ((chartAt H a).symm z)) ∈ (chartAt H b).source) at hz
  have hza : ContMDiffAt I I ∞ (chartAt H a).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz.1.1
  have hzlift : (chartAt H a).symm z ∈ (e.symm.trans e').source := ⟨hz.1.2, hz.2.1⟩
  have hzl : ContMDiffAt I I ∞ (e.symm.trans e') ((chartAt H a).symm z) :=
    ((involution_lift_transition_contMDiffOn tau hfree pi hfibres e e' he he')
      _ hzlift).contMDiffAt ((e.symm.trans e').open_source.mem_nhds hzlift)
  have hzb : ContMDiffAt I I ∞ (chartAt H b)
      ((e.symm.trans e') ((chartAt H a).symm z)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hz.2.2
  exact (hzb.comp z (hzl.comp z hza)).contMDiffWithinAt

theorem involutionQuotient_isManifold_of_rightInverse
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (g : Q → M) (hg : Function.RightInverse g pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
    IsManifold I ∞ Q := by
  let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
  refine { compatible := ?_ }
  rintro c c' ⟨q, rfl⟩ ⟨q', rfl⟩
  let e := hlocal.localInverseAt (g q)
  let e' := hlocal.localInverseAt (g q')
  have he : (e.symm : M → Q) = pi := hlocal.localInverseAt_symm (g q)
  have he' : (e'.symm : M → Q) = pi := hlocal.localInverseAt_symm (g q')
  let f := (e.trans (chartAt H (g q))).symm.trans (e'.trans (chartAt H (g q')))
  have hforward : ContMDiffOn I I ∞ f f.source :=
    involutionQuotient_chart_transition tau hfree pi hfibres e e' he he' (g q) (g q')
  have hbackward : ContMDiffOn I I ∞ f.symm f.target :=
    involutionQuotient_chart_transition tau hfree pi hfibres e' e he' he (g q') (g q)
  have hmaximal := f.mem_maximalAtlas_of_contMDiffOn hforward hbackward
  have hcompatible := (contDiffGroupoid ∞ I).compatible_of_mem_maximalAtlas
    (contDiffGroupoid ∞ I).id_mem_maximalAtlas hmaximal
  simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using
    hcompatible

theorem involutionQuotient_isManifold
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (hsurjective : Function.Surjective pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpace hsurjective
    IsManifold I ∞ Q :=
  involutionQuotient_isManifold_of_rightInverse tau hfree pi hfibres hlocal
    hsurjective.hasRightInverse.choose hsurjective.hasRightInverse.choose_spec

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Involution/QuotientManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Involution/QuotientProjection.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Q : Type*} [TopologicalSpace Q]

private theorem involutionQuotient_projection_smooth
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (g : Q → M) (hg : Function.RightInverse g pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
    ContMDiff I I ∞ pi := by
  let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
  let _ : IsManifold I ∞ Q :=
    involutionQuotient_isManifold_of_rightInverse tau hfree pi hfibres hlocal g hg
  change ContMDiff I I ∞ pi
  intro x
  let q := pi x
  let a := g q
  let e := hlocal.localInverseAt a
  let c := chartAt H q
  have hga : pi a = q := hg q
  have heq : e q = a := by
    simpa only [hga] using (hlocal.localInverseAt_apply_self (x := a))
  have he_source : q ∈ e.source := by
    simpa only [hga] using (hlocal.apply_self_mem_localInverseAt_source (x := a))
  have hlift : ContMDiffAt I I ∞ (e ∘ pi) x :=
    (involution_inverseLift_contMDiffOn tau hfree pi hlocal.continuous hfibres e
      (fun _ hy => hlocal.apply_localInverseAt_of_mem hy)).contMDiffAt
        ((e.open_source.preimage hlocal.continuous).mem_nhds he_source)
  have ha_chart : e q ∈ (chartAt H a).source := by
    rw [heq]
    exact mem_chart_source H a
  have hchart : ContMDiffAt I I ∞ (chartAt H a) (e q) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) ha_chart
  have hcoordinate : ContMDiffAt I I ∞ (c ∘ pi) x := by
    change ContMDiffAt I I ∞ ((chartAt H a) ∘ (e ∘ pi)) x
    exact hchart.comp x hlift
  have hinverse : ContMDiffAt I I ∞ c.symm (c q) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)
      (mem_chart_target H q)
  apply (hinverse.comp x hcoordinate).congr_of_eventuallyEq
  filter_upwards [hlocal.continuous.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source H q))] with y hy
  exact (c.left_inv hy).symm

private theorem involutionQuotient_localInverse_smooth
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (g : Q → M) (hg : Function.RightInverse g pi)
    (sigma : OpenPartialHomeomorph Q M) (hsigma : (sigma.symm : M → Q) = pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
    ContMDiffOn I I ∞ sigma sigma.source := by
  let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
  let _ : IsManifold I ∞ Q :=
    involutionQuotient_isManifold_of_rightInverse tau hfree pi hfibres hlocal g hg
  change ContMDiffOn I I ∞ sigma sigma.source
  intro q hq
  let a := g q
  let e := hlocal.localInverseAt a
  let c := chartAt H q
  have hga : pi a = q := hg q
  have heq : e q = a := by
    simpa only [hga] using (hlocal.localInverseAt_apply_self (x := a))
  have hsection : ∀ y ∈ sigma.source, pi (sigma y) = y := by
    intro y hy
    rw [← hsigma]
    exact sigma.left_inv hy
  have ha : a ∈ pi ⁻¹' sigma.source := by
    change pi a ∈ sigma.source
    rw [hga]
    exact hq
  have hlift : ContMDiffAt I I ∞ (sigma ∘ pi) a :=
    (involution_inverseLift_contMDiffOn tau hfree pi hlocal.continuous hfibres
      sigma hsection).contMDiffAt
        ((sigma.open_source.preimage hlocal.continuous).mem_nhds ha)
  have htarget : c q ∈ (chartAt H a).target := by
    change (chartAt H a) (e q) ∈ (chartAt H a).target
    rw [heq]
    exact mem_chart_target H a
  have hinverse_value : (chartAt H a).symm (c q) = a := by
    change (chartAt H a).symm ((chartAt H a) (e q)) = a
    rw [heq]
    exact (chartAt H a).left_inv (mem_chart_source H a)
  have hinverse : ContMDiffAt I I ∞ (chartAt H a).symm (c q) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) htarget
  have hchart : ContMDiffAt I I ∞ c q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)
      (mem_chart_source H q)
  have hlift' : ContMDiffAt I I ∞ (sigma ∘ pi) ((chartAt H a).symm (c q)) := by
    rw [hinverse_value]
    exact hlift
  have hsmooth : ContMDiffAt I I ∞ sigma q := by
    apply (hlift'.comp q (hinverse.comp q hchart)).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds (mem_chart_source H q)] with y hy
    change y ∈ e.source ∧ e y ∈ (chartAt H a).source at hy
    change sigma y = sigma (pi ((chartAt H a).symm ((chartAt H a) (e y))))
    rw [(chartAt H a).left_inv hy.2, hlocal.apply_localInverseAt_of_mem hy.1]
  exact hsmooth.contMDiffWithinAt

theorem involutionQuotient_projection_isLocalDiffeomorph_of_rightInverse
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (g : Q → M) (hg : Function.RightInverse g pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
    IsLocalDiffeomorph I I ∞ pi := by
  let _ : ChartedSpace H Q := hlocal.chartedSpaceOfRightInverse hg
  change IsLocalDiffeomorph I I ∞ pi
  have hprojection : ContMDiff I I ∞ pi :=
    involutionQuotient_projection_smooth tau hfree pi hfibres hlocal g hg
  intro x
  let e := hlocal.localInverseAt x
  have he : (e.symm : M → Q) = pi := hlocal.localInverseAt_symm x
  let d : PartialDiffeomorph I I M Q ∞ := {
    toPartialEquiv := e.symm.toPartialEquiv
    open_source := e.open_target
    open_target := e.open_source
    contMDiffOn_toFun := by
      change ContMDiffOn I I ∞ e.symm e.target
      rw [he]
      exact hprojection.contMDiffOn
    contMDiffOn_invFun :=
      involutionQuotient_localInverse_smooth tau hfree pi hfibres hlocal g hg e he }
  refine ⟨d, hlocal.self_mem_localInverseAt_target, ?_⟩
  intro y _
  exact (congrFun he y).symm

theorem involutionQuotient_projection_isLocalDiffeomorph
    (tau : M ≃ₘ⟮I, I⟯ M) (hfree : ∀ x : M, tau x ≠ x)
    (pi : M → Q)
    (hfibres : ∀ x y : M, pi x = pi y ↔ y = x ∨ y = tau x)
    (hlocal : IsLocalHomeomorph pi) (hsurjective : Function.Surjective pi) :
    let _ : ChartedSpace H Q := hlocal.chartedSpace hsurjective
    IsLocalDiffeomorph I I ∞ pi :=
  involutionQuotient_projection_isLocalDiffeomorph_of_rightInverse tau hfree pi hfibres hlocal
    hsurjective.hasRightInverse.choose hsurjective.hasRightInverse.choose_spec

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Involution/QuotientProjection.lean ======

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/CylinderQuotientSmoothModels.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Manifold
open scoped ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "SphereI" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)

private local instance cylinderQuotientSmoothDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

def sphereAntipodalDiffeomorph : SphereTwo ≃ₘ⟮SphereI, SphereI⟯ SphereTwo where
  toEquiv := {
    toFun := fun x => -x
    invFun := fun x => -x
    left_inv := neg_neg
    right_inv := neg_neg }
  contMDiff_toFun := contMDiff_neg_sphere (n := 2) (m := ∞)
  contMDiff_invFun := contMDiff_neg_sphere (n := 2) (m := ∞)

theorem sphereAntipodalDiffeomorph_ne_self (x : SphereTwo) :
    sphereAntipodalDiffeomorph x ≠ x := by
  intro h
  have hzero : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    have hi := congrArg (fun y : SphereTwo => (y : EuclideanSpace ℝ (Fin 3)) i) h
    change -(x : EuclideanSpace ℝ (Fin 3)) i = (x : EuclideanSpace ℝ (Fin 3)) i at hi
    change (x : EuclideanSpace ℝ (Fin 3)) i = 0
    linarith
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

abbrev cylinderDiagonalDiffeomorph : Cylinder ≃ₘ⟮CylinderI, CylinderI⟯ Cylinder :=
  Geometry.cylinderDiagonalDiffeomorph

theorem cylinderDiagonalDiffeomorph_ne_self (p : Cylinder) :
    cylinderDiagonalDiffeomorph p ≠ p :=
  Geometry.cylinderDiagonalDiffeomorph_fixed_point_free p

private theorem twoPointQuotient_t2Space
    {X Q : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Q]
    (tau : X → X) (htau : Continuous tau) (pi : X → Q)
    (hlocal : IsLocalHomeomorph pi) (hsurj : Function.Surjective pi)
    (hfibres : ∀ x y : X, pi x = pi y ↔ y = x ∨ y = tau x) : T2Space Q := by
  have hopen : IsOpenQuotientMap pi := ⟨hsurj, hlocal.continuous, hlocal.isOpenMap⟩
  apply (t2Space_iff_of_isOpenQuotientMap hopen).mpr
  have hrel : {p : X × X | pi p.1 = pi p.2} =
      {p : X × X | p.2 = p.1} ∪ {p : X × X | p.2 = tau p.1} := by
    ext p
    exact hfibres p.1 p.2
  rw [hrel]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (htau.comp continuous_fst))

namespace SphereAntipodalQuotient

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  isLocalHomeomorph_of_free_two_point_fibres sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph.continuous sphereAntipodalDiffeomorph_ne_self
    proj continuous_proj isOpenMap_proj proj_eq_iff

instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) SphereAntipodalQuotient :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

instance instIsManifold : IsManifold SphereI ∞ SphereAntipodalQuotient :=
  involutionQuotient_isManifold sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph_ne_self proj proj_eq_iff isLocalHomeomorph_proj surjective_proj

instance instT2Space : T2Space SphereAntipodalQuotient :=
  twoPointQuotient_t2Space sphereAntipodalDiffeomorph sphereAntipodalDiffeomorph.continuous
    proj isLocalHomeomorph_proj surjective_proj proj_eq_iff

theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph SphereI SphereI ∞ proj :=
  involutionQuotient_projection_isLocalDiffeomorph sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph_ne_self proj proj_eq_iff isLocalHomeomorph_proj surjective_proj

end SphereAntipodalQuotient

namespace CylinderDiagonalQuotient

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.isLocalHomeomorph

theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph CylinderI CylinderI ∞ proj :=
  Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph

end CylinderDiagonalQuotient

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/CylinderQuotientSmoothModels.lean ======
