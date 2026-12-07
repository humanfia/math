-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/AddCircle/VectorField.lean, DifferentialGeometry/Topology/Manifold/AddCircle/PeriodicExtension.lean, DifferentialGeometry/Topology/Manifold/Diffeomorph/InverseFamily.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/CenteredInterval.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/Periodicity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Topology.Manifold.AddCircle.Descent
import Submission.DG.Topology.Manifold.IntervalExtension
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import Submission.DG.Analysis.ODE.TimeDependentFlow.BoundaryExtension.ClosedInterval
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CalculusGeometry
import Mathlib.Topology.UniformSpace.UniformConvergence
import Submission.DG.Analysis.ODE.TimeDependentFlow.AddCircleLift
import Submission.DG.Topology.Manifold.AddCircle.LocalLift
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Reparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/AddCircle/VectorField.lean ======
section


noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace AddCircle

theorem contMDiff_periodic_lift_family {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hper : ∀ t, Function.Periodic (fun x => β (t, x)) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => (hper p.1).lift p.2) := by
  rw [← contMDiffOn_univ, ← Set.univ_prod_univ]
  apply contMDiffOn_of_comp_coe
  change ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ β (univ ×ˢ univ)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hβ.contMDiff.contMDiffOn

theorem contMDiff_parameterTangent_smul {β : ℝ × AddCircle (1 : ℝ) → ℝ}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ β) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        (⟨p.2, β p • parameterTangent p.2⟩ : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))) := by
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        (⟨p.2, parameterTangent p.2⟩ : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))) :=
    contMDiff_parameterTangent.comp contMDiff_snd
  intro p₀
  have hVat := hV p₀
  rw [Bundle.contMDiffAt_totalSpace] at hVat ⊢
  refine ⟨hVat.1, ?_⟩
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : AddCircle (1 : ℝ) → Type) p₀.2
  have hfib := (hβ p₀).smul hVat.2
  have hmem : e.baseSet ∈ 𝓝 p₀.2 :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀.2)
  refine hfib.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hmem] with p hp
  exact (e.linear ℝ hp).2 (β p) (parameterTangent p.2)

end AddCircle
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/AddCircle/VectorField.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AddCircle/PeriodicExtension.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace AddCircle

theorem exists_contMDiff_extension_of_periodic
    {a b : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
      (Icc a b ×ˢ (univ : Set ℝ)))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (β t) 1) :
    ∃ γ : ℝ × AddCircle (1 : ℝ) → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ γ ∧
        ∀ t ∈ Icc a b, ∀ x : ℝ, γ (t, (x : AddCircle (1 : ℝ))) = β t x := by
  classical
  let β₀ : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc a b then β t x else 0
  have hp₀ : ∀ t, Function.Periodic (β₀ t) 1 := by
    intro t x
    dsimp only [β₀]
    by_cases ht : t ∈ Icc a b
    · simp only [ite_eq_left ht]
      exact hper t ht x
    · simp only [ite_eq_right ht]
  let f : ℝ × AddCircle (1 : ℝ) → ℝ := fun p => (hp₀ p.1).lift p.2
  have hcoe (t x : ℝ) : f (t, (x : AddCircle (1 : ℝ))) = β₀ t x := rfl
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f
      (Icc a b ×ˢ (univ : Set (AddCircle (1 : ℝ)))) := by
    apply contMDiffOn_of_comp_coe
    have heq : EqOn (fun p : ℝ × ℝ => f (p.1, (p.2 : AddCircle (1 : ℝ))))
        (fun p => β p.1 p.2) (Icc a b ×ˢ (univ : Set ℝ)) := by
      intro p hp
      change f (p.1, (p.2 : AddCircle (1 : ℝ))) = β p.1 p.2
      rw [hcoe]
      exact ite_eq_left hp.1
    have hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (p.1, (p.2 : AddCircle (1 : ℝ))))
        (Icc a b ×ˢ (univ : Set ℝ)) := hβ.congr heq
    rw [← contMDiffOn_iff_contDiffOn, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod] at hh
    exact hh
  obtain ⟨γ, hγ, hγf⟩ := Manifold.exists_contMDiff_extension_Icc hf
  refine ⟨γ, hγ, ?_⟩
  intro t ht x
  rw [hγf ⟨ht, mem_univ _⟩, hcoe]
  exact ite_eq_left ht

end AddCircle
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/AddCircle/PeriodicExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Diffeomorph/InverseFamily.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isLocalDiffeomorphOn_diffeomorph_family
    (Ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) {U : Set ℝ} (hU : IsOpen U)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Ψ q.1 q.2) (U ×ˢ univ)) :
    IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, Ψ q.1 q.2)) (U ×ˢ univ) := by
  let F : ℝ × M → ℝ × M := fun q => (q.1, Ψ q.1 q.2)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ F
      (U ×ˢ univ) := contMDiffOn_fst.prodMk hΨ
  apply hF.isLocalDiffeomorphOn_of_isInvertible_mfderiv (hU.prod isOpen_univ) (by simp)
  intro p hp
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I
      (fun q : ℝ × M => Ψ q.1 q.2) p :=
    (hΨ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).mdifferentiableAt (by simp)
  let A := (Ψ p.1).mfderivToContinuousLinearEquiv (by simp) p.2
  let B := mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Ψ s p.2) p.1
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd A B
  refine ⟨L, ?_⟩
  ext v
  rw [mfderiv_prodMk mdifferentiableAt_fst hd, mfderiv_fst]
  change (v.1, A v.2 + B v.1) = (v.1, mfderiv (𝓘(ℝ, ℝ).prod I) I
    (fun q : ℝ × M => Ψ q.1 q.2) p v)
  congr 1
  rw [mfderiv_prod_eq_add_apply hd, add_comm]
  rfl

theorem contMDiffOn_diffeomorph_family_symm
    (Ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) {U : Set ℝ} (hU : IsOpen U)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Ψ q.1 q.2) (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Ψ q.1).symm q.2) (U ×ˢ univ) := by
  let F : ℝ × M → ℝ × M := fun q => (q.1, Ψ q.1 q.2)
  let G : ℝ × M → ℝ × M := fun q => (q.1, (Ψ q.1).symm q.2)
  have hlocal := isLocalDiffeomorphOn_diffeomorph_family Ψ hU hΨ
  have hinj : Function.Injective F := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    have hst : s = t := congrArg Prod.fst h
    subst t
    have hxy : Ψ s x = Ψ s y := congrArg Prod.snd h
    exact Prod.ext rfl ((Ψ s).injective hxy)
  have hFG : ∀ q, F (G q) = q := by
    rintro ⟨s, x⟩
    exact Prod.ext rfl ((Ψ s).apply_symm_apply x)
  intro q hq
  have hGq : G q ∈ U ×ˢ (univ : Set M) := ⟨hq.1, mem_univ _⟩
  let hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ F (G q) :=
    hlocal ⟨G q, hGq⟩
  have hsource : q ∈ hloc.localInverse.source := by
    simpa only [hFG q] using hloc.localInverse_mem_source
  have heq : G =ᶠ[𝓝 q] hloc.localInverse := by
    filter_upwards [hloc.localInverse_open_source.mem_nhds hsource] with r hr
    apply hinj
    rw [hFG r, hloc.localInverse_right_inv hr]
  have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      hloc.localInverse q := by
    simpa only [hFG q] using hloc.contMDiffAt_localInverse
  exact (contMDiffAt_snd.comp q (hi.congr_of_eventuallyEq heq)).contMDiffWithinAt

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Diffeomorph/InverseFamily.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/CenteredInterval.lean ======
section


noncomputable section
open Set Function Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

theorem exists_diffeomorph_flow_on_centered_interval
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (t₀ T : ℝ) (hT : 0 < T) :
    ∃ Φ : ℝ → (M ≃ₘ⟮I, I⟯ M),
      (∀ x, Φ t₀ x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)
        (Ioo (t₀ - T) (t₀ + T) ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Φ q.1).symm q.2)
        (Ioo (t₀ - T) (t₀ + T) ×ˢ univ) ∧
      (∀ t ∈ Ioo (t₀ - T) (t₀ + T), ∀ x,
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x)))) := by
  classical
  let a := t₀ - T - 1
  let Y : ℝ → ∀ x : M, TangentSpace I x := fun s x => X (s + a) x
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) :=
    hX.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  obtain ⟨F, G, lo, hi, hlo, hhi, hF0, hFsm, hFode, hGsm, hGF, hFG⟩ :=
    global_flow_with_reverse_on_closed_interval_of_closed_manifold Y hY (2 * T + 2) (by linarith)
  have hslice (s : ℝ) (hs : s ∈ Ioo 0 hi) : ContMDiff I I ∞ (F s) := by
    intro x
    have hat := hFsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (s, x) ∈ Ioo lo hi ×ˢ (univ : Set M) from
        ⟨⟨lt_trans hlo hs.1, hs.2⟩, mem_univ _⟩))
    exact hat.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  let D : ℝ → (M ≃ₘ⟮I, I⟯ M) := fun s => if hs : s ∈ Ioo 0 hi then
    { toEquiv := {
        toFun := F s
        invFun := G s
        left_inv := hGF s ⟨hs.1.le, hs.2⟩
        right_inv := hFG s ⟨hs.1.le, hs.2⟩ }
      contMDiff_toFun := hslice s hs
      contMDiff_invFun := hGsm s hs.1 hs.2 }
    else Diffeomorph.refl I M ∞
  have hD (s : ℝ) (hs : s ∈ Ioo 0 hi) (x : M) : D s x = F s x := by
    simp only [D, dite_eq_left hs]
    rfl
  have hDsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => D q.1 q.2) (Ioo 0 hi ×ˢ univ) := by
    apply (hFsm.mono (prod_mono (Ioo_subset_Ioo hlo.le le_rfl) (subset_refl _))).congr
    intro q hq
    exact hD q.1 hq.1 q.2
  have hcenter : t₀ - a ∈ Ioo 0 hi := by
    dsimp [a]
    constructor <;> linarith
  let Φ : ℝ → (M ≃ₘ⟮I, I⟯ M) := fun t => (D (t₀ - a)).symm.trans (D (t - a))
  have htime (t : ℝ) (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) : t - a ∈ Ioo 0 hi := by
    dsimp [a]
    constructor <;> linarith [ht.1, ht.2]
  have hΦsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Φ q.1 q.2) (Ioo (t₀ - T) (t₀ + T) ×ˢ univ) := by
    have hparam : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1 - a, (D (t₀ - a)).symm q.2)) := by
      apply ContMDiff.prodMk
      · change ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => q.1 - a)
        have hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (Prod.fst + fun _ : ℝ × M => -a) := contMDiff_fst.add contMDiff_const
        exact hh.congr (fun _ => by rfl)
      · exact (D (t₀ - a)).symm.contMDiff.comp contMDiff_snd
    exact hDsm.comp hparam.contMDiffOn
      (fun q hq => ⟨htime q.1 hq.1, mem_univ _⟩)
  refine ⟨Φ, ?_, hΦsm,
    DifferentialGeometry.Topology.Manifold.contMDiffOn_diffeomorph_family_symm Φ isOpen_Ioo hΦsm, ?_⟩
  · intro x
    exact (D (t₀ - a)).apply_symm_apply x
  · intro t ht x
    let y := (D (t₀ - a)).symm x
    have hs := htime t ht
    have hode := hFode (t - a) ⟨lt_trans hlo hs.1, hs.2⟩ y
    have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - a) t
        (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id t).sub_const a).hasMFDerivAt
    have hcomp := hode.comp t hshift
    have heq : (fun s : ℝ => Φ s x) =ᶠ[𝓝 t] fun s => F (s - a) y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hD (s - a) (htime s hs) y
    have hv : Y (t - a) (F (t - a) y) = X t (Φ t x) := by
      rw [show Φ t x = F (t - a) y from hD (t - a) hs y]
      simp only [Y, sub_add_cancel]
    rw [hv] at hcomp
    have hresult := hcomp.congr_of_eventuallyEq heq
    exact hresult.congr_mfderiv (by rfl)

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/CenteredInterval.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/Periodicity.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem velocity_add_period (c : CurveMap M) (J : Set ℝ) (t x : ℝ) :
    c.velocity (I := I) J (x + 1) t = c.velocity (I := I) J x t := by
  have hfun : c.lift (x + 1) = c.lift x := by
    funext s
    exact c.lift_add_period s x
  exact congrArg (fun f : ℝ → M => mfderivWithin 𝓘(ℝ, ℝ) I f J t (1 : ℝ)) hfun

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem curvatureVector_add_period (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.curvatureVector g (x + 1) t = c.curvatureVector g x t := by
  have hγ : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z => c.lift z t) y :=
    fun y => (contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)).mdifferentiableAt (by norm_num)
  have hs : c.speed g (x + 1) t = c.speed g x t :=
    c.speed_add_period g t x (hγ (x + 1))
  have hD : c.Dx g (c.unitTangent g) (x + 1) t = c.Dx g (c.unitTangent g) x t :=
    c.Dx_add_period g t x (c.unitTangent g)
      (fun y => c.unitTangent_add_period g t y (hγ (y + 1)))
      (c.unitTangent_contMDiff g J hc hi t ht) (hγ (x + 1))
  change (c.speed g (x + 1) t)⁻¹ • c.Dx g (c.unitTangent g) (x + 1) t =
    (c.speed g x t)⁻¹ • c.Dx g (c.unitTangent g) x t
  rw [hs, hD]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/Periodicity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalization.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem IsGeometricSolutionOn.tangent_periodic {g : ℝ → SmoothRiemannianMetric I M}
    {c : CurveMap M} {J : Set ℝ} {α : ℝ → ℝ → ℝ}
    (hc : c.IsGeometricSolutionOn g J α) {t : ℝ} (ht : t ∈ J) :
    Function.Periodic (fun x => α x t) 1 := by
  intro x
  have hγ := (contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc.smooth t ht)).mdifferentiableAt (x := x + 1)
    (by norm_num)
  have hT : c.unitTangent g x t ≠ 0 :=
    smul_ne_zero (inv_ne_zero (c.speed_pos g hc.immersed x t ht).ne') (hc.immersed x t ht)
  apply smul_left_injective ℝ hT
  have h := hc.equation (x + 1) t ht
  rw [c.velocity_add_period J t x, c.curvatureVector_add_period g J hc.smooth hc.immersed t ht x,
    c.unitTangent_add_period g t x hγ, hc.equation x t ht] at h
  change (c.curvatureVector g x t : E) + α x t • c.unitTangent g x t =
    c.curvatureVector g x t + α (x + 1) t • c.unitTangent g x t at h
  exact (add_left_cancel h).symm

omit [I.Boundaryless] in
theorem IsGeometricSolutionOn.neg_tangent_div_speed_periodic
    {g : ℝ → SmoothRiemannianMetric I M} {c : CurveMap M} {J : Set ℝ}
    {α : ℝ → ℝ → ℝ} (hc : c.IsGeometricSolutionOn g J α) {t : ℝ} (ht : t ∈ J) :
    Function.Periodic (fun x => -(α x t / c.speed g x t)) 1 := by
  intro x
  have hγ := (contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc.smooth t ht)).mdifferentiableAt (x := x + 1)
    (by norm_num)
  change -(α (x + 1) t / c.speed g (x + 1) t) = -(α x t / c.speed g x t)
  have hα : α (x + 1) t = α x t := hc.tangent_periodic ht x
  rw [hα, c.speed_add_period g t x hγ]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
theorem CurveMap.IsGeometricSolutionOn.exists_diffeomorph_flow_isSolutionOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ D.regular)
    {c : CurveMap M} {α : ℝ → ℝ → ℝ}
    (hc : c.IsGeometricSolutionOn g (Icc a b) α) :
    ∃ (βcircle : ℝ → AddCircle (1 : ℝ) → ℝ)
      (F : ℝ → (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ))),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry βcircle) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ,
        βcircle t (x : AddCircle (1 : ℝ)) = -(α x t) / c.speed g x t) ∧
      (∀ z, F a z = z) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × AddCircle (1 : ℝ) => F q.1 q.2) (Icc a b ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × AddCircle (1 : ℝ) => (F q.1).symm q.2) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ z,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => F s z) (Icc a b) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (βcircle t (F t z) • AddCircle.parameterTangent (F t z)))) ∧
      CurveMap.IsSolutionOn (I := I) (fun z t => c (F t z) t) g (Icc a b) := by
  let β : ℝ → ℝ → ℝ := fun t x => -(α x t / c.speed g x t)
  have hspeed := CurveMap.Field.smoothOn_speed g hG hJ c hc.smooth hc.immersed
  have hβraw : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => -(α p.1 p.2 / c.speed g p.1 p.2))
      (univ ×ˢ Icc a b) :=
    (hc.tangentSmooth.div hspeed (fun p hp => (c.speed_pos g hc.immersed p.1 p.2 hp.2).ne')).neg
  have hβ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2) (Icc a b ×ˢ univ) := by
    exact hβraw.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp => ⟨hp.2, hp.1⟩)
  have hper : ∀ t ∈ Icc a b, Function.Periodic (β t) 1 :=
    fun t ht => hc.neg_tangent_div_speed_periodic ht
  obtain ⟨γ, hγ, hγeq⟩ := AddCircle.exists_contMDiff_extension_of_periodic hβ hper
  let X : ℝ → ∀ z : AddCircle (1 : ℝ), TangentSpace 𝓘(ℝ, ℝ) z :=
    fun t z => γ (t, z) • AddCircle.parameterTangent z
  have hX := AddCircle.contMDiff_parameterTangent_smul hγ
  obtain ⟨F, hF0, hFsm, hGsm, hFode⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_diffeomorph_flow_on_centered_interval X hX a
      (b - a + 1) (by linarith)
  have hsub : Icc a b ⊆ Ioo (a - (b - a + 1)) (a + (b - a + 1)) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨(fun t z => γ (t, z)), F, hγ, ?_, hF0,
    hFsm.mono (prod_mono hsub (subset_refl _)),
    hGsm.mono (prod_mono hsub (subset_refl _)), ?_, ?_⟩
  · intro t ht x
    simpa only [β, neg_div] using hγeq t ht x
  · intro t ht z
    exact (hFode t (hsub ht) z).hasMFDerivWithinAt (s := Icc a b)
  · let φ : CircleReparametrization (Icc a b) :=
      CircleReparametrization.ofContMDiffOn (fun t => (F t).toHomeomorph)
        (hFsm.mono (prod_mono hsub (subset_refl _)))
        (hGsm.mono (prod_mono hsub (subset_refl _)))
    apply hc.isSolutionOn_reparam_of_local_lifts φ (uniqueDiffOn_Icc hab)
    intro x t ht
    obtain ⟨l, hl, hleq⟩ := φ.smooth x t ht
    refine ⟨l, hl, hleq, ?_⟩
    have htime : (fun s => (l (x, s) : AddCircle (1 : ℝ))) =ᶠ[𝓝[Icc a b] t]
        fun s => F s (x : AddCircle (1 : ℝ)) := by
      have hi : Continuous (fun s : ℝ => (x, s)) := continuous_const.prodMk continuous_id
      have hm : MapsTo (fun s : ℝ => (x, s)) (Icc a b) (univ ×ˢ Icc a b) :=
        fun s hs => ⟨mem_univ _, hs⟩
      exact (hi.continuousWithinAt.tendsto_nhdsWithin hm).eventually hleq
    have hlt : (l (x, t) : AddCircle (1 : ℝ)) = F t (x : AddCircle (1 : ℝ)) :=
      htime.eq_of_nhdsWithin ht
    have hls : DifferentiableWithinAt ℝ (fun s => l (x, s)) (Icc a b) t := by
      have hm : MapsTo (fun s : ℝ => (x, s)) (Icc a b) (univ ×ˢ Icc a b) :=
        fun s hs => ⟨mem_univ _, hs⟩
      exact (hl.comp t (contDiff_const.prodMk contDiff_id).contDiffWithinAt hm).differentiableWithinAt (by simp)
    have hgval : γ (t, F t (x : AddCircle (1 : ℝ))) =
        -(α (l (x, t)) t) / c.speed g (l (x, t)) t := by
      rw [← hlt, hγeq t ht]
      change -(α (l (x, t)) t / c.speed g (l (x, t)) t) = _
      rw [neg_div]
    have ho := (hFode t (hsub ht) (x : AddCircle (1 : ℝ))).hasMFDerivWithinAt (s := Icc a b)
    change HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => F s (x : AddCircle (1 : ℝ)))
      (Icc a b) t ((1 : ℝ →L[ℝ] ℝ).smulRight
        (γ (t, F t (x : AddCircle (1 : ℝ))) •
          AddCircle.parameterTangent (F t (x : AddCircle (1 : ℝ))))) at ho
    rw [hgval] at ho
    exact AddCircle.hasDerivWithinAt_of_local_lift ht (uniqueDiffOn_Icc hab t ht) hls htime ho

omit [I.Boundaryless] in
theorem CurveMap.IsGeometricSolutionOn.exists_reparametrization_isSolutionOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ D.regular)
    {c : CurveMap M} {α : ℝ → ℝ → ℝ}
    (hc : c.IsGeometricSolutionOn g (Icc a b) α) :
    ∃ φ : CircleReparametrization (Icc a b),
      (∀ z, φ.map a z = z) ∧
      CurveMap.IsSolutionOn (I := I) (fun z t => c (φ.map t z) t) g (Icc a b) := by
  obtain ⟨_, F, _, _, hF0, hFsm, hGsm, _, hsol⟩ :=
    hc.exists_diffeomorph_flow_isSolutionOn hG hab hJ
  let φ : CircleReparametrization (Icc a b) :=
    CircleReparametrization.ofContMDiffOn (fun t => (F t).toHomeomorph) hFsm hGsm
  exact ⟨φ, hF0, hsol⟩

omit [I.Boundaryless] in
theorem geometric_solution_gauge_normalization
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) :
    geometricSolutionGaugeNormalization (I := I) (M := M) B := by
  intro s u hsu hwindow c α hc
  obtain ⟨φ, hφ, hsol⟩ := hc.exists_reparametrization_isSolutionOn B.smooth hsu
    (hwindow.trans B.regular)
  refine ⟨u - s, sub_pos.mpr hsu, by linarith, ?_⟩
  have hsu' : s + (u - s) = u := by ring
  rw [hsu']
  exact
    (show ∃ ψ : CircleReparametrization (Icc s u),
      (∀ z, ψ.map s z = z) ∧
      CurveMap.IsSolutionOn (I := I) (fun z t => c (ψ.map t z) t)
        B.family.metric (Icc s u) from ⟨φ, hφ, hsol⟩)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Filter Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_diffeomorph_flow_lift_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι}
    {D : ι → RealTimeInterval} {DInf : RealTimeInterval}
    {g : ι → ℝ → SmoothRiemannianMetric I M} {gInf : ℝ → SmoothRiemannianMetric I M}
    (hG : ∀ i, MetricFamilySmoothOn (I := I) (M := M) (D i) (g i))
    (hGInf : MetricFamilySmoothOn (I := I) (M := M) DInf gInf)
    {a b : ℝ} (hab : a < b)
    (hJ : ∀ i, Icc a b ⊆ (D i).regular) (hJInf : Icc a b ⊆ DInf.regular)
    {c : ι → CurveMap M} {cInf : CurveMap M}
    {α : ι → ℝ → ℝ → ℝ} {αInf : ℝ → ℝ → ℝ}
    (hc : ∀ i, (c i).IsGeometricSolutionOn (g i) (Icc a b) (α i))
    (hcInf : cInf.IsGeometricSolutionOn gInf (Icc a b) αInf)
    (hv : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => -(α i q.1 q.2) / (c i).speed (g i) q.1 q.2)
      (fun q : ℝ × ℝ => -(αInf q.1 q.2) / cInf.speed gInf q.1 q.2)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hDv : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) =>
        fderiv ℝ (fun x => -(α i x q.2) / (c i).speed (g i) x q.2) q.1)
      (fun q : ℝ × ℝ =>
        fderiv ℝ (fun x => -(αInf x q.2) / cInf.speed gInf x q.2) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hD₂v : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) =>
        fderiv ℝ (fderiv ℝ (fun x => -(α i x q.2) / (c i).speed (g i) x q.2)) q.1)
      (fun q : ℝ × ℝ =>
        fderiv ℝ (fderiv ℝ (fun x => -(αInf x q.2) / cInf.speed gInf x q.2)) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :
    ∃ (F : ι → ℝ → (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ)))
      (FInf : ℝ → (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ)))
      (γ : ι → ℝ → ℝ → ℝ) (γInf : ℝ → ℝ → ℝ),
      (∀ i, CurveMap.IsSolutionOn (I := I) (fun z t => c i (F i t z) t) (g i) (Icc a b)) ∧
      CurveMap.IsSolutionOn (I := I) (fun z t => cInf (FInf t z) t) gInf (Icc a b) ∧
      (∀ i z, F i a z = z) ∧ (∀ z, FInf a z = z) ∧
      (∀ i, ContDiffOn ℝ ∞ (Function.uncurry (γ i)) (univ ×ˢ Icc a b)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry γInf) (univ ×ˢ Icc a b) ∧
      (∀ i x t, t ∈ Icc a b →
        (γ i x t : AddCircle (1 : ℝ)) = F i t (x : AddCircle (1 : ℝ))) ∧
      (∀ x t, t ∈ Icc a b →
        (γInf x t : AddCircle (1 : ℝ)) = FInf t (x : AddCircle (1 : ℝ))) ∧
      (∀ i x t, t ∈ Icc a b → γ i (x + 1) t = γ i x t + 1) ∧
      (∀ x t, t ∈ Icc a b → γInf (x + 1) t = γInf x t + 1) ∧
      (∀ i x, γ i x a = x) ∧ (∀ x, γInf x a = x) ∧
      (∀ i x, IsIntegralCurveOn (γ i x)
        (fun t y => -(α i y t) / (c i).speed (g i) y t) (Icc a b)) ∧
      (∀ x, IsIntegralCurveOn (γInf x)
        (fun t y => -(αInf y t) / cInf.speed gInf y t) (Icc a b)) ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun i (q : ℝ × ℝ) => Analysis.ODE.Flow.paramTangentCurve (γ i) q.1 q.2)
        (fun q : ℝ × ℝ => Analysis.ODE.Flow.paramTangentCurve γInf q.1 q.2)
        l (K ×ˢ Icc a b) := by
  classical
  choose β F hβ hβeq hF0 hFsm hGsm hFode hsol using
    fun i => (hc i).exists_diffeomorph_flow_isSolutionOn (hG i) hab (hJ i)
  obtain ⟨βInf, FInf, hβInf, hβInfEq, hFInf0, hFInfSm, hGInfSm, hFInfOde, hsolInf⟩ :=
    hcInf.exists_diffeomorph_flow_isSolutionOn hGInf hab hJInf
  have hvEq (i : ι) (t : ℝ) (ht : t ∈ Icc a b) :
      (fun x : ℝ => β i t (x : AddCircle (1 : ℝ))) =
        fun x => -(α i x t) / (c i).speed (g i) x t :=
    funext (hβeq i t ht)
  have hvInfEq (t : ℝ) (ht : t ∈ Icc a b) :
      (fun x : ℝ => βInf t (x : AddCircle (1 : ℝ))) =
        fun x => -(αInf x t) / cInf.speed gInf x t :=
    funext (hβInfEq t ht)
  have hvc : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => β i q.2 (q.1 : AddCircle (1 : ℝ)))
      (fun q : ℝ × ℝ => βInf q.2 (q.1 : AddCircle (1 : ℝ)))
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    (hv.congr (Eventually.of_forall fun i q hq => (hβeq i q.2 hq.2 q.1).symm)).congr_right
      (fun q hq => (hβInfEq q.2 hq.2 q.1).symm)
  have hDvc : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => fderiv ℝ (fun x : ℝ => β i q.2 (x : AddCircle (1 : ℝ))) q.1)
      (fun q : ℝ × ℝ => fderiv ℝ (fun x : ℝ => βInf q.2 (x : AddCircle (1 : ℝ))) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    apply (hDv.congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hvEq i q.2 hq.2]
    · rw [hvInfEq q.2 hq.2]
  have hD₂vc : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) =>
        fderiv ℝ (fderiv ℝ (fun x : ℝ => β i q.2 (x : AddCircle (1 : ℝ)))) q.1)
      (fun q : ℝ × ℝ =>
        fderiv ℝ (fderiv ℝ (fun x : ℝ => βInf q.2 (x : AddCircle (1 : ℝ)))) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    apply (hD₂v.congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hvEq i q.2 hq.2]
    · rw [hvInfEq q.2 hq.2]
  obtain ⟨γ, γInf, hγsm, hγInfSm, hγcoe, hγInfCoe, hγper, hγInfPer,
      hγ0, hγInf0, hγode, hγInfOde, hconv⟩ :=
    AddCircle.exists_affine_periodic_integralCurve_lift_tendstoUniformlyOn
      (F := fun i t z => F i t z) (FInf := fun t z => FInf t z)
      hab.le hFsm hFInfSm hF0 hFInf0 (fun i => (hβ i).contMDiffOn)
      hβInf.contMDiffOn hFode hFInfOde hvc hDvc hD₂vc
  refine ⟨F, FInf, γ, γInf, hsol, hsolInf, hF0, hFInf0, hγsm, hγInfSm,
    hγcoe, hγInfCoe, hγper, hγInfPer, hγ0, hγInf0, ?_, ?_, hconv⟩
  · intro i x t ht
    have hh := hγode i x t ht
    dsimp only at hh
    rw [hβeq i t ht] at hh
    exact hh
  · intro x t ht
    have hh := hγInfOde x t ht
    dsimp only at hh
    rw [hβInfEq t ht] at hh
    exact hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tendstoUniformlyOn_gaugeCoefficient_of_diffusion
    {ι : Type*} {l : Filter ι} {J K : Set ℝ}
    {g : ι → ℝ → SmoothRiemannianMetric I M} {gInf : ℝ → SmoothRiemannianMetric I M}
    {c : ι → CurveMap M} {cInf : CurveMap M}
    (hc : ∀ i, (c i).SmoothOn (I := I) J) (hi : ∀ i, (c i).ImmersedOn (I := I) J)
    (hcInf : cInf.SmoothOn (I := I) J) (hiInf : cInf.ImmersedOn (I := I) J)
    (h₀ : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => deriv (fun x => (c i).speed (g i) x q.2 ^ (-2 : ℤ)) q.1)
      (fun q : ℝ × ℝ => deriv (fun x => cInf.speed gInf x q.2 ^ (-2 : ℤ)) q.1)
      l (K ×ˢ J))
    (h₁ : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => fderiv ℝ
        (deriv (fun x => (c i).speed (g i) x q.2 ^ (-2 : ℤ))) q.1)
      (fun q : ℝ × ℝ => fderiv ℝ
        (deriv (fun x => cInf.speed gInf x q.2 ^ (-2 : ℤ))) q.1)
      l (K ×ˢ J))
    (h₂ : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => fderiv ℝ (fderiv ℝ
        (deriv (fun x => (c i).speed (g i) x q.2 ^ (-2 : ℤ)))) q.1)
      (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ
        (deriv (fun x => cInf.speed gInf x q.2 ^ (-2 : ℤ)))) q.1)
      l (K ×ˢ J)) :
    let β := fun i t x =>
      -(deriv (fun y => (c i).speed (g i) y t) x / (c i).speed (g i) x t ^ 2) /
        (c i).speed (g i) x t
    let βInf := fun t x =>
      -(deriv (fun y => cInf.speed gInf y t) x / cInf.speed gInf x t ^ 2) /
        cInf.speed gInf x t
    TendstoUniformlyOn (fun i (q : ℝ × ℝ) => β i q.2 q.1)
      (fun q : ℝ × ℝ => βInf q.2 q.1) l (K ×ˢ J) ∧
    TendstoUniformlyOn (fun i (q : ℝ × ℝ) => fderiv ℝ (β i q.2) q.1)
      (fun q : ℝ × ℝ => fderiv ℝ (βInf q.2) q.1) l (K ×ˢ J) ∧
    TendstoUniformlyOn (fun i (q : ℝ × ℝ) => fderiv ℝ (fderiv ℝ (β i q.2)) q.1)
      (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ (βInf q.2)) q.1) l (K ×ˢ J) := by
  intro β βInf
  have hEq (i : ι) (t : ℝ) (ht : t ∈ J) : β i t =
      (1 / 2 : ℝ) • deriv (fun x => (c i).speed (g i) x t ^ (-2 : ℤ)) :=
    funext fun x => neg_deriv_speed_div_sq_div_speed_eq (hc i) (hi i) ht x
  have hEqInf (t : ℝ) (ht : t ∈ J) : βInf t =
      (1 / 2 : ℝ) • deriv (fun x => cInf.speed gInf x t ^ (-2 : ℤ)) :=
    funext fun x => neg_deriv_speed_div_sq_div_speed_eq hcInf hiInf ht x
  have H₀ := ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).uniformContinuous.comp_tendstoUniformlyOn h₀
  have H₁ := ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ)).uniformContinuous.comp_tendstoUniformlyOn h₁
  have H₂ := ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ))).uniformContinuous.comp_tendstoUniformlyOn h₂
  refine ⟨?_, ?_, ?_⟩
  · apply (H₀.congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hEq i q.2 hq.2]
      rfl
    · rw [hEqInf q.2 hq.2]
      rfl
  · apply (H₁.congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hEq i q.2 hq.2, fderiv_const_smul_field]
      rfl
    · rw [hEqInf q.2 hq.2, fderiv_const_smul_field]
      rfl
  · apply (H₂.congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hEq i q.2 hq.2, fderiv_const_smul_field, fderiv_const_smul_field]
      rfl
    · rw [hEqInf q.2 hq.2, fderiv_const_smul_field, fderiv_const_smul_field]
      rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tendstoUniformlyOn_iteratedFDeriv_gaugeCoefficient_of_diffusion
    {ι : Type*} {l : Filter ι} {J K : Set ℝ}
    {g : ι → ℝ → SmoothRiemannianMetric I M} {gInf : ℝ → SmoothRiemannianMetric I M}
    {c : ι → CurveMap M} {cInf : CurveMap M}
    (hc : ∀ i, (c i).SmoothOn (I := I) J) (hi : ∀ i, (c i).ImmersedOn (I := I) J)
    (hcInf : cInf.SmoothOn (I := I) J) (hiInf : cInf.ImmersedOn (I := I) J) (k : ℕ)
    (hconv : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedDeriv (k + 1)
        (fun x => (c i).speed (g i) x q.2 ^ (-2 : ℤ)) q.1)
      (fun q : ℝ × ℝ => iteratedDeriv (k + 1)
        (fun x => cInf.speed gInf x q.2 ^ (-2 : ℤ)) q.1)
      l (K ×ˢ J)) :
    let β := fun i t x =>
      -(deriv (fun y => (c i).speed (g i) y t) x / (c i).speed (g i) x t ^ 2) /
        (c i).speed (g i) x t
    let βInf := fun t x =>
      -(deriv (fun y => cInf.speed gInf y t) x / cInf.speed gInf x t ^ 2) /
        cInf.speed gInf x t
    TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedFDeriv ℝ k (β i q.2) q.1)
      (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (βInf q.2) q.1) l (K ×ˢ J) := by
  intro β βInf
  have hscalar : TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedDeriv k (β i q.2) q.1)
      (fun q : ℝ × ℝ => iteratedDeriv k (βInf q.2) q.1) l (K ×ˢ J) := by
    have hh := ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).uniformContinuous.comp_tendstoUniformlyOn hconv
    apply (hh.congr (Eventually.of_forall fun i q hq => ?_)).congr_right (fun q hq => ?_)
    · exact (iteratedDeriv_neg_deriv_speed_div_sq_div_speed (hc i) (hi i) hq.2 k q.1).symm
    · exact (iteratedDeriv_neg_deriv_speed_div_sq_div_speed hcInf hiInf hq.2 k q.1).symm
  have hh := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).isometry.uniformContinuous.comp_tendstoUniformlyOn hscalar
  simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_def] using hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section

open Filter Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_diffeomorph_flow_lift_iteratedFDeriv_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι}
    {D : ι → RealTimeInterval} {DInf : RealTimeInterval}
    {g : ι → ℝ → SmoothRiemannianMetric I M} {gInf : ℝ → SmoothRiemannianMetric I M}
    (hG : ∀ i, MetricFamilySmoothOn (I := I) (M := M) (D i) (g i))
    (hGInf : MetricFamilySmoothOn (I := I) (M := M) DInf gInf)
    {a b : ℝ} (hab : a < b)
    (hJ : ∀ i, Icc a b ⊆ (D i).regular) (hJInf : Icc a b ⊆ DInf.regular)
    {c : ι → CurveMap M} {cInf : CurveMap M}
    {α : ι → ℝ → ℝ → ℝ} {αInf : ℝ → ℝ → ℝ}
    (hc : ∀ i, (c i).IsGeometricSolutionOn (g i) (Icc a b) (α i))
    (hcInf : cInf.IsGeometricSolutionOn gInf (Icc a b) αInf)
    (hconv : ∀ k : ℕ, TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedFDeriv ℝ k
        (fun x : ℝ => -(α i x q.2) / (c i).speed (g i) x q.2) q.1)
      (fun q : ℝ × ℝ => iteratedFDeriv ℝ k
        (fun x : ℝ => -(αInf x q.2) / cInf.speed gInf x q.2) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :
    ∃ (F : ι → ℝ → (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ)))
      (FInf : ℝ → (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ)))
      (γ : ι → ℝ → ℝ → ℝ) (γInf : ℝ → ℝ → ℝ),
      (∀ i, CurveMap.IsSolutionOn (I := I) (fun z t => c i (F i t z) t) (g i) (Icc a b)) ∧
      CurveMap.IsSolutionOn (I := I) (fun z t => cInf (FInf t z) t) gInf (Icc a b) ∧
      (∀ i z, F i a z = z) ∧ (∀ z, FInf a z = z) ∧
      (∀ i, ContDiffOn ℝ ∞ (Function.uncurry (γ i)) (univ ×ˢ Icc a b)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry γInf) (univ ×ˢ Icc a b) ∧
      (∀ i x t, t ∈ Icc a b →
        (γ i x t : AddCircle (1 : ℝ)) = F i t (x : AddCircle (1 : ℝ))) ∧
      (∀ x t, t ∈ Icc a b →
        (γInf x t : AddCircle (1 : ℝ)) = FInf t (x : AddCircle (1 : ℝ))) ∧
      (∀ i x t, t ∈ Icc a b → γ i (x + 1) t = γ i x t + 1) ∧
      (∀ x t, t ∈ Icc a b → γInf (x + 1) t = γInf x t + 1) ∧
      (∀ i x, γ i x a = x) ∧ (∀ x, γInf x a = x) ∧
      (∀ i x, IsIntegralCurveOn (γ i x)
        (fun t y => -(α i y t) / (c i).speed (g i) y t) (Icc a b)) ∧
      (∀ x, IsIntegralCurveOn (γInf x)
        (fun t y => -(αInf y t) / cInf.speed gInf y t) (Icc a b)) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
        (fun i (q : ℝ × ℝ) => iteratedFDeriv ℝ k (fun x => γ i x q.2) q.1)
        (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (fun x => γInf x q.2) q.1)
        l (K ×ˢ Icc a b) := by
  classical
  choose β F hβ hβeq hF0 hFsm hGsm hFode hsol using
    fun i => (hc i).exists_diffeomorph_flow_isSolutionOn (hG i) hab (hJ i)
  obtain ⟨βInf, FInf, hβInf, hβInfEq, hFInf0, hFInfSm, hGInfSm, hFInfOde, hsolInf⟩ :=
    hcInf.exists_diffeomorph_flow_isSolutionOn hGInf hab hJInf
  have hvEq (i : ι) (t : ℝ) (ht : t ∈ Icc a b) :
      (fun x : ℝ => β i t (x : AddCircle (1 : ℝ))) =
        fun x => -(α i x t) / (c i).speed (g i) x t :=
    funext (hβeq i t ht)
  have hvInfEq (t : ℝ) (ht : t ∈ Icc a b) :
      (fun x : ℝ => βInf t (x : AddCircle (1 : ℝ))) =
        fun x => -(αInf x t) / cInf.speed gInf x t :=
    funext (hβInfEq t ht)
  have hconvβ : ∀ k : ℕ, TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedFDeriv ℝ k
        (fun x : ℝ => β i q.2 (x : AddCircle (1 : ℝ))) q.1)
      (fun q : ℝ × ℝ => iteratedFDeriv ℝ k
        (fun x : ℝ => βInf q.2 (x : AddCircle (1 : ℝ))) q.1)
      l (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    intro k
    apply ((hconv k).congr (Eventually.of_forall fun i q hq => ?_)).congr_right
      (fun q hq => ?_)
    · rw [hvEq i q.2 hq.2]
    · rw [hvInfEq q.2 hq.2]
  obtain ⟨γ, γInf, hγsm, hγInfSm, hγcoe, hγInfCoe, hγper, hγInfPer,
      hγ0, hγInf0, hγode, hγInfOde, hconv⟩ :=
    AddCircle.exists_affine_periodic_integralCurve_lift_iteratedFDeriv_tendstoUniformlyOn
      (F := fun i t z => F i t z) (FInf := fun t z => FInf t z)
      hab.le hFsm hFInfSm hF0 hFInf0 (fun i => (hβ i).contMDiffOn)
      hβInf.contMDiffOn hFode hFInfOde hconvβ
  refine ⟨F, FInf, γ, γInf, hsol, hsolInf, hF0, hFInf0, hγsm, hγInfSm,
    hγcoe, hγInfCoe, hγper, hγInfPer, hγ0, hγInf0, ?_, ?_, hconv⟩
  · intro i x t ht
    have hh := hγode i x t ht
    dsimp only at hh
    rw [hβeq i t ht] at hh
    exact hh
  · intro x t ht
    have hh := hγInfOde x t ht
    dsimp only at hh
    rw [hβInfEq t ht] at hh
    exact hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalization.lean ======
