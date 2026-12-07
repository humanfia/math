-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Existence.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Uniqueness.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Global/InteriorInterval.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyVelocityExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.Manifold
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.ChartOperator.ConventionBridge
import Submission.DG.Analysis.ODE.Existence.ForwardVariationalFromZero
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.ForwardIntegralCurveUniqueness
import Submission.DG.Analysis.ODE.TimeDependentFlow.BoundaryExtension.SeeleyTimeExtension
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LoopModel
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.ODE.ExistUnique
import Submission.DG.Topology.Diffeomorph.Flow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Existence.lean ======
section

open DifferentialGeometry.Geometry.Curvature


open Set Function Filter Metric Bundle
open scoped Topology NNReal ContDiff Manifold

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]

noncomputable def fromZeroChartField (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) :
    ℝ → E → E :=
  fun s c =>
    ((trivializationAt E (TangentSpace I) α)
      (TotalSpace.mk' E ((extChartAt I α).symm c) (X s ((extChartAt I α).symm c)))).2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
lemma fromZeroChartField_eq_tangentCoordChange
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) (s : ℝ) (c : E) :
    fromZeroChartField (I := I) X α s c
      = tangentCoordChange I ((extChartAt I α).symm c) α ((extChartAt I α).symm c)
          (X s ((extChartAt I α).symm c)) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
theorem fromZeroChartField_jointContDiffOn_Ioo
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    {ρ : ℝ}
    (hρ_sub : Metric.ball (extChartAt I α α) ρ ⊆ (extChartAt I α).target) :
    ContDiffOn ℝ ∞ (Function.uncurry (fromZeroChartField (I := I) X α))
      (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball (extChartAt I α α) ρ) := by
  set x₀ : E := extChartAt I α α with hx₀
  set e := trivializationAt E (TangentSpace I) α with he
  set f : ℝ × M → TangentBundle I M :=
    fun q => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M) with hf
  set S : Set (ℝ × M) :=
    Set.Ioo (0 : ℝ) T ×ˢ ((extChartAt I α).symm '' Metric.ball x₀ ρ) with hS
  have hX_on : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞ f S := by
    refine hint.mono ?_
    rintro ⟨s, p⟩ ⟨hs, _⟩
    exact ⟨hs, Set.mem_univ _⟩
  have hmaps : Set.MapsTo f S e.source := by
    rintro ⟨s, p⟩ hq
    obtain ⟨-, c, hc, rfl⟩ := hq
    have hcsrc : (extChartAt I α).symm c ∈ (chartAt H α).source := by
      have hmem : (extChartAt I α).symm c ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target (hρ_sub hc)
      rwa [extChartAt_source] at hmem
    rw [he, TangentBundle.trivializationAt_source]
    exact hcsrc
  have hreading : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M => (e (f q)).2) S :=
    ((e.contMDiffOn_iff hmaps).mp hX_on).2
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm (Metric.ball x₀ ρ) :=
    (contMDiffOn_extChartAt_symm α).mono hρ_sub
  have hreindex :
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
        (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball x₀ ρ) :=
    (contMDiffOn_id (I := 𝓘(ℝ, ℝ))).prodMap hsymm
  have hsub :
      (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball x₀ ρ) ⊆
        Prod.map (id : ℝ → ℝ) (extChartAt I α).symm ⁻¹' S := by
    rintro ⟨s, c⟩ ⟨hs, hc⟩
    exact ⟨hs, Set.mem_image_of_mem _ hc⟩
  have hcomp :
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        ((fun q : ℝ × M => (e (f q)).2) ∘ Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
        (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball x₀ ρ) :=
    hreading.comp hreindex hsub
  have hfun :
      ((fun q : ℝ × M => (e (f q)).2) ∘ Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
        = Function.uncurry (fromZeroChartField (I := I) X α) := by
    funext q
    rfl
  rw [hfun] at hcomp
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hcomp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
theorem fromZeroChartField_continuousOn_time_from_zero
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) {T δ : ℝ} (hδT : δ ≤ T)
    (hcont0 : ContinuousOn
      (fun q : ℝ × M => (X q.1 q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (c : E) :
    ContinuousOn (fun s : ℝ => fromZeroChartField (I := I) X α s c) (Set.Icc (0 : ℝ) δ) := by
  set y : M := (extChartAt I α).symm c with hy
  set T₀ : E →L[ℝ] E := tangentCoordChange I y α y with hT₀
  have hrw : (fun s : ℝ => fromZeroChartField (I := I) X α s c)
      = fun s : ℝ => T₀ (X s y) := by
    funext s
    rw [fromZeroChartField_eq_tangentCoordChange]
  rw [hrw]
  have hXy : ContinuousOn (fun s : ℝ => (X s y : TangentSpace I y)) (Set.Icc (0 : ℝ) δ) := by
    have hcomp : ContinuousOn (fun s : ℝ => (X s y : TangentSpace I y))
        (Set.Icc (0 : ℝ) T) := by
      have hmaps : Set.MapsTo (fun s : ℝ => ((s, y) : ℝ × M))
          (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        fun s hs => ⟨hs, Set.mem_univ _⟩
      have hpair : ContinuousOn (fun s : ℝ => ((s, y) : ℝ × M)) (Set.Icc (0 : ℝ) T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hcont0.comp hpair hmaps
    exact hcomp.mono (Set.Icc_subset_Icc_right hδT)
  exact T₀.continuous.comp_continuousOn hXy

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem fromZero_orbit_confined
    {f : ℝ → E → E} {x₀ : E} {a L : ℝ} {δ : ℝ} (hL : 0 ≤ L)
    (γ : ℝ → E) (hγ_initial : γ 0 = x₀)
    (hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) δ))
    (hγderiv : ∀ t ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt γ (f t (γ t)) (Set.Ici (0 : ℝ)) t)
    (hfnorm : ∀ t ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Metric.closedBall x₀ a, ‖f t y‖ ≤ L)
    (hLδ : L * δ < a) :
    ∀ s ∈ Set.Icc (0 : ℝ) δ, γ s ∈ Metric.closedBall x₀ a := by
  have hdist_continuousOn : ContinuousOn (fun t : ℝ => dist (γ t) x₀) (Set.Icc 0 δ) :=
    continuous_dist.comp_continuousOn (hγcont.prodMk continuousOn_const)
  set g : ℝ → ℝ := fun t => dist (γ t) x₀ - L * t with hg
  have hg_cont : ContinuousOn g (Set.Icc 0 δ) :=
    hdist_continuousOn.sub (continuousOn_const.mul continuousOn_id)
  set S : Set ℝ := {t : ℝ | dist (γ t) x₀ ≤ L * t} with hS
  have hbound_to_openball : ∀ s, s ∈ Set.Ico (0 : ℝ) δ → s ∈ S →
      dist (γ s) x₀ < a := by
    intro s hs hsS
    refine lt_of_le_of_lt hsS ?_
    have hsδ : s ≤ δ := le_of_lt hs.2
    calc L * s ≤ L * δ := by nlinarith [hL]
      _ < a := hLδ
  have hScl : IsClosed (S ∩ Set.Icc (0 : ℝ) δ) := by
    have hpre : IsClosed (Set.Icc (0 : ℝ) δ ∩ g ⁻¹' Set.Iic 0) :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have heq : Set.Icc (0 : ℝ) δ ∩ g ⁻¹' Set.Iic 0 = S ∩ Set.Icc (0 : ℝ) δ := by
      ext t
      simp only [hS, hg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
        sub_nonpos]
      tauto
    rwa [heq] at hpre
  have h0S : (0 : ℝ) ∈ S := by
    simp only [hS, Set.mem_ofPred_eq, hγ_initial, dist_self, mul_zero, le_refl]
  have hgt : ∀ x ∈ S ∩ Set.Ico (0 : ℝ) δ, ∀ y ∈ Set.Ioi x, (S ∩ Set.Ioc x y).Nonempty := by
    rintro x ⟨hxS, hx_mem⟩ y hy
    have hxδ : x < δ := hx_mem.2
    have hx0 : 0 ≤ x := hx_mem.1
    have hopen_x : dist (γ x) x₀ < a := hbound_to_openball x hx_mem hxS
    have hballnbhd : {u : ℝ | dist (γ u) x₀ < a} ∈ nhdsWithin x (Set.Icc (0 : ℝ) δ) := by
      have hcontx : ContinuousWithinAt (fun u : ℝ => dist (γ u) x₀) (Set.Icc 0 δ) x :=
        hdist_continuousOn x ⟨hx0, le_of_lt hxδ⟩
      exact hcontx (isOpen_Iio.mem_nhds hopen_x)
    obtain ⟨ε, hε_pos, hε_sub⟩ : ∃ ε > 0, ∀ u ∈ Set.Icc x (x + ε),
        u ∈ Set.Icc (0 : ℝ) δ ∧ dist (γ u) x₀ ≤ a := by
      rw [Metric.mem_nhdsWithin_iff] at hballnbhd
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hballnbhd
      have hm_pos : 0 < min ρ (δ - x) := lt_min hρ_pos (by linarith)
      refine ⟨min ρ (δ - x) / 2, by positivity, fun u hu => ?_⟩
      have hu1 : x ≤ u := hu.1
      have hu2 : u ≤ x + min ρ (δ - x) / 2 := hu.2
      have hux_lt : u - x < min ρ (δ - x) := by
        have : u - x ≤ min ρ (δ - x) / 2 := by linarith
        linarith [hm_pos]
      have hu_le_δ : u ≤ δ := by
        have h1 : u - x < δ - x := lt_of_lt_of_le hux_lt (min_le_right _ _)
        linarith
      have hu_mem : u ∈ Set.Icc (0 : ℝ) δ := ⟨le_trans hx0 hu1, hu_le_δ⟩
      refine ⟨hu_mem, le_of_lt ?_⟩
      have hu_ball : u ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le hux_lt (min_le_left _ _)
      have := hρ_sub ⟨hu_ball, hu_mem⟩
      simpa using this
    set z : ℝ := min y (x + ε / 2) with hz
    have hxz : x < z := by
      rw [hz]; exact lt_min hy (by linarith)
    have hzy : z ≤ y := by rw [hz]; exact min_le_left _ _
    have hz_lt : z < x + ε := by
      rw [hz]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hvel : ∀ u ∈ Set.Ico x z, ‖f u (γ u)‖ ≤ L := by
      intro u hu
      have huicc : u ∈ Set.Icc x (x + ε) :=
        ⟨hu.1, le_of_lt (lt_trans hu.2 hz_lt)⟩
      obtain ⟨hu_mem, hu_ball⟩ := hε_sub u huicc
      exact hfnorm u hu_mem (γ u) (by rwa [Metric.mem_closedBall])
    have hz_le_δ : z ≤ δ := by
      have hxe : x + ε ≤ δ :=
        (hε_sub (x + ε) ⟨by linarith, le_refl _⟩).1.2
      linarith [hz_lt]
    have hseg : ‖γ z - γ x‖ ≤ L * (z - x) := by
      have hcont_xz : ContinuousOn γ (Set.Icc x z) :=
        hγcont.mono (fun u hu => ⟨le_trans hx0 hu.1, le_trans hu.2 hz_le_δ⟩)
      have hderiv_xz : ∀ u ∈ Set.Ico x z, HasDerivWithinAt γ (f u (γ u)) (Set.Ici u) u := by
        intro u hu
        have hu_mem : u ∈ Set.Ico (0 : ℝ) δ :=
          ⟨le_trans hx0 hu.1, lt_of_lt_of_le hu.2 hz_le_δ⟩
        exact (hγderiv u hu_mem).mono_of_mem_nhdsWithin
          (by
            apply Filter.mem_of_superset (self_mem_nhdsWithin)
            intro w hw; exact le_trans (le_trans hx0 hu.1) hw)
      exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont_xz hderiv_xz hvel z
        (right_mem_Icc.2 (le_of_lt hxz))
    refine ⟨z, ?_, hxz, hzy⟩
    simp only [hS, Set.mem_ofPred_eq]
    calc dist (γ z) x₀ ≤ dist (γ z) (γ x) + dist (γ x) x₀ := dist_triangle _ _ _
      _ = ‖γ z - γ x‖ + dist (γ x) x₀ := by rw [dist_eq_norm]
      _ ≤ L * (z - x) + L * x := by gcongr; exact hxS
      _ = L * z := by ring
  have hmain : Set.Icc (0 : ℝ) δ ⊆ S :=
    hScl.Icc_subset_of_forall_exists_gt h0S hgt
  intro s hs
  rw [Metric.mem_closedBall]
  rcases eq_or_lt_of_le hs.2 with hsδ | hsδ
  · have hsS : s ∈ S := hmain hs
    refine le_of_lt (lt_of_le_of_lt hsS ?_)
    rw [hsδ]; exact hLδ
  · exact le_of_lt (hbound_to_openball s ⟨hs.1, hsδ⟩ (hmain hs))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem fromZero_manifold_orbit_of_lipschitz
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    {a r : ℝ≥0} {K L : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall (extChartAt I α α) (a : ℝ) ⊆ (extChartAt I α).target)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      LipschitzOnWith K (fromZeroChartField (I := I) X α t)
        (Metric.closedBall (extChartAt I α α) a))
    (hcont : ∀ c ∈ Metric.closedBall (extChartAt I α α) a,
      ContinuousOn (fun s : ℝ => fromZeroChartField (I := I) X α s c) (Set.Icc (0 : ℝ) δ))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) δ, ∀ c ∈ Metric.closedBall (extChartAt I α α) a,
      ‖fromZeroChartField (I := I) X α t c‖ ≤ L)
    (hmul : (L : ℝ) * δ < (a : ℝ) - r) (hr : (0 : ℝ) < r) :
    ∃ Φ : ℝ → M, Φ 0 = α ∧
      (∀ s ∈ Set.Ico (0 : ℝ) δ, Φ s ∈ (chartAt H α).source) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) δ,
        HasDerivWithinAt (fun s : ℝ => extChartAt I α (Φ s))
          (tangentCoordChange I (Φ t) α (Φ t) (X t (Φ t))) (Set.Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) δ,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s) (Set.Ici (0 : ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t)))) := by
  classical
  set x₀ : E := extChartAt I α α with hx₀
  set F : ℝ → E → E := fromZeroChartField (I := I) X α with hF
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hmul_le : (L : ℝ) * δ ≤ (a : ℝ) - r := le_of_lt hmul
  have hxmem : x₀ ∈ Metric.closedBall x₀ (r : ℝ) := Metric.mem_closedBall_self r.coe_nonneg
  obtain ⟨γE, hγE0, hγEcont, hγEderiv⟩ :=
    DifferentialGeometry.Analysis.ODE.forward_picard_solution_from_zero
      (E := E) (f := F) (x₀ := x₀)
      (a := a) (r := r) (L := L) (K := K) (δ := δ) hδ hlip hcont hnorm hmul_le hxmem
  have hLδ_a : (L : ℝ) * δ < (a : ℝ) := lt_of_lt_of_le hmul (by linarith [r.coe_nonneg])
  have hconf : ∀ s ∈ Set.Icc (0 : ℝ) δ, γE s ∈ Metric.closedBall x₀ (a : ℝ) :=
    fromZero_orbit_confined (f := F) (x₀ := x₀) (a := a) (L := L) hLnn γE hγE0 hγEcont hγEderiv
      hnorm hLδ_a
  refine ⟨fun s => (extChartAt I α).symm (γE s), ?_, ?_, ?_, ?_⟩
  · simp only [hγE0, hx₀]
    exact (extChartAt I α).left_inv (mem_extChartAt_source α)
  · intro s hs
    have hsicc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1, le_of_lt hs.2⟩
    have htgt : γE s ∈ (extChartAt I α).target := hball (hconf s hsicc)
    have : (extChartAt I α).symm (γE s) ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target htgt
    rwa [extChartAt_source] at this
  · intro t ht
    have hticc : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1, le_of_lt ht.2⟩
    have hIco_mem : Set.Ico (0 : ℝ) δ ∈ nhdsWithin t (Set.Ici (0 : ℝ)) := by
      have hIco_eq : Set.Ico (0 : ℝ) δ = Set.Ici (0 : ℝ) ∩ Set.Iio δ := by
        ext u; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [hIco_eq]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
    have hd : HasDerivWithinAt γE (F t (γE t)) (Set.Ici (0 : ℝ)) t := hγEderiv t ht
    have hvel_eq : F t (γE t)
        = tangentCoordChange I ((extChartAt I α).symm (γE t)) α ((extChartAt I α).symm (γE t))
            (X t ((extChartAt I α).symm (γE t))) := rfl
    have hcongr : (fun s : ℝ => extChartAt I α ((extChartAt I α).symm (γE s)))
        =ᶠ[nhdsWithin t (Set.Ici (0 : ℝ))] γE := by
      filter_upwards [hIco_mem] with u hu
      have huicc : u ∈ Set.Icc (0 : ℝ) δ := ⟨hu.1, le_of_lt hu.2⟩
      exact (extChartAt I α).right_inv (hball (hconf u huicc))
    have hd' : HasDerivWithinAt (fun s : ℝ => extChartAt I α ((extChartAt I α).symm (γE s)))
        (F t (γE t)) (Set.Ici (0 : ℝ)) t :=
      hd.congr_of_eventuallyEq hcongr
        ((extChartAt I α).right_inv (hball (hconf t hticc)))
    rw [hvel_eq] at hd'
    exact hd'
  · intro t ht
    have hticc : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1, le_of_lt ht.2⟩
    have htgt_t : γE t ∈ (extChartAt I α).target := hball (hconf t hticc)
    have hIco_mem : Set.Ico (0 : ℝ) δ ∈ nhdsWithin t (Set.Ici (0 : ℝ)) := by
      have hIco_eq : Set.Ico (0 : ℝ) δ = Set.Ici (0 : ℝ) ∩ Set.Iio δ := by
        ext u; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [hIco_eq]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
    have hconf_range : γE ⁻¹' (Set.range I) ∈ nhdsWithin t (Set.Ici (0 : ℝ)) := by
      filter_upwards [hIco_mem] with u hu
      have huicc : u ∈ Set.Icc (0 : ℝ) δ := ⟨hu.1, le_of_lt hu.2⟩
      exact extChartAt_target_subset_range α (hball (hconf u huicc))
    have hd : HasDerivWithinAt γE (F t (γE t)) (Set.Ici (0 : ℝ)) t := hγEderiv t ht
    have hbridge := chartCoord_hasDerivWithinAt_to_manifold_hasMFDerivWithinAt
      (I := I) α γE (Set.Ici (0 : ℝ)) t (F t (γE t)) htgt_t hconf_range hd
    set q : M := (extChartAt I α).symm (γE t) with hq_def
    have hq_source : q ∈ (extChartAt I α).source := (extChartAt I α).map_target htgt_t
    have hq_round : extChartAt I α q = γE t := (extChartAt I α).right_inv htgt_t
    have hcancel :
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I) (γE t)) (F t (γE t))
          = X t q := by
      have hFeq : F t (γE t)
          = tangentCoordChange I q α q (X t q) := rfl
      rw [hFeq, ← hq_round]
      exact pushforward_velocity_cancellation (I := I) α q hq_source (X t q)
    let w : TangentSpace 𝓘(ℝ, E) (γE t) := F t (γE t)
    have hw :
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I) (γE t)) w =
          X t q := hcancel
    have hvelCLM :
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I) (γE t)) ∘L
            ((ContinuousLinearMap.id ℝ ℝ).smulRight w)
          = (1 : ℝ →L[ℝ] ℝ).smulRight (X t q) :=
      ContinuousLinearMap.ext fun rr => by
        change
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I) (γE t))
              (rr • w) = rr • X t q
        rw [map_smul, hw]
    rw [← hvelCLM]
    let h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s' => (extChartAt I α).symm (γE s')) (Set.Ici (0 : ℝ)) t
          ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I) (γE t)) ∘L
            ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) := hbridge
    exact h

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
private theorem fromZero_orbit_of_window
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) {T : ℝ}
    {a : ℝ≥0} {δ_w : ℝ} {K : ℝ≥0} {Mbd : ℝ}
    (ha_pos : 0 < (a : ℝ)) (hδw_pos : 0 < δ_w) (hδw_le : δ_w ≤ T)
    (hcont0 : ContinuousOn
      (fun q : ℝ × M => (X q.1 q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hball : Metric.closedBall (extChartAt I α α) (a : ℝ) ⊆ (extChartAt I α).target)
    (hlip0 : ∀ t ∈ Set.Icc (0 : ℝ) δ_w,
      LipschitzOnWith K (fromZeroChartField (I := I) X α t)
        (Metric.closedBall (extChartAt I α α) a))
    (hcenter : ∀ t ∈ Set.Icc (0 : ℝ) δ_w,
      ‖fromZeroChartField (I := I) X α t (extChartAt I α α)‖ ≤ Mbd)
    (hstrict : ((Real.toNNReal Mbd + K * a : ℝ≥0) : ℝ) * δ_w < (a : ℝ) / 2) :
    ∃ Φ : ℝ → M, Φ 0 = α ∧
      (∀ s ∈ Set.Ico (0 : ℝ) δ_w, Φ s ∈ (chartAt H α).source) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) δ_w,
        HasDerivWithinAt (fun s : ℝ => extChartAt I α (Φ s))
          (tangentCoordChange I (Φ t) α (Φ t) (X t (Φ t))) (Set.Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) δ_w,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s) (Set.Ici (0 : ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t)))) := by
  set x₀ : E := extChartAt I α α with hx₀
  set F : ℝ → E → E := fromZeroChartField (I := I) X α with hF
  set M₀N : ℝ≥0 := Real.toNNReal Mbd with hM₀N
  have hM₀N_coe : (M₀N : ℝ) = max Mbd 0 := by rw [hM₀N, Real.coe_toNNReal']
  set L : ℝ≥0 := M₀N + K * a with hL
  have hL_coe : (L : ℝ) = (M₀N : ℝ) + (K : ℝ) * (a : ℝ) := by push_cast [hL]; ring
  set r : ℝ≥0 := a / 2 with hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rw [hr]; push_cast; positivity
  have har : (a : ℝ) - (r : ℝ) = (a : ℝ) / 2 := by rw [hr]; push_cast; ring
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) δ_w, ∀ c ∈ Metric.closedBall x₀ (a : ℝ),
      ‖F t c‖ ≤ L := by
    intro t ht c hc
    have hdist : dist c x₀ ≤ (a : ℝ) := by rwa [Metric.mem_closedBall] at hc
    have hLip := (hlip0 t ht).dist_le_mul c hc x₀ (Metric.mem_closedBall_self ha_pos.le)
    have hcb : ‖F t x₀‖ ≤ (M₀N : ℝ) :=
      le_trans (hcenter t ht) (by rw [hM₀N_coe]; exact le_max_left _ _)
    calc ‖F t c‖
        ≤ ‖F t c - F t x₀‖ + ‖F t x₀‖ := norm_le_norm_sub_add _ _
      _ = dist (F t c) (F t x₀) + ‖F t x₀‖ := by rw [dist_eq_norm]
      _ ≤ (K : ℝ) * dist c x₀ + ‖F t x₀‖ := by gcongr
      _ ≤ (K : ℝ) * (a : ℝ) + (M₀N : ℝ) := by gcongr
      _ = (L : ℝ) := by rw [hL_coe]; ring
  have hstrict' : (L : ℝ) * δ_w < (a : ℝ) - r := by rw [har]; exact hstrict
  exact fromZero_manifold_orbit_of_lipschitz (I := I) X α (a := a) (r := r) (K := K) (L := L)
    (δ := δ_w) hδw_pos hball hlip0
    (fun c _ => fromZeroChartField_continuousOn_time_from_zero (I := I) X α hδw_le hcont0 c)
    hnorm hstrict' hr_pos

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
private lemma fromZeroChartField_center_eq
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) (t : ℝ) :
    fromZeroChartField (I := I) X α t (extChartAt I α α) = (X t α : TangentSpace I α) := by
  have hsymm : (extChartAt I α).symm (extChartAt I α α) = α :=
    (extChartAt I α).left_inv (mem_extChartAt_source α)
  rw [fromZeroChartField_eq_tangentCoordChange, hsymm]
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source α)

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Existence.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Uniqueness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open Set Function Filter Metric Bundle
open scoped Topology NNReal ContDiff Manifold

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] in
private theorem bareVelocity_to_chartDeriv
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) (γ : ℝ → M) (s : Set ℝ) (t : ℝ)
    (hsrc : γ t ∈ (chartAt H α).source)
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    HasDerivWithinAt ((extChartAt I α) ∘ γ)
      (tangentCoordChange I (γ t) α (γ t)
        (tangentSpaceModelContinuousLinearEquiv (I := I) (γ t) (X t (γ t)))) s t := by
  have hcomp := HasMFDerivWithinAt.comp t
    (hasMFDerivWithinAt_extChartAt (I := I) hsrc) hd
    (Set.subset_preimage_image _ _)
  have hfmodel :=
    DifferentialGeometry.HasMFDerivWithinAt.hasFDerivWithinAt_model hcomp
  let A : TangentSpace I (γ t) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) (extChartAt I α (γ t)) :=
    mfderiv I I (chartAt H α) (γ t)
  let B : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I (γ t) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))
  have hraw := mfderiv_chartAt_eq_tangentCoordChange (I := I) hsrc
  have hmodel := congrArg
    (fun A : TangentSpace I (γ t) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (extChartAt I α (γ t)) =>
      tangentLinearMapToModel A) hraw
  apply hfmodel.hasDerivWithinAt.congr_deriv
  change tangentLinearMapToModel (A.comp B) 1 = _
  rw [tangentLinearMapToModel_comp, ContinuousLinearMap.comp_apply]
  have hvel : ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) 1 = X t (γ t) := by
    simp
  have hB : tangentLinearMapToModel B 1 =
      tangentSpaceModelContinuousLinearEquiv (I := I) (γ t) (X t (γ t)) := by
    rw [tangentLinearMapToModel_apply]
    change tangentSpaceModelContinuousLinearEquiv (I := I) (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) 1) = _
    rw [hvel]
  rw [hB]
  have hmodelApply := DFunLike.congr_fun hmodel
    (tangentSpaceModelContinuousLinearEquiv (I := I) (γ t) (X t (γ t)))
  convert hmodelApply using 1
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
private theorem orbit_confine_source_ball (α : M) {a : ℝ} (ha : 0 < a) (γ : ℝ → M)
    (hγ0 : γ 0 = α)
    (hcw : ContinuousWithinAt γ (Set.Ici (0 : ℝ)) 0) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ t ∈ Set.Icc (0:ℝ) δ',
      γ t ∈ (extChartAt I α).source ∧
        extChartAt I α (γ t) ∈ Metric.ball (extChartAt I α α) a := by
  set x₀ : E := extChartAt I α α with hx₀
  set U : Set M := (extChartAt I α).source ∩ (extChartAt I α) ⁻¹' (Metric.ball x₀ a) with hU
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt α).isOpen_inter_preimage
      (isOpen_extChartAt_source α) Metric.isOpen_ball
  have hα_U : α ∈ U := ⟨mem_extChartAt_source α, by
    rw [Set.mem_preimage, ← hx₀]; exact Metric.mem_ball_self ha⟩
  have hpre : γ ⁻¹' U ∈ 𝓝[Set.Ici (0:ℝ)] 0 := by
    apply hcw.preimage_mem_nhdsWithin
    rw [hγ0]; exact hU_open.mem_nhds hα_U
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
  obtain ⟨W, hW_nhds, hW_sub⟩ := hpre
  rw [Metric.mem_nhds_iff] at hW_nhds
  obtain ⟨ε, hε, hε_sub⟩ := hW_nhds
  refine ⟨ε/2, by linarith, ?_⟩
  intro t ht
  have htball : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  have hmem : γ t ∈ U := hW_sub ⟨hε_sub htball, ht.1⟩
  exact ⟨hmem.1, hmem.2⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
theorem integral_curves_eventuallyEq_zero_of_lipschitz
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    {a : ℝ≥0} {δ₀ : ℝ} {K : ℝ≥0} (ha_pos : 0 < (a:ℝ)) (hδ₀_pos : 0 < δ₀)
    (hlipdat : ∀ t ∈ Set.Icc (0 : ℝ) δ₀,
      LipschitzOnWith K (fromZeroChartField (I := I) X α t)
        (Metric.closedBall (extChartAt I α α) a))
    (γ₁ γ₂ : ℝ → M) {δ : ℝ} (hδ : 0 < δ)
    (hstart : γ₁ 0 = α) (hstart2 : γ₂ 0 = α)
    (hflow₁ : ∀ t ∈ Set.Ico (0:ℝ) δ,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₁ (Set.Ici 0) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ₁ t))))
    (hflow₂ : ∀ t ∈ Set.Ico (0:ℝ) δ,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₂ (Set.Ici 0) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ₂ t)))) :
    ∃ δ' : ℝ, 0 < δ' ∧ Set.EqOn γ₁ γ₂ (Set.Icc 0 δ') := by
  classical
  set x₀ : E := extChartAt I α α with hx₀
  set f₁ : ℝ → E := fun u => extChartAt I α (γ₁ u) with hf₁
  set f₂ : ℝ → E := fun u => extChartAt I α (γ₂ u) with hf₂
  have hinit₁ : f₁ 0 = x₀ := by rw [hf₁]; simp only; rw [hstart]
  have hinit₂ : f₂ 0 = x₀ := by rw [hf₂]; simp only; rw [hstart2]
  have h0ico : (0:ℝ) ∈ Set.Ico (0:ℝ) δ := ⟨le_refl _, hδ⟩
  have hcw₁ : ContinuousWithinAt γ₁ (Set.Ici (0:ℝ)) 0 := (hflow₁ 0 h0ico).1
  have hcw₂ : ContinuousWithinAt γ₂ (Set.Ici (0:ℝ)) 0 := (hflow₂ 0 h0ico).1
  obtain ⟨δ'₁, hδ'₁_pos, hconf₁⟩ := orbit_confine_source_ball (I := I) α ha_pos γ₁ hstart hcw₁
  obtain ⟨δ'₂, hδ'₂_pos, hconf₂⟩ := orbit_confine_source_ball (I := I) α ha_pos γ₂ hstart2 hcw₂
  set δ' : ℝ := min (min δ'₁ δ'₂) (min (δ/2) δ₀) with hδ'def
  have hδ'_pos : 0 < δ' := lt_min (lt_min hδ'₁_pos hδ'₂_pos) (lt_min (by linarith) hδ₀_pos)
  have hδ'_le1 : δ' ≤ δ'₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ'_le2 : δ' ≤ δ'₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ'_lt_δ : δ' < δ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hδ'_le_δ₀ : δ' ≤ δ₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc₁ : ∀ t ∈ Set.Icc (0:ℝ) δ', γ₁ t ∈ (extChartAt I α).source ∧
      f₁ t ∈ Metric.ball x₀ (a:ℝ) :=
    fun t ht => hconf₁ t ⟨ht.1, le_trans ht.2 hδ'_le1⟩
  have hc₂ : ∀ t ∈ Set.Icc (0:ℝ) δ', γ₂ t ∈ (extChartAt I α).source ∧
      f₂ t ∈ Metric.ball x₀ (a:ℝ) :=
    fun t ht => hconf₂ t ⟨ht.1, le_trans ht.2 hδ'_le2⟩
  refine ⟨δ', hδ'_pos, ?_⟩
  have hf₁cont : ContinuousOn f₁ (Set.Icc (0:ℝ) δ') := by
    intro t ht
    have hsrc : γ₁ t ∈ (extChartAt I α).source := (hc₁ t ht).1
    have hcw : ContinuousWithinAt γ₁ (Set.Icc (0:ℝ) δ') t :=
      ((hflow₁ t ⟨ht.1, lt_of_le_of_lt ht.2 hδ'_lt_δ⟩).1).mono (fun u hu => hu.1)
    exact (continuousAt_extChartAt' hsrc).comp_continuousWithinAt hcw
  have hf₂cont : ContinuousOn f₂ (Set.Icc (0:ℝ) δ') := by
    intro t ht
    have hsrc : γ₂ t ∈ (extChartAt I α).source := (hc₂ t ht).1
    have hcw : ContinuousWithinAt γ₂ (Set.Icc (0:ℝ) δ') t :=
      ((hflow₂ t ⟨ht.1, lt_of_le_of_lt ht.2 hδ'_lt_δ⟩).1).mono (fun u hu => hu.1)
    exact (continuousAt_extChartAt' hsrc).comp_continuousWithinAt hcw
  have hvelid : ∀ (γ : ℝ → M) (t : ℝ), γ t ∈ (extChartAt I α).source →
      tangentCoordChange I (γ t) α (γ t) (X t (γ t))
        = fromZeroChartField (I := I) X α t (extChartAt I α (γ t)) := by
    intro γ t hsrc
    rw [fromZeroChartField_eq_tangentCoordChange, (extChartAt I α).left_inv hsrc]
  have hf₁deriv : ∀ t ∈ Set.Ico (0:ℝ) δ',
      HasDerivWithinAt f₁ (fromZeroChartField (I := I) X α t (f₁ t)) (Set.Ici t) t := by
    intro t ht
    have hsrc' : γ₁ t ∈ (extChartAt I α).source := (hc₁ t ⟨ht.1, le_of_lt ht.2⟩).1
    have hsrcch : γ₁ t ∈ (chartAt H α).source := by rwa [extChartAt_source] at hsrc'
    have hbridge := bareVelocity_to_chartDeriv (I := I) X α γ₁ (Set.Ici 0) t hsrcch
      (hflow₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (le_of_lt hδ'_lt_δ)⟩)
    have hbridge' : HasDerivWithinAt f₁ (tangentCoordChange I (γ₁ t) α (γ₁ t) (X t (γ₁ t)))
        (Set.Ici t) t := hbridge.mono (fun u hu => le_trans ht.1 hu)
    rwa [hvelid γ₁ t hsrc'] at hbridge'
  have hf₂deriv : ∀ t ∈ Set.Ico (0:ℝ) δ',
      HasDerivWithinAt f₂ (fromZeroChartField (I := I) X α t (f₂ t)) (Set.Ici t) t := by
    intro t ht
    have hsrc' : γ₂ t ∈ (extChartAt I α).source := (hc₂ t ⟨ht.1, le_of_lt ht.2⟩).1
    have hsrcch : γ₂ t ∈ (chartAt H α).source := by rwa [extChartAt_source] at hsrc'
    have hbridge := bareVelocity_to_chartDeriv (I := I) X α γ₂ (Set.Ici 0) t hsrcch
      (hflow₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (le_of_lt hδ'_lt_δ)⟩)
    have hbridge' : HasDerivWithinAt f₂ (tangentCoordChange I (γ₂ t) α (γ₂ t) (X t (γ₂ t)))
        (Set.Ici t) t := hbridge.mono (fun u hu => le_trans ht.1 hu)
    rwa [hvelid γ₂ t hsrc'] at hbridge'
  have hlip' : ∀ t ∈ Set.Ico (0:ℝ) δ',
      LipschitzOnWith K (fromZeroChartField (I := I) X α t) (Metric.closedBall x₀ (a:ℝ)) :=
    fun t ht => hlipdat t ⟨ht.1, le_trans (le_of_lt ht.2) hδ'_le_δ₀⟩
  have hmem₁ : ∀ t ∈ Set.Ico (0:ℝ) δ', f₁ t ∈ Metric.closedBall x₀ (a:ℝ) :=
    fun t ht => Metric.ball_subset_closedBall (hc₁ t ⟨ht.1, le_of_lt ht.2⟩).2
  have hmem₂ : ∀ t ∈ Set.Ico (0:ℝ) δ', f₂ t ∈ Metric.closedBall x₀ (a:ℝ) :=
    fun t ht => Metric.ball_subset_closedBall (hc₂ t ⟨ht.1, le_of_lt ht.2⟩).2
  have hdist := DifferentialGeometry.Analysis.ODE.forward_orbit_dist_le (E := E)
    (f := fromZeroChartField (I := I) X α) (γ₁ := f₁) (γ₂ := f₂)
    (S := Metric.closedBall x₀ (a:ℝ)) (K := K) (δ := δ')
    hlip' hf₁cont hf₁deriv hmem₁ hf₂cont hf₂deriv hmem₂
  intro t ht
  have hd := hdist t ht
  have hinit_dist : dist (f₁ 0) (f₂ 0) = 0 := by rw [hinit₁, hinit₂, dist_self]
  rw [hinit_dist, zero_mul] at hd
  have hfeq : f₁ t = f₂ t := dist_le_zero.mp hd
  have hsrc₁ : γ₁ t ∈ (extChartAt I α).source := (hc₁ t ht).1
  have hsrc₂ : γ₂ t ∈ (extChartAt I α).source := (hc₂ t ht).1
  have hpb : (extChartAt I α).symm (f₁ t) = (extChartAt I α).symm (f₂ t) := by rw [hfeq]
  rwa [hf₁, hf₂, (extChartAt I α).left_inv hsrc₁, (extChartAt I α).left_inv hsrc₂] at hpb

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ManifoldOrbit/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Global/InteriorInterval.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open Set Function Filter Bundle
open scoped Topology Manifold ContDiff NNReal

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]

noncomputable def timeWindowBump (a b δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (a - 2 * δ)) / δ) *
    Real.smoothTransition (((b + 2 * δ) - s) / δ)

theorem timeWindowBump_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (timeWindowBump a b δ) := by
  unfold timeWindowBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem timeWindowBump_eq_one (a b δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Set.Ioo (a - δ) (b + δ)) :
    timeWindowBump a b δ s = 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold timeWindowBump
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

theorem timeWindowBump_mem_Icc_of_ne_zero (a b δ s : ℝ) (hδ : 0 < δ)
    (hs : timeWindowBump a b δ s ≠ 0) : s ∈ Set.Icc (a - 2 * δ) (b + 2 * δ) := by
  unfold timeWindowBump at hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hlt : s < a - 2 * δ := lt_of_not_ge h
    have hnum : s - (a - 2 * δ) < 0 := by linarith
    have hle : (s - (a - 2 * δ)) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul] at hs
    exact hs rfl
  · by_contra h
    have hlt : b + 2 * δ < s := lt_of_not_ge h
    have hnum : (b + 2 * δ) - s < 0 := by linarith
    have hle : ((b + 2 * δ) - s) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero] at hs
    exact hs rfl

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompleteSpace E] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem timeWindowBump_section_contMDiff (a b δ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => timeWindowBump a b δ q.1) :=
  (timeWindowBump_contDiff a b δ).contMDiff.comp contMDiff_fst
omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem smul_tangentBundleSection_contMDiffWithinAt
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hη : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1) u q₀)
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hη.smul hXfib
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).2 (η x.1) (X x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).2 (η q₀.1) (X q₀.1 q₀.2)
omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem smul_tangentBundleSection_contMDiff
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ) (T : ℝ)
    (hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1))
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (htsupp : tsupport (fun q : ℝ × M => η q.1) ⊆
      Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) := by
  set U : Set (ℝ × M) := Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) with hU
  set V : Set (ℝ × M) := (tsupport (fun q : ℝ × M => η q.1))ᶜ with hV
  have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hVopen : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have honU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) U :=
    fun q hq => smul_tangentBundleSection_contMDiffWithinAt X η (hηsm.contMDiffOn q hq) (hX q hq)
  have honV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) V := by
    have hzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (0 : TangentSpace I q.2) : TangentBundle I M)) V :=
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
        contMDiff_snd).contMDiffOn
    refine hzero.congr ?_
    intro q hq
    have hη0 : η q.1 = 0 := by
      have hnotsupp : q ∉ Function.support (fun q : ℝ × M => η q.1) :=
        fun hc => hq (subset_tsupport _ hc)
      simpa [Function.mem_support] using hnotsupp
    simp [hη0]
  have hcover : U ∪ V = Set.univ := by
    refine Set.eq_univ_of_forall (fun q => ?_)
    by_cases h : q ∈ tsupport (fun q : ℝ × M => η q.1)
    · exact Or.inl (htsupp h)
    · exact Or.inr h
  exact contMDiff_of_contMDiffOn_union_of_isOpen honU honV hcover hUopen hVopen
omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem interior_field_global_cutoff_extension_local
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    {a b : ℝ} (hab : 0 < a) (hbT : b < T) :
    ∃ (Xt : ℝ → ∀ x : M, TangentSpace I x) (δ : ℝ), 0 < δ ∧
      (∀ s ∈ Set.Ioo (a - δ) (b + δ), ∀ x : M, Xt s x = X_DT s x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Xt q.1 q.2) : TangentBundle I M)) ∧
      AutonomizedFieldJointC1 (I := I) Xt := by
  set δ : ℝ := min a (T - b) / 3 with hδ_def
  have hTb : 0 < T - b := by linarith
  have hmin_pos : 0 < min a (T - b) := lt_min hab hTb
  have hle_a : min a (T - b) ≤ a := min_le_left _ _
  have hle_Tb : min a (T - b) ≤ T - b := min_le_right _ _
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hlo : 0 < a - 2 * δ := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * (a / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hhi : b + 2 * δ < T := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * ((T - b) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  refine ⟨fun s x => timeWindowBump a b δ s • X_DT s x, δ, hδ_pos, ?_, ?_, ?_⟩
  · intro s hs x
    simp only [timeWindowBump_eq_one a b δ s hδ_pos hs, one_smul]
  · have hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => timeWindowBump a b δ q.1) := timeWindowBump_section_contMDiff a b δ
    have htsupp : tsupport (fun q : ℝ × M => timeWindowBump a b δ q.1) ⊆
        Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
      have hclosed : IsClosed (Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M)) :=
        isClosed_Icc.prod isClosed_univ
      have hsupp_sub : Function.support (fun q : ℝ × M => timeWindowBump a b δ q.1) ⊆
          Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M) := by
        intro q hq
        rw [Function.mem_support] at hq
        exact ⟨timeWindowBump_mem_Icc_of_ne_zero a b δ q.1 hδ_pos hq, Set.mem_univ _⟩
      refine (closure_minimal hsupp_sub hclosed).trans ?_
      refine Set.prod_mono (fun x hx => ?_) (subset_refl _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact smul_tangentBundleSection_contMDiff X_DT (timeWindowBump a b δ) T hηsm hint htsupp
  · have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (timeWindowBump a b δ q.1 • X_DT q.1 q.2) :
            TangentBundle I M)) := by
      have hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => timeWindowBump a b δ q.1) := timeWindowBump_section_contMDiff a b δ
      have htsupp : tsupport (fun q : ℝ × M => timeWindowBump a b δ q.1) ⊆
          Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
        have hclosed : IsClosed (Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M)) :=
          isClosed_Icc.prod isClosed_univ
        have hsupp_sub : Function.support (fun q : ℝ × M => timeWindowBump a b δ q.1) ⊆
            Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M) := by
          intro q hq
          rw [Function.mem_support] at hq
          exact ⟨timeWindowBump_mem_Icc_of_ne_zero a b δ q.1 hδ_pos hq, Set.mem_univ _⟩
        refine (closure_minimal hsupp_sub hclosed).trans ?_
        refine Set.prod_mono (fun x hx => ?_) (subset_refl _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact smul_tangentBundleSection_contMDiff X_DT (timeWindowBump a b δ) T hηsm hint htsupp
    exact autonomizedFieldJointC1_of_contMDiff (fun s x => timeWindowBump a b δ s • X_DT s x) hsm
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem contMDiff_timeSlice_of_jointlyContMDiffOn
    {Ψ : M → ℝ → M} {a b : ℝ} (t : ℝ) (ht : t ∈ Set.Ioo a b)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.2 q.1)
      (Set.Ioo a b ×ˢ (Set.univ : Set M))) :
    ContMDiff I I ∞ (fun x : M => Ψ x t) := by
  intro x
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => ((t, y) : ℝ × M)) :=
    contMDiff_const.prodMk contMDiff_id
  have hmaps : Set.MapsTo (fun y : M => ((t, y) : ℝ × M)) Set.univ
      (Set.Ioo a b ×ˢ (Set.univ : Set M)) := fun y _ => ⟨ht, Set.mem_univ _⟩
  have hmem : ((t, x) : ℝ × M) ∈ Set.Ioo a b ×ˢ (Set.univ : Set M) := ⟨ht, Set.mem_univ _⟩
  have hcomp : ContMDiffWithinAt I I ∞ (fun y : M => Ψ y t) Set.univ x := by
    have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.2 q.1)
        (Set.Ioo a b ×ˢ (Set.univ : Set M)) (t, x) := hsm (t, x) hmem
    exact h1.comp x (hpair x).contMDiffWithinAt hmaps
  exact hcomp.contMDiffAt (by simp)
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem hasMFDerivWithinAt_piecewise_of_agree_at_junction
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (f1 f2 : ℝ → M) {c c' : ℝ} (hcc' : c < c')
    (hagree : f1 c = f2 c)
    (hf1 : ∀ t ∈ Set.Ico (0 : ℝ) c, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f1 (Set.Ici (0:ℝ)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f1 t))))
    (hf1c : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f1 (Set.Iic c) c
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f1 c))))
    (hf2 : ∀ t ∈ Set.Ico c c', HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f2 (Set.Ici c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f2 t)))) :
    ∀ t ∈ Set.Ico (0:ℝ) c', HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun s => if s ≤ c then f1 s else f2 s) (Set.Ici (0:ℝ)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t ((fun s => if s ≤ c then f1 s else f2 s) t))) := by
  intro t ht
  set g : ℝ → M := fun s => if s ≤ c then f1 s else f2 s with hg
  by_cases htc : t < c
  · have hval : g t = f1 t := by simp only [hg, ite_eq_left (le_of_lt htc)]
    have heq : g =ᶠ[𝓝[Set.Ici (0:ℝ)] t] f1 := by
      have hmem : Set.Iio c ∈ 𝓝[Set.Ici (0:ℝ)] t :=
        nhdsWithin_le_nhds (Iio_mem_nhds htc)
      filter_upwards [hmem] with s hs
      simp only [hg, ite_eq_left (le_of_lt (Set.mem_Iio.mp hs))]
    have hbase := hf1 t ⟨ht.1, htc⟩
    rw [show ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (g t)))
        = ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f1 t))) by rw [hval]]
    exact hbase.congr_of_eventuallyEq heq hval
  · rw [not_lt] at htc
    rcases eq_or_lt_of_le htc with htc_eq | htc_lt
    · have htval : t = c := htc_eq.symm
      have hgc_val : g c = f1 c := by simp only [hg, ite_eq_left (le_refl c)]
      have heqL : g =ᶠ[𝓝[Set.Iic c] c] f1 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [hg, ite_eq_left (Set.mem_Iic.mp hs)]
      have hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Set.Iic c) c
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f1 c))) :=
        hf1c.congr_of_eventuallyEq heqL hgc_val
      have heqR : g =ᶠ[𝓝[Set.Ici c] c] f2 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with hsc | hsc
        · simp only [hg, ← hsc, ite_eq_left (le_refl c), hagree]
        · simp only [hg, ite_eq_right (not_le.mpr hsc)]
      have hgc_val2 : g c = f2 c := by rw [hgc_val, hagree]
      have hf2c := hf2 c ⟨le_refl c, hcc'⟩
      have hR : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Set.Ici c) c
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f2 c))) :=
        hf2c.congr_of_eventuallyEq heqR hgc_val2
      have hRval : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Set.Ici c) c
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f1 c))) := by
        have : (X c (f2 c)) = (X c (f1 c)) := by rw [hagree]
        rw [this] at hR; exact hR
      have hunion : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Set.Iic c ∪ Set.Ici c) c
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f1 c))) := hL.union hRval
      have huniv : Set.Iic c ∪ Set.Ici c = Set.univ := by
        ext s; simp
      rw [huniv] at hunion
      have hfull : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Set.Ici (0:ℝ)) c
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X c (f1 c))) :=
        (hasMFDerivWithinAt_univ.mp hunion).hasMFDerivWithinAt
      rw [htval]
      have hgc2 : (X c (g c)) = (X c (f1 c)) := by rw [hgc_val]
      rw [hgc2]
      exact hfull
    · have hval : g t = f2 t := by simp only [hg, ite_eq_right (not_le.mpr htc_lt)]
      have heq : g =ᶠ[𝓝[Set.Ici (0:ℝ)] t] f2 := by
        have hmem : Set.Ioi c ∈ 𝓝[Set.Ici (0:ℝ)] t :=
          nhdsWithin_le_nhds (Ioi_mem_nhds htc_lt)
        filter_upwards [hmem] with s hs
        simp only [hg, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hs))]
      have hbase := hf2 t ⟨le_of_lt htc_lt, ht.2⟩
      have hmono : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f2 (Set.Ici (0:ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f2 t))) := by
        apply hbase.mono_of_mem_nhdsWithin
        have : Set.Ioi c ∈ 𝓝[Set.Ici (0:ℝ)] t := nhdsWithin_le_nhds (Ioi_mem_nhds htc_lt)
        filter_upwards [this] with s hs using le_of_lt (Set.mem_Ioi.mp hs)
      rw [show ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (g t)))
          = ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f2 t))) by rw [hval]]
      exact hmono.congr_of_eventuallyEq heq hval

omit [SigmaCompactSpace M] in
theorem exists_local_flow_anchored_at_interior_time
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0:ℝ) T) :
    ∃ (T' : ℝ) (W : M → ℝ → M), 0 < T' ∧ Set.Ioo (t₀ - T') (t₀ + T') ⊆ Set.Ioo (0:ℝ) T ∧
      (∀ p, W p t₀ = p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => W q.2 q.1)
        (Set.Ioo (t₀ - T') (t₀ + T') ×ˢ (Set.univ : Set M)) ∧
      (∀ p, ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => W p s) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W p t)))) := by
  obtain ⟨lo, hlo0, hlot₀⟩ := exists_between ht₀.1
  obtain ⟨hi, ht₀hi, hhiT⟩ := exists_between ht₀.2
  obtain ⟨Xt, δ, hδ, hXt_eq, hXt_cont, hXt_auto⟩ :=
    interior_field_global_cutoff_extension_local X T hint hlo0 hhiT
  obtain ⟨Tg, hTg, Φ, hΦ_initial, hΦ_smooth, hΦ_bare⟩ :=
    global_flow_jointContMDiffOn_on_closed_manifold Xt hXt_cont t₀
  set T' : ℝ := min (min Tg (t₀ - (lo - δ))) (min ((hi + δ) - t₀) (min t₀ (T - t₀))) with hT'_def
  have hT'_pos : 0 < T' := by
    rw [hT'_def]
    refine lt_min (lt_min hTg ?_) (lt_min ?_ (lt_min ht₀.1 ?_))
    · have : lo - δ < lo := by linarith
      linarith [hlot₀]
    · have : hi < hi + δ := by linarith
      linarith [ht₀hi]
    · linarith [ht₀.2]
  have hwin_aδ : Set.Ioo (t₀ - T') (t₀ + T') ⊆ Set.Ioo (lo - δ) (hi + δ) := by
    apply Set.Ioo_subset_Ioo
    · have : T' ≤ t₀ - (lo - δ) := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have : T' ≤ (hi + δ) - t₀ := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
  have hwin_Tg : Set.Ioo (t₀ - T') (t₀ + T') ⊆ Set.Ioo (t₀ - Tg) (t₀ + Tg) := by
    apply Set.Ioo_subset_Ioo <;>
      (have : T' ≤ Tg := le_trans (min_le_left _ _) (min_le_left _ _)) <;> linarith
  have hwin_0T : Set.Ioo (t₀ - T') (t₀ + T') ⊆ Set.Ioo (0:ℝ) T := by
    apply Set.Ioo_subset_Ioo
    · have : T' ≤ t₀ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    · have : T' ≤ T - t₀ :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
  have hXtX : ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'), ∀ p, Xt t p = X t p := by
    intro t ht p
    exact hXt_eq t (hwin_aδ ht) p
  refine ⟨T', Φ, hT'_pos, hwin_0T, hΦ_initial, ?_, ?_⟩
  · exact (hΦ_smooth).mono (Set.prod_mono hwin_Tg (subset_refl _))
  · intro p t ht
    have hbare := hΦ_bare p t (hwin_Tg ht)
    have heq : Xt t (Φ p t) = X t (Φ p t) := hXtX t ht (Φ p t)
    rw [show ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ p t)))
        = ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt t (Φ p t))) by rw [heq]]
    exact hbare
omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem integralCurves_eqOn_Icc_of_agree_at_left
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (Φ Φ' : ℝ → M → M) (x x' : M) {a b : ℝ}
    (hab0 : 0 < a) (hab : a < b) (hbT : b < T)
    (hflow : ∀ t ∈ Set.Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Icc a b) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x))))
    (hflow' : ∀ t ∈ Set.Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Icc a b) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ' t x'))))
    (hstart : Φ a x = Φ' a x') :
    ∀ t ∈ Set.Icc a b, Φ t x = Φ' t x' := by
  set lo : ℝ := a / 2 with hlo
  set hi : ℝ := (b + T) / 2 with hhi
  have hlo0 : 0 < lo := by rw [hlo]; linarith
  have hlohi : lo < hi := by rw [hlo, hhi]; linarith
  have hhiT : hi < T := by rw [hhi]; linarith
  obtain ⟨Xt, δ, hδ, hXt_eq, hXt_cont, hXt_auto⟩ :=
    interior_field_global_cutoff_extension_local X T hint hlo0 hhiT
  have hlo_a : lo < a := by rw [hlo]; linarith
  have hb_hi : b < hi := by rw [hhi]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo (lo - δ) (hi + δ) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hflowXt : ∀ t ∈ Set.Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Icc a b) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt t (Φ t x))) := by
    intro t ht
    rw [hXt_eq t (hsub ht) (Φ t x)]; exact hflow t ht
  have hflowXt' : ∀ t ∈ Set.Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Icc a b) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt t (Φ' t x'))) := by
    intro t ht
    rw [hXt_eq t (hsub ht) (Φ' t x')]; exact hflow' t ht
  exact forward_integral_curves_eqOn_of_jointC1 Xt hXt_auto Φ Φ' x x' hflowXt hflowXt' hstart

omit [CompactSpace M]
  [I.Boundaryless]
  [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] in
omit [CompleteSpace E] in
theorem integral_curves_eqOn_Ico_of_local_lipschitz
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hLip : ∀ α : M, ∃ (a : ℝ≥0) (delta₀ : ℝ) (K : ℝ≥0),
      0 < (a : ℝ) ∧ 0 < delta₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) delta₀,
          LipschitzOnWith K (fromZeroChartField (I := I) X α t)
            (Metric.closedBall (extChartAt I α α) a))
    (Φ Φ' : ℝ → M → M) (x x' : M)
    (hflow : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x))))
    (hflow' : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ' t x'))))
    (hstart : Φ 0 x = Φ' 0 x') :
    ∀ t ∈ Set.Ico (0 : ℝ) T, Φ t x = Φ' t x' := by
  obtain ⟨a, delta₀, K, ha, hdelta₀, hlip⟩ := hLip (Φ 0 x)
  obtain ⟨delta, hdelta, hlocal⟩ :=
    integral_curves_eventuallyEq_zero_of_lipschitz (I := I) X (Φ 0 x) ha hdelta₀ hlip
      (fun t => Φ t x) (fun t => Φ' t x') hT rfl hstart.symm hflow hflow'
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · simpa [ht0] using hstart
  · set e : ℝ := min (delta / 2) (t / 2) with he
    have he0 : 0 < e := by
      rw [he]
      exact lt_min (half_pos hdelta) (half_pos ht0)
    have het : e < t := by
      have he_le : e ≤ t / 2 := by rw [he]; exact min_le_right _ _
      linarith
    have hedelta : e ≤ delta := by
      have he_le : e ≤ delta / 2 := by rw [he]; exact min_le_left _ _
      linarith
    have heq : Φ e x = Φ' e x' := hlocal ⟨he0.le, hedelta⟩
    have hflowIcc : ∀ s ∈ Set.Icc e t,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Icc e t) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (Φ s x))) := by
      intro s hs
      exact (hflow s ⟨le_trans he0.le hs.1, lt_of_le_of_lt hs.2 ht.2⟩).mono
        (fun u hu => le_trans he0.le hu.1)
    have hflowIcc' : ∀ s ∈ Set.Icc e t,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Icc e t) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (Φ' s x'))) := by
      intro s hs
      exact (hflow' s ⟨le_trans he0.le hs.1, lt_of_le_of_lt hs.2 ht.2⟩).mono
        (fun u hu => le_trans he0.le hu.1)
    exact integralCurves_eqOn_Icc_of_agree_at_left X T hint Φ Φ' x x' he0 het ht.2
          hflowIcc hflowIcc' heq t ⟨het.le, le_rfl⟩

omit [CompactSpace M] [CompleteSpace E] in
theorem integral_curves_eqOn_Ico_of_smooth
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (Φ Φ' : ℝ → M → M) (x x' : M)
    (hflow : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x))))
    (hflow' : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ' t x'))))
    (hstart : Φ 0 x = Φ' 0 x') :
    ∀ t ∈ Set.Ico (0 : ℝ) T, Φ t x = Φ' t x' := by
  obtain ⟨Xext, hXext, hXeq⟩ := seeley_time_extend X T hT hsmooth
  have hXc1 : AutonomizedFieldJointC1 (I := I) Xext :=
    autonomizedFieldJointC1_of_contMDiff Xext hXext
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · simpa [ht0] using hstart
  · have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := by
      intro s hs
      exact hs.1
    have hflowIcc : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ u x) (Set.Icc (0 : ℝ) t) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xext s (Φ s x))) := by
      intro s hs
      have hsT : s ∈ Set.Ico (0 : ℝ) T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hsT' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, (lt_of_le_of_lt hs.2 ht.2).le⟩
      have hd := (hflow s hsT).mono hsub
      rw [hXeq s hsT' (Φ s x)]
      exact hd
    have hflowIcc' : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ' u x') (Set.Icc (0 : ℝ) t) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xext s (Φ' s x'))) := by
      intro s hs
      have hsT : s ∈ Set.Ico (0 : ℝ) T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hsT' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, (lt_of_le_of_lt hs.2 ht.2).le⟩
      have hd := (hflow' s hsT).mono hsub
      rw [hXeq s hsT' (Φ' s x')]
      exact hd
    exact forward_integral_curves_eqOn_of_jointC1 Xext hXc1 Φ Φ' x x'
      hflowIcc hflowIcc' hstart t ⟨ht0.le, le_rfl⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem exists_uniformRadius_local_flow_cover_of_compact_Icc
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    {a b : ℝ} (ha : 0 < a) (hbT : b < T) :
    ∃ r : ℝ, 0 < r ∧
      ∀ e ∈ Set.Icc a b, ∃ W : M → ℝ → M,
        Set.Ioo (e - r) (e + r) ⊆ Set.Ioo (0 : ℝ) T ∧
        (∀ p, W p e = p) ∧
        (∀ p, ∀ t ∈ Set.Ioo (e - r) (e + r),
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => W p s) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W p t)))) := by
  classical
  obtain ⟨Xt, δc, hδc, hXt_eq, hXt_cont, _hXt_auto⟩ :=
    interior_field_global_cutoff_extension_local X T hint (a := a / 2) (b := (b + T) / 2)
      (by linarith) (by linarith)
  set lo : ℝ := a / 2 with hlo_def
  set hi : ℝ := (b + T) / 2 with hhi_def
  have hlo_a : lo < a := by rw [hlo_def]; linarith
  have hb_hi : b < hi := by rw [hhi_def]; linarith
  set Xi : ℝ → ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
    fun _ p => autonomizedFlowVF Xt p with hXi_def
  have hXi' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun q : ℝ × (ℝ × M) =>
        (TotalSpace.mk' (ℝ × E) q.2 (Xi q.1 q.2) :
          TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    (autonomizedFlowVF_section_contMDiff Xt hXt_cont).comp contMDiff_snd
  have hper := fun p₀ : ℝ × M =>
    local_flow_jointSmooth_and_integralCurve (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M)
      Xi hXi' 0 p₀
  choose U hUopen hUmem Tnb hTnb_pos Ψ hΨinitial _hΨsm hΨbare using hper
  have hKcompact : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  have hKcover : (Set.Icc a b ×ˢ (Set.univ : Set M)) ⊆ ⋃ p : ℝ × M, U p :=
    fun q _ => Set.mem_iUnion.mpr ⟨q, hUmem q⟩
  obtain ⟨S, hScover⟩ := hKcompact.elim_finite_subcover U hUopen hKcover
  set rcap : ℝ := min (min a (T - b)) (min (a - lo) (hi - b)) with hrcap_def
  have hrcap_pos : 0 < rcap := by
    rw [hrcap_def]
    exact lt_min (lt_min ha (by linarith))
      (lt_min (by linarith) (by linarith))
  have hrcap_le_a : rcap ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hrcap_le_Tb : rcap ≤ T - b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hrcap_le_alo : rcap ≤ a - lo := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrcap_le_hib : rcap ≤ hi - b := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hSne : S.Nonempty
  · set Tmin : ℝ := S.inf' hSne Tnb with hTmin_def
    have hTmin_pos : 0 < Tmin := by
      rw [hTmin_def, Finset.lt_inf'_iff]; exact fun p _ => hTnb_pos p
    have hTmin_le : ∀ p ∈ S, Tmin ≤ Tnb p := fun p hp => Finset.inf'_le _ hp
    set r : ℝ := min rcap Tmin with hr_def
    have hr_pos : 0 < r := lt_min hrcap_pos hTmin_pos
    have hr_le_cap : r ≤ rcap := min_le_left _ _
    have hr_le_Tmin : r ≤ Tmin := min_le_right _ _
    have hr_le_a : r ≤ a := le_trans hr_le_cap hrcap_le_a
    have hr_le_Tb : r ≤ T - b := le_trans hr_le_cap hrcap_le_Tb
    have hr_le_alo : r ≤ a - lo := le_trans hr_le_cap hrcap_le_alo
    have hr_le_hib : r ≤ hi - b := le_trans hr_le_cap hrcap_le_hib
    refine ⟨r, hr_pos, fun e he => ?_⟩
    have he_a : a ≤ e := he.1
    have he_b : e ≤ b := he.2
    have hsub0T : Set.Ioo (e - r) (e + r) ⊆ Set.Ioo (0 : ℝ) T := by
      apply Set.Ioo_subset_Ioo <;> · linarith
    have hsubAgree : Set.Ioo (e - r) (e + r) ⊆ Set.Ioo (lo - δc) (hi + δc) := by
      apply Set.Ioo_subset_Ioo <;> · linarith
    have hmem : ∀ q : M, ∃ p₀ ∈ S, ((e, q) : ℝ × M) ∈ U p₀ := by
      intro q
      have hmemK : ((e, q) : ℝ × M) ∈ Set.Icc a b ×ˢ (Set.univ : Set M) :=
        ⟨he, Set.mem_univ _⟩
      rcases Set.mem_iUnion₂.mp (hScover hmemK) with ⟨p₀, hp₀S, hp₀U⟩
      exact ⟨p₀, hp₀S, hp₀U⟩
    choose p0 hp0S hp0U using hmem
    set c : M → ℝ → (ℝ × M) := fun q s => Ψ (p0 q) (e, q) s with hc_def
    have hwin : ∀ q : M, ∀ τ ∈ Set.Ioo (-r) r,
        τ ∈ Set.Ioo (0 - Tnb (p0 q)) (0 + Tnb (p0 q)) := by
      intro q τ hτ
      have hle : r ≤ Tnb (p0 q) := le_trans hr_le_Tmin (hTmin_le _ (hp0S q))
      exact ⟨by simp only [zero_sub]; linarith [hτ.1],
        by simp only [zero_add]; linarith [hτ.2]⟩
    have hgbare : ∀ q : M, ∀ s ∈ Set.Ioo (-r) r,
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (c q) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF Xt (c q s))) := by
      intro q s hs
      exact hΨbare (p0 q) (e, q) (hp0U q) s (hwin q s hs)
    have htimeid : ∀ q : M, ∀ s ∈ Set.Ioo (-r) r, (c q s).1 = e + s := by
      intro q
      have hfst : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt (fun u => (c q u).1) 1 s :=
        fun s hs => autonomizedFlow_fst_hasDerivAt Xt (c q) s (hgbare q s hs)
      have hval : (c q 0).1 = e := by
        simp only [hc_def]
        rw [hΨinitial (p0 q) (e, q) (hp0U q)]
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
      have hconst : ∀ s ∈ Set.Ioo (-r) r,
          HasDerivAt (fun u => (c q u).1 - u) (0 : ℝ) s := by
        intro u hu
        exact (((hfst u hu).sub (hasDerivAt_id u)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (sub_self 1)
      intro s hs
      have hkey : (fun u => (c q u).1 - u) s = (fun u => (c q u).1 - u) 0 := by
        apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo (-r) r)
          (f := fun u => (c q u).1 - u) (s := Set.Ioo (-r) r)
        · intro u hu; exact (hconst u hu).differentiableAt.differentiableWithinAt
        · intro u hu
          have huniq : UniqueDiffWithinAt ℝ (Set.Ioo (-r) r) u :=
            isOpen_Ioo.uniqueDiffWithinAt hu
          have hfd : HasFDerivWithinAt (fun u => (c q u).1 - u)
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) (Set.Ioo (-r) r) u :=
            ((hconst u hu).hasDerivWithinAt).hasFDerivWithinAt
          rw [hfd.fderivWithin huniq]; ext1; simp
        · exact hs
        · exact h0mem
      simp only at hkey; rw [hval] at hkey; linarith
    have hXtX : ∀ q : M, ∀ s ∈ Set.Ioo (e - r) (e + r), ∀ x : M, Xt s x = X s x :=
      fun q s hs x => hXt_eq s (hsubAgree hs) x
    refine ⟨fun q t => (c q (t - e)).2, hsub0T, ?_, ?_⟩
    · intro q
      simp only [hc_def, sub_self]
      exact congrArg Prod.snd (hΨinitial (p0 q) (e, q) (hp0U q))
    · intro q t ht
      have hte : (t - e) ∈ Set.Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsnd := autonomizedFlow_snd_hasMFDerivAt Xt (c q) (t - e) (hgbare q (t - e) hte)
      have htime : (c q (t - e)).1 = t := by rw [htimeid q (t - e) hte]; ring
      rw [htime] at hsnd
      have hXeq : Xt t ((c q (t - e)).2) = X t ((c q (t - e)).2) :=
        hXtX q t ht ((c q (t - e)).2)
      rw [hXeq] at hsnd
      have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - e) t (1 : ℝ →L[ℝ] ℝ) := by
        have h2 := ((hasDerivAt_id t).sub_const e).hasFDerivAt
        have he1 : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) = (1 : ℝ →L[ℝ] ℝ) := by
          ext1; simp
        rw [← he1]
        exact h2.hasMFDerivAt
      have hcomp := hsnd.comp t hshift
      have hfun : ((fun s => (c q s).2) ∘ fun s : ℝ => s - e)
          = (fun s => (c q (s - e)).2) := rfl
      rw [hfun] at hcomp
      refine hcomp.congr_mfderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      rfl
  · refine ⟨rcap, hrcap_pos, fun e he => ?_⟩
    have hMempty : IsEmpty M := by
      rw [isEmpty_iff]
      intro q
      have hmemK : ((e, q) : ℝ × M) ∈ Set.Icc a b ×ˢ (Set.univ : Set M) :=
        ⟨he, Set.mem_univ _⟩
      rcases Set.mem_iUnion₂.mp (hScover hmemK) with ⟨p₀, hp₀S, _⟩
      exact hSne ⟨p₀, hp₀S⟩
    refine ⟨fun p _ => p, ?_, fun p => (hMempty.false p).elim,
      fun p => (hMempty.false p).elim⟩
    have he_a : a ≤ e := he.1
    have he_b : e ≤ b := he.2
    apply Set.Ioo_subset_Ioo <;> · linarith

private def existsForwardIntegralCurveUpTo (X : ℝ → ∀ x : M, TangentSpace I x) (x : M) (s : ℝ) :
    Prop :=
  ∃ c : ℝ → M, c 0 = x ∧
    ∀ t ∈ Set.Ico (0:ℝ) s,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (Set.Ici (0:ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (c t)))
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem existsForwardIntegralCurveUpTo_mono (X : ℝ → ∀ x : M, TangentSpace I x) (x : M)
    {s s' : ℝ}
    (hss : s' ≤ s) (h : existsForwardIntegralCurveUpTo X x s) : existsForwardIntegralCurveUpTo X x
      s' := by
  obtain ⟨c, hc0, hc⟩ := h
  exact ⟨c, hc0, fun t ht => hc t ⟨ht.1, lt_of_lt_of_le ht.2 hss⟩⟩
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem existsForwardIntegralCurveUpTo_extend
    (X : ℝ → ∀ x : M, TangentSpace I x) (x : M) {s e ρ : ℝ}
    (he0 : 0 < e) (hes : e < s) (hρ : 0 < ρ)
    (hR : existsForwardIntegralCurveUpTo X x s)
    (W : M → ℝ → M)
    (hW : ∀ p, ∀ t ∈ Set.Ioo (e - ρ) (e + ρ),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u => W p u) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W p t))))
    (hWinit : ∀ p, W p e = p) :
    existsForwardIntegralCurveUpTo X x (e + ρ) := by
  classical
  obtain ⟨c, hc0, hc⟩ := hR
  set f2 : ℝ → M := fun u => W (c e) u with hf2def
  refine ⟨fun t => if t ≤ e then c t else f2 t, ?_, ?_⟩
  · simp only [ite_eq_left (le_of_lt he0)]; exact hc0
  · have hf1 : ∀ t ∈ Set.Ico (0:ℝ) e, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (Set.Ici (0:ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (c t))) :=
      fun t ht => hc t ⟨ht.1, lt_trans ht.2 hes⟩
    have hce_two : HasMFDerivAt 𝓘(ℝ, ℝ) I c e ((1 : ℝ →L[ℝ] ℝ).smulRight (X e (c e))) :=
      (hc e ⟨le_of_lt he0, hes⟩).hasMFDerivAt (Ici_mem_nhds he0)
    have hf1c : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (Set.Iic e) e
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X e (c e))) := hce_two.hasMFDerivWithinAt
    have hf2 : ∀ t ∈ Set.Ico e (e + ρ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f2 (Set.Ici e) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f2 t))) := by
      intro t ht
      have htw : t ∈ Set.Ioo (e - ρ) (e + ρ) := ⟨by linarith [ht.1], ht.2⟩
      exact (hW (c e) t htw).hasMFDerivWithinAt
    have hagree : c e = f2 e := by rw [hf2def]; exact (hWinit (c e)).symm
    exact hasMFDerivWithinAt_piecewise_of_agree_at_junction X c f2 (c := e) (c' := e + ρ)
      (by linarith) hagree hf1 hf1c hf2
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem existsForwardIntegralCurveUpTo_chain
    (X : ℝ → ∀ x : M, TangentSpace I x) (x : M)
    {δ β r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hRδ : existsForwardIntegralCurveUpTo X x δ)
    (hwin : ∀ e ∈ Set.Icc (δ/2) β, ∃ W : M → ℝ → M,
        (∀ p, W p e = p) ∧
        (∀ p, ∀ t ∈ Set.Ioo (e - r) (e + r),
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => W p s) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W p t))))) :
    existsForwardIntegralCurveUpTo X x β := by
  classical
  set step : ℝ := r / 4 with hstep
  have hstep_pos : 0 < step := by rw [hstep]; positivity
  have key : ∀ n : ℕ, existsForwardIntegralCurveUpTo X x (min (δ + n * step) β) := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact existsForwardIntegralCurveUpTo_mono X x (min_le_left _ _) hRδ
    | succ k ih =>
        set s : ℝ := min (δ + (k:ℝ) * step) β with hs
        by_cases hsβ : δ + (k:ℝ) * step < β
        · have hs_eq : s = δ + (k:ℝ) * step := by rw [hs, min_eq_left (le_of_lt hsβ)]
          have hs_lt_β : s < β := by rw [hs_eq]; exact hsβ
          have hs_ge_δ : δ ≤ s := by
            rw [hs_eq]
            have hk : (0:ℝ) ≤ (k:ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_pos.le
            linarith
          have hs_pos : 0 < s := lt_of_lt_of_le hδ hs_ge_δ
          set m : ℝ := min step (s/2) with hm
          have hm_pos : 0 < m := lt_min hstep_pos (by linarith)
          set e : ℝ := s - m with he
          have he0 : 0 < e := by
            rw [he]; have : m ≤ s/2 := min_le_right _ _; linarith
          have hes : e < s := by rw [he]; linarith
          have he_ge : δ/2 ≤ e := by
            have hms : m ≤ s/2 := min_le_right _ _
            have hhalf : s/2 ≤ e := by rw [he]; linarith
            have : δ/2 ≤ s/2 := by linarith
            linarith
          have he_le : e ≤ β := le_of_lt (lt_trans hes hs_lt_β)
          obtain ⟨W, hWinit, hWbare⟩ := hwin e ⟨he_ge, he_le⟩
          have hext : existsForwardIntegralCurveUpTo X x (e + r) :=
            existsForwardIntegralCurveUpTo_extend X x he0 hes hr ih W hWbare hWinit
          have hmr : m ≤ step := min_le_left _ _
          have hge : δ + ((k:ℝ)+1) * step ≤ e + r := by
            have hee : e + r = s - m + r := by rw [he]
            rw [hee, hs_eq]
            have : step ≤ r := by rw [hstep]; linarith
            nlinarith [hmr, hstep_pos.le, hr]
          have hbig : min (δ + ((k+1:ℕ):ℝ) * step) β ≤ e + r := by
            push_cast
            calc min (δ + ((k:ℝ)+1) * step) β ≤ δ + ((k:ℝ)+1) * step := min_le_left _ _
              _ ≤ e + r := hge
          exact existsForwardIntegralCurveUpTo_mono X x hbig hext
        · have hsβ' : β ≤ δ + (k:ℝ) * step := not_lt.mp hsβ
          have hs_eq : s = β := by rw [hs, min_eq_right hsβ']
          have h1 : β ≤ δ + ((k:ℝ)+1) * step := by nlinarith [hstep_pos.le]
          have heq2 : min (δ + ((k+1:ℕ):ℝ) * step) β = β := by
            rw [min_eq_right]; push_cast; nlinarith [hstep_pos.le, h1]
          rw [heq2]
          rw [hs_eq] at ih
          exact ih
  obtain ⟨n, hn⟩ := exists_nat_ge ((β - δ) / step)
  have hn' : β ≤ δ + (n:ℝ) * step := by
    rw [div_le_iff₀ hstep_pos] at hn
    nlinarith [hn]
  have hkey := key n
  rwa [min_eq_right hn'] at hkey
end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Global/InteriorInterval.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyVelocityExtension.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def curveOfLoopFamily (γ : ℝ → ContinuousFreeLoop M) : CurveMap M := fun z t => γ t z

def LoopFamilyVelocityExtension (a b : ℝ) (γ : ℝ → ContinuousFreeLoop M) : Prop :=
  ∃ X : ℝ → (p : M) → TangentSpace I p,
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) ∧
    (∀ t ∈ Ico a b, ∀ z : Surgery.Topology.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Ici t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z)))) ∧
    ∀ t ∈ Ioc a b, ∀ z : Surgery.Topology.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Iic t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z)))

theorem loopFamilyVelocityExtension_zero (a b : ℝ)
    (γ : ℝ → ContinuousFreeLoop M) (hconst : ∀ t t' : ℝ, γ t = γ t') :
    LoopFamilyVelocityExtension (I := I) a b γ := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞))
  · intro t _ z
    have hpt : (fun s : ℝ => γ s z) = fun _ : ℝ => γ t z := by
      funext s
      rw [hconst s t]
    rw [hpt, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivWithinAt_const (γ t z) (Ici t) t
  · intro t _ z
    have hpt : (fun s : ℝ => γ s z) = fun _ : ℝ => γ t z := by
      funext s
      rw [hconst s t]
    rw [hpt, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivWithinAt_const (γ t z) (Iic t) t

def LiftLoopFamily (X : ℝ → (p : M) → TangentSpace I p) :
    ℝ → (p : ℝ × M) → TangentSpace (𝓘(ℝ,ℝ).prod I) p :=
  fun _ (q : ℝ × M) => ((1:ℝ), X q.1 q.2)

theorem liftLoopFamily_contMDiff (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M => (⟨p, LiftLoopFamily (I := I) X p.1 p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  DifferentialGeometry.Analysis.ODE.autonomizedFlowVF_section_contMDiff (I := I) X hX

variable {a b : ℝ}

theorem loopFamilyVelocityExtension_of_subset {a' b' : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (ha : a' ≤ a) (hb : b ≤ b') (h : LoopFamilyVelocityExtension (I := I) a' b' γ) :
    LoopFamilyVelocityExtension (I := I) a b γ := by
  obtain ⟨X, hX, hIco, hIoc⟩ := h
  exact ⟨X, hX,
    fun t ht z => hIco t ⟨le_trans ha ht.1, lt_of_lt_of_le ht.2 hb⟩ z,
    fun t ht z => hIoc t ⟨lt_of_le_of_lt ha ht.1, le_trans ht.2 hb⟩ z⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyVelocityExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopy.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
private theorem cutoffLift_contMDiff (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M =>
        (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) := by
  have hV := liftLoopFamily_contMDiff (I := I) X hX
  have hsmul : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => χ p.1) :=
    hχ.contMDiff.comp contMDiff_fst
  exact hsmul.smul_section hV

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hNonempty
  [SigmaCompactSpace M] in
private theorem cutoffLift_isCompactSupport (X : ℝ → (p : M) → TangentSpace I p)
    (χ : ℝ → ℝ) (hχc : HasCompactSupport χ) :
    IsCompact (tsupport fun q : ℝ × M =>
      χ q.1 • LiftLoopFamily (I := I) X q.1 q) := by
  have hsub : Function.support (fun q : ℝ × M =>
      χ q.1 • LiftLoopFamily (I := I) X q.1 q) ⊆
      Function.support (fun q : ℝ × M => χ q.1) := by
    intro q hq h0
    exact hq (by simp only [h0, zero_smul]; rfl)
  have hts : tsupport (fun q : ℝ × M => χ q.1) ⊆ tsupport χ ×ˢ univ := by
    apply closure_minimal _ (isClosed_tsupport _ |>.prod isClosed_univ)
    intro q hq
    exact ⟨subset_tsupport χ hq, mem_univ _⟩
  exact (hχc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
    ((closure_mono hsub).trans hts)

private noncomputable def phaseFlow (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ℝ → Diffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (ℝ × M) (ℝ × M) ∞ :=
  Diffeomorph.compactSupportFlow (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M)
    (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q)
    (cutoffLift_contMDiff (I := I) X hX χ hχ)
    (cutoffLift_isCompactSupport (I := I) X χ hχc)

omit [CompleteSpace E] hNonempty [SigmaCompactSpace M] in
private theorem phaseFlow_fst_eq (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t₀ r : ℝ) (hr : 0 < r)
    (hχ1 : ∀ s : ℝ, s ∈ Ioo (t₀ - r) (t₀ + r) → χ s = 1)
    (x : M) {u : ℝ} (hu : dist u 0 < r) :
    (phaseFlow (I := I) X hX χ hχ hχc u (t₀, x)).1 = t₀ + u := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  set Ψ := phaseFlow (I := I) X hX χ hχ hχc with hΨdef
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M =>
        (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    cutoffLift_contMDiff (I := I) X hX χ hχ
  have hsupp : IsCompact (tsupport fun q : ℝ × M =>
      χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
    cutoffLift_isCompactSupport (I := I) X χ hχc
  have hzero : Ψ 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ := by
    rw [hΨdef]
    exact Diffeomorph.compactSupportFlow_zero _ hv hsupp
  have h0 : Ψ 0 (t₀, x) = (t₀, x) := by
    rw [DFunLike.congr_fun hzero (t₀, x)]
    rfl
  have hderiv (u : ℝ) :
      HasDerivAt (fun s : ℝ => (Ψ s (t₀, x)).1) (χ ((Ψ u (t₀, x)).1)) u := by
    have hcurve : IsMIntegralCurve (fun s : ℝ => Ψ s (t₀, x))
        (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) := by
      rw [hΨdef]
      exact Diffeomorph.isMIntegralCurve_compactSupportFlow _ hv hsupp (t₀, x)
    have hraw : HasFDerivAt (fun s : ℝ => (Ψ s (t₀, x)).1)
        ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) (Ψ u (t₀, x)).1)
          (TangentSpace I (Ψ u (t₀, x)).2)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (χ (Ψ u (t₀, x)).1 •
              LiftLoopFamily (I := I) X (Ψ u (t₀, x)).1 (Ψ u (t₀, x))))) u :=
      ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (Ψ u (t₀, x))).comp u
        ((hcurve.isMIntegralCurveAt u).hasMFDerivAt)).hasFDerivAt
    have hmap : ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) (Ψ u (t₀, x)).1)
          (TangentSpace I (Ψ u (t₀, x)).2)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (χ (Ψ u (t₀, x)).1 •
              LiftLoopFamily (I := I) X (Ψ u (t₀, x)).1 (Ψ u (t₀, x))))) =
        ContinuousLinearMap.toSpanSingleton ℝ (χ (Ψ u (t₀, x)).1) := by
      apply ContinuousLinearMap.ext
      intro s
      change (s • (χ (Ψ u (t₀, x)).1 •
        ((1 : ℝ), X (Ψ u (t₀, x)).1 (Ψ u (t₀, x)).2))).1 = s • χ ((Ψ u (t₀, x)).1)
      simp
    change HasDerivAt (fun s : ℝ => (Ψ s (t₀, x)).1) (χ ((Ψ u (t₀, x)).1)) u
    exact hasDerivAt_iff_hasFDerivAt.mpr (hraw.congr_fderiv hmap)
  have heq : (fun s : ℝ => (Ψ s (t₀, x)).1) 0 = (fun s : ℝ => t₀ + s) 0 := by
    change (Ψ 0 (t₀, x)).1 = t₀ + 0
    rw [h0]
    norm_num
  have hσeq : EqOn (fun s : ℝ => (Ψ s (t₀, x)).1) (fun s : ℝ => t₀ + s) (Ioo (-r) r) :=
    ODE_solution_unique_of_mem_Ioo (v := fun _ : ℝ => χ) (s := fun _ => univ) (K := K)
      (a := -r) (b := r) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith)
      (by simp only [mem_Ioo]; exact ⟨by linarith, hr⟩)
      (fun t _ => ⟨hderiv t, mem_univ _⟩)
      (fun t ht => by
        refine ⟨?_, mem_univ _⟩
        have hdist : dist (t₀ + t) t₀ < r := by
          rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
          exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
        rw [hχ1 _ (by rw [mem_Ioo]; constructor <;> linarith [ht.1, ht.2])]
        exact ((hasFDerivAt_id t).const_add t₀).hasDerivAt)
      heq
  have hu' : u ∈ Ioo (-r) r := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hu
    exact ⟨hu.1, hu.2⟩
  exact hσeq hu'

omit [CompleteSpace E] hNonempty in
private theorem phaseFlow_trajectory_eq (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {r : ℝ} (hr : 0 < r) {a b : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hvelIci : ∀ t ∈ Ico a b, ∀ z : Surgery.Topology.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Ici t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z))))
    (hvelIic : ∀ t ∈ Ioc a b, ∀ z : Surgery.Topology.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Iic t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z))))
    {τ u : ℝ} (hτ : τ ∈ Icc a b) (hτu : τ + u ∈ Icc a b) (hu : 0 ≤ u)
    (hur : u < r) (hχ1 : ∀ s : ℝ, s ∈ Ioo (τ - r) (τ + r) → χ s = 1)
    (z : Surgery.Topology.Circle) :
    (phaseFlow (I := I) X hX χ hχ hχc u (τ, γ τ z)).2 = γ (τ + u) z := by
  rcases eq_or_lt_of_le hu with h0 | hpos
  · subst h0
    have hzero : phaseFlow (I := I) X hX χ hχ hχc 0 =
        Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ :=
      Diffeomorph.compactSupportFlow_zero _ _ _
    rw [DFunLike.congr_fun hzero (τ, γ τ z)]
    rw [add_zero]
    rfl
  · set Ψ := phaseFlow (I := I) X hX χ hχ hχc with hΨdef
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have htraj : IsMIntegralCurve (fun s : ℝ => Ψ s (τ, γ τ z))
        (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) := by
      rw [hΨdef]
      exact Diffeomorph.isMIntegralCurve_compactSupportFlow _ hv hsupp (τ, γ τ z)
    have hA : ∀ t ∈ Icc (0 : ℝ) u,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u' : ℝ => (Ψ u' (τ, γ τ z)).2) (Ici 0) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (Ψ t (τ, γ τ z)).2)) := by
      intro t ht
      have ht0 : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero]
        exact abs_lt.mpr ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hur⟩
      have hσ : (Ψ t (τ, γ τ z)).1 = τ + t := by
        rw [hΨdef]
        exact phaseFlow_fst_eq (I := I) X hX χ hχ hχc τ r hr hχ1 (γ τ z) ht0
      have hχτ : χ (τ + t) = 1 := hχ1 _ (by
        rw [mem_Ioo]; constructor <;> linarith [ht.1, ht.2, hur])
      have hraw := ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (Ψ t (τ, γ τ z))).comp t
        ((htraj.isMIntegralCurveAt t).hasMFDerivAt))
      have hL : ((ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) (Ψ t (τ, γ τ z)).1)
            (TangentSpace I (Ψ t (τ, γ τ z)).2)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (χ (Ψ t (τ, γ τ z)).1 •
                LiftLoopFamily (I := I) X (Ψ t (τ, γ τ z)).1 (Ψ t (τ, γ τ z))))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (Ψ t (τ, γ τ z)).2) := by
        apply ContinuousLinearMap.ext
        intro c
        change (c • (χ (Ψ t (τ, γ τ z)).1 •
          ((1 : ℝ), X (Ψ t (τ, γ τ z)).1 (Ψ t (τ, γ τ z)).2))).2 =
            c • X (τ + t) (Ψ t (τ, γ τ z)).2
        rw [hσ, hχτ]
        simp only [one_smul, Prod.smul_snd]
      exact (hraw.congr_mfderiv hL).hasMFDerivWithinAt
    have hB : ∀ t ∈ Ico (0 : ℝ) u,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u' : ℝ => γ (τ + u') z) (Ici 0) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))) := by
      intro t ht
      have hpl : a ≤ τ + t := le_trans hτ.1 (by linarith [ht.1])
      have hpr : τ + t < b := by linarith [ht.2, hτu.2]
      have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r' : ℝ => γ r' z) (Ici τ) (τ + t)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))) := by
        by_cases hpa : a < τ + t
        · have h1 := hvelIci (τ + t) ⟨hpl, hpr⟩ z
          have h2 := hvelIic (τ + t) ⟨hpa, le_of_lt hpr⟩ z
          exact (h1.union h2).mono (by
            intro r' hr'
            simp only [mem_Ici, mem_union, mem_Iic] at hr' ⊢
            rcases le_total (τ + t) r' with h | h
            · exact Or.inl h
            · exact Or.inr h)
        · have hpa' : τ + t = a := le_antisymm (le_of_not_gt hpa) hpl
          exact (hvelIci (τ + t) ⟨hpl, hpr⟩ z).mono (by
            intro r' hr'
            simp only [mem_Ici] at hr' ⊢
            linarith [hr', hpa', hτ.1])
      have hinner : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun u' : ℝ => τ + u') (Ici 0) t
          (1 : ℝ →L[ℝ] ℝ) :=
        (((hasFDerivAt_id t).const_add τ)).hasMFDerivAt.hasMFDerivWithinAt
      have hmt : MapsTo (fun u' : ℝ => τ + u') (Ici (0 : ℝ)) (Ici τ) := by
        intro u' hu'
        simp only [mem_Ici] at hu' ⊢
        linarith
      have hcomp := houter.comp t hinner hmt
      have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))).comp
          (1 : ℝ →L[ℝ] ℝ) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z)) := by
        apply ContinuousLinearMap.ext
        intro c
        change c • X (τ + t) (γ (τ + t) z) = c • X (τ + t) (γ (τ + t) z)
        rfl
      exact hcomp.congr_mfderiv hclm
    have hXtil : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X (τ + q.1) q.2) : TangentBundle I M)) :=
      hX.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
    have hsmoothIcc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (X (τ + q.1) q.2) : TangentBundle I M))
        (Icc (0 : ℝ) u ×ˢ univ) :=
      hXtil.contMDiffOn.mono (subset_univ _)
    have hsmoothIoo : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (X (τ + q.1) q.2) : TangentBundle I M))
        (Ioo (0 : ℝ) (u + 1) ×ˢ univ) :=
      hXtil.contMDiffOn.mono (subset_univ _)
    have hstart : (fun _ : M => (Ψ 0 (τ, γ τ z)).2) (γ τ z) =
        (fun _ : M => γ (τ + 0) z) (γ τ z) := by
      have hzeroΨ : Ψ 0 = Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ := by
        rw [hΨdef]
        exact Diffeomorph.compactSupportFlow_zero _ hv hsupp
      change (Ψ 0 (τ, γ τ z)).2 = γ (τ + 0) z
      rw [DFunLike.congr_fun hzeroΨ (τ, γ τ z)]
      rw [add_zero]
      rfl
    have hIco : ∀ t ∈ Ico (0 : ℝ) u,
        (fun p : M => (Ψ t (τ, p)).2) (γ τ z) = (fun _ : M => γ (τ + t) z) (γ τ z) :=
      DifferentialGeometry.Analysis.ODE.integral_curves_eqOn_Ico_of_smooth
        (X := fun u' : ℝ => fun p : M => X (τ + u') p) u hpos hsmoothIcc
        (fun t : ℝ => fun p : M => (Ψ t (τ, p)).2) (fun t : ℝ => fun _ : M => γ (τ + t) z)
        (γ τ z) (γ τ z) (fun t ht => hA t ⟨ht.1, ht.2.le⟩)
        hB hstart
    have hhalf : (Ψ (u / 2) (τ, γ τ z)).2 = γ (τ + u / 2) z :=
      hIco (u / 2) ⟨by linarith, by linarith⟩
    have hsub : Icc (u / 2) u ⊆ Ici (0 : ℝ) := by
      intro r hr
      exact le_trans (by linarith [hpos]) hr.1
    have hA' : ∀ t ∈ Icc (u / 2) u,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u' : ℝ => (Ψ u' (τ, γ τ z)).2)
          (Icc (u / 2) u) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (Ψ t (τ, γ τ z)).2)) :=
      fun t ht => (hA t ⟨by linarith [ht.1, hpos], ht.2⟩).mono hsub
    have hB' : ∀ t ∈ Icc (u / 2) u,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u' : ℝ => γ (τ + u') z) (Icc (u / 2) u) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))) := by
      intro t ht
      have hpl : a < τ + t := by linarith [ht.1, hpos, hτ.1]
      have hpr : τ + t ≤ b := by linarith [ht.2, hτu.2]
      have hinner : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun u' : ℝ => τ + u') (Icc (u / 2) u) t
          (1 : ℝ →L[ℝ] ℝ) :=
        (((hasFDerivAt_id t).const_add τ)).hasMFDerivAt.hasMFDerivWithinAt
      have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))).comp
          (1 : ℝ →L[ℝ] ℝ) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z)) := by
        apply ContinuousLinearMap.ext
        intro c
        change c • X (τ + t) (γ (τ + t) z) = c • X (τ + t) (γ (τ + t) z)
        rfl
      by_cases hpb : τ + t < b
      · have h1 := hvelIci (τ + t) ⟨hpl.le, hpb⟩ z
        have h2 := hvelIic (τ + t) ⟨hpl, hpr⟩ z
        have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r' : ℝ => γ r' z)
            (Icc a b) (τ + t)
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))) :=
          (h1.union h2).mono (by
            intro r' hr'
            simp only [mem_Icc] at hr' ⊢
            rcases le_total (τ + t) r' with h | h
            · exact Or.inl h
            · exact Or.inr h)
        have hmt : MapsTo (fun u' : ℝ => τ + u') (Icc (u / 2) u) (Icc a b) := by
          intro u' hu'
          simp only [mem_Icc] at hu' ⊢
          exact ⟨by linarith [hu'.1, hpos, hτ.1], by linarith [hu'.2, hτu.2]⟩
        exact (houter.comp t hinner hmt).congr_mfderiv hclm
      · have hpb' : τ + t = b := le_antisymm hpr (le_of_not_gt hpb)
        have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r' : ℝ => γ r' z)
            (Iic (τ + t)) (τ + t)
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ + t) (γ (τ + t) z))) :=
          hvelIic (τ + t) ⟨hpl, hpr⟩ z
        have hmt : MapsTo (fun u' : ℝ => τ + u') (Icc (u / 2) u) (Iic (τ + t)) := by
          intro u' hu'
          simp only [mem_Iic] at hu' ⊢
          linarith [hu'.2, hτu.2, hpb']
        exact (houter.comp t hinner hmt).congr_mfderiv hclm
    exact DifferentialGeometry.Analysis.ODE.integralCurves_eqOn_Icc_of_agree_at_left
      (X := fun u' : ℝ => fun p : M => X (τ + u') p) (u + 1) hsmoothIoo
      (fun t : ℝ => fun p : M => (Ψ t (τ, p)).2) (fun t : ℝ => fun _ : M => γ (τ + t) z)
      (γ τ z) (γ τ z) (a := u / 2) (b := u) (by linarith) (by linarith) (by linarith)
      hA' hB' hhalf u ⟨by linarith, le_rfl⟩

omit [CompleteSpace E] hNonempty [SigmaCompactSpace M] in
private theorem phaseFlow_eq_compactSupportFlow (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M =>
        (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))))
    (hsupp : IsCompact (tsupport fun q : ℝ × M =>
      χ q.1 • LiftLoopFamily (I := I) X q.1 q)) :
    phaseFlow (I := I) X hX χ hχ hχc =
      Diffeomorph.compactSupportFlow
        (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) hv hsupp := rfl

private noncomputable def phaseSliceEquiv (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (t₀ R r : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hRr : R - r ≤ r)
    (hχR : ∀ s : ℝ, s ∈ Ioo (t₀ - R) (t₀ + R) → χ s = 1)
    (t : ℝ) (ht : dist t t₀ < R - r) : M ≃ M where
  toFun := fun x => (phaseFlow (I := I) X hX χ hχ hχc (t - t₀) (t₀, x)).2
  invFun := fun y => (phaseFlow (I := I) X hX χ hχ hχc (t₀ - t) (t, y)).2
  left_inv := by
    intro x
    set Ψ := phaseFlow (I := I) X hX χ hχ hχc with hΨdef
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hΨeq : Ψ = Diffeomorph.compactSupportFlow
        (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) hv hsupp := by
      rw [hΨdef]; rfl
    have hd : dist (t - t₀) 0 < r := by
      rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
      linarith [ht, hRr]
    have h1 : (Ψ (t - t₀) (t₀, x)).1 = t := by
      rw [phaseFlow_fst_eq (I := I) X hX χ hχ hχc t₀ r hr
        (fun s hs => hχR s (Ioo_subset_Ioo (by linarith) (by linarith) hs)) x hd]
      ring
    have hpt : (t, (Ψ (t - t₀) (t₀, x)).2) = Ψ (t - t₀) (t₀, x) := Prod.ext h1.symm rfl
    have hgroup : (Ψ (t - t₀)).trans (Ψ (t₀ - t)) =
        Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ := by
      have h := Diffeomorph.compactSupportFlow_add
        (v := fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) (hv := hv)
        (hsupp := hsupp) (t - t₀) (t₀ - t)
      have hz : (t - t₀) + (t₀ - t) = 0 := by ring
      rw [hz, Diffeomorph.compactSupportFlow_zero] at h
      rw [hΨeq]
      exact h.symm
    have hc := DFunLike.congr_fun hgroup (t₀, x)
    change (Ψ (t₀ - t) (t, (Ψ (t - t₀) (t₀, x)).2)).2 = x
    rw [hpt]
    simp only [Diffeomorph.coe_trans, Function.comp_apply] at hc
    rw [hc]
    rfl
  right_inv := by
    intro y
    set Ψ := phaseFlow (I := I) X hX χ hχ hχc with hΨdef
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hΨeq : Ψ = Diffeomorph.compactSupportFlow
        (fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) hv hsupp := by
      rw [hΨdef]; rfl
    have hd : dist (t₀ - t) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq]
      linarith [ht, hRr]
    have h1 : (Ψ (t₀ - t) (t, y)).1 = t₀ := by
      rw [phaseFlow_fst_eq (I := I) X hX χ hχ hχc t r hr
        (fun s hs => hχR s (by
          rw [mem_Ioo] at hs ⊢
          have hlt : t - t₀ < R - r := (abs_lt.mp (by rw [← Real.dist_eq]; exact ht)).2
          have hgt : -(R - r) < t - t₀ := (abs_lt.mp (by rw [← Real.dist_eq]; exact ht)).1
          constructor <;> linarith [hs.1, hs.2])) y hd]
      ring
    have hpt : (t₀, (Ψ (t₀ - t) (t, y)).2) = Ψ (t₀ - t) (t, y) := Prod.ext h1.symm rfl
    have hgroup : (Ψ (t₀ - t)).trans (Ψ (t - t₀)) =
        Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ := by
      have h := Diffeomorph.compactSupportFlow_add
        (v := fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) (hv := hv)
        (hsupp := hsupp) (t₀ - t) (t - t₀)
      have hz : (t₀ - t) + (t - t₀) = 0 := by ring
      rw [hz, Diffeomorph.compactSupportFlow_zero] at h
      rw [hΨeq]
      exact h.symm
    have hc := DFunLike.congr_fun hgroup (t, y)
    change (Ψ (t - t₀) (t₀, (Ψ (t₀ - t) (t, y)).2)).2 = y
    rw [hpt]
    simp only [Diffeomorph.coe_trans, Function.comp_apply] at hc
    rw [hc]
    rfl

private noncomputable def phaseSlice (X : ℝ → (p : M) → TangentSpace I p)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (t₀ R r : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hRr : R - r ≤ r)
    (hχR : ∀ s : ℝ, s ∈ Ioo (t₀ - R) (t₀ + R) → χ s = 1)
    (t : ℝ) (ht : dist t t₀ < R - r) : Diffeomorph I I M M ∞ where
  toEquiv := phaseSliceEquiv (I := I) X hX χ hχ hχc t₀ R r hr hrR hRr hχR t ht
  contMDiff_toFun := by
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun y : ℝ × M =>
          (phaseFlow (I := I) X hX χ hχ hχc (t - t₀) y).2) := by
      rw [phaseFlow_eq_compactSupportFlow X hX χ hχ hχc hv hsupp]
      exact contMDiff_snd.comp
        ((Diffeomorph.contMDiff_compactSupportFlow _ hv hsupp).comp
          (contMDiff_const.prodMk contMDiff_id))
    exact hcomp.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := by
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun y : ℝ × M =>
          (phaseFlow (I := I) X hX χ hχ hχc (t₀ - t) y).2) := by
      rw [phaseFlow_eq_compactSupportFlow X hX χ hχ hχc hv hsupp]
      exact contMDiff_snd.comp
        ((Diffeomorph.contMDiff_compactSupportFlow _ hv hsupp).comp
          (contMDiff_const.prodMk contMDiff_id))
    exact hcomp.comp (contMDiff_const.prodMk contMDiff_id)

omit [CompleteSpace E] hNonempty in
theorem rfs_csf_boundary_isotopy_of_velocityExtension (a b : ℝ)
    (γ : ℝ → ContinuousFreeLoop M) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b)
    (hvel : LoopFamilyVelocityExtension (I := I) a b γ) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  obtain ⟨X, hX, hvelIci, hvelIic⟩ := hvel
  let bmp : ContDiffBump (t₀ : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := ⇑bmp
  have hχ : ContDiff ℝ ∞ χ := bmp.contDiff
  have hχc : HasCompactSupport χ := bmp.hasCompactSupport
  have hχR : ∀ s : ℝ, s ∈ Ioo (t₀ - 2) (t₀ + 2) → χ s = 1 := by
    intro s hs
    exact bmp.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).le)
  have hwin : ∀ t : ℝ, t ∈ Ioo (t₀ - (1 / 2 : ℝ)) (t₀ + 1 / 2) →
      dist t t₀ < 2 - 3 / 2 := by
    intro t ht
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨1 / 2, by norm_num, fun t =>
    if ht : dist t t₀ < 2 - 3 / 2 then
      phaseSlice (I := I) X hX χ hχ hχc t₀ 2 (3 / 2) (by norm_num) (by norm_num)
        (by norm_num) hχR t ht
    else Diffeomorph.refl I M ∞, ?_, ?_, ?_⟩
  · have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hjoint : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : M × ℝ =>
          (phaseFlow (I := I) X hX χ hχ hχc (p.2 - t₀) (t₀, p.1)).2) := by
      have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × (ℝ × M) => phaseFlow (I := I) X hX χ hχ hχc q.1 q.2) := by
        rw [phaseFlow_eq_compactSupportFlow X hX χ hχ hχc hv hsupp]
        exact Diffeomorph.contMDiff_compactSupportFlow _ hv hsupp
      have hinner : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
          ∞
          (fun p : M × ℝ => (p.2 - t₀, (t₀, p.1))) :=
        (contMDiff_snd.sub contMDiff_const).prodMk (contMDiff_const.prodMk contMDiff_fst)
      exact contMDiff_snd.comp (hj.comp hinner)
    refine (hjoint.contMDiffOn.mono (subset_univ _)).congr ?_
    intro p hp
    obtain ⟨-, htw⟩ := hp
    dsimp only
    rw [dite_eq_left (hwin p.2 htw.2)]
    rfl
  · intro p
    have hd : dist t₀ t₀ < 2 - 3 / 2 := by
      rw [Real.dist_eq, sub_self, abs_zero]
      norm_num
    dsimp only
    rw [dite_eq_left hd]
    change (phaseFlow (I := I) X hX χ hχ hχc (t₀ - t₀) (t₀, p)).2 = p
    have hzero : phaseFlow (I := I) X hX χ hχ hχc 0 =
        Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ :=
      Diffeomorph.compactSupportFlow_zero _ _ _
    rw [sub_self, DFunLike.congr_fun hzero (t₀, p)]
    rfl
  · intro t ht z
    obtain ⟨hta, htw⟩ := ht
    have hd : dist t t₀ < 2 - 3 / 2 := hwin t htw
    dsimp only
    rw [dite_eq_left hd]
    change (phaseFlow (I := I) X hX χ hχ hχc (t - t₀) (t₀, γ t₀ z)).2 = γ t z
    set Ψ := phaseFlow (I := I) X hX χ hχ hχc with hΨdef
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
        (fun p : ℝ × M =>
          (⟨p, χ p.1 • LiftLoopFamily (I := I) X p.1 p⟩ :
            TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      cutoffLift_contMDiff (I := I) X hX χ hχ
    have hsupp : IsCompact (tsupport fun q : ℝ × M =>
        χ q.1 • LiftLoopFamily (I := I) X q.1 q) :=
      cutoffLift_isCompactSupport (I := I) X χ hχc
    have hχsub : ∀ s : ℝ, s ∈ Ioo (t₀ - (3 / 2)) (t₀ + 3 / 2) → χ s = 1 :=
      fun s hs => hχR s (Ioo_subset_Ioo (by linarith) (by linarith) hs)
    rcases le_or_gt t₀ t with hle | hlt
    · have hdA : |t - t₀| < 2 - 3 / 2 := by rw [← Real.dist_eq]; exact hd
      have hur0 : t - t₀ < 3 / 2 := by
        have := (abs_lt.mp hdA).2
        linarith
      have htu : t₀ + (t - t₀) = t := by ring
      have htraj := phaseFlow_trajectory_eq (I := I) X hX χ hχ hχc (r := (3 : ℝ) / 2)
        (by norm_num) (hvelIci := hvelIci) (hvelIic := hvelIic) (hτ := ht₀)
        (hτu := by rw [htu]; exact hta)
        (hu := by linarith) (hur := hur0) (hχ1 := hχsub) (z := z)
      rw [htu] at htraj
      exact htraj
    · have hdA : |t - t₀| < 2 - 3 / 2 := by rw [← Real.dist_eq]; exact hd
      have hur1 : t₀ - t < 3 / 2 := by
        have := (abs_lt.mp hdA).1
        linarith
      have htu : t + (t₀ - t) = t₀ := by ring
      have hχt : ∀ s : ℝ, s ∈ Ioo (t - (3 / 2)) (t + 3 / 2) → χ s = 1 := by
        intro s hs
        refine hχR s ?_
        rw [mem_Ioo] at hs ⊢
        have hd2 : |t - t₀| < 2 - 3 / 2 := by rw [← Real.dist_eq]; exact hd
        have hlt2 : t - t₀ < 2 - 3 / 2 := (abs_lt.mp hd2).2
        have hgt2 : -(2 - 3 / 2) < t - t₀ := (abs_lt.mp hd2).1
        constructor <;> linarith [hs.1, hs.2]
      have htraj := phaseFlow_trajectory_eq (I := I) X hX χ hχ hχc (r := (3 : ℝ) / 2)
        (by norm_num) (hvelIci := hvelIci) (hvelIic := hvelIic) (hτ := hta)
        (hτu := by rw [htu]; exact ht₀)
        (hu := by linarith) (hur := hur1) (hχ1 := hχt) (z := z)
      rw [htu] at htraj
      have hd1 : dist (t₀ - t) 0 < 3 / 2 := by
        rw [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq]
        linarith [hd]
      have h1 : (Ψ (t₀ - t) (t, γ t z)).1 = t₀ := by
        rw [hΨdef, phaseFlow_fst_eq (I := I) X hX χ hχ hχc t (3 / 2) (by norm_num) hχt
          (γ t z) hd1]
        ring
      have hpt : (t₀, γ t₀ z) = Ψ (t₀ - t) (t, γ t z) := Prod.ext h1.symm htraj.symm
      have hgroup : (Ψ (t₀ - t)).trans (Ψ (t - t₀)) =
          Diffeomorph.refl (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∞ := by
        have h := Diffeomorph.compactSupportFlow_add
          (v := fun q : ℝ × M => χ q.1 • LiftLoopFamily (I := I) X q.1 q) (hv := hv)
          (hsupp := hsupp) (t₀ - t) (t - t₀)
        have hz : (t₀ - t) + (t - t₀) = 0 := by ring
        rw [hz, Diffeomorph.compactSupportFlow_zero] at h
        rw [hΨdef, phaseFlow_eq_compactSupportFlow X hX χ hχ hχc hv hsupp]
        exact h.symm
      have hc := DFunLike.congr_fun hgroup (t, γ t z)
      simp only [Diffeomorph.coe_trans, Function.comp_apply] at hc
      rw [hpt]
      rw [hc]
      rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopy.lean ======
