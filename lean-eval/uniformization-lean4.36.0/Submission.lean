import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Category.Grp.Injective
import Submission.Helpers
import Submission.RiemannSurface
import Submission.SurfaceCore
import Submission.SurfaceGeneralPosition
import Submission.RegularizedDiskFamily
import Submission.SurfaceLocalModel
import Submission.SurfaceExhaustion
import Submission.FiniteComplementComponents
import Submission.SurfaceExteriorLocal
import Submission.SurfaceFilling
import Submission.FullSurfaceExhaustion
import Submission.FilledSurfaceLocalModel
import Submission.ConnectedInterior
import Submission.SurfaceLayer
import Submission.BoundaryStructure
import Submission.BoundaryLocalBicollar
import Submission.RoundedSurfaceLayer
import Submission.RoundedLayerBoundaryComponents
import Submission.SurfaceC1Atlas
import Submission.BoundaryFlowCollarC1
import Submission.BoundaryCollarFamily
import Submission.CompactDetection
import Submission.CompactSurfaceDisk
import Submission.BorderedDiskUniformization.GreenDiffeomorph
import Submission.PlanarDomainUniformization
import Submission.NormalizedUnivalentGrowth
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.Montel.Basic
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.Hurwitz
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.Biholomorph
import Submission.ThirdParty.LeanPool.JacobianDiffgeo.Surface.Bridges
import Submission.IFT.LocalDiffeomorph

namespace Submission

/-- The abelianization of the fundamental group of a noncompact Riemann surface is nontrivial
whenever its fundamental group is nontrivial. -/
theorem noncompact_riemann_surface_abelianization_nontrivial
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (_hX : ¬ CompactSpace X) (x : X) :
    (¬ Subsingleton (FundamentalGroup X x)) →
      ¬ Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) := by
  intro hπ
  let E := complex_charted_compactExhaustion X
  have hπ_nontrivial : Nontrivial (FundamentalGroup X x) :=
    not_subsingleton_iff_nontrivial.mp hπ
  obtain ⟨g, hg⟩ :=
    (nontrivial_iff_exists_ne (1 : FundamentalGroup X x)).mp hπ_nontrivial
  obtain ⟨n, gₙ, hgₙ⟩ := RoundedStageSystem.exists_stage_preimage E x g
  have hgₙ_ne : gₙ ≠ 1 := by
    intro hgone
    apply hg
    rw [← hgₙ, hgone, map_one]
  have hstage_nontrivial : Nontrivial
      (FundamentalGroup (RoundedStageSystem.Stage E x n)
        (RoundedStageSystem.basepoint E x n)) :=
    ⟨⟨gₙ, 1, hgₙ_ne⟩⟩
  let K := roundedFullSurfaceStage E x n
  let hstage_free : IsFreeGroup
      (FundamentalGroup (RoundedStageSystem.Stage E x n)
        (RoundedStageSystem.basepoint E x n)) :=
    K.fundamentalGroup_isFreeGroup
      (roundedFullSurfaceStage_frontier_nonempty _hX E x n)
      (RoundedStageSystem.basepoint E x n)
  have hstage_ab : ¬ Subsingleton
      (Additive (Group.Abelianization
        (FundamentalGroup (RoundedStageSystem.Stage E x n)
          (RoundedStageSystem.basepoint E x n)))) :=
    @Helpers.nontrivial_additive_abelianization_of_isFreeGroup _ _ hstage_free
      (not_subsingleton_iff_nontrivial.mpr hstage_nontrivial)
  intro hambient_ab
  let hambient_mul : Subsingleton (Group.Abelianization (FundamentalGroup X x)) :=
    (@Additive.ofMul (Group.Abelianization (FundamentalGroup X x))).subsingleton_congr.mpr hambient_ab
  have hstage_mul : Subsingleton
      (Group.Abelianization
        (FundamentalGroup (RoundedStageSystem.Stage E x n)
          (RoundedStageSystem.basepoint E x n))) :=
    ⟨fun a b ↦ RoundedStageSystem.ambientAbelianizationInclusion_injective E x n
      (hambient_mul.elim _ _)⟩
  exact hstage_ab
    ((@Additive.ofMul
      (Group.Abelianization
        (FundamentalGroup (RoundedStageSystem.Stage E x n)
          (RoundedStageSystem.basepoint E x n)))).subsingleton_congr.mp hstage_mul)

/-- The additive abelianization of the fundamental group of a noncompact Riemann surface has no
nonzero natural-number torsion. -/
theorem noncompact_riemann_surface_abelianization_torsion_free
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (_hX : ¬ CompactSpace X) (x : X) (n : ℕ)
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    n ≠ 0 → n • a = 0 → a = 0 := by
  intro hn ha
  let E := complex_charted_compactExhaustion X
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
    (commutator (FundamentalGroup X x)) a.toMul
  obtain ⟨k, gk, hgk⟩ := RoundedStageSystem.exists_stage_preimage E x g
  let K := roundedFullSurfaceStage E x k
  let hstage_free : IsFreeGroup
      (FundamentalGroup (RoundedStageSystem.Stage E x k)
        (RoundedStageSystem.basepoint E x k)) :=
    K.fundamentalGroup_isFreeGroup
      (roundedFullSurfaceStage_frontier_nonempty _hX E x k)
      (RoundedStageSystem.basepoint E x k)
  let _ : IsFreeGroup
      (FundamentalGroup (RoundedStageSystem.Stage E x k)
        (RoundedStageSystem.basepoint E x k)) := hstage_free
  let b : Additive
      (Group.Abelianization
        (FundamentalGroup (RoundedStageSystem.Stage E x k)
          (RoundedStageSystem.basepoint E x k))) :=
    Additive.ofMul (Group.Abelianization.of gk)
  let f := MonoidHom.toAdditive
    (RoundedStageSystem.ambientAbelianizationInclusion E x k)
  have hb : f b = a := by
    apply Additive.toMul.injective
    change RoundedStageSystem.ambientAbelianizationInclusion E x k
        (Group.Abelianization.of gk) = a.toMul
    rw [RoundedStageSystem.ambientAbelianizationInclusion, Group.Abelianization.map_of, hgk]
    exact hg
  have hf : Function.Injective f := by
    intro u v huv
    apply Additive.toMul.injective
    apply RoundedStageSystem.ambientAbelianizationInclusion_injective E x k
    exact congrArg Additive.toMul huv
  have hnb : n • b = 0 := by
    apply hf
    rw [map_nsmul, hb, ha, map_zero]
  let e : Additive
        (Group.Abelianization
          (FundamentalGroup (RoundedStageSystem.Stage E x k)
            (RoundedStageSystem.basepoint E x k))) ≃+
      FreeAbelianGroup
        (IsFreeGroup.Generators
          (FundamentalGroup (RoundedStageSystem.Stage E x k)
            (RoundedStageSystem.basepoint E x k))) :=
    MulEquiv.toAdditive
      (IsFreeGroup.toFreeGroup
        (FundamentalGroup (RoundedStageSystem.Stage E x k)
          (RoundedStageSystem.basepoint E x k))).abelianizationCongr
  let eF := e.trans (FreeAbelianGroup.equivFinsupp _)
  have hb_zero : b = 0 := by
    apply eF.injective
    apply nsmul_right_injective hn
    simpa using congrArg eF hnb
  calc
    a = f b := hb.symm
    _ = f 0 := congrArg f hb_zero
    _ = 0 := map_zero f

/-- A noncompact simply connected Riemann surface admits a nested compact exhaustion by closed
topological disks. -/
theorem exists_compact_disk_exhaustion
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (_hX : ¬ CompactSpace X) (x : X)
    [Subsingleton (FundamentalGroup X x)] :
    ∃ K : ℕ → AmbientC1CompactSurface X,
      (∀ n, x ∈ interior (K n).carrier) ∧
      (∀ n, (K n).carrier ⊆ interior (K (n + 1)).carrier) ∧
      (∀ A : Set X, IsCompact A → ∃ n, A ⊆ interior (K n).carrier) ∧
      (∀ n, Nonempty ((K n).carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)) := by
  let E := complex_charted_compactExhaustion X
  let K : ℕ → AmbientC1CompactSurface X := roundedFullSurfaceStage E x
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro n
    exact basepoint_mem_roundedFullSurfaceStage_interior E x n
  · intro n
    exact roundedFullSurfaceStage_subset_interior_succ E x n
  · intro A hA
    exact exists_subset_roundedFullSurfaceStage_interior_of_isCompact E x hA
  · intro n
    let xK : (K n).carrier := RoundedStageSystem.basepoint E x n
    let _ : Subsingleton (FundamentalGroup (K n).carrier xK) :=
      RoundedStageSystem.stageFundamentalGroup_subsingleton E x n
    exact AmbientC1CompactSurface.compactSurfaceDiskCriterion (K n)
      (roundedFullSurfaceStage_frontier_nonempty _hX E x n) xK

/-- A group whose nontrivial abelianization is torsion-free admits a nonzero real additive
character. -/
theorem nontrivial_real_character_of_torsion_free_abelianization
    (G : Type*) [Group G]
    (h_nontrivial : ¬ Subsingleton (Additive (Group.Abelianization G)))
    (h_torsion_free : ∀ (n : ℕ) (a : Additive (Group.Abelianization G)),
      n ≠ 0 → n • a = 0 → a = 0) :
    ∃ χ : Additive G →+ ℝ, χ ≠ 0 := by
  let A := Additive (Group.Abelianization G)
  have hA_nontrivial : Nontrivial A := not_subsingleton_iff_nontrivial.mp h_nontrivial
  have hA_torsion_free : IsAddTorsionFree A := ⟨by
      intro n hn x y _ hxy
      apply sub_eq_zero.mp
      apply h_torsion_free n (x - y) hn
      rw [nsmul_sub]
      exact sub_eq_zero.mpr hxy⟩
  obtain ⟨a, ha⟩ : ∃ a : A, a ≠ 0 := @exists_ne A hA_nontrivial 0
  let i : ℤ →+ A := zmultiplesHom A a
  have hi : Function.Injective i := by
    intro m n hmn
    apply sub_eq_zero.mp
    haveI := hA_torsion_free
    apply (IsAddTorsionFree.zsmul_eq_zero_iff_left (n := m - n) ha).mp
    rw [sub_zsmul]
    have hmn' : m • a = n • a := by simpa [i] using hmn
    simp [hmn']
  obtain ⟨φ, hφ⟩ :=
    (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
      i hi (Int.castAddHom ℝ)
  have hφa : φ a = 1 := by
    have hφ_one := DFunLike.congr_fun hφ (1 : ℤ)
    simpa [i] using hφ_one
  let q : Additive G →+ A :=
    MonoidHom.toAdditive (Group.Abelianization.of : G →* Group.Abelianization G)
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) a.toMul
  have hqg : q (Additive.ofMul g) = a := by
    apply Additive.toMul.injective
    change Group.Abelianization.of g = a.toMul
    exact hg
  let χ : Additive G →+ ℝ := φ.comp q
  refine ⟨χ, ?_⟩
  intro hχ
  have hone : (1 : ℝ) = 0 := calc
    (1 : ℝ) = χ (Additive.ofMul g) := by
      rw [show χ (Additive.ofMul g) = φ (q (Additive.ofMul g)) from rfl, hqg, hφa]
    _ = 0 := by simp [hχ]
  exact (one_ne_zero : (1 : ℝ) ≠ 0) hone

/-- A noncompact Riemann surface whose fundamental group has no nonzero real additive
characters has trivial fundamental group. -/
theorem characterless_riemann_surface_fund_group
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (_hX : ¬ CompactSpace X) (x : X)
    [Subsingleton <| Additive (FundamentalGroup X x) →+ ℝ] :
    Subsingleton (FundamentalGroup X x) := by
  constructor
  intro g h
  by_contra hgh
  have hfund : ¬ Subsingleton (FundamentalGroup X x) := by
    intro hsub
    exact hgh (hsub.elim g h)
  have hab : ¬ Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) :=
    noncompact_riemann_surface_abelianization_nontrivial _hX x hfund
  obtain ⟨χ, hχ⟩ :=
    nontrivial_real_character_of_torsion_free_abelianization
      (FundamentalGroup X x) hab
      (noncompact_riemann_surface_abelianization_torsion_free _hX x)
  exact hχ (Subsingleton.elim χ 0)

/-- A compact bordered Riemann surface homeomorphic to a closed disk has an
interior uniformizing coordinate onto the unit disk, normalized at any chosen
interior point. -/
theorem bordered_disk_uniformization
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (K : AmbientC1CompactSurface X) (a : X) :
    a ∈ interior K.carrier →
    Nonempty (K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) →
    ∃ f : PartialDiffeomorph LeanEval.Geometry.mℂ LeanEval.Geometry.mℂ X ℂ
        ((⊤ : ℕ∞) : WithTop ℕ∞),
      f.source = interior K.carrier ∧
      f.target = Metric.ball (0 : ℂ) 1 ∧ f a = 0 := by
  intro ha hK
  obtain ⟨H⟩ := hK
  obtain ⟨D⟩ := BorderedDiskUniformization.exists_greenMapData K H a ha
  let f := BorderedDiskUniformization.ambientGreenPartialDiffeomorph H D
  exact ⟨f,
    BorderedDiskUniformization.ambientGreenPartialDiffeomorph_source H D,
    BorderedDiskUniformization.ambientGreenPartialDiffeomorph_target H D,
    BorderedDiskUniformization.ambientGreenPartialDiffeomorph_center H D⟩

open LeanEval.Geometry Set Metric Function Filter Topology Complex
open scoped Manifold ContDiff Topology

noncomputable section

/-- A noncompact simply connected Riemann surface admits a global complex-smooth
coordinate onto a simply connected plane domain. -/
theorem simply_connected_riemann_surface_planar_chart {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (hX : ¬ CompactSpace X) (x : X)
    [Subsingleton (FundamentalGroup X x)] :
    ∃ f : PartialDiffeomorph LeanEval.Geometry.mℂ LeanEval.Geometry.mℂ X ℂ
        ((⊤ : ℕ∞) : WithTop ℕ∞),
      f.source = Set.univ ∧ IsSimplyConnected f.target := by
  classical
  let _ : IsManifold mℂ (⊤ : WithTop ℕ∞) X :=
    complex_c1_manifold_is_analytic
  let _ : IsManifold mℂ ((⊤ : ℕ∞) : WithTop ℕ∞) X := inferInstance
  obtain ⟨K, hxK, hKnest, hKcof, hKdisk⟩ :=
    exists_compact_disk_exhaustion hX x
  let Omega : ℕ → Set X := fun n => interior (K n).carrier
  have hxOmega (n : ℕ) : x ∈ Omega n := hxK n
  have hOmega_succ (n : ℕ) : Omega n ⊆ Omega (n + 1) := by
    exact interior_subset.trans (hKnest n)
  have hOmega_mono : Monotone Omega := by
    apply monotone_nat_of_le_succ
    intro n
    exact hOmega_succ n
  have hOmega_open (n : ℕ) : IsOpen (Omega n) := isOpen_interior
  have hOmega_cover (p : X) : ∃ n, p ∈ Omega n := by
    obtain ⟨n, hn⟩ := hKcof {p} isCompact_singleton
    exact ⟨n, hn (mem_singleton p)⟩
  have hOmega_pair (p q : X) : ∃ n, p ∈ Omega n ∧ q ∈ Omega n := by
    obtain ⟨n, hn⟩ := hKcof {p, q} (isCompact_singleton.union isCompact_singleton)
    exact ⟨n, hn (mem_insert p {q}), hn (mem_insert_iff.mpr (Or.inr (mem_singleton q)))⟩
  have hchart : ∀ n, ∃ f : PartialDiffeomorph mℂ mℂ X ℂ
      ((⊤ : ℕ∞) : WithTop ℕ∞),
      f.source = Omega n ∧ f.target = ball (0 : ℂ) 1 ∧ f x = 0 := by
    intro n
    exact bordered_disk_uniformization (K n) x (hxK n) (hKdisk n)
  choose phi hphi_source hphi_target hphi_x using hchart
  let transition (m n : ℕ) (z : ℂ) : ℂ := phi n ((phi m).symm z)
  let tau (m n : ℕ) : PartialDiffeomorph mℂ mℂ ℂ ℂ
      ((⊤ : ℕ∞) : WithTop ℕ∞) := (phi m).symm.trans (phi n)
  have hball_tau_source {m n : ℕ} (hmn : m ≤ n) :
      ball (0 : ℂ) 1 ⊆ (tau m n).source := by
    intro z hz
    change z ∈ (phi m).target ∩ (phi m).symm ⁻¹' (phi n).source
    have hz' : z ∈ (phi m).target := hphi_target m ▸ hz
    refine ⟨hz', ?_⟩
    change (phi m).symm z ∈ (phi n).source
    rw [hphi_source]
    apply hOmega_mono hmn
    rw [← hphi_source]
    exact (phi m).symm.map_source hz'
  have transition_eq_tau (m n : ℕ) : transition m n = tau m n := rfl
  have transition_differentiableOn {m n : ℕ} (hmn : m ≤ n) :
      DifferentiableOn ℂ (transition m n) (ball (0 : ℂ) 1) := by
    have hsmooth := (tau m n).contMDiffOn
    have hdiff := (contMDiffOn_iff_contDiffOn.mp hsmooth).differentiableOn (by simp)
    rw [transition_eq_tau]
    exact hdiff.mono (hball_tau_source hmn)
  have transition_injOn {m n : ℕ} (hmn : m ≤ n) :
      Set.InjOn (transition m n) (ball (0 : ℂ) 1) := by
    rw [transition_eq_tau]
    exact (tau m n).injOn.mono (hball_tau_source hmn)
  have hphi_symm_zero (n : ℕ) : (phi n).symm 0 = x := by
    rw [← hphi_x n]
    exact (phi n).left_inv (hphi_source n ▸ hxOmega n)
  have transition_zero (m n : ℕ) : transition m n 0 = 0 := by
    simp only [transition, hphi_symm_zero, hphi_x]
  have transition_cocycle {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
      Set.EqOn (transition l n) (transition m n ∘ transition l m) (ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : z ∈ (phi l).target := hphi_target l ▸ hz
    have hp_l : (phi l).symm z ∈ (phi l).source := (phi l).symm.map_source hz'
    have hp_m : (phi l).symm z ∈ (phi m).source := by
      rw [hphi_source]
      apply hOmega_mono hlm
      rwa [← hphi_source]
    simp only [transition, Function.comp_apply]
    exact (congrArg (fun p => phi n p) ((phi m).left_inv hp_m)).symm
  let a : ℕ → ℂ := fun n => deriv (transition 0 n) 0
  have ha_ne (n : ℕ) : a n ≠ 0 := by
    exact TauCeti.deriv_ne_zero_of_injOn (transition_differentiableOn (Nat.zero_le n))
      isOpen_ball (transition_injOn (Nat.zero_le n)) (mem_ball_self zero_lt_one)
  have ha_eq {m n : ℕ} (hmn : m ≤ n) :
      a n = deriv (transition m n) 0 * a m := by
    have h0m_at : DifferentiableAt ℂ (transition 0 m) 0 :=
      (transition_differentiableOn (Nat.zero_le m)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hmn_at : DifferentiableAt ℂ (transition m n) 0 :=
      (transition_differentiableOn hmn).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hcomp := hmn_at.hasDerivAt.comp_of_eq 0 h0m_at.hasDerivAt
      (transition_zero 0 m).symm
    have hc := (transition_cocycle (Nat.zero_le m) hmn).deriv isOpen_ball
      (mem_ball_self zero_lt_one)
    change deriv (transition 0 n) 0 = _
    rw [hc, hcomp.deriv]
  let stage (m n : ℕ) (z : ℂ) : ℂ :=
    if m ≤ n then transition m n z / a n else 0
  let normalized (m n : ℕ) (z : ℂ) : ℂ :=
    (a m / a n) * transition m n z
  have stage_of_le {m n : ℕ} (hmn : m ≤ n) :
      stage m n = fun z => transition m n z / a n := by
    funext z
    simp [stage, hmn]
  have normalized_differentiableOn {m n : ℕ} (hmn : m ≤ n) :
      DifferentiableOn ℂ (normalized m n) (ball (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableWithinAt_const (c := a m / a n)).mul
      (transition_differentiableOn hmn z hz)
  have normalized_injOn {m n : ℕ} (hmn : m ≤ n) :
      Set.InjOn (normalized m n) (ball (0 : ℂ) 1) := by
    intro z hz w hw hzw
    apply transition_injOn hmn hz hw
    exact (mul_left_cancel₀ (div_ne_zero (ha_ne m) (ha_ne n))) hzw
  have normalized_zero {m n : ℕ} (hmn : m ≤ n) : normalized m n 0 = 0 := by
    simp [normalized, transition_zero]
  have normalized_deriv_zero {m n : ℕ} (hmn : m ≤ n) :
      deriv (normalized m n) 0 = 1 := by
    have hderiv_ne : deriv (transition m n) 0 ≠ 0 := by
      intro hzero
      apply ha_ne n
      rw [ha_eq hmn, hzero, zero_mul]
    have hd : deriv (normalized m n) 0 =
        (a m / a n) * deriv (transition m n) 0 := by
      simp [normalized]
    rw [hd, ha_eq hmn]
    field_simp [ha_ne m, hderiv_ne]
  have stage_locally_bounded (m : ℕ) :
      TauCeti.IsLocallyBoundedOn (stage m) (ball (0 : ℂ) 1) := by
    intro C hCsub hCcompact
    by_cases hCne : C.Nonempty
    · obtain ⟨z, hzC, hzmax⟩ :=
        hCcompact.exists_isMaxOn hCne continuous_norm.continuousOn
      have hr1 : ‖z‖ < 1 := by
        have := hCsub hzC
        simpa [mem_ball_zero_iff] using this
      refine ⟨‖z‖ * Real.exp (6 * ‖z‖ / (1 - ‖z‖ ^ 2)) / ‖a m‖, ?_⟩
      intro n w hw
      by_cases hmn : m ≤ n
      · have hgrowth := normalizedUnivalent_norm_le
          (normalized_differentiableOn hmn) (normalized_injOn hmn)
          (normalized_zero hmn) (normalized_deriv_zero hmn)
          (norm_nonneg z) hr1 (hzmax hw)
        have hstage : stage m n w = normalized m n w / a m := by
          rw [stage_of_le hmn]
          simp only [normalized]
          field_simp [ha_ne m, ha_ne n]
        rw [hstage, norm_div]
        exact div_le_div_of_nonneg_right hgrowth (norm_nonneg _)
      · rw [show stage m n w = 0 by simp [stage, hmn]]
        simp only [norm_zero]
        positivity
    · refine ⟨0, fun n z hz => ?_⟩
      exact (hCne ⟨z, hz⟩).elim
  have stage_differentiableOn (m n : ℕ) :
      DifferentiableOn ℂ (stage m n) (ball (0 : ℂ) 1) := by
    by_cases hmn : m ≤ n
    · rw [stage_of_le hmn]
      exact (transition_differentiableOn hmn).div_const _
    · simp only [stage, hmn, ↓reduceIte]
      exact differentiableOn_const 0
  have stage_injOn {m n : ℕ} (hmn : m ≤ n) :
      Set.InjOn (stage m n) (ball (0 : ℂ) 1) := by
    rw [stage_of_le hmn]
    intro z hz w hw hzw
    exact transition_injOn hmn hz hw ((div_left_inj' (ha_ne n)).mp hzw)
  have stage_deriv_zero {m n : ℕ} (hmn : m ≤ n) :
      deriv (stage m n) 0 = 1 / a m := by
    have hderiv_ne : deriv (transition m n) 0 ≠ 0 := by
      intro hzero
      apply ha_ne n
      rw [ha_eq hmn, hzero, zero_mul]
    rw [stage_of_le hmn, deriv_div_const, ha_eq hmn]
    field_simp [ha_ne m, hderiv_ne]
  let _ : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  let cstage (m n : ℕ) : C(ball (0 : ℂ) 1, ℂ) :=
    ⟨(ball (0 : ℂ) 1).domRestrict (stage m n),
      (stage_differentiableOn m n).continuousOn.domRestrict⟩
  have cstage_apply (m n : ℕ) (z : ball (0 : ℂ) 1) :
      cstage m n z = stage m n z := rfl
  have hcstage (m : ℕ) : IsCompact (closure (Set.range (cstage m))) :=
    TauCeti.isCompact_closure_range_of_isLocallyBoundedOn isOpen_ball
      (stage_differentiableOn m) (stage_locally_bounded m) (fun _ => rfl)
  let S (m : ℕ) : Set C(ball (0 : ℂ) 1, ℂ) := closure (Set.range (cstage m))
  let _ (m : ℕ) : CompactSpace (S m) :=
    isCompact_iff_compactSpace.mp (hcstage m)
  let allStages : ℕ → (∀ m, S m) := fun n m =>
    ⟨cstage m n, subset_closure ⟨n, rfl⟩⟩
  obtain ⟨limit, d, hd_mono, hd_tendsto⟩ := CompactSpace.tendsto_subseq allStages
  let g (m : ℕ) (z : ℂ) : ℂ :=
    if hz : z ∈ ball (0 : ℂ) 1 then (limit m : C(ball (0 : ℂ) 1, ℂ)) ⟨z, hz⟩ else 0
  have hstage_tendsto (m : ℕ) :
      TendstoLocallyUniformlyOn (fun j => stage m (d j)) (g m) atTop
        (ball (0 : ℂ) 1) := by
    have hcoord_sub : Tendsto (fun j => allStages (d j) m) atTop (𝓝 (limit m)) :=
      tendsto_pi_nhds.mp hd_tendsto m
    have hcoord : Tendsto (fun j => cstage m (d j)) atTop
        (𝓝 (limit m : C(ball (0 : ℂ) 1, ℂ))) :=
      (continuous_subtype_val.tendsto (limit m)).comp hcoord_sub
    have hlocal := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hcoord
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have hlim : g m ∘ (Subtype.val : ball (0 : ℂ) 1 → ℂ) =
        fun z => (limit m : C(ball (0 : ℂ) 1, ℂ)) z := by
      funext z
      simp only [g, Function.comp_apply, dif_pos z.2]
    rw [hlim]
    simpa only [cstage_apply] using hlocal
  have hg_differentiableOn (m : ℕ) :
      DifferentiableOn ℂ (g m) (ball (0 : ℂ) 1) :=
    (hstage_tendsto m).differentiableOn
      (Eventually.of_forall fun j => stage_differentiableOn m (d j)) isOpen_ball
  have eventually_stage_tail (m : ℕ) : ∀ᶠ j : ℕ in atTop, m ≤ d j := by
    filter_upwards [eventually_ge_atTop m] with j hj
    exact hj.trans (hd_mono.id_le j)
  have hg_deriv_zero (m : ℕ) : deriv (g m) 0 = 1 / a m := by
    have hderiv := (hstage_tendsto m).deriv
      (Eventually.of_forall fun j => stage_differentiableOn m (d j)) isOpen_ball
    have htend : Tendsto (fun j => deriv (stage m (d j)) 0) atTop
        (𝓝 (deriv (g m) 0)) := by
      simpa [Function.comp_def] using hderiv.tendsto_at (mem_ball_self zero_lt_one)
    apply tendsto_nhds_unique htend
    exact tendsto_const_nhds.congr'
      ((eventually_stage_tail m).mono fun j hj => (stage_deriv_zero hj).symm)
  have hg_injOn (m : ℕ) : Set.InjOn (g m) (ball (0 : ℂ) 1) := by
    rcases TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun j => stage_differentiableOn m (d j))
      (hstage_tendsto m)
      ((eventually_stage_tail m).mono fun j hj => stage_injOn hj) with hinj | ⟨v, hv⟩
    · exact hinj
    · exfalso
      apply one_div_ne_zero (ha_ne m)
      rw [← hg_deriv_zero m]
      have hderiv := (show Set.EqOn (g m) (fun _ => v) (ball (0 : ℂ) 1) from hv).deriv
        isOpen_ball (mem_ball_self zero_lt_one)
      simpa using hderiv
  have hphi_mem_ball {m : ℕ} {p : X} (hp : p ∈ Omega m) :
      phi m p ∈ ball (0 : ℂ) 1 := by
    rw [← hphi_target]
    exact (phi m).map_source (hphi_source m ▸ hp)
  have stage_chart {m n : ℕ} (hmn : m ≤ n) {p : X} (hp : p ∈ Omega m) :
      stage m n (phi m p) = phi n p / a n := by
    rw [stage_of_le hmn]
    simp only [transition]
    exact congrArg (fun q => phi n q / a n)
      ((phi m).left_inv (hphi_source m ▸ hp))
  have hg_compatible (m l : ℕ) {p : X} (hpm : p ∈ Omega m) (hpl : p ∈ Omega l) :
      g m (phi m p) = g l (phi l p) := by
    have hm_tend := (hstage_tendsto m).tendsto_at (hphi_mem_ball hpm)
    have hl_tend := (hstage_tendsto l).tendsto_at (hphi_mem_ball hpl)
    have heq : (fun j => stage m (d j) (phi m p)) =ᶠ[atTop]
        (fun j => stage l (d j) (phi l p)) := by
      filter_upwards [eventually_stage_tail m, eventually_stage_tail l] with j hmj hlj
      rw [stage_chart hmj hpm, stage_chart hlj hpl]
    exact tendsto_nhds_unique hm_tend (hl_tend.congr' heq.symm)
  choose stageIndex hstageIndex using hOmega_cover
  let F : X → ℂ := fun p => g (stageIndex p) (phi (stageIndex p) p)
  have hF_eq (m : ℕ) : Set.EqOn F (g m ∘ phi m) (Omega m) := by
    intro p hp
    exact hg_compatible (stageIndex p) m (hstageIndex p) hp
  have hF_injective : Function.Injective F := by
    intro p q hpq
    obtain ⟨m, hpm, hqm⟩ := hOmega_pair p q
    apply (phi m).injOn (hphi_source m ▸ hpm) (hphi_source m ▸ hqm)
    apply hg_injOn m (hphi_mem_ball hpm) (hphi_mem_ball hqm)
    have hpF := hF_eq m hpm
    have hqF := hF_eq m hqm
    change F p = g m (phi m p) at hpF
    change F q = g m (phi m q) at hqF
    rw [← hpF, ← hqF, hpq]
  let _ : PathConnectedSpace X := complex_charted_pathConnectedSpace
  have hX_simplyConnected : SimplyConnectedSpace X := by
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨inferInstance, ?_⟩
    intro y loop
    let baseChange := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y
    have hsub : Subsingleton (FundamentalGroup X y) :=
      ⟨fun u v => baseChange.symm.injective
        (Subsingleton.elim (baseChange.symm u) (baseChange.symm v))⟩
    exact Quotient.eq.mp (congrArg CategoryTheory.End.asHom
      (@Subsingleton.elim _ hsub (FundamentalGroup.fromPath ⟦loop⟧)
        (FundamentalGroup.fromPath ⟦Path.refl y⟧)))
  let planeEquiv (m : ℕ) : OpenPartialHomeomorph ℂ ℂ :=
    TauCeti.DifferentiableOn.toOpenPartialHomeomorph
      (hg_differentiableOn m) isOpen_ball (hg_injOn m)
  let planeDiffeomorph (m : ℕ) :
      PartialDiffeomorph mℂ mℂ ℂ ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph (planeEquiv m)
      ((complex_differentiable_on_is_analytic isOpen_ball
        (hg_differentiableOn m)).of_le le_top)
      ((complex_differentiable_on_is_analytic
        (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
          (hg_differentiableOn m) (hg_injOn m))
        (TauCeti.DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
          (hg_differentiableOn m) isOpen_ball (hg_injOn m))).of_le le_top)
  have planeDiffeomorph_source (m : ℕ) :
      (planeDiffeomorph m).source = ball (0 : ℂ) 1 := by
    rfl
  have planeDiffeomorph_apply (m : ℕ) (z : ℂ) : planeDiffeomorph m z = g m z := by
    rfl
  have hF_local : IsLocalDiffeomorph mℂ mℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    intro p
    let m := stageIndex p
    let Psi := (phi m).trans (planeDiffeomorph m)
    have hp : p ∈ Omega m := hstageIndex p
    have hpPsi : p ∈ Psi.source := by
      change p ∈ (phi m).source ∩ phi m ⁻¹' (planeDiffeomorph m).source
      refine ⟨hphi_source m ▸ hp, ?_⟩
      rw [planeDiffeomorph_source m]
      exact hphi_mem_ball hp
    refine ⟨Psi, hpPsi, ?_⟩
    intro q hq
    have hqsource : q ∈ (phi m).source := by
      exact hq.1
    have hqOmega : q ∈ Omega m := hphi_source m ▸ hqsource
    change F q = planeDiffeomorph m (phi m q)
    have hFq := hF_eq m hqOmega
    change F q = g m (phi m q) at hFq
    exact hFq.trans (planeDiffeomorph_apply m (phi m q)).symm
  let U : TopologicalSpace.Opens ℂ := hF_local.image
  let xU : U := ⟨F x, ⟨x, rfl⟩⟩
  let inclusion := BorderedDiskUniformization.openSubsetInclusionPartialDiffeomorph U ⟨xU⟩
  let F' : X → U := inclusion.symm ∘ F
  have hF'_val (p : X) : (F' p : ℂ) = F p := by
    change inclusion (inclusion.symm (F p)) = F p
    apply inclusion.right_inv
    rw [BorderedDiskUniformization.openSubsetInclusionPartialDiffeomorph_target]
    exact ⟨p, rfl⟩
  have hF'_bijective : Function.Bijective F' := by
    constructor
    · intro p q hpq
      apply hF_injective
      rw [← hF'_val p, ← hF'_val q, hpq]
    · intro y
      obtain ⟨p, hp⟩ := y.2
      refine ⟨p, Subtype.ext ?_⟩
      rw [hF'_val]
      exact hp
  have hF'_local : IsLocalDiffeomorph mℂ mℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F' := by
    intro p
    have hFp : F p ∈ inclusion.symm.source := by
      change F p ∈ inclusion.target
      rw [BorderedDiskUniformization.openSubsetInclusionPartialDiffeomorph_target]
      exact ⟨p, rfl⟩
    have hi : IsLocalDiffeomorphAt mℂ mℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        inclusion.symm (F p) :=
      PartialDiffeomorph.isLocalDiffeomorphAt mℂ mℂ _ inclusion.symm hFp
    exact IsLocalDiffeomorphAt.comp (I := mℂ) (J := mℂ) (K := mℂ)
      (M := X) (N := ℂ) (P := U) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (hF_local p) hi
  let D : Diffeomorph mℂ mℂ X U ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    hF'_local.diffeomorphOfBijective hF'_bijective
  let f : PartialDiffeomorph mℂ mℂ X ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    D.toPartialDiffeomorph.trans inclusion
  have hf_source : f.source = Set.univ := by
    calc
      f.source = D.toPartialDiffeomorph.source :=
        BorderedDiskUniformization.partialDiffeomorph_trans_source_of_right_eq_univ
          D.toPartialDiffeomorph inclusion
          (BorderedDiskUniformization.openSubsetInclusionPartialDiffeomorph_source U ⟨xU⟩)
      _ = Set.univ := rfl
  have hf_target : f.target = Set.range F := by
    calc
      f.target = inclusion.target :=
        BorderedDiskUniformization.partialDiffeomorph_trans_target_of_left_eq_univ
          D.toPartialDiffeomorph inclusion rfl
      _ = (U : Set ℂ) :=
        BorderedDiskUniformization.openSubsetInclusionPartialDiffeomorph_target U ⟨xU⟩
      _ = Set.range F := rfl
  refine ⟨f, hf_source, ?_⟩
  rw [hf_target]
  have hEmbedding : Topology.IsOpenEmbedding F :=
    hF_local.isLocalHomeomorph.isOpenEmbedding_of_injective hF_injective
  have himage := hEmbedding.isEmbedding.isSimplyConnected_image (s := (Set.univ : Set X))
  rw [Set.image_univ] at himage
  apply himage.mpr
  let _ : SimplyConnectedSpace X := hX_simplyConnected
  exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace

/-- A noncompact Riemann surface with trivial fundamental group is smoothly equivalent either to
the complex plane or to the upper half-plane. -/
theorem uniformization_of_trivial_fund_group
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold LeanEval.Geometry.mℂ 1 X]
    (_hX : ¬ CompactSpace X) (x : X)
    [Subsingleton (FundamentalGroup X x)] :
    Nonempty (Diffeomorph LeanEval.Geometry.mℂ LeanEval.Geometry.mℂ X ℂ
      ((⊤ : ℕ∞) : WithTop ℕ∞)) ∨
    Nonempty (Diffeomorph LeanEval.Geometry.mℂ LeanEval.Geometry.mℂ X UpperHalfPlane
      ((⊤ : ℕ∞) : WithTop ℕ∞)) := by
  obtain ⟨f, hf_source, hf_simplyConnected⟩ :=
    simply_connected_riemann_surface_planar_chart _hX x
  have hf_target_nonempty : f.target.Nonempty := by
    refine ⟨f x, f.map_source ?_⟩
    rw [hf_source]
    exact Set.mem_univ x
  rcases simply_connected_planar_domain_uniformization f.target hf_target_nonempty
      f.open_target hf_simplyConnected with ⟨g, hg_source, hg_target⟩ |
        ⟨g, hg_source, hg_target⟩
  · let fg := f.trans g
    have hfg_source : fg.source = Set.univ := by
      have hsource : fg.source = f.source := by
        change f.source ∩ f ⁻¹' g.source = f.source
        apply Set.Subset.antisymm Set.inter_subset_left
        intro p hp
        refine ⟨hp, ?_⟩
        change f p ∈ g.source
        rw [hg_source]
        exact f.map_source hp
      exact hsource.trans hf_source
    have hfg_target : fg.target = Set.univ := by
      have htarget : fg.target = g.target := by
        change g.target ∩ g.symm ⁻¹' f.target = g.target
        apply Set.Subset.antisymm Set.inter_subset_left
        intro z hz
        refine ⟨hz, ?_⟩
        change g.symm z ∈ f.target
        rw [← hg_source]
        exact g.map_target hz
      exact htarget.trans hg_target
    have hfg_local : IsLocalDiffeomorph mℂ mℂ
        ((⊤ : ℕ∞) : WithTop ℕ∞) fg := by
      intro p
      exact PartialDiffeomorph.isLocalDiffeomorphAt mℂ mℂ _ fg
        (hfg_source.symm ▸ Set.mem_univ p)
    have hfg_bijective : Function.Bijective fg :=
      ⟨fg.toPartialEquiv.injective_of_source_eq_univ hfg_source,
        fg.toPartialEquiv.surjective_of_target_eq_univ hfg_target⟩
    exact Or.inl ⟨hfg_local.diffeomorphOfBijective hfg_bijective⟩
  · let fg := f.trans g
    have hfg_source : fg.source = Set.univ := by
      have hsource : fg.source = f.source := by
        change f.source ∩ f ⁻¹' g.source = f.source
        apply Set.Subset.antisymm Set.inter_subset_left
        intro p hp
        refine ⟨hp, ?_⟩
        change f p ∈ g.source
        rw [hg_source]
        exact f.map_source hp
      exact hsource.trans hf_source
    have hfg_target : fg.target = UpperHalfPlane.upperHalfPlaneSet := by
      have htarget : fg.target = g.target := by
        change g.target ∩ g.symm ⁻¹' f.target = g.target
        apply Set.Subset.antisymm Set.inter_subset_left
        intro z hz
        refine ⟨hz, ?_⟩
        change g.symm z ∈ f.target
        rw [← hg_source]
        exact g.map_target hz
      exact htarget.trans hg_target
    let upper : PartialDiffeomorph mℂ mℂ ℂ UpperHalfPlane
        ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      { toPartialEquiv := UpperHalfPlane.ofComplex.toPartialEquiv
        open_source := UpperHalfPlane.ofComplex.open_source
        open_target := UpperHalfPlane.ofComplex.open_target
        contMDiffOn_toFun := by
          intro z hz
          apply (UpperHalfPlane.contMDiffAt_ofComplex
            (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) ?_).contMDiffWithinAt
          simpa [UpperHalfPlane.ofComplex, UpperHalfPlane.range_coe] using hz
        contMDiffOn_invFun := by
          change ContMDiffOn mℂ mℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
            ((↑) : UpperHalfPlane → ℂ) UpperHalfPlane.ofComplex.target
          exact UpperHalfPlane.contMDiff_coe.contMDiffOn }
    have hupper_source : upper.source = UpperHalfPlane.upperHalfPlaneSet := by
      change UpperHalfPlane.ofComplex.source = UpperHalfPlane.upperHalfPlaneSet
      simp [UpperHalfPlane.ofComplex, UpperHalfPlane.range_coe]
    have hupper_target : upper.target = Set.univ := by
      change UpperHalfPlane.ofComplex.target = Set.univ
      simp [UpperHalfPlane.ofComplex]
    let F := fg.trans upper
    have hF_source : F.source = Set.univ := by
      have hsource : F.source = fg.source := by
        change fg.source ∩ fg ⁻¹' upper.source = fg.source
        apply Set.Subset.antisymm Set.inter_subset_left
        intro p hp
        refine ⟨hp, ?_⟩
        change fg p ∈ upper.source
        rw [hupper_source, ← hfg_target]
        exact fg.map_source hp
      exact hsource.trans hfg_source
    have hF_target : F.target = Set.univ := by
      have htarget : F.target = upper.target := by
        change upper.target ∩ upper.symm ⁻¹' fg.target = upper.target
        apply Set.Subset.antisymm Set.inter_subset_left
        intro z hz
        refine ⟨hz, ?_⟩
        change upper.symm z ∈ fg.target
        rw [hfg_target, ← hupper_source]
        exact upper.map_target hz
      exact htarget.trans hupper_target
    have hF_local : IsLocalDiffeomorph mℂ mℂ
        ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
      intro p
      exact PartialDiffeomorph.isLocalDiffeomorphAt mℂ mℂ _ F
        (hF_source.symm ▸ Set.mem_univ p)
    have hF_bijective : Function.Bijective F :=
      ⟨F.toPartialEquiv.injective_of_source_eq_univ hF_source,
        F.toPartialEquiv.surjective_of_target_eq_univ hF_target⟩
    exact Or.inr ⟨hF_local.diffeomorphOfBijective hF_bijective⟩


end

attribute [instance 10000] NormedField.toNormedCommRing
theorem uniformization {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (hX : ¬ CompactSpace X) (x : X) [Subsingleton <| Additive (FundamentalGroup X x) →+ ℝ] :
    Nonempty (X ≃ₘ⟮mℂ, mℂ⟯ ℂ) ∨ Nonempty (X ≃ₘ⟮mℂ, mℂ⟯ UpperHalfPlane) := by
  let _ : IsManifold mℂ (⊤ : WithTop ℕ∞) X :=
    complex_c1_manifold_is_analytic
  let _ : Subsingleton (FundamentalGroup X x) :=
    characterless_riemann_surface_fund_group hX x
  exact uniformization_of_trivial_fund_group hX x

end Submission
