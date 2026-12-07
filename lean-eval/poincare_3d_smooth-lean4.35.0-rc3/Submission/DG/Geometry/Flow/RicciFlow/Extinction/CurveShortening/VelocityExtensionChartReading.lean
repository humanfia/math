-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionEuclidean.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionManifoldFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopyFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionLocalGluing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartLocal.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionTraceCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartReading.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Maps.Proper.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BoundaryIsotopy
import Submission.DG.Analysis.Calculus.Inverse.SmoothLocalInverse
import Submission.DG.Geometry.Connection.ChartFrame.ChartSection
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistence
import Submission.DG.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtension.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def graphLift (γ : ℝ → ContinuousFreeLoop E) : ℝ × ℝ → ℝ × E :=
  fun q => (q.1, γ q.1 (q.2 : Surgery.Topology.Circle))

def velocityLift (γ : ℝ → ContinuousFreeLoop E) (q : ℝ × ℝ) : E :=
  deriv (fun s : ℝ => γ s (q.2 : Surgery.Topology.Circle)) q.1

omit [FiniteDimensional ℝ E] in
theorem velocityLift_eq_of_graphLift_eq {γ : ℝ → ContinuousFreeLoop E}
    (hemb : ∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ t z)) {y y' : ℝ × ℝ}
    (h : graphLift γ y = graphLift γ y') : velocityLift γ y = velocityLift γ y' := by
  have h1 : y.1 = y'.1 := congrArg (fun z : ℝ × E => z.1) h
  have h2 : γ y.1 (y.2 : Surgery.Topology.Circle) =
      γ y'.1 (y'.2 : Surgery.Topology.Circle) := congrArg (fun z : ℝ × E => z.2) h
  have h3 : γ y.1 (y.2 : Surgery.Topology.Circle) =
      γ y.1 (y'.2 : Surgery.Topology.Circle) := by rw [← h1] at h2; exact h2
  have hz : (y.2 : Surgery.Topology.Circle) = (y'.2 : Surgery.Topology.Circle) := hemb y.1 h3
  have hfun : (fun s : ℝ => γ s (y.2 : Surgery.Topology.Circle)) =
      (fun s : ℝ => γ s (y'.2 : Surgery.Topology.Circle)) := by
    funext s
    rw [hz]
  simp only [velocityLift, h1, hfun]

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_graphLift {γ : ℝ → ContinuousFreeLoop E} {O : Set (ℝ × ℝ)}
    (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)) O) :
    ContDiffOn ℝ ∞ (graphLift γ) O := by
  have hfst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.1) O := contDiff_fst.contDiffOn
  have h := hfst.prodMk hγ
  exact h

theorem exists_local_velocityExtension {γ : ℝ → ContinuousFreeLoop E} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)) O)
    {p : ℝ × ℝ} (hp : p ∈ O)
    (hinj : Function.Injective (fderiv ℝ (graphLift γ) p)) :
    ∃ V W σ, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ IsOpen W ∧ graphLift γ p ∈ W ∧
      ContDiffOn ℝ ∞ σ W ∧ MapsTo (graphLift γ) V W ∧
      (∀ y ∈ V, σ (graphLift γ y) = y) ∧
      (∀ y ∈ V, velocityLift γ (σ (graphLift γ y)) = velocityLift γ y) := by
  obtain ⟨r, U, V, hU, hpU, hV, hpV, hVsub, hr, hleft, -⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_local_leftInverse hO
      (contDiffOn_graphLift hγ) hp hinj
  refine ⟨V ∩ (O ∩ (graphLift γ) ⁻¹' U), U, r, ?_, ?_, ?_, hU, hpU, hr, ?_, ?_, ?_⟩
  · exact hV.inter ((contDiffOn_graphLift hγ).continuousOn.isOpen_inter_preimage hO hU)
  · exact ⟨hpV, hp, hpU⟩
  · intro y hy
    exact hVsub hy.1
  · rintro y ⟨-, -, hyU⟩
    exact hyU
  · rintro y ⟨hyV, -⟩
    exact hleft y hyV
  · rintro y ⟨hyV, -⟩
    rw [hleft y hyV]

theorem coe_add_intCast_period (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : Surgery.Topology.Circle) = (x : Surgery.Topology.Circle) := by
  rw [show x + (k : ℝ) = x + k • (1 : ℝ) by simp [zsmul_eq_mul]]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period (1 : ℝ), smul_zero, add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem graphLift_add_intCast {γ : ℝ → ContinuousFreeLoop E} (t x : ℝ) (k : ℤ) :
    graphLift γ (t, x + (k : ℝ)) = graphLift γ (t, x) := by
  simp only [graphLift, Prod.mk.injEq, true_and]
  rw [coe_add_intCast_period]

omit [FiniteDimensional ℝ E] in
theorem velocityLift_add_intCast {γ : ℝ → ContinuousFreeLoop E} (t x : ℝ) (k : ℤ) :
    velocityLift γ (t, x + (k : ℝ)) = velocityLift γ (t, x) := by
  have hfun : (fun s : ℝ => γ s ((x + (k : ℝ) : ℝ) : Surgery.Topology.Circle)) =
      (fun s : ℝ => γ s (x : Surgery.Topology.Circle)) := by
    funext s
    rw [coe_add_intCast_period]
  simp only [velocityLift, hfun]

theorem exists_lift_mem_Ico (z : Surgery.Topology.Circle) :
    ∃ x : ℝ, x ∈ Ico (0 : ℝ) 1 ∧ (x : Surgery.Topology.Circle) = z := by
  have hp : (0 : ℝ) < 1 := by norm_num
  refine ⟨((QuotientAddGroup.equivIcoMod hp 0 z : Set.Ico (0:ℝ) (0 + 1)) : ℝ), ?_, ?_⟩
  · simpa using (QuotientAddGroup.equivIcoMod hp 0 z).2
  · have h := (QuotientAddGroup.equivIcoMod hp 0).symm_apply_apply z
    rw [QuotientAddGroup.equivIcoMod_symm_apply] at h
    exact h

theorem exists_lift_mem_Icc (z : Surgery.Topology.Circle) :
    ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (x : Surgery.Topology.Circle) = z := by
  obtain ⟨x, hx, hxz⟩ := exists_lift_mem_Ico z
  exact ⟨x, ⟨hx.1, hx.2.le⟩, hxz⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_graphLift {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))) :
    Continuous (graphLift γ) := by
  rw [← continuousOn_univ]
  exact (contDiffOn_graphLift hγ.contDiffOn).continuousOn

omit [FiniteDimensional ℝ E] in
theorem contDiff_velocityLift {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))) :
    ContDiff ℝ ∞ (velocityLift γ) := by
  have hjoint : ContDiff ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => γ p.2 (p.1.2 : Surgery.Topology.Circle)) :=
    hγ.comp (contDiff_snd.prodMk contDiff_fst.snd)
  have h1 : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => fderiv ℝ (fun s : ℝ => γ s (q.2 : Surgery.Topology.Circle)) q.1) :=
    ContDiff.fderiv
      (f := fun (q : ℝ × ℝ) (s : ℝ) => γ s (q.2 : Surgery.Topology.Circle))
      hjoint contDiff_fst (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have h2 : ContDiff ℝ ∞
      (fun q : ℝ × ℝ =>
        (fderiv ℝ (fun s : ℝ => γ s (q.2 : Surgery.Topology.Circle)) q.1) (1 : ℝ)) :=
    h1.clm_apply contDiff_const
  convert h2 using 1
  funext q
  simp only [velocityLift, fderiv_apply_one_eq_deriv]

theorem exists_local_target_extension {γ : ℝ → ContinuousFreeLoop E} {A : Set (ℝ × ℝ)}
    (hA : IsCompact A)
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (hi : ∀ q : ℝ × ℝ, Function.Injective (fderiv ℝ (graphLift γ) q))
    (hemb : ∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (p : ℝ × ℝ) :
    ∃ U g, IsOpen U ∧ graphLift γ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ A, graphLift γ y ∈ U → g (graphLift γ y) = velocityLift γ y := by
  obtain ⟨V, W, σ, hV, hpV, -, hW, hpW, hσ, -, hleft, -⟩ :=
    exists_local_velocityExtension isOpen_univ hγ.contDiffOn (mem_univ p) (hi p)
  let V' : Set (ℝ × ℝ) := {y : ℝ × ℝ | ∃ k : ℤ, (y.1, y.2 - (k : ℝ)) ∈ V}
  have hV'open : IsOpen V' := by
    have : V' = ⋃ k : ℤ, {y : ℝ × ℝ | (y.1, y.2 - (k : ℝ)) ∈ V} := by
      ext y; simp [V']
    rw [this]
    refine isOpen_iUnion fun k => hV.preimage ?_
    exact continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hpV' : p ∈ V' := ⟨0, by simpa using hpV⟩
  have hV'val : ∀ y ∈ V', velocityLift γ (σ (graphLift γ y)) = velocityLift γ y := by
    rintro y ⟨k, hk⟩
    have hgraph : graphLift γ y = graphLift γ (y.1, y.2 - (k : ℝ)) := by
      conv_lhs => rw [show y = (y.1, (y.2 - (k : ℝ)) + (k : ℝ)) by simp]
      exact graphLift_add_intCast y.1 (y.2 - (k : ℝ)) k
    rw [hgraph, hleft _ hk]
    simpa using (velocityLift_add_intCast (γ := γ) y.1 (y.2 - (k : ℝ)) k).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
  have hBclosed : IsClosed (A ∩ (V'ᶜ ∩ (graphLift γ) ⁻¹' Metric.closedBall (graphLift γ p) r)) :=
    (hA.isClosed.inter (hV'open.isClosed_compl.inter
      (Metric.isClosed_closedBall.preimage (continuous_graphLift hγ))))
  have hBcomp : IsCompact (A ∩ (V'ᶜ ∩ (graphLift γ) ⁻¹' Metric.closedBall (graphLift γ p) r)) :=
    hA.of_isClosed_subset hBclosed fun y hy => hy.1
  have hgp : graphLift γ p ∉
      graphLift γ '' (A ∩ (V'ᶜ ∩ (graphLift γ) ⁻¹' Metric.closedBall (graphLift γ p) r)) := by
    rintro ⟨y, hy, hyeq⟩
    have h1 : y.1 = p.1 := congrArg (fun z : ℝ × E => z.1) hyeq
    have h2 : γ p.1 (y.2 : Surgery.Topology.Circle) =
        γ p.1 (p.2 : Surgery.Topology.Circle) := by
      have := congrArg (fun z : ℝ × E => z.2) hyeq
      simpa only [graphLift, h1] using this
    have h3 : (y.2 : Surgery.Topology.Circle) = (p.2 : Surgery.Topology.Circle) := hemb p.1 h2
    have h4 : y.2 - p.2 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_iff_sub_mem.mp h3)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h4
    have hk' : (k : ℝ) = y.2 - p.2 := by simpa using hk
    have : y.2 - (k : ℝ) = p.2 := by linarith
    exact hy.2.1 ⟨k, by
      rw [show (y.1, y.2 - (k : ℝ)) = p by ext <;> simp [h1, this]]
      exact hpV⟩
  refine ⟨Metric.ball (graphLift γ p) r ∩
      (graphLift γ '' (A ∩ (V'ᶜ ∩ (graphLift γ) ⁻¹' Metric.closedBall (graphLift γ p) r)))ᶜ,
    fun q => velocityLift γ (σ q),
    Metric.isOpen_ball.inter (hBcomp.image (continuous_graphLift hγ)).isClosed.isOpen_compl,
    ⟨Metric.mem_ball_self hr, hgp⟩, ?_, ?_⟩
  · refine ContDiffOn.comp (t := univ) (contDiff_velocityLift hγ).contDiffOn (hσ.mono ?_) ?_
    · exact fun q hq => hball hq.1
    exact fun q _ => mem_univ _
  · intro y hyA hyU
    have hyB : ¬ (y ∈ A ∩ (V'ᶜ ∩ (graphLift γ) ⁻¹' Metric.closedBall (graphLift γ p) r)) :=
      fun h => hyU.2 ⟨y, h, rfl⟩
    have hyV' : y ∈ V' := by
      by_contra h
      exact hyB ⟨hyA, h, Metric.ball_subset_closedBall hyU.1⟩
    exact hV'val y hyV'

omit [FiniteDimensional ℝ E] in
private theorem contDiff_smul_of_tsupport_subset {ρ : ℝ × E → ℝ} {g : ℝ × E → E}
    {O : Set (ℝ × E)}
    (hρ : ContDiff ℝ ∞ ρ) (hg : ContDiffOn ℝ ∞ g O) (hO : IsOpen O)
    (hsub : tsupport ρ ⊆ O) : ContDiff ℝ ∞ (fun y => ρ y • g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport ρ
  · exact (hρ.contDiffAt.smul ((hg y (hsub hy)).contDiffAt (hO.mem_nhds (hsub hy))))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [hz, Pi.zero_apply, zero_smul]

theorem exists_contDiff_eqOn_of_localCover {ι : Type*} {K : Set (ℝ × E)} (hK : IsCompact K)
    (s : Finset ι) (U : ι → Set (ℝ × E)) (hUo : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i ∈ s, U i) {g : ι → ℝ × E → E} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ (K ∩ U i) ∩ U j, g i q = g j q) :
    ∃ G : ℝ × E → E, ContDiff ℝ ∞ G ∧ ∀ i ∈ s, ∀ q ∈ K ∩ U i, G q = g i q := by
  classical
  let U' : Option {i // i ∈ s} → Set (ℝ × E) := fun o =>
    match o with
    | none => Kᶜ
    | some i => U i.1
  have hU'o : ∀ o, IsOpen (U' o) := by
    rintro (_ | i)
    · exact hK.isClosed.isOpen_compl
    · exact hUo i.1
  have hcover' : (univ : Set (ℝ × E)) ⊆ ⋃ o, U' o := by
    intro q _
    by_cases hq : q ∈ K
    · obtain ⟨i, his, hqi⟩ := mem_iUnion₂.mp (hcover hq)
      exact mem_iUnion.mpr ⟨some ⟨i, his⟩, hqi⟩
    · exact mem_iUnion.mpr ⟨none, hq⟩
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ × E)) isClosed_univ U' hU'o hcover'
  let G' : Option {i // i ∈ s} → ℝ × E → E := fun o =>
    match o with
    | none => fun _ => 0
    | some i => g i.1
  have hG' : ∀ o, ContDiffOn ℝ ∞ (G' o) (U' o) := by
    rintro (_ | i)
    · exact contDiffOn_const
    · exact hg i.1
  refine ⟨fun q => ∑ o, ρ o q • G' o q, ?_, ?_⟩
  · refine ContDiff.sum fun o _ =>
      contDiff_smul_of_tsupport_subset (contMDiff_iff_contDiff.mp (ρ o).2) (hG' o) (hU'o o) (hρ o)
  · intro i his q hqi
    have hsum : ∑ o, ρ o q = 1 := by
      have h := ρ.sum_eq_one (mem_univ q)
      rwa [finsum_eq_sum_of_fintype] at h
    have hcongr : ∑ o, ρ o q • G' o q = ∑ o, ρ o q • g i q := by
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases h0 : ρ o q = 0
      · rw [h0, zero_smul, zero_smul]
      · have hmem : q ∈ U' o := hρ o (subset_closure (Function.mem_support.mpr h0))
        cases o with
        | none => exact absurd hqi.1 hmem
        | some j =>
          have hj := hcons j.1 j.2 i his q ⟨⟨hqi.1, hmem⟩, hqi.2⟩
          simp only [G']
          rw [hj]
    change (∑ o, ρ o q • G' o q) = g i q
    rw [hcongr, ← Finset.sum_smul, hsum, one_smul]

theorem exists_contDiff_loopFamilyVelocity (a b : ℝ) (γ : ℝ → ContinuousFreeLoop E)
    (hemb : ∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (hi : ∀ q : ℝ × ℝ, Function.Injective (fderiv ℝ (graphLift γ) q)) :
    ∃ X : ℝ → E → E, ContDiff ℝ ∞ (fun q : ℝ × E => X q.1 q.2) ∧
      ∀ t ∈ Icc a b, ∀ z : Surgery.Topology.Circle,
        X t (γ t z) = deriv (fun s : ℝ => γ s z) t := by
  classical
  set A : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1 with hAdef
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ p : A, ∃ U g, IsOpen U ∧ graphLift γ p.1 ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ A, graphLift γ y ∈ U → g (graphLift γ y) = velocityLift γ y :=
    fun p => exists_local_target_extension hA hγ hi hemb p.1
  choose U g hUo hUp hgs hgval using hloc
  have hK : IsCompact (graphLift γ '' A) := hA.image (continuous_graphLift hγ)
  have hcover : graphLift γ '' A ⊆ ⋃ p : A, U p := by
    rintro _ ⟨y, hyA, rfl⟩
    exact mem_iUnion.mpr ⟨⟨y, hyA⟩, hUp ⟨y, hyA⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo hcover
  have hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ ((graphLift γ '' A) ∩ U i) ∩ U j,
      g i q = g j q := by
    rintro i _ j _ q ⟨⟨⟨y, hyA, hyq⟩, hqi⟩, hqj⟩
    have h1 : g i (graphLift γ y) = velocityLift γ y := hgval i y hyA (by rw [hyq]; exact hqi)
    have h2 : g j (graphLift γ y) = velocityLift γ y := hgval j y hyA (by rw [hyq]; exact hqj)
    rw [← hyq, h1, h2]
  obtain ⟨G, hG, hGeq⟩ := exists_contDiff_eqOn_of_localCover hK s U hUo hs hgs hcons
  refine ⟨fun t p => G (t, p), hG, ?_⟩
  suffices hGvel : ∀ y ∈ A, G (graphLift γ y) = velocityLift γ y by
    intro t ht z
    obtain ⟨x, hxIcc, hxz⟩ := exists_lift_mem_Icc z
    have hyA : (t, x) ∈ A := ⟨ht, hxIcc⟩
    have hGx := hGvel (t, x) hyA
    have hfun : (fun s : ℝ => γ s (x : Surgery.Topology.Circle)) = (fun s : ℝ => γ s z) := by
      funext s
      rw [hxz]
    have hpair : (t, γ t z) = graphLift γ (t, x) := by
      simp only [graphLift]
      rw [← hxz]
    change G (t, γ t z) = deriv (fun s : ℝ => γ s z) t
    rw [hpair, hGx]
    exact congrArg (fun f : ℝ → E => deriv f t) hfun
  intro y hyA
  obtain ⟨p, hps, hyp⟩ := mem_iUnion₂.mp (hs ⟨y, hyA, rfl⟩)
  exact (hGeq p hps (graphLift γ y) ⟨⟨y, hyA, rfl⟩, hyp⟩).trans (hgval p y hyA hyp)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionEuclidean.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contMDiff_tangentSection_of_contDiff {X : ℝ → E → E}
    (hX : ContDiff ℝ ∞ (fun q : ℝ × E => X q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle 𝓘(ℝ, E) E)) := by
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => X q.1 q.2) := by
    rw [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := E),
      chartedSpaceSelf_prod (H := ℝ) (H' := E)]
    exact hX.contMDiff
  intro q
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiffAt_snd :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × E => q.2) q)
  · refine hg.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with y
    rw [trivializationAt_model_space_apply]

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_smulRight_of_hasDerivWithinAt {f : ℝ → E} {t : ℝ} {v : E}
    {s : Set ℝ} (h : HasDerivWithinAt f v s t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f s t ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
  h.hasFDerivWithinAt.hasMFDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem contDiff_loopSlice {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (z : Surgery.Topology.Circle) : ContDiff ℝ ∞ (fun r : ℝ => γ r z) := by
  obtain ⟨x, -, hx⟩ := exists_lift_mem_Icc z
  have h : ContDiff ℝ ∞ (fun r : ℝ => γ r (x : Surgery.Topology.Circle)) :=
    hγ.comp (contDiff_id.prodMk contDiff_const)
  simpa only [hx] using h

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_loopSlice_of_deriv_eq {γ : ℝ → ContinuousFreeLoop E}
    {X : ℝ → E → E} {t : ℝ} {z : Surgery.Topology.Circle} {s : Set ℝ}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (hX : X t (γ t z) = deriv (fun r : ℝ => γ r z) t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => γ r z) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z))) := by
  have hdiff : DifferentiableAt ℝ (fun r : ℝ => γ r z) t :=
    ((contDiff_loopSlice hγ z).differentiable (by norm_num)).differentiableAt
  have hd : HasDerivAt (fun r : ℝ => γ r z) (deriv (fun r : ℝ => γ r z) t) t :=
    hdiff.hasDerivAt
  rw [hX]
  exact hasMFDerivWithinAt_smulRight_of_hasDerivWithinAt hd.hasDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem fderiv_graphLift_apply {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (q : ℝ × ℝ) :
    fderiv ℝ (graphLift γ) q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q) := by
  have hΓ : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q :=
    (hγ.differentiable (by norm_num)).differentiableAt
  rw [show graphLift γ = fun p : ℝ × ℝ =>
    (p.1, γ p.1 (p.2 : Surgery.Topology.Circle)) from rfl]
  rw [(differentiableAt_fst (p := q)).fderiv_prodMk hΓ, fderiv_fst]

omit [FiniteDimensional ℝ E] in
theorem fderiv_slice_apply_zero_one_eq_deriv {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q (0, 1) =
      deriv (fun y : ℝ => γ q.1 (y : Surgery.Topology.Circle)) q.2 := by
  have hΓ : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q :=
    (hγ.differentiable (by norm_num)).differentiableAt
  have hin : HasFDerivAt (fun y : ℝ => (q.1, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q.2 :=
    hasFDerivAt_prodMk_right q.1 q.2
  have hcomp := hΓ.hasFDerivAt.comp q.2 hin
  have hslice : (fun y : ℝ => γ q.1 (y : Surgery.Topology.Circle)) =
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) ∘
        (fun y : ℝ => (q.1, y)) := rfl
  rw [← fderiv_apply_one_eq_deriv
    (f := fun y : ℝ => γ q.1 (y : Surgery.Topology.Circle)) (x := q.2), hslice, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ E] in
theorem injective_fderiv_graphLift_of_slice_deriv_ne {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    {q : ℝ × ℝ}
    (hne : deriv (fun y : ℝ => γ q.1 (y : Surgery.Topology.Circle)) q.2 ≠ 0) :
    Function.Injective (fderiv ℝ (graphLift γ) q) := by
  rw [fderiv_graphLift_apply hγ q]
  intro u v huv
  have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q))
      (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have h1 : (u - v).1 = 0 := by
    have := congrArg Prod.fst h0
    simpa using this
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q
      (u - v) = 0 := by
    have := congrArg Prod.snd h0
    simpa using this
  have h3 : (u - v).2 = 0 := by
    have hsplit0 : u - v = (0, (u - v).2) := by
      rw [← Prod.eta (u - v), h1]
    have hsm : u - v = (u - v).2 • ((0, 1) : ℝ × ℝ) := by
      rw [hsplit0]
      simp
    have hsplit : fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q
        (u - v) = (u - v).2 •
        fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) q (0, 1) := by
      conv_lhs => rw [hsm]
      rw [map_smul]
    have h4 : (u - v).2 •
        deriv (fun y : ℝ => γ q.1 (y : Surgery.Topology.Circle)) q.2 = 0 := by
      rw [← fderiv_slice_apply_zero_one_eq_deriv hγ q, ← hsplit, h2]
    exact (smul_eq_zero.mp h4).resolve_right hne
  have hz : u - v = 0 := Prod.ext h1 h3
  exact sub_eq_zero.mp hz

theorem loopFamilyVelocityExtension_modelSpace (a b : ℝ) (γ : ℝ → ContinuousFreeLoop E)
    (hemb : ∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (hi : ∀ q : ℝ × ℝ, Function.Injective (fderiv ℝ (graphLift γ) q)) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b γ := by
  obtain ⟨X, hX, hXeq⟩ := exists_contDiff_loopFamilyVelocity a b γ hemb hγ hi
  refine ⟨fun t p => (X t p : TangentSpace 𝓘(ℝ, E) p), ?_, ?_, ?_⟩
  · exact contMDiff_tangentSection_of_contDiff hX
  · intro t ht z
    exact hasMFDerivWithinAt_loopSlice_of_deriv_eq hγ (hXeq t (Ico_subset_Icc_self ht) z)
  · intro t ht z
    exact hasMFDerivWithinAt_loopSlice_of_deriv_eq hγ (hXeq t (Ioc_subset_Icc_self ht) z)

omit [FiniteDimensional ℝ E] in
private theorem deriv_loopSlice_ne_zero_of_immersedOn {γ : ℝ → ContinuousFreeLoop E}
    {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J) :
    deriv (fun y : ℝ => γ t (y : Surgery.Topology.Circle)) x ≠ 0 := by
  intro hzero
  refine hi x t ht ?_
  simp only [CurveMap.X, CurveMap.lift, curveOfLoopFamily, mfderiv_eq_fderiv]
  exact hzero

omit [FiniteDimensional ℝ E] in
theorem injective_fderiv_graphLift_of_immersedOn {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    {J : Set ℝ} (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J)
    {x t : ℝ} (ht : t ∈ J) :
    Function.Injective (fderiv ℝ (graphLift γ) (t, x)) :=
  injective_fderiv_graphLift_of_slice_deriv_ne hγ (deriv_loopSlice_ne_zero_of_immersedOn ht hi)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_translationLoops (v : E) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      (ContinuousMap.const (Surgery.Topology.Circle) (q.1 • v))
        (q.2 : Surgery.Topology.Circle)) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 • v) :=
    (contDiff_fst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1)).smul contDiff_const
  simpa only [ContinuousMap.const_apply] using h

omit [FiniteDimensional ℝ E] in
theorem loopFamilyVelocityExtension_translation (a b : ℝ) (v : E) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b
      (fun t : ℝ => ContinuousMap.const (Surgery.Topology.Circle) (t • v)) := by
  refine ⟨fun _ p => (v : TangentSpace 𝓘(ℝ, E) p), ?_, ?_, ?_⟩
  · exact contMDiff_tangentSection_of_contDiff (X := fun _ _ => v) contDiff_const
  · intro t ht z
    refine hasMFDerivWithinAt_smulRight_of_hasDerivWithinAt ?_
    simpa [ContinuousMap.const_apply] using
      ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
  · intro t ht z
    refine hasMFDerivWithinAt_smulRight_of_hasDerivWithinAt ?_
    simpa [ContinuousMap.const_apply] using
      ((hasDerivAt_id t).smul_const v).hasDerivWithinAt

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
theorem translation_velocity_eq {a b : ℝ} {v : E}
    {X : ℝ → (p : E) → TangentSpace 𝓘(ℝ, E) p}
    (hX : ∀ t ∈ Ico a b, ∀ z : Surgery.Topology.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s : ℝ => (ContinuousMap.const (Surgery.Topology.Circle) (s • v))
          (z : Surgery.Topology.Circle)) (Ici t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (t • v)))) :
    ∀ t ∈ Ico a b, ∀ _z : Surgery.Topology.Circle, X t (t • v) = v := by
  intro t ht z
  have h1 : HasFDerivWithinAt (fun s : ℝ => s • v)
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) (Ici t) t := by
    have hd : HasDerivWithinAt (fun s : ℝ => s • v) v (Ici t) t := by
      simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    simpa only [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using hd.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun s : ℝ => s • v)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (t • v))) (Ici t) t := by
    simpa [ContinuousMap.const_apply] using (hX t ht z).hasFDerivWithinAt
  have hval := congrArg (fun L : ℝ →L[ℝ] E => L 1) ((uniqueDiffWithinAt_Ici t).eq h2 h1)
  simpa [ContinuousLinearMap.smulRight_apply] using hval

theorem exists_contMDiff_tangentSection_eqOn_of_localCover {ι : Type*} {K : Set (ℝ × E)}
    (hK : IsCompact K) (s : Finset ι) (U : ι → Set (ℝ × E)) (hUo : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i ∈ s, U i) {g : ι → ℝ × E → E}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ (K ∩ U i) ∩ U j, g i q = g j q) :
    ∃ G : ℝ × E → E,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E =>
          (TotalSpace.mk' E q.2 (G q) : TangentBundle 𝓘(ℝ, E) E)) ∧
      ∀ i ∈ s, ∀ q ∈ K ∩ U i, G q = g i q := by
  obtain ⟨G, hG, hGeq⟩ := exists_contDiff_eqOn_of_localCover hK s U hUo hcover hg hcons
  exact ⟨G, contMDiff_tangentSection_of_contDiff (X := fun t p => G (t, p))
    (by simpa using hG), hGeq⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionEuclidean.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionManifoldFrontier.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [SigmaCompactSpace M]
variable {a b : ℝ}

/-- The single analytic input that the boundary isotopy headline consumes: on an immersed
family of embedded loops, smooth on the closed time window, the temporal velocity field extends
to a global smooth time dependent vector field whose one sided time derivatives reproduce the
family on the window. -/
def LoopFamilyVelocityExtensionProducer (a b : ℝ) : Prop :=
  ∀ γ : ℝ → ContinuousFreeLoop M,
    (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
    (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b) →
    (∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) →
    LoopFamilyVelocityExtension (I := I) a b γ

omit [CompleteSpace E] hNonempty in
theorem rfs_csf_boundary_isotopy_of_velocityExtensionProducer
    (h : LoopFamilyVelocityExtensionProducer (I := I) (M := M) a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (hab : a < b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z :=
  let _ := hab
  rfs_csf_boundary_isotopy_of_velocityExtension a b γ t₀ ht₀ (h γ hγ hi hemb)

omit [CompleteSpace E] [FiniteDimensional ℝ E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionProducer_of_allWindows
    (h : ∀ (a' b' : ℝ) (γ : ℝ → ContinuousFreeLoop M),
      (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a' b') →
      (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a' b') →
      (∀ t ∈ Icc a' b', Topology.IsEmbedding (γ t)) →
      LoopFamilyVelocityExtension (I := I) a' b' γ) :
    LoopFamilyVelocityExtensionProducer (I := I) (M := M) a b :=
  fun γ hγ hi hemb => h a b γ hγ hi hemb

end Manifold

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b : ℝ}

/-- The remaining genuinely analytic gap of the model space producer: a family that is only
smooth on the closed time window has to be replaced by a globally smooth family with the same
values on the window and with injective graph lift derivative. -/
def LoopFamilyGlobalSmoothExtension (a b : ℝ) (γ : ℝ → ContinuousFreeLoop E) : Prop :=
  ∃ γ' : ℝ → ContinuousFreeLoop E,
    (∀ t ∈ Icc a b, γ' t = γ t) ∧
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ' q.1 (q.2 : Surgery.Topology.Circle)) ∧
    (∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ' t z)) ∧
    ∀ q, Function.Injective (fderiv ℝ (graphLift γ') q)

omit [FiniteDimensional ℝ E] in
theorem loopFamilyGlobalSmoothExtension_of_globalSmooth
    {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle)))
    (hemb : ∀ t, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hi : ∀ q, Function.Injective (fderiv ℝ (graphLift γ) q)) :
    LoopFamilyGlobalSmoothExtension a b γ :=
  ⟨γ, fun _ _ => rfl, hγ, hemb, hi⟩

theorem loopFamilyVelocityExtension_modelSpace_of_globalSmoothExtension
    {γ : ℝ → ContinuousFreeLoop E} (h : LoopFamilyGlobalSmoothExtension a b γ) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b γ := by
  obtain ⟨γ', hagree, hγ', hemb', hi'⟩ := h
  obtain ⟨X, hX, hIco, hIoc⟩ := loopFamilyVelocityExtension_modelSpace a b γ' hemb' hγ' hi'
  refine ⟨X, hX, ?_, ?_⟩
  · intro t ht z
    have htIcc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hsub : Iio (t + (b - t)) ∩ Ici t ⊆ Icc a b := by
      rintro s ⟨hs1, hs2⟩
      refine ⟨le_trans ht.1 hs2, ?_⟩
      have : s < b := by
        have h1 : t + (b - t) = b := by ring
        rwa [h1] at hs1
      exact this.le
    have hmem : Icc a b ∈ 𝓝[Ici t] t :=
      mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by
            have h1 : t + (b - t) = b := by ring
            rw [h1]; exact ht.2)))
          self_mem_nhdsWithin) hsub
    have heq : (fun s : ℝ => γ s z) =ᶠ[𝓝[Ici t] t] (fun s : ℝ => γ' s z) :=
      eventually_of_mem hmem fun s hs =>
        (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree s hs)).symm
    have hx : γ t z = γ' t z :=
      (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree t htIcc)).symm
    have hbase := hIco t ht z
    rw [show X t (γ' t z) = X t (γ t z) from by rw [hx]] at hbase
    exact hbase.congr_of_eventuallyEq heq hx
  · intro t ht z
    have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hsub : Ioi (t - (t - a)) ∩ Iic t ⊆ Icc a b := by
      rintro s ⟨hs1, hs2⟩
      refine ⟨?_, le_trans hs2 ht.2⟩
      have : a < s := by
        have h1 : t - (t - a) = a := by ring
        rwa [h1] at hs1
      exact this.le
    have hmem : Icc a b ∈ 𝓝[Iic t] t :=
      mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by
            have h1 : t - (t - a) = a := by ring
            rw [h1]; exact ht.1)))
          self_mem_nhdsWithin) hsub
    have heq : (fun s : ℝ => γ s z) =ᶠ[𝓝[Iic t] t] (fun s : ℝ => γ' s z) :=
      eventually_of_mem hmem fun s hs =>
        (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree s hs)).symm
    have hx : γ t z = γ' t z :=
      (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree t htIcc)).symm
    have hbase := hIoc t ht z
    rw [show X t (γ' t z) = X t (γ t z) from by rw [hx]] at hbase
    exact hbase.congr_of_eventuallyEq heq hx

end ModelSpace

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionManifoldFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopyFrontier.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {a b : ℝ}

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem smoothOn_mono {c : CurveMap M} {J J' : Set ℝ} (h : c.SmoothOn (I := I) J)
    (hsub : J' ⊆ J) : c.SmoothOn (I := I) J' :=
  h.mono fun _ hp => ⟨hp.1, hsub hp.2⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem immersedOn_mono {c : CurveMap M} {J J' : Set ℝ} (h : c.ImmersedOn (I := I) J)
    (hsub : J' ⊆ J) : c.ImmersedOn (I := I) J' :=
  fun x t ht => h x t (hsub ht)

end CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
def HasBoundaryIsotopyVelocityExtension (a b : ℝ) : Prop :=
  ∀ γ : ℝ → ContinuousFreeLoop M,
    (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
    (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b) →
    (∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) →
    LoopFamilyVelocityExtension (I := I) a b γ

omit [CompleteSpace E] hNonempty in
theorem rfs_csf_boundary_isotopy_of_hasBoundaryIsotopyVelocityExtension
    (hfront : HasBoundaryIsotopyVelocityExtension (I := I) (M := M) a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (hab : a < b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  let _ := hab
  exact rfs_csf_boundary_isotopy_of_velocityExtension a b γ t₀ ht₀
    (hfront γ hγ hi hemb)

omit [CompleteSpace E] hNonempty in
theorem rfs_csf_boundary_isotopy_of_hasBoundaryIsotopyVelocityExtension_subset
    {α β : ℝ} (hfront : HasBoundaryIsotopyVelocityExtension (I := I) (M := M) a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc α β))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc α β))
    (hemb : ∀ t ∈ Icc α β, Topology.IsEmbedding (γ t))
    (ha : α ≤ a) (hb : b ≤ β)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (hab : a < b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z :=
  rfs_csf_boundary_isotopy_of_hasBoundaryIsotopyVelocityExtension (I := I) (M := M)
    hfront γ (CurveMap.smoothOn_mono hγ (Icc_subset_Icc ha hb))
    (CurveMap.immersedOn_mono hi (Icc_subset_Icc ha hb))
    (fun t ht => hemb t (Icc_subset_Icc ha hb ht)) t₀ ht₀ hab

omit [CompleteSpace E] hNonempty in
theorem rfs_csf_boundary_isotopy_of_constantLoopFamily
    (γ : ℝ → ContinuousFreeLoop M) (hconst : ∀ t t' : ℝ, γ t = γ t')
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (hab : a < b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  let _ := hγ
  let _ := hi
  let _ := hemb
  let _ := hab
  exact rfs_csf_boundary_isotopy_of_velocityExtension a b γ t₀ ht₀
    (loopFamilyVelocityExtension_zero a b γ hconst)

omit [CompleteSpace E] hCompact hNonempty [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtension_of_compactSupportFlow
    (γ₀ : ContinuousFreeLoop M) (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v)) (a b : ℝ) :
    LoopFamilyVelocityExtension (I := I) a b
      (fun t : ℝ =>
        (⟨fun x : M => Diffeomorph.compactSupportFlow v hv hsupp t x,
          (Diffeomorph.contMDiff_compactSupportFlow v hv hsupp).continuous.comp
            (continuous_const.prodMk continuous_id)⟩ : C(M, M)).comp γ₀) := by
  refine ⟨fun _ p => v p, hv.comp contMDiff_snd, ?_, ?_⟩
  · intro t _ z
    exact ((Diffeomorph.isMIntegralCurve_compactSupportFlow v hv hsupp (γ₀ z)) t).hasMFDerivWithinAt
  · intro t _ z
    exact ((Diffeomorph.isMIntegralCurve_compactSupportFlow v hv hsupp (γ₀ z)) t).hasMFDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/BoundaryIsotopyFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionLocalGluing.lean ======
section


noncomputable section

open Bundle Manifold Set Filter

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [SigmaCompactSpace M]
variable {a b : ℝ} {γ : ℝ → ContinuousFreeLoop M}

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
def LoopFamilyVelocityExtensionOn (γ : ℝ → ContinuousFreeLoop M) (a b : ℝ)
    (O : Set (ℝ × M)) (X : ℝ → (p : M) → TangentSpace I p) : Prop :=
  (∀ t ∈ Ico a b, ∀ z : Surgery.Topology.Circle, (t, γ t z) ∈ O →
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z)))) ∧
  ∀ t ∈ Ioc a b, ∀ z : Surgery.Topology.Circle, (t, γ t z) ∈ O →
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Iic t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
def LoopFamilyVelocityExtensionLocalAt (γ : ℝ → ContinuousFreeLoop M) (a b : ℝ)
    (q : ℝ × M) : Prop :=
  ∃ (X : ℝ → (p : M) → TangentSpace I p) (O : Set (ℝ × M)),
    IsOpen O ∧ q ∈ O ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun r : ℝ × M => (TotalSpace.mk' E r.2 (X r.1 r.2) : TangentBundle I M)) O ∧
    LoopFamilyVelocityExtensionOn (I := I) γ a b O X

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
def LoopFamilyVelocityExtensionLocalCover (γ : ℝ → ContinuousFreeLoop M) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x : ℝ,
    LoopFamilyVelocityExtensionLocalAt (I := I) γ a b (t, γ t (x : Surgery.Topology.Circle))

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
theorem contMDiff_assembledLoopFamilySection {ι : Type*} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ).prod I) (ℝ × M) univ)
    {U : ι → Set (ℝ × M)} (hUo : ∀ i, IsOpen (U i)) (hsub : ρ.IsSubordinate U)
    (Y : ι → ℝ → (p : M) → TangentSpace I p)
    (hY : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M)) (U i)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2) : TangentBundle I M)) := by
  classical
  intro q₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  set x₀ : M := q₀.2 with hx₀
  set e := trivializationAt E (TangentSpace I) x₀ with he
  set g : ι → ℝ × M → E := fun i q => e.continuousLinearMapAt ℝ q.2 (Y i q.1 q.2) with hg
  have hsummand : ∀ i, q₀ ∈ tsupport (fun q : ℝ × M => ρ i q) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (g i) q₀ := by
    intro i hi
    have hq₀U : q₀ ∈ U i := hsub i hi
    have hbase : x₀ ∈ e.baseSet := by
      rw [he, TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H x₀
    have hYat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M)) q₀ :=
      (hY i q₀ hq₀U).contMDiffAt ((hUo i).mem_nhds hq₀U)
    have hYat' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun q : ℝ × M => (e (TotalSpace.mk' E q.2 (Y i q.1 q.2))).2) q₀ := by
      have hsrc : (TotalSpace.mk' E q₀.2 (Y i q₀.1 q₀.2) : TangentBundle I M) ∈
          e.source := by
        rw [Trivialization.mem_source]; exact hbase
      exact ((e.contMDiffAt_iff (n := ∞) (IM := 𝓘(ℝ, ℝ).prod I) (IB := I)
        (f := fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M))
        hsrc).mp hYat).2
    refine hYat'.congr_of_eventuallyEq ?_
    have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝 q₀ :=
      continuous_snd.continuousAt (e.open_baseSet.mem_nhds hbase)
    filter_upwards [hpre] with q hq
    show g i q = (e (TotalSpace.mk' E q.2 (Y i q.1 q.2))).2
    rw [← chartE_section_repr_eq_trivialization_snd (I := I) x₀ (Y i q.1) hq]
    rfl
  have hfib_eq : (fun q : ℝ × M =>
      (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2)
      =ᶠ[𝓝 q₀] (fun q : ℝ × M => ∑ i, ρ i q • g i q) := by
    have hbase : x₀ ∈ e.baseSet := by
      rw [he, TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀
    have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝 q₀ :=
      continuous_snd.continuousAt (e.open_baseSet.mem_nhds hbase)
    filter_upwards [hpre] with q hq
    have hcl : (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2
        = e.continuousLinearMapAt ℝ q.2 (∑ i, ρ i q • Y i q.1 q.2) :=
      (chartE_section_repr_eq_trivialization_snd (I := I) x₀
        (fun y => ∑ i, ρ i q • Y i q.1 y) hq).symm
    rw [hcl, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  change ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
    (fun q : ℝ × M => (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2) q₀
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hfib_eq
  refine ContMDiffAt.sum fun i _ => ?_
  by_cases hi : q₀ ∈ tsupport (fun q : ℝ × M => ρ i q)
  · exact (((ρ i).contMDiff.contMDiffAt).smul (hsummand i hi))
  · exact contMDiffAt_of_notMem (compl_subset_compl.mpr
      (tsupport_smul_subset_left (fun q : ℝ × M => ρ i q) (g i)) hi) ∞

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem hasMFDerivWithinAt_smulRight_value_unique {f : ℝ → M} {t : ℝ} {s : Set ℝ}
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s t) {v w : TangentSpace I (f t)}
    (h₁ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f s t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (h₂ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f s t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    v = w := by
  have hL := hs.eq h₁ h₂
  have h := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (f t) => L 1) hL
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionOn_value_unique {O O' : Set (ℝ × M)}
    {X X' : ℝ → (p : M) → TangentSpace I p}
    (hX : LoopFamilyVelocityExtensionOn (I := I) γ a b O X)
    (hX' : LoopFamilyVelocityExtensionOn (I := I) γ a b O' X')
    {t : ℝ} (ht : t ∈ Ico a b) {z : Surgery.Topology.Circle}
    (hmem : (t, γ t z) ∈ O) (hmem' : (t, γ t z) ∈ O') :
    X t (γ t z) = X' t (γ t z) :=
  hasMFDerivWithinAt_smulRight_value_unique (I := I)
    (uniqueDiffWithinAt_Ici t).uniqueMDiffWithinAt (hX.1 t ht z hmem) (hX'.1 t ht z hmem')

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionOn_value_unique' {O O' : Set (ℝ × M)}
    {X X' : ℝ → (p : M) → TangentSpace I p}
    (hX : LoopFamilyVelocityExtensionOn (I := I) γ a b O X)
    (hX' : LoopFamilyVelocityExtensionOn (I := I) γ a b O' X')
    {t : ℝ} (ht : t ∈ Ioc a b) {z : Surgery.Topology.Circle}
    (hmem : (t, γ t z) ∈ O) (hmem' : (t, γ t z) ∈ O') :
    X t (γ t z) = X' t (γ t z) :=
  hasMFDerivWithinAt_smulRight_value_unique (I := I)
    (uniqueDiffWithinAt_Iic t).uniqueMDiffWithinAt (hX.2 t ht z hmem) (hX'.2 t ht z hmem')

omit [CompleteSpace E] hBoundary hCompact hNonempty in
theorem loopFamilyVelocityExtension_of_localCover
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (h : LoopFamilyVelocityExtensionLocalCover (I := I) γ a b) :
    LoopFamilyVelocityExtension (I := I) a b γ := by
  classical
  set F : ℝ × ℝ → ℝ × M := fun p => (p.2, γ p.2 (p.1 : Surgery.Topology.Circle)) with hF
  set P : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc a b with hP
  set K : Set (ℝ × M) := F '' P with hK
  have hFcont : ContinuousOn F P := by
    have hbase : ContinuousOn (fun p : ℝ × ℝ => (curveOfLoopFamily γ).lift p.1 p.2)
        (univ ×ˢ Icc a b) := hγ.continuousOn
    refine ContinuousOn.prodMk continuousOn_snd ?_
    exact hbase.mono fun p hp => ⟨trivial, hp.2⟩
  have hKcompact : IsCompact K := by
    rw [hK, hP]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (by simpa only [hF] using hFcont)
  have hloc : ∀ p : ↥P, ∃ (X : ℝ → (p : M) → TangentSpace I p) (O : Set (ℝ × M)),
      IsOpen O ∧ F p.1 ∈ O ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun r : ℝ × M => (TotalSpace.mk' E r.2 (X r.1 r.2) : TangentBundle I M)) O ∧
      LoopFamilyVelocityExtensionOn (I := I) γ a b O X := by
    intro p
    have hmem : p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b := p.2
    exact h p.1.2 hmem.2 p.1.1
  choose X O hOo hFO hXs hXv using hloc
  have hcoverK : K ⊆ ⋃ p : ↥P, O p := by
    rintro q ⟨p, hp, rfl⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hFO ⟨p, hp⟩⟩
  obtain ⟨s, hs⟩ := hKcompact.elim_finite_subcover O hOo hcoverK
  let U : Option {p : ↥P // p ∈ s} → Set (ℝ × M) := fun o =>
    match o with
    | none => Kᶜ
    | some p => O p.1
  have hUo : ∀ o, IsOpen (U o) := by
    rintro (_ | p)
    · exact hKcompact.isClosed.isOpen_compl
    · exact hOo p.1
  have hcoverU : (univ : Set (ℝ × M)) ⊆ ⋃ o, U o := by
    intro q _
    by_cases hq : q ∈ K
    · obtain ⟨p, hps, hqp⟩ := mem_iUnion₂.mp (hs hq)
      exact mem_iUnion.mpr ⟨some ⟨p, hps⟩, hqp⟩
    · exact mem_iUnion.mpr ⟨none, hq⟩
  obtain ⟨ρ, hρsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod I) (M := ℝ × M)
      isClosed_univ U hUo hcoverU
  let Y : Option {p : ↥P // p ∈ s} → ℝ → (p : M) → TangentSpace I p := fun o =>
    match o with
    | none => 0
    | some p => X p.1
  have hY : ∀ o, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y o q.1 q.2) : TangentBundle I M)) (U o) := by
    rintro (_ | p)
    · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞))).contMDiffOn
    · exact hXs p.1
  refine ⟨fun t x => ∑ o, ρ o (t, x) • Y o t x, ?_, ?_, ?_⟩
  · exact contMDiff_assembledLoopFamilySection (I := I) ρ hUo hρsub Y hY
  · intro t ht z
    obtain ⟨x, hx, hxz⟩ := exists_lift_mem_Icc z
    have htIcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hqK : (t, γ t z) ∈ K := by
      refine ⟨(x, t), ⟨hx, htIcc⟩, ?_⟩
      change (t, γ t (x : Surgery.Topology.Circle)) = (t, γ t z)
      rw [hxz]
    obtain ⟨p, hps, hqp⟩ := mem_iUnion₂.mp (hs hqK)
    have hval : ∀ o, (t, γ t z) ∈ U o → Y o t (γ t z) = X p t (γ t z) := by
      rintro (_ | p') ho
      · exact absurd hqK ho
      · exact loopFamilyVelocityExtensionOn_value_unique (I := I) (hXv p') (hXv p) ht ho hqp
    have hsum1 : ∑ o, ρ o (t, γ t z) = 1 := by
      have h1 := ρ.sum_eq_one (show (t, γ t z) ∈ (univ : Set (ℝ × M)) from mem_univ _)
      rwa [finsum_eq_sum_of_fintype] at h1
    have hterm : ∀ o ∈ (Finset.univ : Finset _),
        ρ o (t, γ t z) • Y o t (γ t z) = ρ o (t, γ t z) • X p t (γ t z) := by
      intro o _
      by_cases h0 : ρ o (t, γ t z) = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hval o (hρsub o (subset_closure (Function.mem_support.mpr h0)))]
    have hsum_eq : ∑ o, ρ o (t, γ t z) • Y o t (γ t z) = X p t (γ t z) :=
      calc ∑ o, ρ o (t, γ t z) • Y o t (γ t z)
          = ∑ o, ρ o (t, γ t z) • X p t (γ t z) := Finset.sum_congr rfl hterm
        _ = (∑ o, ρ o (t, γ t z)) • X p t (γ t z) := (Finset.sum_smul ..).symm
        _ = X p t (γ t z) := by rw [hsum1, one_smul]
    change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ o, ρ o (t, γ t z) • Y o t (γ t z)))
    rw [hsum_eq]
    exact (hXv p).1 t ht z hqp
  · intro t ht z
    obtain ⟨x, hx, hxz⟩ := exists_lift_mem_Icc z
    have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hqK : (t, γ t z) ∈ K := by
      refine ⟨(x, t), ⟨hx, htIcc⟩, ?_⟩
      change (t, γ t (x : Surgery.Topology.Circle)) = (t, γ t z)
      rw [hxz]
    obtain ⟨p, hps, hqp⟩ := mem_iUnion₂.mp (hs hqK)
    have hval : ∀ o, (t, γ t z) ∈ U o → Y o t (γ t z) = X p t (γ t z) := by
      rintro (_ | p') ho
      · exact absurd hqK ho
      · exact loopFamilyVelocityExtensionOn_value_unique' (I := I) (hXv p') (hXv p) ht ho hqp
    have hsum1 : ∑ o, ρ o (t, γ t z) = 1 := by
      have h1 := ρ.sum_eq_one (show (t, γ t z) ∈ (univ : Set (ℝ × M)) from mem_univ _)
      rwa [finsum_eq_sum_of_fintype] at h1
    have hterm : ∀ o ∈ (Finset.univ : Finset _),
        ρ o (t, γ t z) • Y o t (γ t z) = ρ o (t, γ t z) • X p t (γ t z) := by
      intro o _
      by_cases h0 : ρ o (t, γ t z) = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hval o (hρsub o (subset_closure (Function.mem_support.mpr h0)))]
    have hsum_eq : ∑ o, ρ o (t, γ t z) • Y o t (γ t z) = X p t (γ t z) :=
      calc ∑ o, ρ o (t, γ t z) • Y o t (γ t z)
          = ∑ o, ρ o (t, γ t z) • X p t (γ t z) := Finset.sum_congr rfl hterm
        _ = (∑ o, ρ o (t, γ t z)) • X p t (γ t z) := (Finset.sum_smul ..).symm
        _ = X p t (γ t z) := by rw [hsum1, one_smul]
    change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) (Iic t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ o, ρ o (t, γ t z) • Y o t (γ t z)))
    rw [hsum_eq]
    exact (hXv p).2 t ht z hqp

omit [CompleteSpace E] hBoundary hCompact hNonempty in
theorem loopFamilyVelocityExtensionProducer_of_localCover
    (h : ∀ γ : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
      (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b) →
      (∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) →
      LoopFamilyVelocityExtensionLocalCover (I := I) γ a b) :
    LoopFamilyVelocityExtensionProducer (I := I) (M := M) a b :=
  fun γ hγ hi hemb => loopFamilyVelocityExtension_of_localCover (I := I) hγ (h γ hγ hi hemb)

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionLocalCover_of_velocityExtension
    (h : LoopFamilyVelocityExtension (I := I) a b γ) :
    LoopFamilyVelocityExtensionLocalCover (I := I) γ a b := by
  obtain ⟨X, hX, h1, h2⟩ := h
  intro t _ x
  exact ⟨X, univ, isOpen_univ, mem_univ _, hX.contMDiffOn,
    (fun t ht z _ => h1 t ht z), fun t ht z _ => h2 t ht z⟩

omit [CompleteSpace E] hBoundary hCompact hNonempty in
theorem loopFamilyVelocityExtensionLocalCover_iff_of_smoothOn
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    LoopFamilyVelocityExtensionLocalCover (I := I) γ a b ↔
      LoopFamilyVelocityExtension (I := I) a b γ :=
  ⟨loopFamilyVelocityExtension_of_localCover (I := I) hγ,
    loopFamilyVelocityExtensionLocalCover_of_velocityExtension (I := I)⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionLocalCover_of_constantLoopFamily
    (γ : ℝ → ContinuousFreeLoop M) (hconst : ∀ t t' : ℝ, γ t = γ t') :
    LoopFamilyVelocityExtensionLocalCover (I := I) γ a b :=
  loopFamilyVelocityExtensionLocalCover_of_velocityExtension (I := I)
    (loopFamilyVelocityExtension_zero (I := I) a b γ hconst)

omit [CompleteSpace E] hBoundary hCompact hNonempty in
theorem loopFamilyVelocityExtensionProducer_iff_localCover :
    LoopFamilyVelocityExtensionProducer (I := I) (M := M) a b ↔
      ∀ γ : ℝ → ContinuousFreeLoop M,
        (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
        (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b) →
        (∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) →
        LoopFamilyVelocityExtensionLocalCover (I := I) γ a b :=
  ⟨fun h γ hγ hi hemb =>
      loopFamilyVelocityExtensionLocalCover_of_velocityExtension (I := I) (h γ hγ hi hemb),
    fun h => loopFamilyVelocityExtensionProducer_of_localCover (I := I) h⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionLocalGluing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartLocal.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology
open DifferentialGeometry.Geometry.Connection

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem continuousLinearMap_eq_smulRight_one (f : ℝ →L[ℝ] T) :
    f = (1 : ℝ →L[ℝ] ℝ).smulRight (f 1) := by
  ext
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_of_hasFDerivWithinAt_chartReading
    {c : ℝ → M} {α : M} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hsrc : ∀ r ∈ s, c r ∈ (chartAt H α).source)
    {L : ℝ →L[ℝ] E}
    (h : HasFDerivWithinAt (fun r => extChartAt I α (c r)) L s t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (trivFromE (I := I) α (c t) (L 1))) := by
  have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => extChartAt I α (c r)) s t L :=
    h.hasMFDerivWithinAt
  have hg : HasMFDerivAt[Set.range (I : H → E)] (extChartAt I α).symm
      (extChartAt I α (c t)) (trivFromE (I := I) α (c t)) := by
    have h1 :=
      (mdifferentiableWithinAt_extChartAt_symm (I := I)
        ((extChartAt I α).map_source (by rw [extChartAt_source]; exact hsrc t ht))
        ).hasMFDerivWithinAt
    rwa [← TangentBundle.symmL_trivializationAt (I := I) (hsrc t ht)] at h1
  have hcomp := HasMFDerivWithinAt.comp t hg hf
    (fun r _ => show extChartAt I α (c r) ∈ Set.range (I : H → E) from
      ⟨(chartAt H α) (c r), rfl⟩)
  have hcongr : Set.EqOn ((extChartAt I α).symm ∘ fun r => extChartAt I α (c r)) c s :=
    fun r hr => (extChartAt I α).left_inv (by rw [extChartAt_source]; exact hsrc r hr)
  have hkey : (trivFromE (I := I) α (c t)).comp L =
      (1 : ℝ →L[ℝ] ℝ).smulRight (trivFromE (I := I) α (c t) (L 1)) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [← hkey]
  refine HasMFDerivWithinAt.congr_of_eventuallyEq
    (f := fun r => (extChartAt I α).symm (extChartAt I α (c r))) (f₁ := c) hcomp ?_ ?_
  · exact Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcongr.symm
  · exact (hcongr ht).symm

omit [FiniteDimensional ℝ E] in
theorem hasFDerivWithinAt_chartReading_of_hasMFDerivWithinAt
    {c : ℝ → M} {α : M} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hsrc : ∀ r ∈ s, c r ∈ (chartAt H α).source)
    {v : TangentSpace I (c t)}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasFDerivWithinAt (fun r => extChartAt I α (c r))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (trivToE (I := I) α (c t) v)) s t := by
  have hψ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I α) (c t) (trivToE (I := I) α (c t)) := by
    have h1 := (mdifferentiableAt_extChartAt (I := I) (hsrc t ht)).hasMFDerivAt
    rwa [← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (hsrc t ht)] at h1
  have hcomp := HasMFDerivWithinAt.comp t (hasMFDerivWithinAt_univ.mpr hψ) h
    (fun _ _ => mem_univ _)
  have hkey : (trivToE (I := I) α (c t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (trivToE (I := I) α (c t) v) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [← hkey]
  exact hcomp.hasFDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_lift_trivFromE_reading (α : M) (g : ℝ → E → E) (W : Set (ℝ × E))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) W) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 ((trivFromE (I := I) α q.2) (g q.1 (extChartAt I α q.2))) :
          TangentBundle I M))
      {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧ (q.1, extChartAt I α q.2) ∈ W} := by
  classical
  set S : Set (ℝ × M) :=
    {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧ (q.1, extChartAt I α q.2) ∈ W}
  set e : Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  set Y : ℝ → ∀ x : M, TangentSpace I x :=
    fun t x => (trivFromE (I := I) α x) (g t (extChartAt I α x))
  have hbase : ∀ q ∈ S, q.2 ∈ e.baseSet := by
    intro q hq
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq.1
  have hmaps : Set.MapsTo
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) S e.source := by
    intro q hq
    rw [Trivialization.mem_source]
    exact hbase q hq
  have hiff := e.contMDiffOn_iff (n := ∞) (IM := 𝓘(ℝ, ℝ).prod I) (IB := I)
    (f := fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) hmaps
  have hgextM :
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry g) W := by
    rw [← contMDiffOn_iff_contDiffOn, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hg
    exact hg
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S := by
    refine ContMDiffOn.prodMk contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).comp contMDiffOn_snd ?_
    intro q hq; exact hq.1
  have hread : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M => g q.1 (extChartAt I α q.2)) S :=
    hgextM.comp hΦ fun q hq => hq.2
  refine (hiff.mpr ⟨contMDiffOn_snd, ?_⟩)
  refine hread.congr ?_
  intro q hq
  have hq2 : q.2 ∈ e.baseSet := hbase q hq
  change (e (TotalSpace.mk' E q.2 (Y q.1 q.2))).2 = g q.1 (extChartAt I α q.2)
  rw [← chartE_section_repr_eq_trivialization_snd (I := I) α (Y q.1) hq2]
  change trivToE (I := I) α q.2
      ((trivFromE (I := I) α q.2) (g q.1 (extChartAt I α q.2))) = g q.1 (extChartAt I α q.2)
  rw [trivToE_trivFromE (I := I) α hq2]

omit [FiniteDimensional ℝ E] in
theorem fderiv_chartReading_eq (c : ℝ → M) (α : M) (t : ℝ)
    (hct : c t ∈ (chartAt H α).source)
    (hsrc : ∀ᶠ r in 𝓝 t, c r ∈ (chartAt H α).source)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) :
    fderiv ℝ (fun r => extChartAt I α (c r)) t 1 =
      trivToE (I := I) α (c t) (mfderiv 𝓘(ℝ, ℝ) I c t 1) := by
  have hkey : mfderiv 𝓘(ℝ, ℝ) I c t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I c t 1) := by
    exact continuousLinearMap_eq_smulRight_one
      (mfderiv 𝓘(ℝ, ℝ) I c t : ℝ →L[ℝ] TangentSpace I (c t))
  have hs_nhds : c ⁻¹' (chartAt H α).source ∈ 𝓝 t := hsrc
  have hts : t ∈ c ⁻¹' (chartAt H α).source := hct
  have hwit : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (c ⁻¹' (chartAt H α).source) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I c t 1)) := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c univ t (mfderiv 𝓘(ℝ, ℝ) I c t) :=
      hasMFDerivWithinAt_univ.mpr hd.hasMFDerivAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (c ⁻¹' (chartAt H α).source) t
        (mfderiv 𝓘(ℝ, ℝ) I c t) :=
      HasMFDerivWithinAt.mono h1 (subset_univ _)
    rwa [hkey] at h2
  have hb := hasFDerivWithinAt_chartReading_of_hasMFDerivWithinAt (I := I) hts
    (fun r hr => hr) hwit
  have hAt : HasFDerivAt (fun r => extChartAt I α (c r))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (trivToE (I := I) α (c t)
        (mfderiv 𝓘(ℝ, ℝ) I c t 1))) t :=
    hb.hasFDerivAt hs_nhds
  rw [hAt.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

omit [FiniteDimensional ℝ E] in
theorem injective_fderiv_chartGraph
    {γ : ℝ → ContinuousFreeLoop M} {a b t₀ x₀ : ℝ} {α : M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hα : α = γ t₀ (x₀ : Surgery.Topology.Circle))
    {gE : ℝ → ℝ → E} {W : Set (ℝ × ℝ)} (hWo : IsOpen W) (hW : (t₀, x₀) ∈ W)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) W)
    (hag : ∀ p ∈ W, p.1 ∈ Icc a b →
      γ p.1 (p.2 : Surgery.Topology.Circle) ∈ (chartAt H α).source ∧
      gE p.1 p.2 = extChartAt I α (γ p.1 (p.2 : Surgery.Topology.Circle))) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => (p.1, gE p.1 p.2)) (t₀, x₀)) := by
  subst hα
  have hsm_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) :=
    hsm.contDiffAt (hWo.mem_nhds hW)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => gE p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀)) (t₀, x₀) :=
    (hsm_at.differentiableAt (by simp)).hasFDerivAt
  have hD : fderiv ℝ (fun p : ℝ × ℝ => (p.1, gE p.1 p.2)) (t₀, x₀) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀)) :=
    (hasFDerivAt_fst.prodMk hL).fderiv
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Filter.mem_prod_iff.mp (show W ∈ 𝓝 t₀ ×ˢ 𝓝 x₀ by
      rw [← nhds_prod_eq]; exact hWo.mem_nhds hW)
  have hWn : ∀ᶠ y in 𝓝 x₀, (t₀, y) ∈ W :=
    Filter.eventually_of_mem hv fun y hy => huv ⟨mem_of_mem_nhds hu, hy⟩
  have hslice : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ =
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) := by
    have hinr : HasFDerivAt (fun y : ℝ => (t₀, y))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    exact (hL.comp x₀ hinr).fderiv
  have hslice_one : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ 1 =
      fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (0, 1) := by
    rw [hslice]
    simp [ContinuousLinearMap.prod_apply]
  have heq : (fun y : ℝ => gE t₀ y) =ᶠ[𝓝 x₀]
      (fun y : ℝ => extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle))
        (γ t₀ (y : Surgery.Topology.Circle))) := by
    filter_upwards [hWn] with y hy
    exact (hag (t₀, y) hy ht₀).2
  have hsrc : ∀ᶠ r : ℝ in 𝓝 x₀,
      γ t₀ (r : Surgery.Topology.Circle)
        ∈ (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source := by
    filter_upwards [hWn] with y hy
    exact (hag (t₀, y) hy ht₀).1
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun y : ℝ => γ t₀ (y : Surgery.Topology.Circle)) x₀ :=
    ((curveOfLoopFamily γ).smooth_slice hγ ht₀).mdifferentiableAt (by simp)
  have hval : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ 1 =
      trivToE (I := I) (γ t₀ (x₀ : Surgery.Topology.Circle))
        (γ t₀ (x₀ : Surgery.Topology.Circle)) ((curveOfLoopFamily γ).X x₀ t₀) := by
    rw [heq.fderiv_eq]
    exact fderiv_chartReading_eq (I := I)
      (c := fun y : ℝ => γ t₀ (y : Surgery.Topology.Circle))
      (γ t₀ (x₀ : Surgery.Topology.Circle)) x₀ (mem_chart_source H _) hsrc hd
  have hbase : γ t₀ (x₀ : Surgery.Topology.Circle) ∈
      (trivializationAt E (TangentSpace I) (γ t₀ (x₀ : Surgery.Topology.Circle))).baseSet :=
    by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H _
  have hne : fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (0, 1) ≠ 0 := by
    rw [← hslice_one, hval]
    intro h0
    have h1 := trivFromE_trivToE (I := I) (γ t₀ (x₀ : Surgery.Topology.Circle)) hbase
      ((curveOfLoopFamily γ).X x₀ t₀)
    rw [h0, map_zero] at h1
    exact hi x₀ t₀ ht₀ h1.symm
  rw [hD]
  intro u v huv
  have hfst : u.1 = v.1 := by
    simpa [ContinuousLinearMap.prod_apply] using congrArg Prod.fst huv
  have hsnd : fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) u =
      fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) v := by
    simpa [ContinuousLinearMap.prod_apply] using congrArg Prod.snd huv
  have hdif : fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (u - v) = 0 := by
    rw [map_sub, hsnd, sub_self]
  have hunit : u - v = (u.2 - v.2) • (0, 1) := by
    ext <;> simp [hfst]
  have hsec :
      (u.2 - v.2) • fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (0, 1) = 0 := by
    rw [← map_smul, ← hunit]
    exact hdif
  have h2eq : u.2 = v.2 := by
    rcases smul_eq_zero.mp hsec with h | h
    · linarith
    · exact absurd h hne
  exact Prod.ext hfst h2eq

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartReading_of_contMDiffOn {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    {α : M} (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U)
    (hsrc : ∀ p ∈ U, F p ∈ (chartAt H α).source) :
    ContDiffOn ℝ ∞ (fun p => extChartAt I α (F p)) U := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro p hp
  exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α) (F p) (hsrc p hp)).comp p
    (hF p hp) fun q hq => hsrc q hq

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartLocal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionTraceCover.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] in
theorem exists_isOpen_trace_lift_mem {a b t₀ x₀ : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hinj : Injective (γ t₀)) {V : Set (ℝ × ℝ)} (hVo : IsOpen V) (hV : (t₀, x₀) ∈ V) :
    ∃ O : Set (ℝ × M), IsOpen O ∧ (t₀, γ t₀ (x₀ : Surgery.Topology.Circle)) ∈ O ∧
      ∀ t ∈ Icc a b, ∀ z : Surgery.Topology.Circle, (t, γ t z) ∈ O →
        ∃ y : ℝ, (y : Surgery.Topology.Circle) = z ∧ (t, y) ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hV)
  set r : ℝ := ε / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hbox : Ioo (t₀ - r) (t₀ + r) ×ˢ Ioo (x₀ - r) (x₀ + r) ⊆ V := by
    intro p hp
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ ?_
    · have h1 : |p.1 - t₀| < r :=
        abs_sub_lt_iff.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      rw [hrdef] at h1
      linarith
    · have h2 : |p.2 - x₀| < r :=
        abs_sub_lt_iff.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
      rw [hrdef] at h2
      linarith
  set A : Set Surgery.Topology.Circle :=
    (fun y : ℝ => (y : Surgery.Topology.Circle)) '' Ioo (x₀ - r) (x₀ + r) with hAdef
  have hAo : IsOpen A := by
    rw [hAdef]
    exact QuotientAddGroup.isOpenMap_coe (Ioo (x₀ - r) (x₀ + r)) isOpen_Ioo
  have hAc : IsClosed Aᶜ := hAo.isClosed_compl
  have hcoe : Continuous (fun y : ℝ => (y : Surgery.Topology.Circle)) :=
    AddCircle.continuous_mk' (1 : ℝ)
  set K : Set ℝ :=
    Icc (x₀ - 1) x₀ ∩ (fun y : ℝ => (y : Surgery.Topology.Circle)) ⁻¹' Aᶜ with hKdef
  have hKc : IsCompact K := by
    rw [hKdef]
    exact isCompact_Icc.inter_right (hAc.preimage hcoe)
  have hrepr : ∀ z : Surgery.Topology.Circle,
      ∃ y : ℝ, y ∈ Icc (x₀ - 1) x₀ ∧ (y : Surgery.Topology.Circle) = z := by
    intro z
    have h : z ∈ (QuotientAddGroup.mk '' Icc (x₀ - 1) ((x₀ - 1) + 1) :
        Set Surgery.Topology.Circle) := by
      rw [AddCircle.coe_image_Icc_eq (1 : ℝ) (x₀ - 1)]
      exact mem_univ z
    rw [show (x₀ - 1) + 1 = x₀ from by ring] at h
    exact h
  set Φ : ℝ × ℝ → ℝ × M := fun p => (p.2, γ p.2 (p.1 : Surgery.Topology.Circle))
    with hΦdef
  have hΦcont : ContinuousOn Φ (univ ×ˢ Icc a b) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2) (univ ×ˢ Icc a b) := continuousOn_snd
    have h2 : ContinuousOn (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle))
        (univ ×ˢ Icc a b) := hγ.continuousOn
    simpa only [hΦdef] using h1.prodMk h2
  set F : Set (ℝ × M) := Φ '' (K ×ˢ Icc a b) with hFdef
  have hFc : IsCompact F := by
    rw [hFdef]
    exact (hKc.prod isCompact_Icc).image_of_continuousOn
      (hΦcont.mono fun p hp => ⟨trivial, hp.2⟩)
  have hFcl : IsClosed F := hFc.isClosed
  have hnot : (t₀, γ t₀ (x₀ : Surgery.Topology.Circle)) ∉ F := by
    rintro ⟨p, hp, hpe⟩
    have hpt : p.2 = t₀ := by
      have h := congrArg Prod.fst hpe
      simpa only [hΦdef] using h
    have hps : γ p.2 (p.1 : Surgery.Topology.Circle) =
        γ t₀ (x₀ : Surgery.Topology.Circle) := by
      have h := congrArg Prod.snd hpe
      simpa only [hΦdef] using h
    have hps' : γ t₀ (p.1 : Surgery.Topology.Circle) =
        γ t₀ (x₀ : Surgery.Topology.Circle) := by
      rw [hpt] at hps
      exact hps
    have heq : (p.1 : Surgery.Topology.Circle) = (x₀ : Surgery.Topology.Circle) :=
      hinj hps'
    have hmem : (p.1 : Surgery.Topology.Circle) ∈ A := by
      rw [heq]
      exact ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
    exact hp.1.2 hmem
  refine ⟨(Ioo (t₀ - r) (t₀ + r) ×ˢ univ) ∩ Fᶜ, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.prod isOpen_univ).inter hFcl.isOpen_compl
  · exact ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, hnot⟩
  · intro t ht z hz
    have htI : t ∈ Ioo (t₀ - r) (t₀ + r) := hz.1.1
    have hzF : (t, γ t z) ∉ F := hz.2
    have hzA : z ∈ A := by
      by_contra hznot
      obtain ⟨y, hy, hyz⟩ := hrepr z
      have hyK : y ∈ K := by
        rw [hKdef]
        refine ⟨hy, ?_⟩
        change (y : Surgery.Topology.Circle) ∉ A
        rw [hyz]
        exact hznot
      have hmem : Φ (y, t) ∈ F := by
        rw [hFdef]
        exact ⟨(y, t), ⟨hyK, ht⟩, rfl⟩
      exact hzF (by simpa only [hΦdef, hyz] using hmem)
    obtain ⟨y, hy, hyz⟩ := hzA
    exact ⟨y, hyz, hbox ⟨htI, hy⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
def LoopFamilyVelocityExtensionChartReading (γ : ℝ → ContinuousFreeLoop M)
    (a b t₀ x₀ : ℝ) : Prop :=
  ∃ (gE : ℝ → ℝ → E) (W : Set (ℝ × ℝ)),
    IsOpen W ∧ (t₀, x₀) ∈ W ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) W ∧
    ∀ p ∈ W, p.1 ∈ Icc a b →
      γ p.1 (p.2 : Surgery.Topology.Circle)
          ∈ (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source ∧
        gE p.1 p.2 = extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle))
          (γ p.1 (p.2 : Surgery.Topology.Circle))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem hasMFDerivWithinAt_trace_of_chartReading {a b t₀ x₀ t y : ℝ}
    {γ : ℝ → ContinuousFreeLoop M} {z : Surgery.Topology.Circle} {S : Set ℝ}
    {gE : ℝ → ℝ → E} {W : Set (ℝ × ℝ)}
    (hwo : IsOpen W) (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) W)
    (hag : ∀ p ∈ W, p.1 ∈ Icc a b →
      γ p.1 (p.2 : Surgery.Topology.Circle)
          ∈ (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source ∧
        gE p.1 p.2 = extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle))
          (γ p.1 (p.2 : Surgery.Topology.Circle)))
    (ht : t ∈ Icc a b) (hyW : (t, y) ∈ W) (hyz : (y : Surgery.Topology.Circle) = z)
    (hSicc : Icc a b ∈ 𝓝[S] t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γ s z) S t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (trivFromE (I := I) (γ t₀ (x₀ : Surgery.Topology.Circle))
        (γ t z) (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y) (1, 0)))) := by
  set T : Set ℝ := Icc a b ∩ {s : ℝ | (s, y) ∈ W} with hTdef
  have hslice : {s : ℝ | (s, y) ∈ W} ∈ 𝓝 t := by
    have hc : Continuous fun s : ℝ => (s, y) := continuous_id.prodMk continuous_const
    exact hc.continuousAt.preimage_mem_nhds (hwo.mem_nhds hyW)
  have hTmem : T ∈ 𝓝[S] t :=
    Filter.inter_mem hSicc (nhdsWithin_le_nhds hslice)
  have htT : t ∈ T := ⟨ht, hyW⟩
  have hD : HasFDerivAt (fun p : ℝ × ℝ => gE p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y)) (t, y) :=
    ((hsm.contDiffAt (hwo.mem_nhds hyW)).differentiableAt (by simp)).hasFDerivAt
  have hinl : HasFDerivAt (fun s : ℝ => (s, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have hcomp : HasFDerivAt ((fun p : ℝ × ℝ => gE p.1 p.2) ∘ fun s : ℝ => (s, y))
      ((fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) t :=
    HasFDerivAt.comp (x := t) hD hinl
  have hEqOn : Set.EqOn (fun s : ℝ => gE s y)
      (fun s : ℝ => extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ s z)) T := by
    intro s hs
    obtain ⟨hsI, hsW⟩ := hs
    simpa only [hyz] using (hag (s, y) hsW hsI).2
  have hF : HasFDerivWithinAt
      (fun s : ℝ => extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ s z))
      ((fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) T t :=
    (hcomp.hasFDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin hEqOn.symm) (hEqOn htT).symm
  have hsrc : ∀ s ∈ T,
      γ s z ∈ (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source := by
    intro s hs
    obtain ⟨hsI, hsW⟩ := hs
    rw [← hyz]
    exact (hag (s, y) hsW hsI).1
  have hb := hasMFDerivWithinAt_of_hasFDerivWithinAt_chartReading (I := I) htT hsrc hF
  have hL1 : (((fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (1 : ℝ)) =
      fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y) (1, 0) := by
    simp [ContinuousLinearMap.prod_apply]
  rw [hL1] at hb
  exact hb.mono_of_mem_nhdsWithin hTmem

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t ∈ Ico a b) :
    Icc a b ∈ 𝓝[Ici t] t :=
  mem_nhdsWithin.mpr
    ⟨Iio b, isOpen_Iio, ht.2, fun x hx =>
      show x ∈ Icc a b from ⟨le_trans ht.1 hx.2, le_of_lt hx.1⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem Icc_mem_nhdsWithin_Iic {a b t : ℝ} (ht : t ∈ Ioc a b) :
    Icc a b ∈ 𝓝[Iic t] t :=
  mem_nhdsWithin.mpr
    ⟨Ioi a, isOpen_Ioi, ht.1, fun x hx =>
      show x ∈ Icc a b from ⟨le_of_lt hx.1, le_trans hx.2 ht.2⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem trace_apply_leftInverse {t₀ x₀ t y : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    {z : Surgery.Topology.Circle} {gE : ℝ → ℝ → E} {V : Set (ℝ × ℝ)}
    {r : ℝ × E → ℝ × ℝ}
    (hleft : ∀ y' ∈ V, r (y'.1, gE y'.1 y'.2) = y') (hyV : (t, y) ∈ V)
    (he : gE t y = extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z)) :
    r (t, extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z)) = (t, y) := by
  have h2 : ((t, y).1, gE (t, y).1 (t, y).2) =
      (t, extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z)) := by
    change (t, gE t y) = (t, extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z))
    rw [he]
  rw [← h2]
  exact hleft (t, y) hyV

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem traceVelocity_eq {t₀ x₀ t y : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    {z : Surgery.Topology.Circle} {gE : ℝ → ℝ → E} {V : Set (ℝ × ℝ)}
    {r : ℝ × E → ℝ × ℝ}
    (hleft : ∀ y' ∈ V, r (y'.1, gE y'.1 y'.2) = y') (hyV : (t, y) ∈ V)
    (he : gE t y = extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z)) :
    (trivFromE (I := I) (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z))
        (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2)
          (r (t, extChartAt I (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z))) (1, 0)) =
      (trivFromE (I := I) (γ t₀ (x₀ : Surgery.Topology.Circle)) (γ t z))
        (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y) (1, 0)) := by
  rw [trace_apply_leftInverse (I := I) hleft hyV he]

omit [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionLocalAt_of_chartReading {a b t₀ x₀ : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hinj : Injective (γ t₀)) (ht₀ : t₀ ∈ Icc a b)
    (hread : LoopFamilyVelocityExtensionChartReading (I := I) γ a b t₀ x₀) :
    LoopFamilyVelocityExtensionLocalAt (I := I) γ a b
      (t₀, γ t₀ (x₀ : Surgery.Topology.Circle)) := by
  classical
  obtain ⟨gE, W, hWo, hW₀, hsm, hag⟩ := hread
  set α : M := γ t₀ (x₀ : Surgery.Topology.Circle) with hα
  obtain ⟨r, U, V, hUo, hfxU, hVo, hV₀, hVW, hr, hleft, hleft₀⟩ :=
    exists_smooth_local_leftInverse (f := fun p : ℝ × ℝ => (p.1, gE p.1 p.2))
      hWo (contDiffOn_fst.prodMk hsm) hW₀
      (injective_fderiv_chartGraph (I := I) hγ hi ht₀ rfl hWo hW₀ hsm hag)
  obtain ⟨O₀, hO₀o, hO₀mem, hO₀tr⟩ :=
    exists_isOpen_trace_lift_mem (I := I) hγ hinj hVo hV₀
  set U' : Set (ℝ × E) := {q | q ∈ U ∧ r q ∈ W} with hU'def
  have hU'o : IsOpen U' := by
    rw [hU'def]
    exact hr.continuousOn.isOpen_inter_preimage hUo hWo
  have hDsm : ContDiffOn ℝ ∞
      (fun q : ℝ × E => fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (r q)) U' :=
    (hsm.fderiv_of_isOpen hWo (by simp)).comp (hr.mono fun q hq => hq.1)
      fun q hq => hq.2
  have hgl : ContDiffOn ℝ ∞
      (fun q : ℝ × E => fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (r q) (1, 0)) U' :=
    hDsm.clm_apply (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : ℝ × E => ((1 : ℝ), (0 : ℝ))) U')
  let X : ℝ → (p : M) → TangentSpace I p := fun t x =>
    (trivFromE (I := I) α x)
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (r (t, extChartAt I α x)) (1, 0))
  have hXs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧ (q.1, extChartAt I α q.2) ∈ U'} :=
    contMDiffOn_lift_trivFromE_reading (I := I) α
      (fun t w => fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (r (t, w)) (1, 0)) U' hgl
  have hO₁o : IsOpen {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧
      (q.1, extChartAt I α q.2) ∈ U'} := by
    have hext : ContinuousOn (fun q : ℝ × M => extChartAt I α q.2)
        {q : ℝ × M | q.2 ∈ (chartAt H α).source} :=
      ContinuousOn.comp (continuousOn_extChartAt (I := I) α) continuousOn_snd
        (fun q hq => by rw [extChartAt_source]; exact hq)
    have hcont : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2))
        {q : ℝ × M | q.2 ∈ (chartAt H α).source} :=
      continuousOn_fst.prodMk hext
    have hsrc : IsOpen {q : ℝ × M | q.2 ∈ (chartAt H α).source} :=
      (chartAt H α).open_source.preimage continuous_snd
    have h := hcont.isOpen_inter_preimage hsrc hU'o
    convert h using 1
    ext q
    rfl
  set O : Set (ℝ × M) := O₀ ∩ {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧
      (q.1, extChartAt I α q.2) ∈ U'} with hOdef
  have hOo : IsOpen O := by
    rw [hOdef]
    exact hO₀o.inter hO₁o
  have hU₀ : (t₀, extChartAt I α α) ∈ U' := by
    have hg₀ := hag (t₀, x₀) hW₀ ht₀
    have h1 : (t₀, extChartAt I α α) =
        (fun p : ℝ × ℝ => (p.1, gE p.1 p.2)) (t₀, x₀) := by
      change _ = (t₀, gE t₀ x₀)
      rw [hg₀.2]
    rw [hU'def]
    exact ⟨by rw [h1]; exact hfxU, by rw [h1, hleft₀]; exact hVW hV₀⟩
  have hOmem : (t₀, α) ∈ O := by
    rw [hOdef]
    exact ⟨hO₀mem, mem_chart_source H α, hU₀⟩
  have hvel : LoopFamilyVelocityExtensionOn (I := I) γ a b O X := by
    refine ⟨?_, ?_⟩
    · intro t ht z hz
      have htI : t ∈ Icc a b := ⟨ht.1, le_of_lt ht.2⟩
      obtain ⟨y, hyz, hyV⟩ := hO₀tr t htI z hz.1
      have hyW : (t, y) ∈ W := hVW hyV
      have he : gE t y = extChartAt I α (γ t z) := by
        simpa only [hyz] using (hag (t, y) hyW htI).2
      have hgoal := hasMFDerivWithinAt_trace_of_chartReading (I := I) (S := Ici t)
        hWo hsm hag htI hyW hyz (Icc_mem_nhdsWithin_Ici ht)
      have hXval : X t (γ t z) = trivFromE (I := I) α (γ t z)
          (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y) (1, 0)) :=
        traceVelocity_eq (I := I) hleft hyV he
      rw [hXval]
      exact hgoal
    · intro t ht z hz
      have htI : t ∈ Icc a b := ⟨le_of_lt ht.1, ht.2⟩
      obtain ⟨y, hyz, hyV⟩ := hO₀tr t htI z hz.1
      have hyW : (t, y) ∈ W := hVW hyV
      have he : gE t y = extChartAt I α (γ t z) := by
        simpa only [hyz] using (hag (t, y) hyW htI).2
      have hgoal := hasMFDerivWithinAt_trace_of_chartReading (I := I) (S := Iic t)
        hWo hsm hag htI hyW hyz (Icc_mem_nhdsWithin_Iic ht)
      have hXval : X t (γ t z) = trivFromE (I := I) α (γ t z)
          (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t, y) (1, 0)) :=
        traceVelocity_eq (I := I) hleft hyV he
      rw [hXval]
      exact hgoal
  exact ⟨X, O, hOo, hOmem, hXs.mono fun q hq => hq.2, hvel⟩

omit [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionLocalCover_of_chartReading {a b : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (h : ∀ t ∈ Icc a b, ∀ x : ℝ,
      LoopFamilyVelocityExtensionChartReading (I := I) γ a b t x) :
    LoopFamilyVelocityExtensionLocalCover (I := I) γ a b :=
  fun t ht x =>
    loopFamilyVelocityExtensionLocalAt_of_chartReading (I := I) hγ hi
      (hemb t ht).injective ht (h t ht x)

theorem loopFamilyVelocityExtension_of_chartReading {a b : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (h : ∀ t ∈ Icc a b, ∀ x : ℝ,
      LoopFamilyVelocityExtensionChartReading (I := I) γ a b t x) :
    LoopFamilyVelocityExtension (I := I) a b γ :=
  loopFamilyVelocityExtension_of_localCover (I := I) hγ
    (loopFamilyVelocityExtensionLocalCover_of_chartReading (I := I) hγ hi hemb h)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem chartReading_constLoopFamily {a b t₀ x₀ : ℝ} (m : M) :
    LoopFamilyVelocityExtensionChartReading (I := I)
      (fun _ : ℝ => constantLoops m) a b t₀ x₀ := by
  refine ⟨fun _ _ => extChartAt I ((constantLoops m) (x₀ : Surgery.Topology.Circle)) m,
    univ, isOpen_univ, mem_univ _, contDiffOn_const, ?_⟩
  intro p _ _
  exact ⟨mem_chart_source H _, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionTraceCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartReading.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_loopFamilyReading {a b : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (Icc a b ×ˢ univ) := by
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ => γ q.2 (q.1 : Surgery.Topology.Circle)) (univ ×ˢ Icc a b) := hγ
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.2, p.1)) (Icc a b ×ˢ univ) :=
    (contMDiffOn_univ.mpr hswap.contMDiff).mono (subset_univ _)
  exact ContMDiffOn.comp hG hf fun p hp => ⟨trivial, hp.1⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem exists_ball_mem_chartAt {a b t₀ x₀ : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, p ∈ Icc a b ×ˢ (univ : Set ℝ) → dist p (t₀, x₀) < ε →
      γ p.1 (p.2 : Surgery.Topology.Circle)
        ∈ (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source := by
  have hpre : (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) ⁻¹'
      (chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).source
      ∈ 𝓝[Icc a b ×ˢ (univ : Set ℝ)] (t₀, x₀) :=
    ((contMDiffOn_loopFamilyReading hγ).continuousOn.continuousWithinAt
        ⟨ht₀, trivial⟩).preimage_mem_nhdsWithin
      ((chartAt H (γ t₀ (x₀ : Surgery.Topology.Circle))).open_source.mem_nhds
        (mem_chart_source H _))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  exact ⟨ε, hε, fun p hp hd => hball ⟨by rwa [Metric.mem_ball], hp⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem chartReading_of_mem_Ioo {a b t₀ x₀ : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) (ht₀ : t₀ ∈ Ioo a b) :
    LoopFamilyVelocityExtensionChartReading (I := I) γ a b t₀ x₀ := by
  set α : M := γ t₀ (x₀ : Surgery.Topology.Circle)
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (Icc a b ×ˢ univ) :=
    contMDiffOn_loopFamilyReading hγ
  have hInt : (t₀, x₀) ∈ interior (Icc a b ×ˢ (univ : Set ℝ)) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨ht₀, by simp⟩
  have hAt := hF.contMDiffAt (mem_interior_iff_mem_nhds.mp hInt)
  have hpre : (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) ⁻¹'
      (chartAt H α).source ∈ 𝓝 (t₀, x₀) :=
    hAt.continuousAt.preimage_mem_nhds
      ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  obtain ⟨W, hWsub, hWopen, hWmem⟩ := mem_nhds_iff.mp hpre
  refine ⟨fun t x => extChartAt I α (γ t (x : Surgery.Topology.Circle)),
    W ∩ (Ioo a b ×ˢ univ), ?_, ?_, ?_, ?_⟩
  · exact hWopen.inter (isOpen_Ioo.prod isOpen_univ)
  · exact ⟨hWmem, ht₀, trivial⟩
  · exact contDiffOn_chartReading_of_contMDiffOn (I := I)
      (hF.mono fun p hp => ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, trivial⟩) (fun p hp => hWsub hp.1)
  · intro p hp _
    exact ⟨hWsub hp.1, rfl⟩

private theorem chartReading_of_leftEndpoint {a b x₀ : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) (hab : a < b) :
    LoopFamilyVelocityExtensionChartReading (I := I) γ a b a x₀ := by
  set α : M := γ a (x₀ : Surgery.Topology.Circle)
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (Icc a b ×ˢ univ) :=
    contMDiffOn_loopFamilyReading hγ
  obtain ⟨ε, hε, hbox⟩ := exists_ball_mem_chartAt (I := I) hγ ⟨le_rfl, hab.le⟩
  set ρ : ℝ := ε / 2
  set T : ℝ := min (b - a) (ε / 2)
  have hρeq : ρ = ε / 2 := rfl
  have hTeq : T = min (b - a) (ε / 2) := rfl
  have hρ : 0 < ρ := by rw [hρeq]; linarith
  have hT : 0 < T := by rw [hTeq]; exact lt_min (by linarith) (by linarith)
  have hTba : T ≤ b - a := by rw [hTeq]; exact min_le_left _ _
  have hTe : T ≤ ε / 2 := by rw [hTeq]; exact min_le_right _ _
  have hTb : a + T ≤ b := by linarith
  set K : Set ℝ := Icc (x₀ - ρ) (x₀ + ρ)
  have hKeq : K = Icc (x₀ - ρ) (x₀ + ρ) := rfl
  have hx₀K : x₀ ∈ interior K := by
    rw [hKeq, interior_Icc]
    exact ⟨by linarith, by linarith⟩
  have hsrcK : ∀ t ∈ Icc a (a + T), ∀ x ∈ K,
      γ t (x : Surgery.Topology.Circle) ∈ (chartAt H α).source := by
    intro t ht x hx
    refine hbox (t, x) ⟨⟨ht.1, by linarith [ht.2, hTb]⟩, trivial⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    rw [hKeq] at hx
    refine ⟨?_, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, hTe]
    · rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2, hρeq]
  have hR : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => extChartAt I α (γ p.1 (p.2 : Surgery.Topology.Circle)))
      (Icc a (a + T) ×ˢ K) :=
    contDiffOn_chartReading_of_contMDiffOn (I := I)
      (hF.mono fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2, hTb]⟩, trivial⟩)
      (fun p hp => hsrcK p.1 hp.1 p.2 hp.2)
  have hsh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (a + p.1, p.2)) (Icc 0 T ×ˢ K) :=
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => extChartAt I α (γ (a + p.1) (p.2 : Surgery.Topology.Circle)))
      (Icc 0 T ×ˢ K) :=
    hR.comp hsh fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  obtain ⟨gext, V, hVmem, hgsm, hgeq⟩ :=
    DifferentialGeometry.Analysis.borel_interval_extend_param
      (g := fun (s : ℝ) (x : ℝ) => extChartAt I α (γ (a + s) (x : Surgery.Topology.Circle)))
      T hT K x₀ hx₀K hg
  set V₀ : Set ℝ := interior (V ∩ K)
  have hV₀eq : V₀ = interior (V ∩ K) := rfl
  have hV₀open : IsOpen V₀ := by rw [hV₀eq]; exact isOpen_interior
  have hx₀V₀ : x₀ ∈ V₀ := by
    rw [hV₀eq]
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem hVmem (mem_interior_iff_mem_nhds.mp hx₀K))
  have hV₀V : V₀ ⊆ V := by rw [hV₀eq]; exact fun x hx => (interior_subset hx).1
  have hV₀K : V₀ ⊆ K := by rw [hV₀eq]; exact fun x hx => (interior_subset hx).2
  refine ⟨fun t x => gext (t - a) x, Ioo (a - T) (a + T) ×ˢ V₀, ?_, ?_, ?_, ?_⟩
  · exact isOpen_Ioo.prod hV₀open
  · exact ⟨⟨by linarith, by linarith⟩, hx₀V₀⟩
  · have hsh' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1 - a, p.2))
        (Ioo (a - T) (a + T) ×ˢ V₀) :=
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
    exact hgsm.comp hsh' fun p hp => ⟨trivial, hV₀V hp.2⟩
  · intro p hp hpI
    have hp1T : p.1 < a + T := hp.1.2
    have hsub : p.1 - a ∈ Icc 0 T := ⟨by linarith [hpI.1], by linarith [hp1T]⟩
    refine ⟨hsrcK p.1 ⟨hpI.1, le_of_lt hp1T⟩ p.2 (hV₀K hp.2), ?_⟩
    have heq := hgeq (p.1 - a) hsub p.2 (hV₀V hp.2)
    rw [show a + (p.1 - a) = p.1 from by ring] at heq
    exact heq

private theorem chartReading_of_rightEndpoint {a b x₀ : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) (hab : a < b) :
    LoopFamilyVelocityExtensionChartReading (I := I) γ a b b x₀ := by
  set α : M := γ b (x₀ : Surgery.Topology.Circle)
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (Icc a b ×ˢ univ) :=
    contMDiffOn_loopFamilyReading hγ
  obtain ⟨ε, hε, hbox⟩ := exists_ball_mem_chartAt (I := I) hγ ⟨hab.le, le_rfl⟩
  set ρ : ℝ := ε / 2
  set T : ℝ := min (b - a) (ε / 2)
  have hρeq : ρ = ε / 2 := rfl
  have hTeq : T = min (b - a) (ε / 2) := rfl
  have hρ : 0 < ρ := by rw [hρeq]; linarith
  have hT : 0 < T := by rw [hTeq]; exact lt_min (by linarith) (by linarith)
  have hTba : T ≤ b - a := by rw [hTeq]; exact min_le_left _ _
  have hTe : T ≤ ε / 2 := by rw [hTeq]; exact min_le_right _ _
  have hTa : a ≤ b - T := by linarith
  set K : Set ℝ := Icc (x₀ - ρ) (x₀ + ρ)
  have hKeq : K = Icc (x₀ - ρ) (x₀ + ρ) := rfl
  have hx₀K : x₀ ∈ interior K := by
    rw [hKeq, interior_Icc]
    exact ⟨by linarith, by linarith⟩
  have hsrcK : ∀ t ∈ Icc (b - T) b, ∀ x ∈ K,
      γ t (x : Surgery.Topology.Circle) ∈ (chartAt H α).source := by
    intro t ht x hx
    refine hbox (t, x) ⟨⟨by linarith [ht.1, hTa], ht.2⟩, trivial⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    rw [hKeq] at hx
    refine ⟨?_, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, hTe]
    · rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2, hρeq]
  have hR : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => extChartAt I α (γ p.1 (p.2 : Surgery.Topology.Circle)))
      (Icc (b - T) b ×ˢ K) :=
    contDiffOn_chartReading_of_contMDiffOn (I := I)
      (hF.mono fun p hp => ⟨⟨by linarith [hp.1.1, hTa], hp.1.2⟩, trivial⟩)
      (fun p hp => hsrcK p.1 hp.1 p.2 hp.2)
  have hsh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (b - p.1, p.2)) (Icc 0 T ×ˢ K) :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => extChartAt I α (γ (b - p.1) (p.2 : Surgery.Topology.Circle)))
      (Icc 0 T ×ˢ K) :=
    hR.comp hsh fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  obtain ⟨gext, V, hVmem, hgsm, hgeq⟩ :=
    DifferentialGeometry.Analysis.borel_interval_extend_param
      (g := fun (s : ℝ) (x : ℝ) => extChartAt I α (γ (b - s) (x : Surgery.Topology.Circle)))
      T hT K x₀ hx₀K hg
  set V₀ : Set ℝ := interior (V ∩ K)
  have hV₀eq : V₀ = interior (V ∩ K) := rfl
  have hV₀open : IsOpen V₀ := by rw [hV₀eq]; exact isOpen_interior
  have hx₀V₀ : x₀ ∈ V₀ := by
    rw [hV₀eq]
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem hVmem (mem_interior_iff_mem_nhds.mp hx₀K))
  have hV₀V : V₀ ⊆ V := by rw [hV₀eq]; exact fun x hx => (interior_subset hx).1
  have hV₀K : V₀ ⊆ K := by rw [hV₀eq]; exact fun x hx => (interior_subset hx).2
  refine ⟨fun t x => gext (b - t) x, Ioo (b - T) (b + T) ×ˢ V₀, ?_, ?_, ?_, ?_⟩
  · exact isOpen_Ioo.prod hV₀open
  · exact ⟨⟨by linarith, by linarith⟩, hx₀V₀⟩
  · have hsh' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (b - p.1, p.2))
        (Ioo (b - T) (b + T) ×ˢ V₀) :=
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
    exact hgsm.comp hsh' fun p hp => ⟨trivial, hV₀V hp.2⟩
  · intro p hp hpI
    have hp1a : b - T < p.1 := hp.1.1
    have hsub : b - p.1 ∈ Icc 0 T := ⟨by linarith [hpI.2], by linarith [hp1a]⟩
    refine ⟨hsrcK p.1 ⟨le_of_lt hp1a, hpI.2⟩ p.2 (hV₀K hp.2), ?_⟩
    have heq := hgeq (b - p.1) hsub p.2 (hV₀V hp.2)
    rw [show b - (b - p.1) = p.1 from by ring] at heq
    exact heq

omit [FiniteDimensional ℝ E] in
private theorem chartReading_of_eq {a x₀ : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a a)) :
    LoopFamilyVelocityExtensionChartReading (I := I) γ a a a x₀ := by
  set α : M := γ a (x₀ : Surgery.Topology.Circle)
  have hslice : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => γ a (x : Surgery.Topology.Circle)) :=
    CurveMap.smooth_slice (curveOfLoopFamily γ) (I := I) hγ (t := a) ⟨le_rfl, le_rfl⟩
  have hpre : (fun x : ℝ => γ a (x : Surgery.Topology.Circle)) ⁻¹'
      (chartAt H α).source ∈ 𝓝 x₀ :=
    hslice.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  obtain ⟨V, hVsub, hVopen, hx₀V⟩ := mem_nhds_iff.mp hpre
  have hR : ContDiffOn ℝ ∞ (fun x : ℝ => extChartAt I α (γ a (x : Surgery.Topology.Circle)))
      V := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro x hx
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
      (γ a (x : Surgery.Topology.Circle)) (hVsub hx)).comp x ?_ fun y hy => hVsub hy
    exact hslice.contMDiffAt.contMDiffWithinAt.mono (subset_univ V)
  refine ⟨fun _ x => extChartAt I α (γ a (x : Surgery.Topology.Circle)),
    univ ×ˢ V, ?_, ?_, ?_, ?_⟩
  · exact isOpen_univ.prod hVopen
  · exact ⟨trivial, hx₀V⟩
  · exact hR.comp contDiffOn_snd fun p hp => hp.2
  · intro p hp hpI
    have hp1 : p.1 = a := le_antisymm hpI.2 hpI.1
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact hVsub hp.2
    · rw [hp1]

theorem loopFamilyVelocityExtensionChartReading_of_smoothOn {a b t₀ x₀ : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    LoopFamilyVelocityExtensionChartReading (I := I) γ a b t₀ x₀ := by
  rcases lt_or_ge a b with hab | hba
  · rcases eq_or_lt_of_le ht₀.1 with h | h
    · rw [h.symm]
      exact chartReading_of_leftEndpoint (I := I) hγ hab
    · rcases eq_or_lt_of_le ht₀.2 with h2 | h2
      · rw [h2]
        exact chartReading_of_rightEndpoint (I := I) hγ hab
      · exact chartReading_of_mem_Ioo (I := I) hγ ⟨h, h2⟩
  · have hta : t₀ = a := le_antisymm (le_trans ht₀.2 hba) ht₀.1
    have hba' : b = a := le_antisymm hba (le_trans ht₀.1 ht₀.2)
    subst hba'
    subst hta
    exact chartReading_of_eq (I := I) hγ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smoothOn_constLoopFamily (m : M) (a b : ℝ) :
    (curveOfLoopFamily (fun _ : ℝ => constantLoops m)).SmoothOn (I := I) (Icc a b) :=
  contMDiffOn_const

variable [T2Space M]

theorem loopFamilyVelocityExtensionLocalCover_of_smoothOn {a b : ℝ}
    {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    LoopFamilyVelocityExtensionLocalCover (I := I) γ a b :=
  loopFamilyVelocityExtensionLocalCover_of_chartReading (I := I) hγ hi hemb
    fun _ ht _ => loopFamilyVelocityExtensionChartReading_of_smoothOn (I := I) hγ ht

variable [SigmaCompactSpace M]

theorem loopFamilyVelocityExtension_of_smoothOn {a b : ℝ} {γ : ℝ → ContinuousFreeLoop M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    LoopFamilyVelocityExtension (I := I) a b γ :=
  loopFamilyVelocityExtension_of_chartReading (I := I) hγ hi hemb
    fun _ ht _ => loopFamilyVelocityExtensionChartReading_of_smoothOn (I := I) hγ ht

variable [hBoundary : I.Boundaryless] [hCompact : CompactSpace M] [hNonempty : Nonempty M]

omit hBoundary hCompact hNonempty in
theorem loopFamilyVelocityExtensionProducer_holds (a b : ℝ) :
    LoopFamilyVelocityExtensionProducer (I := I) (M := M) a b :=
  fun _ hγ hi hemb => loopFamilyVelocityExtension_of_smoothOn (I := I) hγ hi hemb

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/VelocityExtensionChartReading.lean ======
