-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicPersistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothSolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicGaugeLocalExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReconstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Submission.DG.Topology.Compactness.TimeInterval
import Submission.DG.Analysis.Parabolic.Euclidean.InvariantSubmanifold
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistenceFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistenceDimensionOne
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ImmersedPersistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.GaugeNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection
import Submission.DG.Geometry.Metric.Family.Retraction
import Submission.DG.Analysis.Calculus.TimeJet.SpatialDerivatives
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ChartEquation
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Submission.DG.Topology.Manifold.OpenSubtypeModel
import Submission.DG.Topology.Manifold.ContMDiff.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicPersistence.lean ======
section


open Set

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_Icc_firstJet_mem_and_pos_le_of_periodic
    {u : ℝ → ℝ → E} {s T : ℝ} (hsT : s < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s T))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s T))
    {U : Set (ℝ × E × E)} (hU : IsOpen U)
    {a : ℝ × E × E → ℝ} (ha : ContinuousOn a U)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, (s, u x s, deriv (fun y => u y s) x) ∈ U)
    (hapos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a (s, u x s, deriv (fun y => u y s) x)) :
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T - s ∧ 0 < δ ∧
      ∀ x t, t ∈ Icc s (s + τ) →
        (t, u x t, deriv (fun y => u y t) x) ∈ U ∧
        δ ≤ a (t, u x t, deriv (fun y => u y t) x) := by
  let Φ : ℝ × ℝ → ℝ × E × E :=
    fun p => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)
  have hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Icc s T) :=
    continuousOn_snd.prodMk (hu.prodMk hDu)
  have hΦs : ContinuousOn (fun x => Φ (x, s)) (Icc 0 1) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx, le_rfl, hsT.le⟩)
  have has : ContinuousOn (fun x => a (Φ (x, s))) (Icc 0 1) :=
    ha.comp hΦs hinit
  obtain ⟨d, hd, hdle⟩ := isCompact_Icc.exists_forall_le' has hapos
  let W := U ∩ a ⁻¹' Ioi (d / 2)
  have hW : IsOpen W := ha.isOpen_inter_preimage hU isOpen_Ioi
  have hWinit : ∀ x ∈ Icc (0 : ℝ) 1, Φ (x, s) ∈ W := by
    intro x hx
    exact ⟨hinit x hx, lt_of_lt_of_le (half_lt_self hd) (hdle x hx)⟩
  obtain ⟨τ, hτ, hτT, hτW⟩ :=
    IsCompact.exists_Icc_mapsTo_of_continuousOn isCompact_Icc hsT hW hΦ hWinit
  refine ⟨τ, d / 2, hτ, hτT, half_pos hd, ?_⟩
  intro x t ht
  have hp : Function.Periodic (fun y => Φ (y, t)) 1 := by
    intro y
    dsimp only [Φ]
    rw [hper, (show Function.Periodic (fun z => u z t) 1 from fun z => hper z t).deriv y]
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
  have hw : Φ (x, t) ∈ W := hxy.symm ▸ hτW y ⟨hy.1, hy.2.le⟩ t ht
  exact ⟨hw.1, hw.2.le⟩

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_Icc_firstJet_mem_and_projected_mem_of_periodic
    {u : ℝ → ℝ → E} {s T : ℝ} (hsT : s < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s T))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s T))
    {U : Set (ℝ × E × E)} (hU : IsOpen U)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1,
      (s, u x s, deriv (fun y => u y s) x) ∈ U)
    {Z : Type*} [TopologicalSpace Z]
    {Q : (ℝ × E × E) → Z} (hQ : ContinuousOn Q U)
    {V : Set Z} (hV : IsOpen V)
    (hQinit : ∀ x ∈ Icc (0 : ℝ) 1,
      Q (s, u x s, deriv (fun y => u y s) x) ∈ V) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T - s ∧
      ∀ x t, t ∈ Icc s (s + τ) →
        (t, u x t, deriv (fun y => u y t) x) ∈ U ∧
        Q (t, u x t, deriv (fun y => u y t) x) ∈ V := by
  let Φ : ℝ × ℝ → ℝ × E × E :=
    fun p => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)
  have hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Icc s T) :=
    continuousOn_snd.prodMk (hu.prodMk hDu)
  let W : Set (ℝ × E × E) := U ∩ Q ⁻¹' V
  have hW : IsOpen W := hQ.isOpen_inter_preimage hU hV
  have hWinit : ∀ x ∈ Icc (0 : ℝ) 1, Φ (x, s) ∈ W := by
    intro x hx
    exact ⟨hinit x hx, hQinit x hx⟩
  obtain ⟨τ, hτ, hτT, hτW⟩ :=
    IsCompact.exists_Icc_mapsTo_of_continuousOn isCompact_Icc hsT hW hΦ hWinit
  refine ⟨τ, hτ, hτT, ?_⟩
  intro x t ht
  have hp : Function.Periodic (fun y => Φ (y, t)) 1 := by
    intro y
    dsimp only [Φ]
    rw [hper, (show Function.Periodic (fun z => u z t) 1 from fun z => hper z t).deriv y]
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
  have hw : Φ (x, t) ∈ W := hxy.symm ▸ hτW y ⟨hy.1, hy.2.le⟩ t ht
  exact ⟨hw.1, hw.2⟩

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isCompact_firstJet_image_subset_of_periodic
    {u : ℝ → ℝ → E} {s T : ℝ} (hsT : s < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s T))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s T))
    {U : Set (ℝ × E × E)} (hU : IsOpen U)
    {Q : (ℝ × E × E) → ℝ × E × E} (hQ : ContinuousOn Q U)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1,
      (s, u x s, deriv (fun y => u y s) x) ∈ U)
    (hQinit : ∀ x ∈ Icc (0 : ℝ) 1,
      Q (s, u x s, deriv (fun y => u y s) x) =
        (s, u x s, deriv (fun y => u y s) x)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T - s ∧
      let K := (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
        (univ ×ˢ Icc s (s + τ))
      IsCompact K ∧ K ⊆ U ∩ Q ⁻¹' U := by
  obtain ⟨τ, hτ, hτT, hτmem⟩ :=
    exists_Icc_firstJet_mem_and_projected_mem_of_periodic hsT hper hu hDu hU hinit hQ hU
      (fun x hx => (hQinit x hx).symm ▸ hinit x hx)
  have hsub : Icc s (s + τ) ⊆ Icc s T :=
    Icc_subset_Icc le_rfl (by linarith)
  refine ⟨τ, hτ, hτT, isCompact_image_firstJet_of_periodic hper
    (hu.mono (prod_mono Subset.rfl hsub)) (hDu.mono (prod_mono Subset.rfl hsub)), ?_⟩
  rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
  exact hτmem x t hxt.2

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isCompact_firstJet_image_subset_of_initial_curve_fixed
    {u : ℝ → ℝ → E} {s T : ℝ} (hsT : s < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s T))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s T))
    {U : Set (ℝ × E × E)} (hU : IsOpen U)
    {P : E → E} {V : Set E} (hV : IsOpen V) (hP : ContDiffOn ℝ 1 P V)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1,
      (s, u x s, deriv (fun y => u y s) x) ∈ U)
    (hfix : ∀ x, P (u x s) = u x s)
    (hdinit : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun y => u y s) x) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T - s ∧
      let K := (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
        (univ ×ˢ Icc s (s + τ))
      IsCompact K ∧ K ⊆ U ∩
        (fun q : ℝ × E × E => (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2)) ⁻¹' U := by
  let Q : (ℝ × E × E) → ℝ × E × E :=
    fun q => (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2)
  have hQ : ContinuousOn Q U := by
    apply continuousOn_fst.prodMk
    apply ContinuousOn.prodMk
    · exact hP.continuousOn.comp continuousOn_snd.fst hUV
    · exact ((hP.continuousOn_fderiv_of_isOpen hV le_rfl).comp
        continuousOn_snd.fst hUV).clm_apply continuousOn_snd.snd
  apply exists_isCompact_firstJet_image_subset_of_periodic hsT hper hu hDu hU hQ hinit
  intro x hx
  have hdP : DifferentiableAt ℝ P (u x s) :=
    (hP.contDiffAt (hV.mem_nhds (hUV _ (hinit x hx)))).differentiableAt (by norm_num)
  have heq : P ∘ (fun y => u y s) = (fun y => u y s) := funext hfix
  have hd : fderiv ℝ P (u x s) (deriv (fun y => u y s) x) =
      deriv (fun y => u y s) x := by
    rw [← fderiv_comp_deriv x hdP (hdinit x hx), heq]
  exact Prod.ext rfl (Prod.ext (hfix x) hd)

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicPersistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothSolution.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    {D : RealTimeInterval} {a b : ℝ}

def curveShorteningParabolicGaugeLocalExistence
    (B : SmoothMetricWindow (I := I) (M := M) D a b) : Prop :=
  ∀ t₀ ∈ Ico a b, ∀ c₀ : SmoothImmersion (I := I) (M := M),
    ∃ τ : ℝ, 0 < τ ∧ t₀ + τ ≤ b ∧
      ∃ c : CurveMap M,
        c.SmoothOn (I := I) (Icc t₀ (t₀ + τ)) ∧
        (∀ z, c z t₀ = c₀.map z) ∧
        (∀ x t, t ∈ Icc t₀ (t₀ + τ) →
          c.velocity (I := I) (Icc t₀ (t₀ + τ)) x t =
            (c.speed B.family.metric x t) ^ (-2 : ℤ) • c.Dx B.family.metric c.X x t -
              (deriv (fun y => c.speed B.family.metric y t) x /
                c.speed B.family.metric x t ^ 3) • c.X x t)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curveShorteningSmoothSolution_of_parabolicGaugeLocalExistence [I.Boundaryless]
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (h : curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B) :
    CurveShorteningSmoothSolution (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  obtain ⟨τ, hτ, hτb, c, hcT, hinit, heq⟩ := h t₀ ht₀ c₀
  have hX₀ : ∀ x, c.X (I := I) x t₀ ≠ 0 := by
    intro x
    have hpoint : c.X (I := I) x t₀ =
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c₀.map (y : AddCircle (1 : ℝ))) x (1 : ℝ) := by
      have hfun : (fun y : ℝ => c.lift y t₀) =
          fun y : ℝ => c₀.map (y : AddCircle (1 : ℝ)) := by
        funext y
        rw [CurveMap.lift, hinit]
      simp only [CurveMap.X]
      exact congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I f x) (1 : ℝ)) hfun
    rw [hpoint]
    exact c₀.immersed x
  obtain ⟨τ', hτ'pos, hτ'le, himm'⟩ :=
    curveShorteningImmersedPersistence (I := I) (M := M)
      (by linarith : t₀ < t₀ + τ) c hcT hX₀
  let τ'' : ℝ := τ' / 2
  have hτ''pos : 0 < τ'' := by dsimp [τ'']; linarith
  have hτ''τ' : τ'' < τ' := by dsimp [τ'']; linarith
  have hτ'τ : τ' ≤ τ := by linarith
  have hτ''τ : τ'' < τ := lt_of_lt_of_le hτ''τ' hτ'τ
  have hτ''b : t₀ + τ'' ≤ b := by linarith
  have hc'' : c.SmoothOn (I := I) (Icc t₀ (t₀ + τ'')) :=
    hcT.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith)))
  refine ⟨τ'', hτ''pos, hτ''b, c, hc'', hinit, ?_⟩
  intro x t ht
  have htT : t ∈ Icc t₀ (t₀ + τ) := ⟨ht.1, le_trans ht.2 (by linarith : t₀ + τ'' ≤ t₀ + τ)⟩
  have ht' : t ∈ Icc t₀ (t₀ + τ') :=
    ⟨ht.1, le_trans ht.2 (by linarith : t₀ + τ'' ≤ t₀ + τ')⟩
  have hvel₁ : c.velocity (I := I) (Icc t₀ (t₀ + τ'')) x t =
      c.velocity (I := I) (Icc t₀ (t₀ + τ)) x t :=
    CurveMap.velocity_Icc_of_lt (t₀ := t₀) (σ := τ'') (τ := τ)
      hτ''pos hτ''τ hcT ht
  have hc' : c.SmoothOn (I := I) (Icc t₀ (t₀ + τ')) :=
    hcT.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith)))
  have hpar := parabolic_gauge_velocity (I := I) B.family.metric c hc' himm' x t ht'
  have hgauge :
      (c.speed B.family.metric x t) ^ (-2 : ℤ) • c.Dx B.family.metric c.X x t -
        (deriv (fun y => c.speed B.family.metric y t) x /
          c.speed B.family.metric x t ^ 3) • c.X x t =
      c.curvatureVector B.family.metric x t := by
    rw [hpar.2, add_sub_cancel_right]
  calc
    c.velocity (I := I) (Icc t₀ (t₀ + τ'')) x t =
        c.velocity (I := I) (Icc t₀ (t₀ + τ)) x t := hvel₁
    _ = (c.speed B.family.metric x t) ^ (-2 : ℤ) • c.Dx B.family.metric c.X x t -
          (deriv (fun y => c.speed B.family.metric y t) x /
            c.speed B.family.metric x t ^ 3) • c.X x t := heq x t htT
    _ = c.curvatureVector B.family.metric x t := hgauge

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curveShorteningLocalExistence_of_parabolicGaugeLocalExistence [I.Boundaryless]
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (h : curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B) :
    curveShorteningLocalExistence (I := I) (M := M) B :=
  curveShorteningLocalExistence_of_smoothSolution B
    (curveShorteningSmoothSolution_of_parabolicGaugeLocalExistence B h)
    curveShorteningImmersedPersistence

theorem curveShorteningParabolicGaugeLocalExistence_of_finrank_eq_one [I.Boundaryless]
    (hE : Module.finrank ℝ E = 1)
    (B : SmoothMetricWindow (I := I) (M := M) D a b) :
    curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  let J : Set ℝ := Icc t₀ (t₀ + (b - t₀))
  refine ⟨b - t₀, sub_pos.mpr ht₀.2, by linarith, staticCurve c₀.map, ?_, ?_, ?_⟩
  · exact staticCurve_smoothOn c₀.map c₀.smooth J
  · intro z
    rfl
  · intro x t ht
    have hc : (staticCurve c₀.map).SmoothOn (I := I) J :=
      staticCurve_smoothOn c₀.map c₀.smooth J
    have hi : (staticCurve c₀.map).ImmersedOn (I := I) J :=
      staticCurve_immersedOn c₀.map J c₀.immersed
    have hpar := parabolic_gauge_velocity (I := I) B.family.metric (staticCurve c₀.map)
      hc hi x t ht
    rw [staticCurve_velocity]
    calc
      0 = (staticCurve c₀.map).curvatureVector B.family.metric x t :=
        (curvatureVector_eq_zero_of_finrank_eq_one hE B.family.metric hc hi ht).symm
      _ = (staticCurve c₀.map).speed B.family.metric x t ^ (-2 : ℤ) •
            (staticCurve c₀.map).Dx B.family.metric (staticCurve c₀.map).X x t -
          (deriv (fun y => (staticCurve c₀.map).speed B.family.metric y t) x /
            (staticCurve c₀.map).speed B.family.metric x t ^ 3) •
            (staticCurve c₀.map).X x t := by
        rw [hpar.2]
        abel

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothSolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicGaugeLocalExistence.lean ======
section


noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

private theorem contDiffOn_deriv_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × ℝ → G} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun y => F (y, p.2)) p.1) (univ ×ˢ J) := by
  have hd := (hF.fderivWithin (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) (univ ×ˢ J))
  refine hd.congr ?_
  intro p hp
  have h := derivWithin_slice_eq_fderivWithin_apply hp.2
    ((hF.differentiableOn (by simp) p hp).hasFDerivWithinAt)
  simpa only [derivWithin_univ] using h

namespace CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isGeometricSolutionOn_of_parabolicGauge [I.Boundaryless]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJD : J ⊆ D.regular)
    {c : CurveMap M} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (heq : ∀ x t, t ∈ J → c.velocity (I := I) J x t =
      (c.speed g x t) ^ (-2 : ℤ) • c.Dx g c.X x t) :
    c.IsGeometricSolutionOn g J
      (fun x t => deriv (fun y => c.speed g y t) x / c.speed g x t ^ 2) := by
  have hs := Field.smoothOn_speed g hG hJD c hc hi
  refine ⟨hc, hi, ?_, ?_⟩
  · exact (contDiffOn_deriv_fst hJ hs).div (hs.pow 2)
      (fun p hp => pow_ne_zero 2 (c.speed_pos g hi p.1 p.2 hp.2).ne')
  · intro x t ht
    rw [heq x t ht, (parabolic_gauge_velocity (I := I) g c hc hi x t ht).2]
    simp only [CurveMap.unitTangent, smul_smul]
    congr 1
    field_simp

end CurveMap

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {a b : ℝ}

theorem curveShorteningParabolicGaugeLocalExistence_of_parabolic_equation
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (h : ∀ t₀ ∈ Ico a b, ∀ c₀ : SmoothImmersion (I := I) (M := M),
      ∃ τ : ℝ, 0 < τ ∧ t₀ + τ ≤ b ∧ ∃ c : CurveMap M,
        c.SmoothOn (I := I) (Icc t₀ (t₀ + τ)) ∧
        (∀ z, c z t₀ = c₀.map z) ∧
        (∀ x t, t ∈ Icc t₀ (t₀ + τ) →
          c.velocity (I := I) (Icc t₀ (t₀ + τ)) x t =
            c.speed B.family.metric x t ^ (-2 : ℤ) • c.Dx B.family.metric c.X x t)) :
    curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  obtain ⟨τ, hτ, hτb, c, hcT, hinit, heq⟩ := h t₀ ht₀ c₀
  have hX₀ : ∀ x, c.X (I := I) x t₀ ≠ 0 := by
    intro x
    have hpoint : c.X (I := I) x t₀ =
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c₀.map (y : AddCircle (1 : ℝ))) x (1 : ℝ) := by
      have hfun : (fun y : ℝ => c.lift y t₀) =
          fun y : ℝ => c₀.map (y : AddCircle (1 : ℝ)) := by
        funext y
        rw [CurveMap.lift, hinit]
      simp only [CurveMap.X]
      exact congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I f x) (1 : ℝ)) hfun
    rw [hpoint]
    exact c₀.immersed x
  obtain ⟨τ', hτ'pos, hτ'le, himm'⟩ :=
    curveShorteningImmersedPersistence (I := I) (M := M)
      (by linarith : t₀ < t₀ + τ) c hcT hX₀
  let τ'' : ℝ := τ' / 2
  have hτ''pos : 0 < τ'' := by dsimp [τ'']; linarith
  have hτ''τ' : τ'' < τ' := by dsimp [τ'']; linarith
  have hτ'τ : τ' ≤ τ := by linarith
  have hτ''τ : τ'' < τ := lt_of_lt_of_le hτ''τ' hτ'τ
  have hτ''b : t₀ + τ'' ≤ b := by linarith
  have hc'' : c.SmoothOn (I := I) (Icc t₀ (t₀ + τ'')) :=
    hcT.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith)))
  have hsub : Icc t₀ (t₀ + τ'') ⊆ Icc t₀ (t₀ + τ) :=
    Icc_subset_Icc le_rfl (by linarith)
  have himm'' : c.ImmersedOn (I := I) (Icc t₀ (t₀ + τ'')) :=
    fun x t ht => himm' x t ⟨ht.1, le_trans ht.2 (by linarith)⟩
  have heq'' : ∀ x t, t ∈ Icc t₀ (t₀ + τ'') →
      c.velocity (I := I) (Icc t₀ (t₀ + τ'')) x t =
        c.speed B.family.metric x t ^ (-2 : ℤ) • c.Dx B.family.metric c.X x t := by
    intro x t ht
    rw [CurveMap.velocity_Icc_of_lt (t₀ := t₀) (σ := τ'') (τ := τ)
      hτ''pos hτ''τ hcT ht]
    exact heq x t (hsub ht)
  have hJD : Icc t₀ (t₀ + τ'') ⊆ D.regular := by
    intro t ht
    exact B.regular ⟨le_trans ht₀.1 ht.1, le_trans ht.2 hτ''b⟩
  have hgeo := c.isGeometricSolutionOn_of_parabolicGauge B.smooth
    (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + τ'')) hJD hc'' himm'' heq''
  obtain ⟨φ, hφ, hsol⟩ := hgeo.exists_reparametrization_isSolutionOn B.smooth
    (by linarith : t₀ < t₀ + τ'') hJD
  let d : CurveMap M := fun z t => c (φ.map t z) t
  refine ⟨τ'', hτ''pos, hτ''b, d, hsol.smooth, ?_, ?_⟩
  · intro z
    change c (φ.map t₀ z) t₀ = c₀.map z
    rw [hφ, hinit]
  · intro x t ht
    have hpar := parabolic_gauge_velocity (I := I) B.family.metric d
      hsol.smooth hsol.immersed x t ht
    rw [hsol.equation x t ht, hpar.2, add_sub_cancel_right]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_diffeomorph_flow_lift_iteratedFDeriv_tendstoUniformlyOn_of_parabolic_equation
    {ι : Type*} {l : Filter ι}
    {D : ι → RealTimeInterval} {DInf : RealTimeInterval}
    {g : ι → ℝ → SmoothRiemannianMetric I M} {gInf : ℝ → SmoothRiemannianMetric I M}
    (hG : ∀ i, MetricFamilySmoothOn (I := I) (M := M) (D i) (g i))
    (hGInf : MetricFamilySmoothOn (I := I) (M := M) DInf gInf)
    {a b : ℝ} (hab : a < b)
    (hJ : ∀ i, Icc a b ⊆ (D i).regular) (hJInf : Icc a b ⊆ DInf.regular)
    {c : ι → CurveMap M} {cInf : CurveMap M}
    (hc : ∀ i, (c i).SmoothOn (I := I) (Icc a b))
    (hi : ∀ i, (c i).ImmersedOn (I := I) (Icc a b))
    (hcInf : cInf.SmoothOn (I := I) (Icc a b))
    (hiInf : cInf.ImmersedOn (I := I) (Icc a b))
    (heq : ∀ i x t, t ∈ Icc a b → (c i).velocity (I := I) (Icc a b) x t =
      (c i).speed (g i) x t ^ (-2 : ℤ) • (c i).Dx (g i) (c i).X x t)
    (heqInf : ∀ x t, t ∈ Icc a b → cInf.velocity (I := I) (Icc a b) x t =
      cInf.speed gInf x t ^ (-2 : ℤ) • cInf.Dx gInf cInf.X x t)
    (hconv : ∀ k : ℕ, TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedDeriv (k + 1)
        (fun x => (c i).speed (g i) x q.2 ^ (-2 : ℤ)) q.1)
      (fun q : ℝ × ℝ => iteratedDeriv (k + 1)
        (fun x => cInf.speed gInf x q.2 ^ (-2 : ℤ)) q.1)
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
        (fun t y => -(deriv (fun z => (c i).speed (g i) z t) y / (c i).speed (g i) y t ^ 2) /
          (c i).speed (g i) y t) (Icc a b)) ∧
      (∀ x, IsIntegralCurveOn (γInf x)
        (fun t y => -(deriv (fun z => cInf.speed gInf z t) y / cInf.speed gInf y t ^ 2) /
        cInf.speed gInf y t) (Icc a b)) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
        (fun i (q : ℝ × ℝ) => iteratedFDeriv ℝ k (fun x => γ i x q.2) q.1)
        (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (fun x => γInf x q.2) q.1)
        l (K ×ˢ Icc a b) := by
  have hgeo (i : ι) := CurveMap.isGeometricSolutionOn_of_parabolicGauge
    (hG i) (uniqueDiffOn_Icc hab) (hJ i) (hc i) (hi i) (heq i)
  have hgeoInf := CurveMap.isGeometricSolutionOn_of_parabolicGauge
    hGInf (uniqueDiffOn_Icc hab) hJInf hcInf hiInf heqInf
  exact exists_diffeomorph_flow_lift_iteratedFDeriv_tendstoUniformlyOn hG hGInf hab hJ hJInf
    hgeo hgeoInf (fun k => CurveMap.tendstoUniformlyOn_iteratedFDeriv_gaugeCoefficient_of_diffusion
      hc hi hcInf hiInf k (hconv k))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicGaugeLocalExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReconstruction.lean ======
section


noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem velocity_eq_parametric_acceleration_of_chart
    {g : ℝ → SmoothRiemannianMetric I M} {c : CurveMap M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (β : M) (x t : ℝ) (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) (hchart : c.lift x t ∈ (extChartAt I β).source)
    (heq : HasDerivWithinAt (fun τ => extChartAt I β (c.lift x τ))
      (curveShorteningParametricChartRhs g β
        (t, extChartAt I β (c.lift x t), deriv (fun y => extChartAt I β (c.lift y t)) x,
          deriv (deriv (fun y => extChartAt I β (c.lift y t))) x)) J t) :
    c.velocity (I := I) J x t = c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have htime := (c.time_slice_contMDiffWithinAt J hc x t ht).mdifferentiableWithinAt
    (by simp)
  have hsrc : c.lift x t ∈ (chartAt H β).source := by
    rwa [extChartAt_source] at hchart
  have hbridge := chartCoord_mfderivWithin_along_curve_eq_fderivWithin
    htime htime.continuousWithinAt hJ.uniqueMDiffWithinAt hsrc
  have hslice : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun y => c.lift y t) x :=
    ((c.space_slice_contMDiffWithinAt J hc x t ht).contMDiffAt
      (univ_mem : (univ : Set ℝ) ∈ 𝓝 x)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hrhs := trivToE_parametric_acceleration_eq_chart g c β x t hslice hchart
  have hvel : trivToE I β (c.lift x t) (c.velocity (I := I) J x t) =
      trivToE I β (c.lift x t) (c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t) := by
    rw [hrhs]
    exact hbridge.trans (heq.derivWithin hJ)
  have hb : c.lift x t ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have h := congrArg ((trivializationAt E (TangentSpace I) β).symmL ℝ (c.lift x t)) hvel
  simpa only [trivToE, (trivializationAt E (TangentSpace I) β).symmL_continuousLinearMapAt hb] using h


theorem velocity_eq_parametric_acceleration_of_chart_of_contMDiffAt
    {g : ℝ → SmoothRiemannianMetric I M} {c : CurveMap M} {J : Set ℝ}
    (β : M) (x t : ℝ)
    (htime : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c.lift x) J t)
    (hslice : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun y => c.lift y t) x)
    (hJ : UniqueDiffWithinAt ℝ J t) (hchart : c.lift x t ∈ (extChartAt I β).source)
    (heq : HasDerivWithinAt (fun τ => extChartAt I β (c.lift x τ))
      (curveShorteningParametricChartRhs g β
        (t, extChartAt I β (c.lift x t), deriv (fun y => extChartAt I β (c.lift y t)) x,
          deriv (deriv (fun y => extChartAt I β (c.lift y t))) x)) J t) :
    c.velocity (I := I) J x t = c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have hsrc : c.lift x t ∈ (chartAt H β).source := by
    rwa [extChartAt_source] at hchart
  have hbridge := chartCoord_mfderivWithin_along_curve_eq_fderivWithin
    htime htime.continuousWithinAt hJ.uniqueMDiffWithinAt hsrc
  have hrhs := trivToE_parametric_acceleration_eq_chart g c β x t hslice hchart
  have hvel : trivToE I β (c.lift x t) (c.velocity (I := I) J x t) =
      trivToE I β (c.lift x t) (c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t) := by
    rw [hrhs]
    exact hbridge.trans (heq.derivWithin hJ)
  have hb : c.lift x t ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have h := congrArg ((trivializationAt E (TangentSpace I) β).symmL ℝ (c.lift x t)) hvel
  simpa only [trivToE, (trivializationAt E (TangentSpace I) β).symmL_continuousLinearMapAt hb] using h




end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] {I' : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem speed_comp_of_inner_map
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N} (he : ContMDiff I I' ∞ e)
    (hg : ∀ t p v w, (g' t).inner (e p) (mfderiv I I' e p v) (mfderiv I I' e p w) =
      (g t).inner p v w)
    {c : CurveMap M} {x t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x) :
    CurveMap.speed (I := I') (fun z τ => e (c z τ)) g' x t = c.speed g x t := by
  have hX : CurveMap.X (I := I') (fun z τ => e (c z τ)) x t =
      mfderiv I I' e (c.lift x t) (c.X (I := I) x t) := by
    exact mfderiv_comp_apply x (he.mdifferentiableAt (by simp)) hc 1
  simp only [CurveMap.speed, hX]
  exact congrArg Real.sqrt (hg t (c.lift x t) _ _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem velocity_comp
    {e : M → N} (he : ContMDiff I I' ∞ e)
    {c : CurveMap M} {J : Set ℝ} {x t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c.lift x) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    CurveMap.velocity (I := I') (fun z τ => e (c z τ)) J x t =
      mfderiv I I' e (c.lift x t) (c.velocity (I := I) J x t) := by
  have h := mfderiv_comp_mfderivWithin t (he.mdifferentiableAt (by simp)) hc
    hJ.uniqueMDiffWithinAt
  exact congrArg (fun L => L (1 : ℝ)) h

theorem Dx_X_comp_of_vanishingSecondFundamentalForm
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N}
    (hII : ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (g' t) e)
    {c : CurveMap M} {t : ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t))
    (x : ℝ) :
    CurveMap.Dx (I := I') (fun z τ => e (c z τ)) g' (CurveMap.X (I := I') (fun z τ => e (c z τ))) x t =
      mfderiv I I' e (c.lift x t) (c.Dx g c.X x t) := by
  exact (hII t).covariantAcceleration_comp (fun y => c.lift y t) x hc

theorem velocity_eq_parametric_acceleration_of_comp
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N} (he : ContMDiff I I' ∞ e)
    (hg : ∀ t p v w, (g' t).inner (e p) (mfderiv I I' e p v) (mfderiv I I' e p w) =
      (g t).inner p v w)
    (hII : ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (g' t) e)
    {c : CurveMap M} {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    {x t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    (heq : CurveMap.velocity (I := I') (fun z τ => e (c z τ)) J x t =
      CurveMap.speed (I := I') (fun z τ => e (c z τ)) g' x t ^ (-2 : ℤ) •
        CurveMap.Dx (I := I') (fun z τ => e (c z τ)) g'
          (CurveMap.X (I := I') (fun z τ => e (c z τ))) x t) :
    c.velocity (I := I) J x t = c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) :=
    contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have htime := (c.time_slice_contMDiffWithinAt J hc x t ht).mdifferentiableWithinAt
    (by simp)
  have hinj : Function.Injective (mfderiv I I' e (c.lift x t)) := by
    intro v w hv
    by_contra hne
    have hpos := (g t).pos (c.lift x t) (v - w) (sub_ne_zero.mpr hne)
    have hz : mfderiv I I' e (c.lift x t) (v - w) = 0 := by
      rw [map_sub, hv, sub_self]
    rw [← hg t (c.lift x t) (v - w) (v - w), hz] at hpos
    simp only [map_zero, lt_self_iff_false] at hpos
  apply hinj
  rw [map_smul, ← Dx_X_comp_of_vanishingSecondFundamentalForm hII hs x,
    ← speed_comp_of_inner_map he hg (hs.mdifferentiableAt (by simp)),
    ← velocity_comp he htime hJ]
  exact heq

theorem velocity_eq_parametric_acceleration_of_eqOn
    {g : ℝ → SmoothRiemannianMetric I M} {c d : CurveMap M} {J : Set ℝ}
    (heq : ∀ z t, t ∈ J → c z t = d z t) {x t : ℝ} (ht : t ∈ J)
    (hd : d.velocity (I := I) J x t = d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t) :
    c.velocity (I := I) J x t = c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have htime : c.velocity (I := I) J x t = d.velocity (I := I) J x t := by
    unfold CurveMap.velocity
    have h := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := I)
      (f₁ := c.lift x) (f := d.lift x) (fun y hy => heq (x : AddCircle (1 : ℝ)) y hy) ht
    exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  have hspace : (fun y => c.lift y t) = (fun y => d.lift y t) :=
    funext (fun y => heq _ t ht)
  have hX : ∀ y, c.X (I := I) y t = d.X (I := I) y t := by
    intro y
    unfold CurveMap.X
    rw [hspace]
    rfl
  have hs : c.speed g x t = d.speed g x t := by
    unfold CurveMap.speed
    rw [hX, show c.lift x t = d.lift x t from heq _ t ht]
  have ha : c.Dx g c.X x t = d.Dx g d.X x t := by
    unfold CurveMap.Dx
    rw [hspace]
    simp only [hX]
    rfl
  rw [htime, hs, ha]
  exact hd

theorem exists_parabolic_curve_of_retraction
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N} (he : ContMDiff I I' ∞ e)
    {r : N → M} (hr : ContMDiff I' I ∞ r) (hleft : LeftInverse r e)
    (hg : ∀ t p v w, (g' t).inner (e p) (mfderiv I I' e p v) (mfderiv I I' e p w) =
      (g t).inner p v w)
    (hII : ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (g' t) e)
    {d : CurveMap N} {J : Set ℝ} (hd : d.SmoothOn (I := I') J)
    (hJ : UniqueDiffOn ℝ J) (hrange : ∀ z t, t ∈ J → d z t ∈ range e)
    (hpde : ∀ x t, t ∈ J → d.velocity (I := I') J x t =
      d.speed g' x t ^ (-2 : ℤ) • d.Dx g' d.X x t) :
    ∃ c : CurveMap M, c.SmoothOn (I := I) J ∧
      (∀ z t, t ∈ J → e (c z t) = d z t) ∧
      ∀ x t, t ∈ J → c.velocity (I := I) J x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  let c : CurveMap M := fun z t => r (d z t)
  have hc : c.SmoothOn (I := I) J := hr.comp_contMDiffOn hd
  have hagree : ∀ z t, t ∈ J → e (c z t) = d z t := by
    intro z t ht
    obtain ⟨p, hp⟩ := hrange z t ht
    change e (r (d z t)) = d z t
    rw [← hp, hleft p]
  refine ⟨c, hc, hagree, ?_⟩
  intro x t ht
  apply velocity_eq_parametric_acceleration_of_comp he hg hII hc ht (hJ t ht)
  exact velocity_eq_parametric_acceleration_of_eqOn hagree ht (hpde x t ht)


theorem velocity_eq_parametric_acceleration_of_comp_of_contMDiffAt [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N} (he : ContMDiff I I' ∞ e)
    (hg : ∀ t p v w, (g' t).inner (e p) (mfderiv I I' e p v) (mfderiv I I' e p w) =
      (g t).inner p v w)
    (hII : ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (g' t) e)
    {c : CurveMap M} {J : Set ℝ} {x t : ℝ}
    (htime : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c.lift x) J t)
    (hs : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun y => c.lift y t) x) (hJ : UniqueDiffWithinAt ℝ J t)
    (heq : CurveMap.velocity (I := I') (fun z τ => e (c z τ)) J x t =
      CurveMap.speed (I := I') (fun z τ => e (c z τ)) g' x t ^ (-2 : ℤ) •
        CurveMap.Dx (I := I') (fun z τ => e (c z τ)) g'
          (CurveMap.X (I := I') (fun z τ => e (c z τ))) x t) :
    c.velocity (I := I) J x t = c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have hinj : Function.Injective (mfderiv I I' e (c.lift x t)) := by
    intro v w hv
    by_contra hne
    have hpos := (g t).pos (c.lift x t) (v - w) (sub_ne_zero.mpr hne)
    have hz : mfderiv I I' e (c.lift x t) (v - w) = 0 := by
      rw [map_sub, hv, sub_self]
    rw [← hg t (c.lift x t) (v - w) (v - w), hz] at hpos
    simp only [map_zero, lt_self_iff_false] at hpos
  have hacc : CurveMap.Dx (I := I') (fun z τ => e (c z τ)) g'
      (CurveMap.X (I := I') (fun z τ => e (c z τ))) x t =
      mfderiv I I' e (c.lift x t) (c.Dx g c.X x t) :=
    (hII t).covariantAcceleration_comp_of_contMDiffAt he (fun y => c.lift y t) x hs
  apply hinj
  rw [map_smul, ← hacc,
    ← speed_comp_of_inner_map he hg (hs.mdifferentiableAt (by norm_num)),
    ← velocity_comp he htime hJ]
  exact heq




end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_parabolic_curve_of_retractionMetric
    (g : ℝ → SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    {d : CurveMap U} {J : Set ℝ} (hd : d.SmoothOn (I := 𝓘(ℝ, F)) J)
    (hJ : UniqueDiffOn ℝ J) (hrange : ∀ z t, t ∈ J → (d z t : F) ∈ range e)
    (hpde : ∀ x t, t ∈ J → d.velocity (I := 𝓘(ℝ, F)) J x t =
      d.speed (fun t => retractionMetric (g t) he hr) x t ^ (-2 : ℤ) •
        d.Dx (fun t => retractionMetric (g t) he hr) d.X x t) :
    ∃ c : CurveMap M, c.SmoothOn (I := I) J ∧
      (∀ z t, t ∈ J → e (c z t) = (d z t : F)) ∧
      ∀ x t, t ∈ J → c.velocity (I := I) J x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  let j : M → U := fun p => ⟨e p, hEU (mem_range_self p)⟩
  have hj : ContMDiff I 𝓘(ℝ, F) ∞ j := (ContMDiff.subtypeVal_comp_iff U j).mp he
  have hr' : ContMDiff 𝓘(ℝ, F) I ∞ (fun p : U => r p) :=
    hr.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hmetric : ∀ t p v w,
      (retractionMetric (g t) he hr).inner (j p)
        (mfderiv I 𝓘(ℝ, F) j p v) (mfderiv I 𝓘(ℝ, F) j p w) = (g t).inner p v w := by
    intro t p v w
    rw [← mfderiv_subtypeVal_comp j p]
    exact retractionMetric_inner_map (g t) he hr hEU hleft p v w
  have hrange' : ∀ z t, t ∈ J → d z t ∈ range j := by
    intro z t ht
    obtain ⟨p, hp⟩ := hrange z t ht
    exact ⟨p, Subtype.ext hp⟩
  obtain ⟨c, hc, hce, hp⟩ := exists_parabolic_curve_of_retraction hj hr' hleft hmetric
    (fun t => hasVanishingSecondFundamentalFormAlongCurves_retractionMetric (g t) he hr hEU hleft)
    hd hJ hrange' hpde
  exact ⟨c, hc, fun z t ht => congrArg Subtype.val (hce z t ht), hp⟩

theorem exists_parabolic_curve_of_classical_retraction_equation
    (g : ℝ → SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (u : CurveMap F) {J : Set ℝ} (hu : u.SmoothOn (I := 𝓘(ℝ, F)) J)
    (hJ : UniqueDiffOn ℝ J) (hrange : ∀ z t, t ∈ J → u z t ∈ range e)
    (hpde : ∀ x t, t ∈ J → HasDerivWithinAt (u.lift x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u.lift x t, deriv (fun y => u.lift y t) x,
          deriv (deriv (fun y => u.lift y t)) x)) J t) :
    ∃ c : CurveMap M, c.SmoothOn (I := I) J ∧
      (∀ z t, t ∈ J → e (c z t) = u z t) ∧
      ∀ x t, t ∈ J → c.velocity (I := I) J x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  classical
  let d : CurveMap U := fun z t => if ht : t ∈ J then ⟨u z t, hEU (hrange z t ht)⟩ else β
  have hdu : ∀ z t, t ∈ J → (d z t : F) = u z t := by
    intro z t ht
    simp only [d, dite_eq_left ht]
  have hd : d.SmoothOn (I := 𝓘(ℝ, F)) J := by
    apply (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff U
      (fun p : ℝ × ℝ => d.lift p.1 p.2) (univ ×ˢ J)).mp
    exact hu.congr (fun p hp => hdu _ _ hp.2)
  have hdeq : ∀ x t, t ∈ J → d.velocity (I := 𝓘(ℝ, F)) J x t =
      d.speed (fun t => retractionMetric (g t) he hr) x t ^ (-2 : ℤ) •
        d.Dx (fun t => retractionMetric (g t) he hr) d.X x t := by
    intro x t ht
    apply velocity_eq_parametric_acceleration_of_chart hd β x t ht (hJ t ht)
      (by rw [DifferentialGeometry.extChartAt_opens_source]; trivial)
    have hspace : (fun y => extChartAt 𝓘(ℝ, F) β (d.lift y t)) =
        (fun y => u.lift y t) := by
      funext y
      rw [DifferentialGeometry.extChartAt_opens_apply]
      exact hdu _ _ ht
    rw [hspace, show extChartAt 𝓘(ℝ, F) β (d.lift x t) = u.lift x t from congrFun hspace x]
    apply (hpde x t ht).congr
    · intro τ hτ
      rw [DifferentialGeometry.extChartAt_opens_apply]
      exact hdu _ _ hτ
    · rw [DifferentialGeometry.extChartAt_opens_apply]
      exact hdu _ _ ht
  obtain ⟨c, hc, hce, hcpde⟩ := exists_parabolic_curve_of_retractionMetric g he hr hEU hleft
    hd hJ (fun z t ht => by rw [hdu _ _ ht]; exact hrange z t ht) hdeq
  exact ⟨c, hc, fun z t ht => (hce z t ht).trans (hdu z t ht), hcpde⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {a b : ℝ}

theorem curveShorteningParabolicGaugeLocalExistence_of_classical_retraction_equation
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (h : ∀ t₀ ∈ Ico a b, ∀ c₀ : SmoothImmersion (I := I) (M := M),
      ∃ τ : ℝ, 0 < τ ∧ t₀ + τ ≤ b ∧ ∃ u : CurveMap F,
        u.SmoothOn (I := 𝓘(ℝ, F)) (Icc t₀ (t₀ + τ)) ∧
        (∀ z, u z t₀ = e (c₀.map z)) ∧
        (∀ z t, t ∈ Icc t₀ (t₀ + τ) → u z t ∈ range e) ∧
        ∀ x t, t ∈ Icc t₀ (t₀ + τ) → HasDerivWithinAt (u.lift x)
          (curveShorteningParametricChartRhs
            (fun t => retractionMetric (B.family.metric t) he hr) β
            (t, u.lift x t, deriv (fun y => u.lift y t) x,
              deriv (deriv (fun y => u.lift y t)) x)) (Icc t₀ (t₀ + τ)) t) :
    curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B := by
  apply curveShorteningParabolicGaugeLocalExistence_of_parabolic_equation B
  intro t₀ ht₀ c₀
  obtain ⟨τ, hτ, hτb, u, hu, hinit, hrange, hpde⟩ := h t₀ ht₀ c₀
  obtain ⟨c, hc, hcu, hcpde⟩ := CurveMap.exists_parabolic_curve_of_classical_retraction_equation
    B.family.metric he hr hEU hleft β u hu
      (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + τ)) hrange hpde
  refine ⟨τ, hτ, hτb, c, hc, ?_, hcpde⟩
  intro z
  apply (show Function.LeftInverse r e from hleft).injective
  exact (hcu z t₀ ⟨le_rfl, by linarith⟩).trans (hinit z)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem periodic_mem_range_of_retraction_equation
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {O : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O)
    (hEO : range e ⊆ O) (hleft : ∀ p, r (e p) = p) (β : O)
    {u : ℝ → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T))
    (hinit : ∀ x, u x 0 ∈ range e)
    (hx : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc 0 T))
    (hjet : ∀ x t, t ∈ Icc 0 T →
      (t, u x t, deriv (fun y => u y t) x) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hprojected : ∀ x t, t ∈ Icc 0 T →
      (t, e (r (u x t)), fderiv ℝ (fun y => e (r y)) (u x t)
        (deriv (fun y => u y t) x)) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hpde : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u x t, deriv (fun y => u y t) x,
          deriv (deriv (fun y => u y t)) x)) t) :
    ∀ x t, t ∈ Icc 0 T → u x t ∈ range e := by
  let G := fun t => retractionMetric (g t) he hr
  let j : M → O := fun p => ⟨e p, hEO (mem_range_self p)⟩
  let U := curveShorteningChartFirstJetDomain D G β
  let a := curveShorteningChartDiffusionCoefficient G β
  have hG : MetricFamilySmoothOn D G := metricFamilySmoothOn_retractionMetric g hg he hr
  have hj : ContMDiff I 𝓘(ℝ, F) ∞ j := (ContMDiff.subtypeVal_comp_iff O j).mp he
  have hgeo : ∀ t ∈ D.regular, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) j :=
    fun t _ => hasVanishingSecondFundamentalFormAlongCurves_retractionMetric (g t) he hr hEO hleft
  have hU : IsOpen U := isOpen_curveShorteningChartFirstJetDomain hG β
  have ha : ContDiffOn ℝ 1 a U :=
    (contDiffOn_curveShorteningChartDiffusionCoefficient hG β).of_le (by norm_num)
  have hUJO : U ⊆ D.regular ×ˢ (O : Set F) ×ˢ univ := by
    intro q hq
    refine ⟨hq.1, ?_, mem_univ _⟩
    simpa only [DifferentialGeometry.extChartAt_opens_target, O.isOpen.interior_eq] using hq.2.1
  let K := (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
    (univ ×ˢ Icc 0 T)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hjet x t hxt.2
  obtain ⟨δ, hδ, hδa⟩ := hK.exists_forall_le' (ha.continuousOn.mono hKU)
    (fun q hq => curveShorteningChartDiffusionCoefficient_pos G β (hKU hq))
  apply periodic_mem_range_of_christoffel_parabolic_equation_on_open_set_of_continuous_deriv
    g G β hG hj hgeo (fun p => hleft p) hU Subset.rfl O.isOpen Subset.rfl
    (hr.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)) ha hUJO hT hδ hper hcont hinit hx (fun x t ht => (hpde x t ht).differentiableAt) hDu hjet hprojected
  · intro x t ht'
    exact hδa _ ⟨(x, t), ⟨mem_univ _, ht'⟩, rfl⟩
  · intro x t ht'
    rw [(hpde x t ht').deriv]
    change a _ • _ + a _ • _ - a _ • _ = a _ • _
    abel

private theorem exists_pos_periodic_mem_range_of_retraction_equation
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {O : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O)
    (hEO : range e ⊆ O) (hleft : ∀ p, r (e p) = p) (β : O)
    {u : ℝ → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T))
    (hinit : ∀ x, u x 0 ∈ range e)
    (hx : ∀ x t, t ∈ Icc 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc 0 T))
    (hjet : ∀ x,
      (0, u x 0, deriv (fun y => u y 0) x) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hpde : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (u x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u x t, deriv (fun y => u y t) x,
          deriv (deriv (fun y => u y t)) x)) (Icc 0 T) t) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧ ∀ x t, t ∈ Icc 0 ε → u x t ∈ range e := by
  let G := fun t => retractionMetric (g t) he hr
  let U := curveShorteningChartFirstJetDomain D G β
  have hG : MetricFamilySmoothOn D G := metricFamilySmoothOn_retractionMetric g hg he hr
  have hU : IsOpen U := isOpen_curveShorteningChartFirstJetDomain hG β
  have hP : ContDiffOn ℝ 1 (fun y => e (r y)) O :=
    (he.comp_contMDiffOn hr).contDiffOn.of_le (by norm_num)
  have hUV : ∀ q ∈ U, q.2.1 ∈ (O : Set F) := by
    intro q hq
    simpa only [DifferentialGeometry.extChartAt_opens_target, O.isOpen.interior_eq] using hq.2.1
  have hfix : ∀ x, e (r (u x 0)) = u x 0 := by
    intro x
    obtain ⟨p, hp⟩ := hinit x
    rw [← hp, hleft]
  obtain ⟨ε, hε, hεT, hK, hKsub⟩ := exists_isCompact_firstJet_image_subset_of_initial_curve_fixed
    hT hper hcont hDu hU O.isOpen hP hUV
    (fun x _ => hjet x) hfix
    (fun x _ => (hx x 0 ⟨le_rfl, hT.le⟩).differentiableAt (by norm_num))
  simp only [sub_zero, zero_add] at hεT hK hKsub
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 T := Icc_subset_Icc le_rfl hεT
  refine ⟨ε, hε, hεT, ?_⟩
  apply periodic_mem_range_of_retraction_equation g hg he hr hEO hleft β hε hper
    (hcont.mono (prod_mono Subset.rfl hsub)) hinit
    (fun x t ht => hx x t (hsub ⟨ht.1.le, ht.2.le⟩))
    (hDu.mono (prod_mono Subset.rfl hsub))
    (fun x t ht => (hKsub ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩).1)
  · intro x t ht
    exact (hKsub ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩).2
  · intro x t ht
    have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le hεT⟩
    exact (hpde x t ⟨htT.1.le, htT.2.le⟩).hasDerivAt (Icc_mem_nhds htT.1 htT.2)

theorem CurveMap.exists_parabolic_curve_on_short_interval_of_classical_retraction_equation
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {O : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O)
    (hEO : range e ⊆ O) (hleft : ∀ p, r (e p) = p) (β : O)
    (u : CurveMap F) {T : ℝ} (hT : 0 < T)
    (hu : u.SmoothOn (I := 𝓘(ℝ, F)) (Icc 0 T))
    (hinit : ∀ z, u z 0 ∈ range e)
    (hjet : ∀ x,
      (0, u.lift x 0, deriv (fun y => u.lift y 0) x) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hpde : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (u.lift x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u.lift x t, deriv (fun y => u.lift y t) x,
          deriv (deriv (fun y => u.lift y t)) x)) (Icc 0 T) t) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧ ∃ c : CurveMap M,
      c.SmoothOn (I := I) (Icc 0 ε) ∧
      (∀ z t, t ∈ Icc 0 ε → e (c z t) = u z t) ∧
      ∀ x t, t ∈ Icc 0 ε → c.velocity (I := I) (Icc 0 ε) x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry u.lift) (univ ×ˢ Icc 0 T) :=
    hu.contDiffOn
  have hcont : ContinuousOn (Function.uncurry u.lift) (Icc 0 1 ×ˢ Icc 0 T) :=
    hsmooth.continuousOn.mono (prod_mono (subset_univ _) Subset.rfl)
  have hx : ∀ x t, t ∈ Icc 0 T → ContDiffAt ℝ 2 (fun y => u.lift y t) x := by
    intro x t ht
    have hs : ContDiff ℝ ∞ (fun y => u.lift y t) := contDiffOn_univ.mp
      (hsmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hy => ⟨hy, ht⟩))
    exact hs.contDiffAt.of_le (by decide)
  have hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u.lift y p.2) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) :=
    (DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ
      (uniqueDiffOn_Icc hT) hsmooth).continuousOn.mono
        (prod_mono (subset_univ _) Subset.rfl)
  have hper : ∀ x t, u.lift (x + 1) t = u.lift x t := by
    intro x t
    simp only [CurveMap.lift, AddCircle.coe_add_period]
  obtain ⟨ε, hε, hεT, hrange⟩ := exists_pos_periodic_mem_range_of_retraction_equation
    g hg he hr hEO hleft β hT hper hcont
    (fun x => hinit (x : AddCircle (1 : ℝ))) hx hDu hjet hpde
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 T := Icc_subset_Icc le_rfl hεT
  have hur : u.SmoothOn (I := 𝓘(ℝ, F)) (Icc 0 ε) :=
    hu.mono (prod_mono Subset.rfl hsub)
  refine ⟨ε, hε, hεT, ?_⟩
  apply CurveMap.exists_parabolic_curve_of_classical_retraction_equation
    g he hr hEO hleft β u hur (uniqueDiffOn_Icc hε)
  · intro z t ht
    induction z using QuotientAddGroup.induction_on with
    | H x => exact hrange x t ht
  · intro x t ht
    exact (hpde x t (hsub ht)).mono hsub

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

noncomputable section

open Set Manifold
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem periodic_mem_range_of_retraction_equation_of_firstJet_mem
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {O : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O)
    (hG : MetricFamilySmoothOn D (fun t => retractionMetric (g t) he hr))
    (hEO : range e ⊆ O) (hleft : ∀ p, r (e p) = p) (β : O)
    {u : ℝ → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T))
    (hinit : ∀ x, u x 0 ∈ range e)
    (hx : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc 0 T))
    (hjet : ∀ x t, t ∈ Icc 0 T →
      (t, u x t, deriv (fun y => u y t) x) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hpde : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u x t, deriv (fun y => u y t) x,
          deriv (deriv (fun y => u y t)) x)) t) :
    ∀ x t, t ∈ Icc 0 T → u x t ∈ range e := by
  let G := fun t => retractionMetric (g t) he hr
  let j : M → O := fun p => ⟨e p, hEO (mem_range_self p)⟩
  let U := curveShorteningChartFirstJetDomain D G β
  let a := curveShorteningChartDiffusionCoefficient G β
  have hj : ContMDiff I 𝓘(ℝ, F) ∞ j := (ContMDiff.subtypeVal_comp_iff O j).mp he
  have hgeo : ∀ t ∈ D.regular, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) j :=
    fun t _ => hasVanishingSecondFundamentalFormAlongCurves_retractionMetric (g t) he hr hEO hleft
  have ha : ContinuousOn a U := (contDiffOn_curveShorteningChartDiffusionCoefficient hG β).continuousOn
  let K := (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
    (univ ×ˢ Icc 0 T)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hjet x t hxt.2
  obtain ⟨δ, hδ, hδa⟩ := hK.exists_forall_le' (ha.mono hKU)
    (fun q hq => curveShorteningChartDiffusionCoefficient_pos G β (hKU hq))
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  let A₀ : ℝ≥0 := ⟨max A 0, le_max_right _ _⟩
  apply periodic_mem_range_of_scaled_christoffel_equation g G β hG hj hgeo
    (fun p => hleft p) D.regular_isOpen Subset.rfl O.isOpen Subset.rfl
    (hr.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)) hEO A₀ hT hδ hper hcont hinit hx
    (fun x t ht => (hpde x t ht).differentiableAt) hDu
  · intro t ht
    exact (hjet 0 t ht).1
  · intro x t ht
    simpa only [DifferentialGeometry.extChartAt_opens_target, O.isOpen.interior_eq] using
      (hjet x t ht).2.1
  · intro x t ht
    exact hδa _ ⟨(x, t), ⟨mem_univ _, ht.1.le, ht.2.le⟩, rfl⟩
  · intro x t ht
    calc
      _ ≤ |a (t, u x t, deriv (fun y => u y t) x)| := le_abs_self _
      _ = ‖a (t, u x t, deriv (fun y => u y t) x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ A := hA _ ⟨(x, t), ⟨mem_univ _, ht.1.le, ht.2.le⟩, rfl⟩
      _ ≤ A₀ := le_max_left _ _
  · intro x t ht
    rw [(hpde x t ht).deriv]
    change a _ • _ + a _ • _ = a _ • (_ + _)
    exact (smul_add _ _ _).symm


theorem CurveMap.exists_parabolic_curve_of_classical_retraction_equation_of_firstJet_mem
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {O : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O)
    (hEO : range e ⊆ O) (hleft : ∀ p, r (e p) = p) (β : O)
    (u : CurveMap F) {T : ℝ} (hT : 0 < T)
    (hu : u.SmoothOn (I := 𝓘(ℝ, F)) (Icc 0 T))
    (hinit : ∀ z, u z 0 ∈ range e)
    (hjet : ∀ x t, t ∈ Icc 0 T →
      (t, u.lift x t, deriv (fun y => u.lift y t) x) ∈
        curveShorteningChartFirstJetDomain D (fun t => retractionMetric (g t) he hr) β)
    (hpde : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (u.lift x)
      (curveShorteningParametricChartRhs (fun t => retractionMetric (g t) he hr) β
        (t, u.lift x t, deriv (fun y => u.lift y t) x,
          deriv (deriv (fun y => u.lift y t)) x)) (Icc 0 T) t) :
    ∃ c : CurveMap M,
      c.SmoothOn (I := I) (Icc 0 T) ∧
      (∀ z t, t ∈ Icc 0 T → e (c z t) = u z t) ∧
      ∀ x t, t ∈ Icc 0 T → c.velocity (I := I) (Icc 0 T) x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry u.lift) (univ ×ˢ Icc 0 T) :=
    hu.contDiffOn
  have hcont : ContinuousOn (Function.uncurry u.lift) (Icc 0 1 ×ˢ Icc 0 T) :=
    hsmooth.continuousOn.mono (prod_mono (subset_univ _) Subset.rfl)
  have hx : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u.lift y t) x := by
    intro x t ht
    have hs : ContDiff ℝ ∞ (fun y => u.lift y t) := contDiffOn_univ.mp
      (hsmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hy => ⟨hy, ht.1.le, ht.2.le⟩))
    exact hs.contDiffAt.of_le (by decide)
  have hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u.lift y p.2) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) :=
    (DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ
      (uniqueDiffOn_Icc hT) hsmooth).continuousOn.mono
        (prod_mono (subset_univ _) Subset.rfl)
  have hper : ∀ x t, u.lift (x + 1) t = u.lift x t := by
    intro x t
    simp only [CurveMap.lift, AddCircle.coe_add_period]
  have hG := metricFamilySmoothOn_retractionMetric g hg he hr
  have hrange := periodic_mem_range_of_retraction_equation_of_firstJet_mem
    g he hr hG hEO hleft β hT hper hcont (fun x => hinit (x : AddCircle (1 : ℝ)))
    hx hDu hjet (fun x t ht =>
      (hpde x t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  apply CurveMap.exists_parabolic_curve_of_classical_retraction_equation
    g he hr hEO hleft β u hu (uniqueDiffOn_Icc hT)
  · intro z t ht
    induction z using QuotientAddGroup.induction_on with
    | H x => exact hrange x t ht
  · exact hpde

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end

noncomputable section

open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem chartDiffusionCoefficient_retractionMetric_eq_speed_inv_sq
    (g : ℝ → SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (c : CurveMap M) (x t : ℝ)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x) :
    curveShorteningChartDiffusionCoefficient
      (fun s => retractionMetric (g s) he hr) β
      (t, e (c.lift x t), deriv (fun y => e (c.lift y t)) x) =
        c.speed g x t ^ (-2 : ℤ) := by
  let j : M → U := fun p => ⟨e p, hEU (mem_range_self p)⟩
  have hj : ContMDiff I 𝓘(ℝ, F) ∞ j := (ContMDiff.subtypeVal_comp_iff U j).mp he
  let d : CurveMap U := fun z s => j (c z s)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun y => d.lift y t) x :=
    (hj.mdifferentiableAt (by simp)).comp x hc
  have hmetric : ∀ s p v w,
      (retractionMetric (g s) he hr).inner (j p)
        (mfderiv I 𝓘(ℝ, F) j p v) (mfderiv I 𝓘(ℝ, F) j p w) = (g s).inner p v w := by
    intro s p v w
    rw [← mfderiv_subtypeVal_comp j p]
    exact retractionMetric_inner_map (g s) he hr hEU hleft p v w
  have hspeed : d.speed (fun s => retractionMetric (g s) he hr) x t = c.speed g x t :=
    speed_comp_of_inner_map hj hmetric hc
  have hchart : d.lift x t ∈ (extChartAt 𝓘(ℝ, F) β).source := by
    rw [DifferentialGeometry.extChartAt_opens_source]
    trivial
  have hdiff := chartDiffusionCoefficient_eq_speed_inv_sq
    (fun s => retractionMetric (g s) he hr) d β x t hd hchart
  exact hdiff.trans (congrArg (fun a : ℝ => a ^ (-2 : ℤ)) hspeed)

theorem retraction_chartDiffusionCoefficient_timeShift_eq_speed_inv_sq
    (g : ℝ → SmoothRiemannianMetric I M) (σ : ℝ)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (c : CurveMap M) (d : CurveMap F) (t : ℝ)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) I (fun y => c.lift y t))
    (hcd : ∀ z, e (c z t) = d z t) :
    (fun x => curveShorteningChartDiffusionCoefficient
      (fun s => retractionMetric (g s) he hr) β
      (σ + t, d.lift x t, deriv (fun y => d.lift y t) x)) =
        fun x => c.speed (fun s => g (σ + s)) x t ^ (-2 : ℤ) := by
  have hspace : (fun y : ℝ => e (c.lift y t)) = fun y => d.lift y t :=
    funext fun y => hcd (y : AddCircle (1 : ℝ))
  funext x
  have h := chartDiffusionCoefficient_retractionMetric_eq_speed_inv_sq
    (fun s => g (σ + s)) he hr hEU hleft β c x t (hc x)
  rw [hspace, congrFun hspace x] at h
  exact h

theorem iteratedDeriv_retraction_chartDiffusionCoefficient_timeShift_eq_speed_inv_sq
    (g : ℝ → SmoothRiemannianMetric I M) (σ : ℝ)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (c : CurveMap M) (d : CurveMap F) (t : ℝ)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) I (fun y => c.lift y t))
    (hcd : ∀ z, e (c z t) = d z t) (k : ℕ) :
    iteratedDeriv k (fun x => curveShorteningChartDiffusionCoefficient
      (fun s => retractionMetric (g s) he hr) β
      (σ + t, d.lift x t, deriv (fun y => d.lift y t) x)) =
        iteratedDeriv k (fun x => c.speed (fun s => g (σ + s)) x t ^ (-2 : ℤ)) :=
  congrArg (iteratedDeriv k)
    (retraction_chartDiffusionCoefficient_timeShift_eq_speed_inv_sq
      g σ he hr hEU hleft β c d t hc hcd)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem iteratedDeriv_gaugeCoefficient_eq_retraction_chartDiffusionCoefficient
    (g : ℝ → SmoothRiemannianMetric I M) (σ : ℝ)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (c : CurveMap M) (d : CurveMap F) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) (hcd : ∀ z, e (c z t) = d z t) (k : ℕ) :
    iteratedDeriv k (fun x =>
      -(deriv (fun y => c.speed (fun s => g (σ + s)) y t) x /
        c.speed (fun s => g (σ + s)) x t ^ 2) /
          c.speed (fun s => g (σ + s)) x t) =
      fun x => (1 / 2 : ℝ) * iteratedDeriv (k + 1)
        (fun y => curveShorteningChartDiffusionCoefficient
          (fun s => retractionMetric (g s) he hr) β
          (σ + t, d.lift y t, deriv (fun z => d.lift z t) y)) x := by
  have hs := contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hA := iteratedDeriv_retraction_chartDiffusionCoefficient_timeShift_eq_speed_inv_sq
    g σ he hr hEU hleft β c d t (hs.mdifferentiable (by simp)) hcd (k + 1)
  funext x
  rw [congrFun hA x]
  exact iteratedDeriv_neg_deriv_speed_div_sq_div_speed hc hi ht k x

theorem continuousOn_mixed_gaugeCoefficient_of_retraction_chartDiffusionCoefficient
    {P : Type*} [TopologicalSpace P] {S : Set P} {J : Set ℝ}
    (g : ℝ → SmoothRiemannianMetric I M) (σ : P → ℝ)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
    (c : P → CurveMap M) (d : P → CurveMap F)
    (hc : ∀ p ∈ S, (c p).SmoothOn (I := I) J)
    (hi : ∀ p ∈ S, (c p).ImmersedOn (I := I) J)
    (hcd : ∀ p ∈ S, ∀ z t, t ∈ J → e (c p z t) = d p z t) :
    let A := fun p t x => curveShorteningChartDiffusionCoefficient
      (fun s => retractionMetric (g s) he hr) β
      (σ p + t, (d p).lift x t, deriv (fun y => (d p).lift y t) x)
    (∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (A q.1 t) q.2.2) J q.2.1) (S ×ˢ J ×ˢ univ)) →
    let ξ := fun p t x =>
      -(deriv (fun y => (c p).speed (fun s => g (σ p + s)) y t) x /
        (c p).speed (fun s => g (σ p + s)) x t ^ 2) /
          (c p).speed (fun s => g (σ p + s)) x t
    ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (ξ q.1 t) q.2.2) J q.2.1) (S ×ˢ J ×ˢ univ) := by
  intro A hA ξ k j
  apply ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hA k (j + 1))).congr
  intro q hq
  have heq : EqOn (fun t => iteratedDeriv j (ξ q.1 t) q.2.2)
      (fun t => (1 / 2 : ℝ) * iteratedDeriv (j + 1) (A q.1 t) q.2.2) J := by
    intro t ht
    exact congrFun (iteratedDeriv_gaugeCoefficient_eq_retraction_chartDiffusionCoefficient
      g (σ q.1) he hr hEU hleft β (c q.1) (d q.1) (hc q.1 hq.1) (hi q.1 hq.1)
      ht (fun z => hcd q.1 hq.1 z t ht) j) q.2.2
  have h := iteratedDerivWithin_congr (n := k) heq hq.2.1
  simpa only [iteratedDerivWithin_const_mul_field, Pi.mul_apply] using h

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReconstruction.lean ======
