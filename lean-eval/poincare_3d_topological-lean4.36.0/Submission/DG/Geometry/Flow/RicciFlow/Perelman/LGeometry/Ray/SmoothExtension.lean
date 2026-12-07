-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Smoothness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/SmoothExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobi.Regularized
import Submission.DG.Analysis.Calculus.Cutoff.Clamp.Smooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Smoothness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedJacobi_smooth
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (V : TangentSpace I x) :
    ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real)) I.tangent ∞
      (fun p : E × Real =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
          (lRegularizedCurve S T x p.1 p.2)
          (lRegularizedJacobiField S T x p.1 V p.2) : TangentBundle I M))
      (lRegularizedJointDom S T x) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let U := lRegularizedJointDom S T x
  let F : E × Real → M := fun p => lRegularizedCurve S T x p.1 p.2
  have hU : IsOpen U := lRegularizedJointDom_open S hS T x
  have hF : ContMDiffOn J I ∞ F U := lRegularizedCurve_smoothOn S hS T x
  have htm := hF.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn
  have hσ : ContMDiff J J.tangent ∞
      (fun p : E × Real =>
        (TotalSpace.mk' (E × Real) p ((V : E), (0 : Real)) :
          TangentBundle J (E × Real))) := by
    have hE : ContMDiff 𝓘(Real, E) 𝓘(Real, E).tangent ∞
        (fun z : E =>
          (TotalSpace.mk' E z (V : E) : TangentBundle 𝓘(Real, E) E)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : E => (V : E))).mpr contDiff_const
    have hR : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real).tangent ∞
        (fun r : Real =>
          (TotalSpace.mk' Real r (0 : Real) :
            TangentBundle 𝓘(Real, Real) Real)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : Real => (0 : Real))).mpr contDiff_const
    have hpair := (hE.comp contMDiff_fst).prodMk (hR.comp contMDiff_snd)
    have hsymm : ContMDiff
        (𝓘(Real, E).tangent.prod 𝓘(Real, Real).tangent) J.tangent ∞
        ((equivTangentBundleProd 𝓘(Real, E) E
          𝓘(Real, Real) Real).symm) :=
      contMDiff_equivTangentBundleProd_symm
    have h := hsymm.comp hpair
    change ContMDiff J J.tangent ∞
      (fun p : E × Real =>
        (TotalSpace.mk' (E × Real) p ((V : E), (0 : Real)) :
          TangentBundle J (E × Real))) at h
    exact h
  have hcomp : ContMDiffOn J I.tangent ∞
      (fun p : E × Real =>
        tangentMapWithin J I F U
          (TotalSpace.mk' (E × Real) p ((V : E), (0 : Real)))) U :=
    htm.comp (hσ.contMDiffOn (s := U)) (fun p hp => hp)
  refine hcomp.congr ?_
  intro p hp
  have hwithin : mfderivWithin J I F U p = mfderiv J I F p :=
    mfderivWithin_of_isOpen hU hp
  have hdiff : MDifferentiableAt J I F p :=
    ((hF p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(Real, E)) (I' := 𝓘(Real, Real)) (I'' := I)
    (f := F) (p := p) (v := ((V : E), (0 : Real))) hdiff
  have hjoint :
      mfderiv J I F p ((V : E), (0 : Real)) =
        lRegularizedJacobiField S T x p.1 V p.2 := by
    have hzero : mfderiv 𝓘(Real, Real) I
        (fun z : Real => F (p.1, z)) p.2 (0 : Real) = 0 :=
      map_zero _
    rw [hzero, add_zero] at hsplit
    simpa only [F, lRegularizedJacobiField] using hsplit
  change TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
      (F p) (lRegularizedJacobiField S T x p.1 V p.2) =
    tangentMapWithin J I F U
      (TotalSpace.mk' (E × Real) p ((V : E), (0 : Real)))
  simp only [tangentMapWithin, hwithin, hjoint]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/SmoothExtension.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_isLRegularizedCurveOn
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z) :
    IsLRegularizedCurveOn S T (lRegularizedCurve S T x Z)
      (Set.uIcc (0 : Real) b) x Z := by
  have h0dom : (0 : Real) ∈ lRegularizedDomain S T x Z :=
    lRegularizedDomain_segment S T x Z hb le_rfl hb0.le
  have hT : T ∈ D.regular := by
    simpa using lRegularizedDomain_regularity S T x Z h0dom
  refine ⟨lRegularizedCurve_zero S T x Z, ?_, ?_⟩
  · have htwo : (2 : Real) • Z = (2 : Nat) • Z := by
      rw [two_smul, two_nsmul]
    with_unfolding_all exact
      ((lRegularizedCurve_velocity_zero S hS T x Z hT).trans htwo)
  intro s hs
  have hsIcc : s ∈ Set.Icc (0 : Real) b := by
    simpa only [Set.uIcc_of_le hb0.le] using hs
  have hsdom : s ∈ lRegularizedDomain S T x Z :=
    lRegularizedDomain_segment S T x Z hb hsIcc.1 hsIcc.2
  obtain ⟨K, hKopen, hKconn, h0K, hsK, hchosen⟩ :=
    lRegularizedChosen_spec S T x Z hsdom
  have heqOn : Set.EqOn (lRegularizedCurve S T x Z)
      (lRegularizedChosen S T x Z hsdom) K :=
    lRegularizedCurve_eqOn S hS T hKopen hKconn h0K hchosen
  have heq : lRegularizedCurve S T x Z =ᶠ[nhds s]
      lRegularizedChosen S T x Z hsdom :=
    Filter.eventuallyEq_of_mem (hKopen.mem_nhds hsK) heqOn
  exact lRegularizedData_congr S T s heq (hchosen.2.2 s hsK)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem exists_lRegularizedDomain_smoothClamp
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z) :
    ∃ rho : Real → Real, ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc (0 : Real) b) ∧
      (∀ s ∈ Set.Icc (0 : Real) b, HasDerivAt rho 1 s) ∧
      ∀ s : Real, rho s ∈ lRegularizedDomain S T x Z := by
  have hseg : Set.Icc (0 : Real) b ⊆ lRegularizedDomain S T x Z := by
    intro s hs
    exact lRegularizedDomain_segment S T x Z hb hs.1 hs.2
  obtain ⟨rho, lo, hi, hlo0, hbhi, hrho, hrho_id, hrho_deriv, hrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      (lRegularizedDomain_isOpen S T x Z) hb0 hseg
  refine ⟨rho, hrho, ?_, ?_, hrange⟩
  · intro s hs
    exact hrho_id ⟨hlo0.le.trans hs.1, hs.2.trans hbhi.le⟩
  · intro s hs
    exact hrho_deriv s ⟨hlo0.le.trans hs.1, hs.2.trans hbhi.le⟩

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem exists_lRegularizedDomain_smoothGerm_in
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z)
    (U : Set Real) (hU : IsOpen U)
    (hsegU : Set.Icc (0 : Real) b ⊆ U) :
    ∃ rho : Real → Real, ∃ a d : Real,
      a < 0 ∧ b < d ∧ ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc a d) ∧
      (∀ s ∈ Set.Icc a d, HasDerivAt rho 1 s) ∧
      (∀ s : Real, rho s ∈ lRegularizedDomain S T x Z) ∧
      ∀ s : Real, rho s ∈ U := by
  let V : Set Real := lRegularizedDomain S T x Z ∩ U
  have hVopen : IsOpen V := (lRegularizedDomain_isOpen S T x Z).inter hU
  have hsegV : Set.Icc (0 : Real) b ⊆ V := by
    intro s hs
    exact ⟨lRegularizedDomain_segment S T x Z hb hs.1 hs.2, hsegU hs⟩
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv, hrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hVopen hb0 hsegV
  refine ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
    fun s ↦ (hrange s).1, fun s ↦ (hrange s).2⟩

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem exists_lRegularizedDomain_smoothGerm
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z) :
    ∃ rho : Real → Real, ∃ a d : Real,
      a < 0 ∧ b < d ∧ ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc a d) ∧
      (∀ s ∈ Set.Icc a d, HasDerivAt rho 1 s) ∧
      ∀ s : Real, rho s ∈ lRegularizedDomain S T x Z := by
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
      hrho_dom, _hrho_univ⟩ :=
    exists_lRegularizedDomain_smoothGerm_in S T x Z hb0 hb Set.univ isOpen_univ
      (fun s _hs ↦ Set.mem_univ s)
  exact ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv, hrho_dom⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedJacobiField_smoothClamp
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z V : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z) :
    ∃ rho : Real → Real, ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc (0 : Real) b) ∧
      (∀ s ∈ Set.Icc (0 : Real) b, HasDerivAt rho 1 s) ∧
      (∀ s : Real, rho s ∈ lRegularizedDomain S T x Z) ∧
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M)) ∧
      Set.EqOn
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M))
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z s)
            (lRegularizedJacobiField S T x Z V s) : TangentBundle I M))
        (Set.Icc (0 : Real) b) := by
  obtain ⟨rho, hrho, hrho_id, hrho_deriv, hrho_range⟩ :=
    exists_lRegularizedDomain_smoothClamp S T x Z hb0 hb
  have hrho_m : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ rho := by
    exact contMDiff_iff_contDiff.mpr hrho
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      ((fun s : Real ↦ ((Z : E), rho s)) : Real → E × Real) :=
    contMDiff_const.prodMk hrho_m
  have hsmooth : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
          (lRegularizedCurve S T x Z (rho s))
          (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M)) := by
    rw [← contMDiffOn_univ]
    exact (lRegularizedJacobi_smooth S hS T x V).comp hpair.contMDiffOn
      (fun s _hs ↦ by
        change rho s ∈ lRegularizedDomain S T x Z
        exact hrho_range s)
  refine ⟨rho, hrho, hrho_id, hrho_deriv, hrho_range, hsmooth, ?_⟩
  intro s hs
  change TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
      (lRegularizedCurve S T x Z (rho s))
      (lRegularizedJacobiField S T x Z V (rho s)) =
    TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
      (lRegularizedCurve S T x Z s) (lRegularizedJacobiField S T x Z V s)
  rw [hrho_id hs]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedJacobiField_smoothGerm_in
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z V : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z)
    (U : Set Real) (hU : IsOpen U)
    (hsegU : Set.Icc (0 : Real) b ⊆ U) :
    ∃ rho : Real → Real, ∃ a d : Real,
      a < 0 ∧ b < d ∧ ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc a d) ∧
      (∀ s ∈ Set.Icc a d, HasDerivAt rho 1 s) ∧
      (∀ s : Real, rho s ∈ lRegularizedDomain S T x Z) ∧
      (∀ s : Real, rho s ∈ U) ∧
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M)) ∧
      Set.EqOn
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M))
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z s)
            (lRegularizedJacobiField S T x Z V s) : TangentBundle I M))
        (Set.Icc a d) := by
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
      hrho_dom, hrho_U⟩ :=
    exists_lRegularizedDomain_smoothGerm_in S T x Z hb0 hb U hU hsegU
  have hrho_m : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ rho := by
    exact contMDiff_iff_contDiff.mpr hrho
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      ((fun s : Real ↦ ((Z : E), rho s)) : Real → E × Real) :=
    contMDiff_const.prodMk hrho_m
  have hsmooth : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
          (lRegularizedCurve S T x Z (rho s))
          (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M)) := by
    rw [← contMDiffOn_univ]
    exact (lRegularizedJacobi_smooth S hS T x V).comp hpair.contMDiffOn
      (fun s _hs ↦ by
        change rho s ∈ lRegularizedDomain S T x Z
        exact hrho_dom s)
  refine ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
    hrho_dom, hrho_U, hsmooth, ?_⟩
  intro s hs
  change TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
      (lRegularizedCurve S T x Z (rho s))
      (lRegularizedJacobiField S T x Z V (rho s)) =
    TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
      (lRegularizedCurve S T x Z s) (lRegularizedJacobiField S T x Z V s)
  rw [hrho_id hs]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedJacobiField_smoothGerm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z V : TangentSpace I x) {b : Real}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z) :
    ∃ rho : Real → Real, ∃ a d : Real,
      a < 0 ∧ b < d ∧ ContDiff Real ∞ rho ∧
      Set.EqOn rho id (Set.Icc a d) ∧
      (∀ s ∈ Set.Icc a d, HasDerivAt rho 1 s) ∧
      (∀ s : Real, rho s ∈ lRegularizedDomain S T x Z) ∧
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M)) ∧
      Set.EqOn
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z (rho s))
            (lRegularizedJacobiField S T x Z V (rho s)) : TangentBundle I M))
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (lRegularizedCurve S T x Z s)
            (lRegularizedJacobiField S T x Z V s) : TangentBundle I M))
        (Set.Icc a d) := by
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
      hrho_dom, _hrho_univ, hsmooth, heq⟩ :=
    exists_lRegularizedJacobiField_smoothGerm_in S hS T x Z V hb0 hb Set.univ isOpen_univ
      (fun s _hs ↦ Set.mem_univ s)
  exact ⟨rho, a, d, ha0, hbd, hrho, hrho_id, hrho_deriv,
    hrho_dom, hsmooth, heq⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/SmoothExtension.lean ======
