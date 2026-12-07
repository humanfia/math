import Submission.P2M.Context_ca0fe573220a4d44b37844ae4745f399
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_homogeneous_discriminant_germs
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_curve_horizontal_model_of_nonzero_germs
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_relation_reverse_parameter
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_vector_projectivization_extension
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_horizontal_closure_contains_regular_fiber
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Data.Set.Finite.Lattice
                                                                
                                                                                               
                                                                                                     
                                                                                        
                                                                                      
                                                                                                       
                                                      
                                      

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff

private theorem phase_continuous {M : Type*} [TopologicalSpace M]
    {cfg : GeneralizedConfig} {D : BoundaryFanData cfg} {n : ℕ}
    (H : M → BoundaryAnchoredHistory D n) (hH : Continuous H) (i : Fin (n + 1)) :
    Continuous (fun x => anchoredHistoryPhase (H x) i) := by
  have h1 : Continuous (fun x => (H x).val) := continuous_subtype_val.comp hH
  have h2 : Continuous (fun x => (H x).val.2) := continuous_snd.comp h1
  have h3 : Continuous (fun x => (H x).val.2.val) := continuous_subtype_val.comp h2
  exact (continuous_apply i).comp h3

private theorem projective_lifts {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    (P : M → Fin 3 → ℂ) (s : M → CP2)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hs : Continuous s) (hz : ∀ x, ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0)
    (he : ∀ x (h : P x ≠ 0), s x = projectivizeVector 2 (P x) h) :
    HasLocalHolomorphicProjectiveLifts 2 s := by
  have hn (x : M) : ¬ ∀ᶠ y in 𝓝 x, P y = 0 := by
    intro h
    exact hz x (h.mono fun y hy => congrFun hy 2)
  obtain ⟨C, hC, p, hp, hl, heq, hu⟩ :=
    holomorphic_vector_projectivization_extension 2 P hP hn
  exact (hu s hs he) ▸ hl

theorem _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (A : BoundaryHistoryModel cfg D n) :
    ∃ B : BoundaryHistoryModel cfg D (n + 1), ∃ r : B.Carrier → A.Carrier,
      IsProperMap r ∧ Surjective r ∧ IsOpenMap r ∧
      (∀ a, (r ⁻¹' {a}).Finite) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
      (∀ x, B.parameter x = A.parameter (r x)) ∧
      (∀ x, anchoredHistoryDrop n (B.history x) = A.history (r x)) ∧
      (∀ i x, B.homogeneous i.succ x = A.homogeneous i (r x)) ∧
      ∀ (a : A.Carrier) (p : CP2),
        (∃ v : ℂ × ℂ, anchoredHistoryPhase (A.history a) 0 = affineToCP2 v ∧
          affineDiscriminant (-(cfg.b : ℂ)) v ≠ 0) →
        CartesianProjectiveRelation (cfg.b : ℂ) p (anchoredHistoryPhase (A.history a) 0) →
        ∃ x, r x = a ∧ anchoredHistoryPhase (B.history x) 0 = p := by
  classical
  let s : A.Carrier → CP2 := fun x => anchoredHistoryPhase (A.history x) 0
  let τ : A.Carrier → ℂ := fun x => (A.parameter x).val
  have hs : Continuous s := phase_continuous A.history A.history_continuous 0
  have hτopen : IsOpenMap τ :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.comp A.parameter_open
  have hτn (x : A.Carrier) : ¬ ∀ᶠ y in 𝓝 x, τ y = τ x := by
    intro hx
    have hnb : ({τ x} : Set ℂ) ∈ 𝓝 (τ x) := by
      rw [← hτopen.map_nhds_eq (A.parameter_analytic.continuous.continuousAt)]
      exact hx
    apply not_isOpen_singleton (τ x)
    rw [isOpen_iff_mem_nhds]
    rintro z rfl
    exact hnb
  have hd := (boundaryAnchoredHistory_homogeneous_discriminant_germs cfg D n
    A.parameter A.parameter_proper.isClosedMap A.parameter_open
    A.history A.history_continuous A.history_parameter A.homogeneous
    A.homogeneous_analytic A.height_no_zero_germ A.projectivizes).2 0
  have hd' : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      (A.homogeneous 0 y 0 - (-(cfg.b : ℂ)) * A.homogeneous 0 y 2) ^ 2 +
        A.homogeneous 0 y 1 ^ 2 = 0 := by simpa using hd
  obtain ⟨X, t, hT2, hcount, c, hm, C, hC, r, p, V,
    hrp, hrs, hro, hrf, hra, _hsra, hpa, hVa, hVz, hVp,
    _hpairp, hrange, _hpairf, hrel⟩ :=
    cartesian_projective_curve_horizontal_model_of_nonzero_germs
      (-(cfg.b : ℂ)) (A.homogeneous 0) s τ (A.homogeneous_analytic 0)
      A.parameter_analytic hτn hs (A.projectivizes 0) (A.height_no_zero_germ 0) hd'
  letI := t
  let : T2Space X := hT2
  let : SecondCountableTopology X := hcount
  letI := c
  let : IsManifold 𝓘(ℂ, ℂ) ω X := hm
  letI := C
  let : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω CP2 := hC
  have hprev (x : X) : CartesianProjectiveRelation (cfg.b : ℂ)
      (p x) (anchoredHistoryPhase (A.history (r x)) 0) :=
    (cartesian_projective_relation_reverse_parameter (cfg.b : ℂ) (p x) (s (r x))).mpr
      (hrel x)
  let H : X → BoundaryAnchoredHistory D (n + 1) := fun x =>
    anchoredHistoryPrepend (A.history (r x)) (p x) (hprev x)
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_fst.comp (continuous_subtype_val.comp A.history_continuous)).comp
        hra.continuous
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      induction i using Fin.cases with
      | zero => exact hpa.continuous
      | succ i => exact (phase_continuous A.history A.history_continuous i).comp hra.continuous
  let W : Fin (n + 2) → X → Fin 3 → ℂ :=
    Fin.cons V (fun i x => A.homogeneous i (r x))
  have hWa (i : Fin (n + 2)) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (W i) := by
    induction i using Fin.cases with
    | zero => exact hVa
    | succ i => exact (A.homogeneous_analytic i).comp hra
  have hWz (i : Fin (n + 2)) (x : X) : ¬ ∀ᶠ y in 𝓝 x, W i y 2 = 0 := by
    induction i using Fin.cases with
    | zero => exact hVz x
    | succ i =>
      intro h
      apply A.height_no_zero_germ i (r x)
      rw [← hro.map_nhds_eq hra.continuous.continuousAt]
      exact h
  have hWp (i : Fin (n + 2)) (x : X) (h : W i x ≠ 0) :
      anchoredHistoryPhase (H x) i = projectivizeVector 2 (W i x) h := by
    induction i using Fin.cases with
    | zero => exact hVp x h
    | succ i => exact A.projectivizes i (r x) h
  have hfinite (z : ball (0 : ℂ) D.r) :
      ((fun x => A.parameter (r x)) ⁻¹' {z}).Finite := by
    apply ((A.parameter_finite z).biUnion (fun a _ => hrf a)).subset
    intro x hx
    exact mem_iUnion₂.mpr ⟨r x, hx, by simp⟩
  let B : BoundaryHistoryModel cfg D (n + 1) := {
    Carrier := X
    parameter := fun x => A.parameter (r x)
    parameter_proper := A.parameter_proper.comp hrp
    parameter_surjective := A.parameter_surjective.comp hrs
    parameter_open := A.parameter_open.comp hro
    parameter_finite := hfinite
    parameter_analytic := A.parameter_analytic.comp hra
    history := H
    history_continuous := hH
    history_parameter := fun x => A.history_parameter (r x)
    homogeneous := W
    homogeneous_analytic := hWa
    height_no_zero_germ := hWz
    projectivizes := hWp
    phase_lifts := fun i => projective_lifts (W i) (fun x => anchoredHistoryPhase (H x) i)
      (hWa i) (phase_continuous H hH i) (hWz i) (hWp i) }
  refine ⟨B, r, hrp, hrs, hro, hrf, hra, (fun _ => rfl),
    (fun _ => rfl), (fun _ _ => rfl), ?_⟩
  intro a z hz hza
  have hmem := cartesian_projective_horizontal_closure_contains_regular_fiber
    (-(cfg.b : ℂ)) (A.homogeneous 0) s hs (A.projectivizes 0) a
    (A.height_no_zero_germ 0 a) z hz
    ((cartesian_projective_relation_reverse_parameter (cfg.b : ℂ) z (s a)).mp hza)
  have hmem' : (a, z) ∈ range (fun x => (r x, p x)) := by
    rw [hrange]
    exact hmem
  obtain ⟨x, hx⟩ := hmem'
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

