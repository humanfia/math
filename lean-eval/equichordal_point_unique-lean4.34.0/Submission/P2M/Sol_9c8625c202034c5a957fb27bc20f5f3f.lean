import Submission.P2M.Context_053b7e3ec45246b380c1c13e86c91b8b
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_primitive_model
import Submission.Theorems.Thm_Geometry_Equichordal_proper_reflected_compatible_normalization_reversal
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_matching_regular_completion
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_projective_matching
import Submission.Theorems.Thm_Geometry_Equichordal_pointedImageGerm_primitive_product_composition
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_real_opposite_germs
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
                                                                                         
                                                                                           
                                                                                          
                                                                                         
                                                                                       
                                                                                  
                                                                                                  
                                                                                      

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

private theorem real_compatible_pair
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : Continuous P)
    (e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus)
    (he : ∀ x, (e x).val = P x.val)
    (J : CP2 ≃ₜ CP2)
    (hJa : ∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) :
    ∃ a b : M, T.phase (P a) = J (T.phase (P b)) ∧
      map (T.phase ∘ P) (𝓝 a) = map (J ∘ T.phase ∘ P) (𝓝 b) := by
  obtain ⟨L, -, -, -, hL⟩ := rawBoundaryTrajectory_real_opposite_germs cfg D T
  obtain ⟨r, hr, -⟩ := hL 1 one_ne_zero
  obtain ⟨-, -, -, c, -, -, -, -, -, -, hphase, -⟩ :=
    rawBoundaryTrajectory_regularAffineLocus_complex_manifold cfg D T
  have hU : IsOpen (P ⁻¹' T.regularAffineLocus) :=
    (rawBoundaryTrajectory_regularAffineLocus_open cfg D T).1.preimage hP
  let Φ : T.regularAffineLocus → CP2 := fun a => T.phase a.val
  have hmap (a : T.regularAffineLocus) :
      map (T.phase ∘ P) (𝓝 (e.symm a).val) = map Φ (𝓝 a) := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq (e.symm a), map_map]
    change map (fun z : P ⁻¹' T.regularAffineLocus => T.phase (P z.val))
      (𝓝 (e.symm a)) = map Φ (𝓝 a)
    have hf : (fun z : P ⁻¹' T.regularAffineLocus => T.phase (P z.val)) = Φ ∘ e :=
      funext fun z => congrArg T.phase (he z).symm
    rw [hf, ← map_map, e.map_nhds_eq, e.apply_symm_apply]
  have hΦ : Φ = affineToCP2 ∘ T.regularAffinePhase :=
    funext fun a => (hphase a).symm
  have hJΦ : J ∘ Φ = affineToCP2 ∘ (fun a => -T.regularAffinePhase a) := by
    funext a
    rw [Function.comp_apply, hΦ, Function.comp_apply, hJa]
    rfl
  have hfilters : map Φ (𝓝 (L 1)) = map (J ∘ Φ) (𝓝 (L r)) := by
    rw [hJΦ, hΦ, ← map_map, ← map_map, hr.2.2]
  refine ⟨(e.symm (L 1)).val, (e.symm (L r)).val, ?_, ?_⟩
  · have ha := he (e.symm (L 1))
    have hb := he (e.symm (L r))
    rw [e.apply_symm_apply] at ha hb
    rw [← ha, ← hb, ← hphase (L 1), ← hphase (L r), hJa, hr.2.1]
  · change map (T.phase ∘ P) (𝓝 (e.symm (L 1)).val) =
      map (J ∘ (T.phase ∘ P)) (𝓝 (e.symm (L r)).val)
    rw [hmap, ← map_map, hmap, map_map]
    exact hfilters

theorem _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ (M : Type) (tM : TopologicalSpace M), letI := tM;
      T2Space M ∧ SecondCountableTopology M ∧
      ∃ cM : ChartedSpace ℂ M, letI := cM;
        IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∃ P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
          range P = closure T.regularAffineLocus ∧
          Injective (pointedImageGerm P) ∧
          (∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
          IsOpenMap (T.parameter ∘ P) ∧ Surjective (T.parameter ∘ P) ∧
          HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
          (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
          (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
            ∀ x, (e x).val = P x.val) ∧
          IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
          IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) ∧
          (∃ σ : M → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
            IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
            P ∘ σ = T.shift ∘ P ∧
            (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
            ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
              (T.phase (P x)) (T.phase (P (σ x)))) ∧
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × M,
            ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧
            range π = {p : M × M | T.phase (P p.1) = J (T.phase (P p.2)) ∧
              Filter.map (T.phase ∘ P) (𝓝 p.1) =
                Filter.map (J ∘ T.phase ∘ P) (𝓝 p.2)} ∧
            range π = derivedSet {p : M × M | T.phase (P p.1) = J (T.phase (P p.2))} ∧
            IsProperMap π ∧ (∀ y, (π ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn π U) ∧
            Injective (pointedImageGerm π) ∧
            IsProperMap (fun x => (P (π x).1, P (π x).2)) ∧
            (∀ y, ((fun x => (P (π x).1, P (π x).2)) ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
              InjOn (fun x => (P (π x).1, P (π x).2)) U) ∧
            Injective (pointedImageGerm (fun x => (P (π x).1, P (π x).2))) ∧
            range (fun x => (P (π x).1, P (π x).2)) =
              derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧ y.2 ∈ closure T.regularAffineLocus ∧
                T.phase y.1 = J (T.phase y.2)} ∧
            (IsOpenMap (fun x => (π x).1) ∧
              ∀ y, IsDiscrete ((fun x => (π x).1) ⁻¹' {y})) ∧
            (IsOpenMap (fun x => (π x).2) ∧
              ∀ y, IsDiscrete ((fun x => (π x).2) ⁻¹' {y})) ∧
            HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P (π x).1)) ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P (π y).1) = T.phase (P (π x).1)) ∧
            let s : X → ℂ := fun x => T.parameter (P (π x).1)
            let u : X → ℂ := fun x => T.parameter (P (π x).2)
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenMap s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u ∧ IsOpenMap u ∧
            (∀ x, (¬ ∀ᶠ y in 𝓝 x, s y = s x) ∧
              (¬ ∀ᶠ y in 𝓝 x, u y = u x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (s x * u x)⁻¹) ∧
            (∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
            let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
              P (π x).2 ∈ T.regularAffineLocus}
            (IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
              (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧
              range (fun x => (P (π x).1, P (π x).2)) =
                closure ((fun x => (P (π x).1, P (π x).2)) '' G)) ∧
            ∃ V : X ≃ₜ X,
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V ∧
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V.symm ∧
              Involutive V ∧ (∀ x, π (V x) = (π x).swap) ∧
              (∀ x, s (V x) = u x ∧ u (V x) = s x ∧
                T.phase (P (π (V x)).1) = J (T.phase (P (π x).1))) ∧
              ∀ k : X → X, Continuous k →
                (∀ x, π (k x) = (π x).swap) → k = V := by
  obtain ⟨M, tM, hM2, hMc, cM, hMa, P, hP, hPf, hPrange, hPg,
    hPlocal, hq, hqsur, hqo, hphase, hphaseN, ⟨e, he⟩, hPlocalReg, hqlocalReg, hσ⟩ :=
    rawBoundaryTrajectory_horizontal_primitive_model cfg D T
  letI := tM
  letI := hM2
  letI := hMc
  letI := cM
  letI := hMa
  obtain ⟨J, hJi, hJa, hJr, X, t, hT2, hcount, c, hman, π, hπ, hrange,
    hderived, hπproper, hπfinite, hlocal, hsep, hrawproper, hrawfinite, hrawrange,
    hfst, hsnd, hΦπ, hΦN, hs, hso, hu, huo, hsuN, hinv, δ, hδ, hδr, hbound⟩ :=
    rawBoundaryTrajectory_proper_projective_matching cfg D T P hP hPf hq hqo hphase hphaseN
  letI := t
  letI := hT2
  letI := c
  letI := hman
  have hne : Nonempty X := by
    obtain ⟨a, b, hab⟩ := real_compatible_pair cfg D T P hP.continuous e he J hJa
    have hm : (a, b) ∈ range π := hrange.symm ▸ hab
    obtain ⟨x, -⟩ := hm
    exact ⟨x⟩
  have hprim := pointedImageGerm_primitive_product_composition P P π
    hPlocal hPlocal hPg hPg hπ.continuous hlocal hsep hfst.1 hsnd.1
  have hregular := rawBoundaryTrajectory_matching_regular_completion cfg D T P
    hP.continuous hPf hPrange.subset π hπ.continuous hfst.2 hsnd.2 hrawproper
  obtain ⟨V, hVa, hVia, hVi, hVp, hVuniq⟩ :=
    proper_reflected_compatible_normalization_reversal (T.phase ∘ P) J hJi hphaseN
      π hπ hπproper hπfinite (fun x => by
        obtain ⟨U, hU, hxU, hinj⟩ := hlocal x
        exact ⟨U, hU.mem_nhds hxU, hinj⟩) hsep hrange
  have hVdata (x : X) :
      T.parameter (P (π (V x)).1) = T.parameter (P (π x).2) ∧
      T.parameter (P (π (V x)).2) = T.parameter (P (π x).1) ∧
      T.phase (P (π (V x)).1) = J (T.phase (P (π x).1)) := by
    rw [hVp]
    refine ⟨rfl, rfl, ?_⟩
    have h : π x ∈ range π := mem_range_self x
    have hh := congrArg J (hrange ▸ h).1
    rw [hJi] at hh
    exact hh.symm
  rw [hPrange] at hrawrange
  exact ⟨M, tM, hM2, hMc, cM, hMa, P, hP, hPf, hPrange, hPg, hPlocal,
    hq, hqo, hqsur, hphase, hphaseN, ⟨e, he⟩, hPlocalReg, hqlocalReg, hσ, J, hJi, hJa, hJr, X, t, hne, hT2,
    hcount, c, hman, π, hπ, hrange, hderived, hπproper, hπfinite, hlocal, hsep,
    hrawproper, hrawfinite, hprim.1, hprim.2, hrawrange, hfst, hsnd, hΦπ, hΦN,
    hs, hso, hu, huo, hsuN, hinv, ⟨δ, hδ, hδr, hbound⟩, hregular, V, hVa, hVia, hVi, hVp, hVdata, hVuniq⟩

