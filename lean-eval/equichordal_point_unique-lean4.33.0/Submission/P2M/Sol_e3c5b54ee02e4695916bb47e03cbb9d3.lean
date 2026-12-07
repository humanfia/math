import Submission.P2M.Context_681ec55be9794e29930a4a8614432f06
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_projective_connection
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_normalized_matching_regular_shift
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_normalized_matching_shift_extension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.DerivedSet
                                                                     
                                                                      
                                                                  
                                                                                               
                                                                                                
                                                                                                  
                                                
                                                      
                                      
                                  

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e3c5b54ee02e4695916bb47e03cbb9d3.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧
          ∃ R : X → (DirectLimit (BoundaryAnchoredHistory D) T.transition) ×
              (DirectLimit (BoundaryAnchoredHistory D) T.transition),
            IsProperMap R ∧ (∀ y, (R ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn R U) ∧
            Injective (pointedImageGerm R) ∧
            range R = derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
              y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} ∧
            (∀ x, T.phase (R x).1 = J (T.phase (R x).2)) ∧
            HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (R x).1) ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (R y).1 = T.phase (R x).1) ∧
            let s : X → ℂ := fun x => T.parameter (R x).1
            let u : X → ℂ := fun x => T.parameter (R x).2
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenMap s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u ∧ IsOpenMap u ∧
            (∀ x, (¬ ∀ᶠ y in 𝓝 x, s y = s x) ∧
              (¬ ∀ᶠ y in 𝓝 x, u y = u x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (s x * u x)⁻¹) ∧
            (∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
            let G : Set X := {x | (R x).1 ∈ T.regularAffineLocus ∧
              (R x).2 ∈ T.regularAffineLocus}
            (IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
              (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧ range R = closure (R '' G)) ∧
            ∃ S : X ≃ₜ X,
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω S ∧
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω S.symm ∧
              S '' G = G ∧ S '' Gᶜ = Gᶜ ∧
              (∀ x, (R (S x)).1 = T.shift (R x).1 ∧
                T.shift (R (S x)).2 = (R x).2) ∧
              (∀ x, T.shift (R (S.symm x)).1 = (R x).1 ∧
                (R (S.symm x)).2 = T.shift (R x).2) ∧
              (∀ (n : ℤ) x, s ((S ^ n) x) = (D.B.μ : ℂ)^n * s x ∧
                u ((S ^ n) x) = (D.B.μ : ℂ)^(-n) * u x) ∧
              (∀ (n : ℤ) x, s ((S ^ n) x) * u ((S ^ n) x) = s x * u x) ∧
              (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
                (T.phase (R x).1) (T.phase (R (S x)).1)) ∧
              ∃ V : X ≃ₜ X,
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V.symm ∧
                Involutive V ∧ (∀ x, R (V x) = (R x).swap) := by
  classical
  obtain ⟨M, tM, hM2, hMc, cM, hMm, P, hP, hPf, hPrange, hPsep, hPlocal,
    hq, hqo, hqs, hphase, hphaseN, ⟨eM, heM⟩, hPloc, hqloc,
    ⟨σ, hσ, hσp, hσf, hσs, hσP, hσq, hσrel⟩, hmatching⟩ :=
    rawBoundaryTrajectory_horizontal_projective_connection cfg D T
  let := tM
  let := hM2
  let := hMc
  let := cM
  let := hMm
  obtain ⟨J, hJinv, hJ, hJrel, X, tX, hXne, hX2, hXc, cX, hXm, π,
    hπ, hπrange, hπderived, hπp, hπf, hπlocal, hπsep,
    hRp, hRf, hRlocal, hRsep, hRrange, hfst, hsnd, hRphase, hRphaseN,
    hs, hso, hu, huo, hparamN, hprod, hbound, hGdata, V, hV, hVi,
    hVinv, hVswap, hVparams, hVunique⟩ := hmatching
  let := tX
  let := hXne
  let := hX2
  let := hXc
  let := cX
  let := hXm
  let R := fun x : X => (P (π x).1, P (π x).2)
  let G : Set X := {x | (R x).1 ∈ T.regularAffineLocus ∧
    (R x).2 ∈ T.regularAffineLocus}
  have hG : IsOpen G := hGdata.1
  have hGd : IsDiscrete Gᶜ := hGdata.2.2.1
  obtain ⟨e, heS, heT, he, hei, heraw, heiraw, hescale, heiscale⟩ :=
    rawBoundaryTrajectory_normalized_matching_regular_shift cfg D T P hP.continuous eM heM
      hq hqo hphaseN J hJ π hπ hπp hπf
      (fun x => by obtain ⟨U, hU, hx, hi⟩ := hπlocal x; exact ⟨U, hU.mem_nhds hx, hi⟩)
      hπsep hπrange hfst.1 hG
  have hPunique (a b : M) (ha : P a ∈ T.regularAffineLocus) (hab : P a = P b) : a = b := by
    have hb : P b ∈ T.regularAffineLocus := hab ▸ ha
    have heq : eM ⟨a, ha⟩ = eM ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [heM, heM, hab]
    exact congrArg Subtype.val (eM.injective heq)
  obtain ⟨S, ⟨⟨hSe, hSie, hS, hSi, hSπ, hSGc⟩, hSraw, hSscale, hSprod, hSrel⟩, _⟩ :=
    rawBoundaryTrajectory_normalized_matching_shift_extension cfg D T P hPunique
      σ hσp hσf (congrFun hσP) π hπp hπf e
      (by simpa only [heS] using hGd) (by simpa only [heT] using hGd)
      (by simpa only [heS] using he)
      (fun x hx => (show x ∈ G by simpa only [heS] using hx).2)
      (fun x hx => (show x ∈ G by simpa only [heT] using hx).1)
      (fun x hx => heraw x (heS ▸ hx))
  have hSGc' : S '' Gᶜ = Gᶜ := by simpa only [heS, heT] using hSGc
  have hSG : S '' G = G := by
    have h := congrArg (fun s : Set X => sᶜ) hSGc'
    simpa only [image_compl_eq S.bijective, compl_compl] using h
  have hSiraw (x : X) : T.shift (R (S.symm x)).1 = (R x).1 ∧
      (R (S.symm x)).2 = T.shift (R x).2 := by
    have h := hSraw (S.symm x)
    constructor
    · simpa only [R, S.apply_symm_apply] using h.1.symm
    · simpa only [R, S.apply_symm_apply] using h.2.symm
  refine ⟨J, hJinv, hJ, hJrel, X, tX, hXne, hX2, hXc, cX, hXm, R,
    hRp, hRf, hRlocal, hRsep, hRrange, ?_, hRphase, hRphaseN,
    hs, hso, hu, huo, hparamN, hprod, hbound, hGdata,
    S, hS, hSi, hSG, hSGc', hSraw, hSiraw, hSscale, hSprod, hSrel,
    V, hV, hVi, hVinv, ?_⟩
  · intro x
    have hx := mem_range_self (f := π) x
    rw [hπrange] at hx
    exact hx.1
  · intro x
    change (P (π (V x)).1, P (π (V x)).2) = (P (π x).2, P (π x).1)
    rw [hVswap]
    rfl

