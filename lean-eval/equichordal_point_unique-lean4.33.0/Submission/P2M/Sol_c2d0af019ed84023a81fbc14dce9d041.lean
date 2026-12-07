import Submission.P2M.Context_0b24e54e1a9d40e09fc48acb6ad358be
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_reciprocal_connection
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_specified_reciprocal_product_locallyConstant
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
                                                                     
                                                                      
                                                                  
                                                
                                                      
                                      
                                  
                                             
                                         
                                                                                               
                                                                                                           
                                                                                      

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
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
            IsLocallyConstant (fun x => s x * u x) ∧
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
  obtain ⟨J, hJi, hJa, hJrel, X, t, hne, hX2, hXc, c, hXa,
    R, hR, hRf, hRlocal, hRsep, hRrange, hmatch, hphase, hnon,
    hs, hso, hu, huo, hnons, hpinv, hbound, hG,
    S, hSa, hSia, hSG, hSGc, hS, hSi, hscale, hprod, hrel,
    V, hVa, hVia, hVi, hVswap⟩ :=
      rawBoundaryTrajectory_horizontal_reciprocal_connection cfg D T
  let _ := t
  let _ := hne
  let _ := hX2
  let _ := hXc
  let _ := c
  let _ := hXa
  let ep : (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition) ≃ₜ
      (DirectLimit (BoundaryAnchoredHistory D) T.transition) ×
      (DirectLimit (BoundaryAnchoredHistory D) T.transition) := Homeomorph.finTwoArrow
  let P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition) :=
    fun x => ep.symm (R x)
  have hP : IsProperMap P := ep.symm.isProperMap.comp hR
  let s : X → ℂ := fun x => T.parameter (R x).1
  let u : X → ℂ := fun x => T.parameter (R x).2
  have hd (v : Fin 2 → ℂ) : IsDiscrete {x | ∀ i, T.parameter (P x i) = v i} :=
    ((mdifferentiable_isOpenMap_and_discrete_fibers s
      (hs.mdifferentiable (by simp)) (fun x => (hnons x).1)).2 (v 0)).mono
        (fun x hx => hx 0)
  let act : AddAction ℤ X := {
    vadd := fun n x => (S ^ n) x
    zero_vadd := fun x => by change (S ^ (0 : ℤ)) x = x; simp
    add_vadd := fun m n x => by
      change (S ^ (m + n)) x = (S ^ m) ((S ^ n) x)
      rw [zpow_add]; rfl }
  let _ := act
  have hnat (f : X ≃ₜ X) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (n : ℕ) :
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ^ n) := by
    induction n with
    | zero =>
      have heq : (⇑(f ^ (0 : ℕ) : X ≃ₜ X)) = id := by
        ext x
        simp only [pow_zero, Homeomorph.one_apply, id_eq]
      rw [heq]
      exact contMDiff_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hf
  have hact (n : ℤ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x) := by
    change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (S ^ n)
    cases n with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat S hSa n
    | negSucc n =>
      change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (S ^ (-((n + 1 : ℕ) : ℤ)))
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact hnat S.symm hSia (n + 1)
  have hconst : IsLocallyConstant (fun x => s x * u x) := by
    apply rawBoundaryTrajectory_specified_reciprocal_product_locallyConstant cfg D T P hP hd
      J hJa (fun x => by change T.phase (R x).2 = J (T.phase (R x).1); rw [hmatch, hJi])
      hs hu hact hscale
    obtain ⟨δ, hδ, -, hb⟩ := hbound
    exact ⟨D.B.μ * δ ^ 2, mul_pos D.B.μ_mem.1 (sq_pos_of_pos hδ),
      fun x => (hb x).2.2.1⟩
  exact ⟨J, hJi, hJa, hJrel, X, t, hne, hX2, hXc, c, hXa,
    R, hR, hRf, hRlocal, hRsep, hRrange, hmatch, hphase, hnon,
    hs, hso, hu, huo, hnons, hpinv, hconst, hbound, hG,
    S, hSa, hSia, hSG, hSGc, hS, hSi, hscale, hprod, hrel,
    V, hVa, hVia, hVi, hVswap⟩

