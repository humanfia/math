import Submission.P2M.Context_e86b2c57729a4e648bedca57fa5ff3d7
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_manifold_quotient_of_analytic_action
import Submission.Theorems.Thm_Geometry_Equichordal_invariant_analytic_map_descends
                                                                                      
                                                                        

open Geometry.Equichordal Topology Set Filter Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [AddAction ℤ X]
    (q : X → Q) (hq : IsAddQuotientCoveringMap q ℤ)
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (R : X ≃ₜ X) (hRi : Involutive R)
    (hRa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R)
    (hrev : ∀ x, R ((1 : ℤ) +ᵥ x) = (-1 : ℤ) +ᵥ R x) :
    (∀ (n : ℤ) x, R (n +ᵥ x) = (-n) +ᵥ R x) ∧
    letI : ChartedSpace ℂ Q :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    ∃! r : Q ≃ₜ Q,
      Involutive r ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r.symm ∧
      ∀ x, r (q x) = q (R x) := by
  have hback (x : X) : R ((-1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ R x := by
    have hh := congrArg (fun y : X => (1 : ℤ) +ᵥ y) (hrev ((-1 : ℤ) +ᵥ x)).symm
    simpa only [← add_vadd, neg_add_cancel, add_neg_cancel, zero_vadd] using hh
  have hall (n : ℤ) (x : X) : R (n +ᵥ x) = (-n) +ᵥ R x := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        R (((n : ℤ) + 1) +ᵥ x) = R ((1 : ℤ) +ᵥ ((n : ℤ) +ᵥ x)) := by
          rw [← add_vadd, add_comm (1 : ℤ)]
        _ = (-1 : ℤ) +ᵥ R ((n : ℤ) +ᵥ x) := hrev _
        _ = (-1 : ℤ) +ᵥ (-(n : ℤ) +ᵥ R x) := by rw [ih]
        _ = (-((n : ℤ) + 1)) +ᵥ R x := by rw [← add_vadd]; simp [add_comm]
    | pred n ih =>
      calc
        R ((-(n : ℤ) - 1) +ᵥ x) = R ((-1 : ℤ) +ᵥ (-(n : ℤ) +ᵥ x)) := by
          rw [← add_vadd]; congr 2; omega
        _ = (1 : ℤ) +ᵥ R (-(n : ℤ) +ᵥ x) := hback _
        _ = (1 : ℤ) +ᵥ (-(-(n : ℤ)) +ᵥ R x) := by rw [ih]
        _ = (-(-(n : ℤ) - 1)) +ᵥ R x := by rw [← add_vadd]; congr 1; omega
  refine ⟨hall, ?_⟩
  letI : ChartedSpace ℂ Q :=
    hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
  obtain ⟨hQ, hqa, _⟩ := analytic_manifold_quotient_of_analytic_action q hq hact
  letI : IsManifold 𝓘(ℂ, ℂ) ω Q := hQ
  have hF (n : ℤ) (x : X) : (q ∘ R) (n +ᵥ x) = (q ∘ R) x := by
    dsimp only [comp_apply]
    rw [hall, hq.map_vadd]
  obtain ⟨f, ⟨hfa, hfq⟩, _⟩ := invariant_analytic_map_descends q hq hact
    (q ∘ R) (hqa.comp hRa) hF
  have hfi : Involutive f := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    change f (f (q x)) = q x
    rw [hfq]
    change f (q (R x)) = q x
    rw [hfq]
    exact congrArg q (hRi x)
  let r : Q ≃ₜ Q := {
    toFun := f
    invFun := f
    left_inv := hfi
    right_inv := hfi
    continuous_toFun := hfa.continuous
    continuous_invFun := hfa.continuous }
  refine ⟨r, ⟨hfi, hfa, hfa, hfq⟩, ?_⟩
  intro r' hr'
  apply Homeomorph.ext
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  exact (hr'.2.2.2 x).trans (hfq x).symm

