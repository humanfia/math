import Submission.P2M.Sol_408470c74c424c2aa58fc0d7d2317a1c
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Topology Function Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_finite_curve_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hfa : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j h))
    (p : ∀ n, X n → BoundaryAnchoredHistory D n)
    (hp : ∀ n, IsProperMap (p n))
    (hpf : ∀ n y, (p n ⁻¹' {y}).Finite)
    (hprange : ∀ n, Surjective
      (fun x : X n => anchoredHistoryParameter (p n x)))
    (hcomm : ∀ n x,
      T.transition n (n + 1) (Nat.le_succ n) (p n x) =
        p (n + 1) (f n (n + 1) (Nat.le_succ n) x))
    (hpull : ∀ n (y : BoundaryAnchoredHistory D n) (x : X (n + 1)),
      p (n + 1) x = T.transition n (n + 1) (Nat.le_succ n) y →
      ∃ z : X n, p n z = y ∧ f n (n + 1) (Nat.le_succ n) z = x)
    (hparameter : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (anchoredHistoryParameter (p n x)).val))
    (hphase : ∀ n, HasLocalHolomorphicProjectiveLifts 2
      (fun x : X n => anchoredHistoryPhase (p n x) 0))
    (hnon : ∀ n (x : X n), ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (p n y) 0 = anchoredHistoryPhase (p n x) 0) :
    ∃ C : ChartedSpace ℂ (DirectLimit X f), letI := C;
      IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
      T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) ∧
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))) ∧
      ∃ P : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        IsProperMap P ∧ (Surjective P ↔ ∀ n, Surjective (p n)) ∧
        (∀ y, (P ⁻¹' {y}).Finite) ∧
        (∀ n (x : X n), P ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧) ∧
        (∀ n (S : Set (BoundaryAnchoredHistory D n)),
          P ⁻¹' ((fun y : BoundaryAnchoredHistory D n =>
            (⟦⟨n, y⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) '' S) =
          (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' (p n ⁻¹' S)) ∧
        (∀ n (y : BoundaryAnchoredHistory D n),
          (P ⁻¹' {(⟦⟨n, y⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
            (p n ⁻¹' {y}).ncard) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
        Surjective (T.parameter ∘ P) ∧
        HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
        (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
        (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
          ∃ n, ∃ L : Set (X n), IsCompact L ∧
            (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' L = P ⁻¹' K) ∧
        (∀ Q : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          (∀ n (x : X n), Q ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧) → Q = P) := by
  first
    | (revert cfg D T X f hf hfa p hp hpf hprange hcomm hpull hparameter hphase hnon; exact @_root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution)
    | (revert cfg D T X f hf hfa p hp hpf hprange hcomm hpull hparameter hphase hnon; exact no_implicit_lambda% _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution)
    | (revert cfg D T X f hf hfa p hp hpf hprange hcomm hpull hparameter hphase hnon; exact _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution)
    | (apply _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution <;> assumption)
    | exact _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution
    | (intros; apply _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution <;> assumption)
