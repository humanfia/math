import Submission.Lib.FiniteBorelFiltration
import Submission.Lib.FiniteMorseApproximation
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CriticalContraction

noncomputable section
namespace Submission.Weinstein

open Set Submission.Lib.FiniteBorelFiltration Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
open scoped ContDiff

theorem stoppedBorelMorseFiltration (b c N : ℕ) (Y : Type*) [TopologicalSpace Y]
    (B : Presentation b c N Y) (f : State b c → ℝ) (K : Set (State b c))
    (φ : Flow ℝ (State b c)) (ψ : Flow ℝ Y) (a : Y → ℝ) (T : ℝ) (lo : Option ℝ) (v : ℝ)
    (_hN : 0 < N) (hT : 0 ≤ T) (hlo : ∀ u, lo = some u → u < v)
    (hK : IsCompact K) (hrot : ∀ z : ℂ, ‖z‖ = 1 → ∀ x ∈ K, rotate z x ∈ K)
    (hf : ContDiff ℝ ∞ f) (hinv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (rotate z y) = f y)
    (hiso : ∀ x, (∀ t ∈ Icc (-T) T, φ t x ∈ K) → x ∈ interior K)
    (hstat : ∀ x ∈ K, critical f x → ∀ t, φ t x = x)
    (hdesc : ∀ x t, 0 < t → (∀ s ∈ Icc 0 t, φ s x ∈ K) →
      f (φ t x) ≤ f x ∧ (f (φ t x) = f x → critical f x))
    (hreg : ∀ x ∈ K, critical f x → f x ≤ v → regularOrbit f x)
    (hφ : ∀ t x w, ψ t (B.project (x,w)) = B.project (φ t x,w))
    (ha : ∀ x w, a (B.project (x,w)) = f x) :
    Nonempty (Filtration B f K ψ T a lo v) := by
  let F : Fiber B := ⟨f,K,φ,ψ,a,T,hT,hK,hrot,hf,hinv,hiso,hstat,hdesc,hφ,ha⟩
  exact filtration F (fun u hu => (hlo u hu).le) hreg

end Submission.Weinstein
