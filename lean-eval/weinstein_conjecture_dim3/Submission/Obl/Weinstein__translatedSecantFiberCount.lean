import Submission.Obl.Weinstein__translatedSecantFiberCount.TranslateCount

/-! # Intersection count for a short translate of an immersed surface -/

open Set Function
open scoped Manifold ContDiff
open Submission.Obl.Weinstein__translatedSecantFiberCount

theorem Submission.Weinstein.translatedSecantFiberCount
    (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin 2 → ℝ) X]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ X] [T2Space X] [CompactSpace X]
    (f : X → (Fin 4 → ℝ)) (hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ f)
    (hi : ∀ x : X, Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f x))
    (htrans : ∀ x y : X, x ≠ y → f x = f y → Surjective
      (mfderiv (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ)
        (fun p : X × X => f p.1 - f p.2) (x, y)))
    (v : Fin 4 → ℝ) (_hv : v ≠ 0)
    (hreg : ∀ p : TangentBundle 𝓘(ℝ, Fin 2 → ℝ) X,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f p.1 p.2 = v →
      Surjective (mfderiv (𝓘(ℝ, Fin 2 → ℝ)).tangent 𝓘(ℝ, Fin 4 → ℝ)
        (fun q : TangentBundle 𝓘(ℝ, Fin 2 → ℝ) X =>
          mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f q.1 q.2) p)) :
    {x : X | ∃ u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f x u = v}.Finite ∧
    ∃ t : ℝ, 0 < t ∧
      (∀ p : X × X, f p.1 - f p.2 = t • v → Surjective
        (mfderiv (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ)
          (fun q : X × X => f q.1 - f q.2) p)) ∧
      ∀ c : X,
        Set.ncard {p : X × X | p.1 ∈ connectedComponent c ∧ p.2 ∈ connectedComponent c ∧
          f p.1 - f p.2 = t • v} =
          Set.ncard (connectedComponent c ∩ {x : X | ∃ u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x,
            mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f x u = v}) +
          Set.ncard {p : X × X | p.1 ∈ connectedComponent c ∧ p.2 ∈ connectedComponent c ∧
            p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (Fin 2 → ℝ) X
  exact translated_fiber_count (by simp) hf hi htrans v hreg
