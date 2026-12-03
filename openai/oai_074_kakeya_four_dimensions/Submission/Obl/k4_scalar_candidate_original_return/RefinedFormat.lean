import Submission.Obl.k4_scalar_candidate_original_return.RefinedAtlas
import Submission.Obl.k4_scalar_candidate_original_return.CoordinateFormat

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open Set MvPolynomial

/-- The old selected predicate already enforces the parent time block, so a
refined selected set adds only the new prior tests and observer lookup tests. -/
theorem refinedSelected_format {p : Code} {k m : ℕ} (a : Layer (W p k))
    (idx : Fin m → Fin a.n) (A : Fin m → Set Line)
    (Ω : Fin m → Set (Base × ℤ)) (b : ℝ) (i : Fin m)
    (hsub : a.selected (idx i) ⊆ Set.univ ×ˢ I a.T (a.time (idx i)))
    {BC BA BO : ℝ} {DC DA DO : ℕ}
    (hBC : 1 ≤ BC) (hBA : 1 ≤ BA) (hBO : 1 ≤ BO)
    (hC : ∀ z, Format 6 BC DC
      {w | ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ a.selected (idx i)})
    (hA : ∀ z, Format 5 BA DA {v | (z, v) ∈ A i})
    (hΩ : ∀ z, Format 6 BO DO
      {w | originalObservation (N p k ^ (-b))
        ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ Ω i}) (z : ℕ) :
    Format 6 (BC + BA + BO) (max (max DC DA) DO)
      {w | ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ refinedSelected a idx A Ω b i} := by
  have hprior := prior_incidence_format hBA (hA z)
  have hfmt := k4_scalar_true_atlas_terminal_lists.Format.inter
    (k4_scalar_true_atlas_terminal_lists.Format.inter (hC z) hprior hBC hBA)
    (hΩ z) (by linarith) hBO
  have hset :
      ({w | ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ a.selected (idx i)} ∩
        {w : Fin 6 → ℝ | (z, fun e : Fin 5 => w e.castSucc) ∈ A i}) ∩
        {w | originalObservation (N p k ^ (-b))
          ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ Ω i} =
      {w | ((z, fun e : Fin 5 => w e.castSucc), w 5) ∈ refinedSelected a idx A Ω b i} := by
    ext w
    constructor
    · rintro ⟨⟨hC, hA⟩, hΩ⟩
      exact ⟨hC, ⟨hA, (hsub hC).2⟩, hΩ⟩
    · rintro ⟨hC, ⟨hA, _⟩, hΩ⟩
      exact ⟨⟨hC, hA⟩, hΩ⟩
  rw [← hset]
  exact hfmt

end Submission.Obl.k4_scalar_candidate_original_return
