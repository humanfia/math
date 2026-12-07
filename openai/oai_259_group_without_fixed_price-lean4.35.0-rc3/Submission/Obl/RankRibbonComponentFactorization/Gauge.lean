import Submission.Lib.PermutationPotentials
import Submission.Obl.RankRibbonComponentFactorization.FactorLists

/-!
# Removing face sectors from ribbon boundary products

Developed in this workspace for o030, session x0100. The finite-cycle
potentials and telescoping identity are imported from the accepted library.
-/

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

open Submission.Lib.PermutationPotentials

variable {D V H : Type*} [Group H] [Finite D]

/-- Face potentials turn the sector-decorated port products into conjugates
of products of inverse-paired labels. -/
theorem exists_gaugedPortProducts (ρ α : Equiv.Perm D) (z b : D → H)
    (p : V → List D)
    (hp : ∀ v, 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ)
    (hinv : ∀ i, α (α i) = i)
    (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hface : ∀ i, orbitProduct (α * ρ) b i (Function.minimalPeriod (α * ρ) i) = 1) :
    ∃ (w : D → H) (t : V → H),
      (∀ i, w (α i) = (w i)⁻¹) ∧
      ∀ v, ((p v).map w).prod =
        t v * ((p v).map (fun i => z i * b i)).prod * (t v)⁻¹ := by
  classical
  obtain ⟨u, w, hw, hwu, _⟩ := exists_gaugedPairing ρ α z b hinv hz hface
  have ht : ∀ v, ∃ t : H, ((p v).map w).prod =
      t * ((p v).map (fun i => z i * b i)).prod * t⁻¹ := by
    intro v
    obtain ⟨i, P, heq⟩ : ∃ i P, p v = i :: P := by
      cases heq : p v with
      | nil => simpa only [heq, List.length_nil, lt_self_iff_false] using (hp v).1
      | cons i P => exact ⟨i, P, rfl⟩
    refine ⟨u (α i), ?_⟩
    have h := portProduct_gauge ρ (fun i => z i * b i) (fun i => u (α i)) i P
      (by simpa only [heq] using (hp v).2)
    simpa only [heq, ← hwu] using h
  choose t ht using ht
  exact ⟨w, t, hw, ht⟩

omit [Finite D] in
/-- The nongauged boundary identity follows from the gauged one, with the
same inner indices and the same component-membership predicate. -/
theorem factorization_of_gaugedPortProducts {N : ℕ}
    (z b w : D → H) (p : Option (Fin N) → List D)
    (t : Option (Fin N) → H) (S : Fin N → Prop)
    (hprod : ∀ v, ((p v).map w).prod =
      t v * ((p v).map (fun i => z i * b i)).prod * (t v)⁻¹)
    (T : List (H × Fin N)) (hn : (T.map Prod.snd).Nodup)
    (hs : ∀ e ∈ T, S e.2)
    (hT : factorProduct (fun v => ((p (some v)).map w).prod) T =
      ((p none).map w).prod) :
    ∃ U : List (H × Fin N), (U.map Prod.snd).Nodup ∧
      (∀ e ∈ U, S e.2) ∧
      factorProduct (fun v => ((p (some v)).map (fun i => z i * b i)).prod) U =
        ((p none).map (fun i => z i * b i)).prod := by
  apply factorization_changeBasepoints _ _ (t none) (fun v => t (some v)) S T hn hs
  simpa only [← hprod] using hT

end Submission.Obl.RankRibbonComponentFactorization
