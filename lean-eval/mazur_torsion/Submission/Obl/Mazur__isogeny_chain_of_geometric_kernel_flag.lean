import Mathlib
import ChallengeDeps
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.FlagChain
open AlgebraicGeometry CategoryTheory
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent
/-- A geometric kernel flag on an isogeny over the rationals is realized by
successive isogenies with the given constant or cyclotomic characters. -/
theorem Submission.Mazur.isogeny_chain_of_geometric_kernel_flag :
    ∀ (A : AbelianScheme baseQ) (h : A.group ⟶ A.group) (ℓ : ℕ), ℓ.Prime →
      IsFinite h.hom.hom.left → Surjective h.hom.hom.left → HasKernelFlag h ℓ →
      ∃ (n : ℕ) (V : ℕ → AbelianScheme baseQ) (q : ∀ i, A.group ⟶ (V i).group)
        (s : ∀ i, (V i).group ⟶ (V (i+1)).group) (e : (V n).group ≅ A.group),
        IsIso (q 0) ∧ q n ≫ e.hom = h ∧
        (∀ i, IsFinite (s i).hom.hom.left ∧ Surjective (s i).hom.hom.left) ∧
        ∀ i < n, q i ≫ s i = q (i+1) ∧ IsLayer ℓ ⊥ (onPoints (s i)).ker := by
  intro A h ℓ _ hf hs flag
  exact Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.FlagChain.exists_chain
    A h ℓ hf hs flag
