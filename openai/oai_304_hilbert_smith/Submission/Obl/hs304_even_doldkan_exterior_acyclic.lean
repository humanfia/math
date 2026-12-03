import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_even_doldkan_exterior_acyclic.GammaRetract

/-!
# `Submission.hs304_even_doldkan_exterior_acyclic`

Exterior powers `⋀^p` (`p ≥ 2`) of the Dold–Kan model `Γ(ℚ[2j+2])` have vanishing
normalized Moore homology.

Proof (no Eilenberg–Zilber theorem): with `J` the cokernel of the constants in the
contractible `[n] ↦ ℚ^{[n]}`, tensoring with `J` shifts homology by one; the braiding
of `J ⊗ J` acts by `-1` on homology (an exact sequence `𝟙 → D → I ⊗ I → J ⊗ J` with
compatible involutions), hence the braiding of `T a = J^{⊗ a}` acts by `(-1)^a`; for `a`
even this kills `⋀² (T a)`, and `⋀^(p+1)` is a retract of `T a ⊗ ⋀^p` up to `(p+1)!`.
Finally `Γ(ℚ[a])` is a retract of `T a` by the Dold–Kan correspondence.
(Written by session x0361 for o102; see the helper files.)
-/

theorem Submission.hs304_even_doldkan_exterior_acyclic : ∀ (j p q : ℕ), 2 ≤ p → Subsingleton (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (2 * j + 2)).obj (ModuleCat.of ℚ ℚ))) (ModuleCat.exteriorPower.functor ℚ (p)))).homology (q)) :=
  fun j p q hp =>
    Submission.Obl.hs304_even_doldkan_exterior_acyclic.exteriorPower_gamma_even_acyclic j p q hp
