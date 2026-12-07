import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Basic
import Submission.Obl.root_essential_loop_component_classification.Uniqueness
import Submission.Obl.normalized_fatou_coordinates_five.Main
import Submission.Obl.root_essential_loop_component_classification.Flower_Data

/-!
# The flower: escaping points near `z` lie in the repelling petal `Ψ {Re ξ < -R}`

Statement: there is `ε > 0` such that every escaping point `y` with `dist y z < ε` is `Ψ ξ`
for some `ξ` with `Re ξ < -R`.

Suggested route (reusing the accepted obligation o012, whose modules can be imported):
1. Re-run the construction in `Submission.Obl.normalized_fatou_coordinates_five.main_theorem`
   (lemmas `exists_Q`, `taylor_bound`, `G0_approx`, `k_re`, `exists_local_inverse`,
   `inverse_approx`, `fatouHyp_shift`, `FatouHyp.exists_good`, `Good.*`) to obtain, in the
   coordinate `u = kap a z w = -1/(a (w - z))`:
   * the attracting petal: a shifted `petal R₁` (`rho u = Re u + |Im u| > R₁` after the shift
     `u ↦ u - iσ`) on which `G0∘G0` orbits tend to `∞`, i.e. `F`-orbits tend to `z`
     (so it lies in `Kset c`);
   * the repelling data `Pr, φr, χr` for `Gr u = -H(-u)` (`H` = local inverse of `G0`) with
     the absorbing property, injectivity of `φr`, `φr ∘ Gr = conj ∘ φr + 1/2`, and the
     asymptotics `‖φr u - ψ u‖ ≤ M` (`Good.norm_phi_sub_psi_le`, `ψ u = u - b log u`).
   Their union covers a punctured neighbourhood of `z`; escaping points near `z` therefore
   have `u` in the repelling region with `Re (-u) → +∞`, hence `Re φr(-u) → +∞` and
   `y = Ψ₀ (-φr (-u))` where `Ψ₀ ξ = kapInv a z (-(χr (-ξ)))` is o012's repelling
   parametrisation.
2. Uniqueness: `Θ ξ := n - φr (-kap a z (Ψ (ξ - n)))` (any large `n`; independent of `n`
   since `-kap ∘ Ψ (· - n - 1) = Gr (Gr (-kap ∘ Ψ (· - n)))` and `φr ∘ Gr ∘ Gr = φr + 1`;
   the backward orbit `Ψ (ξ - n)` tends to `z` so eventually lies in `Pr` by the absorbing
   property). `Θ` is entire, injective, `Θ (ξ + 1) = Θ ξ + 1`, so by
   `exists_add_const_of_injective_of_add_one`, `Θ ξ = ξ + c₀`. Then `Ψ ξ = Ψ₀ (ξ + c₀)` for
   `Re ξ` very negative, and step 1 gives the claim.

Implementation. `Flower_Data.flower_exists_repData` carries out step 1 and packages the result
as `FlowerRepData` (petal `Pr`, coordinate `φr`, inverse branch `Gr`, covering property).
`Flower_Abstract.flower_of_repData` carries out step 2 directly, without `Ψ₀`: for an escaping
`y` near `z` with `s = -kap a z y ∈ Pr`, the point `ξ = -φr s - c₀` satisfies
`-kap a z (Ψ (ξ - m)) = (Gr ∘ Gr)^[m] s` for large `m` (injectivity of `φr`), and pushing
forward by `F^[m]` gives `Ψ ξ = y`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

theorem flower (hData : DataHyp c z) (hRep : RepHyp c z Ψ R) :
    ∃ ε > 0, ∀ y : ℂ, dist y z < ε → y ∉ Kset c → ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = y := by
  obtain ⟨a, Gr, Pr, φr, hD⟩ := flower_exists_repData hData
  exact flower_of_repData hD hData hRep

end Submission.Obl.root_essential_loop_component_classification
