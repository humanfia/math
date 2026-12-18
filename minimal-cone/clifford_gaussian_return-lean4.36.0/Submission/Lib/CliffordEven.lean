-- Adapted from: here:o001
import Submission.Lib.CliffordAngularProfile
import Submission.Lib.CliffordEven.Factor

/-!
# The signed Gaussian profile from one angular graph

`Seeley.extend` extends a function that is smooth on a closed half-space
of ℝ × ℝ × ℝ to a smooth function on the whole space, and
`Seeley.evenFactorization` writes a smooth function that is even in its first
variable as a smooth function of the square of that variable (Whitney), with two
parameters. `signed_factor` applies it to ambient signed variations.

`profile_of_angular` is the resulting sufficient criterion: a regular smooth odd
angular graph Q = G(r,t) that solves the Gaussian equation at parameter zero on
its strip and has no nonzero smooth odd linearized displacement there gives a
profile that is admissible, transverse, solves the equation and is nondegenerate.
Its hypothesis is the statement of the obligation `Clifford.angularGaussian`,
its conclusion that of `Clifford.gaussianProfile`. No converse is claimed.
-/
open CliffordGaussianReturn
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEven

theorem profile_of_angular (h : ∃ G : Submission.Lib.CliffordAngular.Angular.Function2, ((ContDiff ℝ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ r t : ℝ, G (r,-t) = -G (r,t))) ∧ (0 < Submission.Lib.CliffordAngular.Angular.dt G (0,0) ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 → |G (r,t)| ≤ r - t^2 → 0 < Submission.Lib.CliffordAngular.Angular.gram (Submission.Lib.CliffordAngular.Angular.dt G (r,t)) r t (G (r,t))) ∧ (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet G (r,t)) r t (G (r,t)) = 0)) ∧ (∀ U : Submission.Lib.CliffordAngular.Angular.Function2, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) U ∧ (∀ r t : ℝ, U (r,-t) = -U (r,t))) → (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → deriv (fun a : ℝ => Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet (G + a • U) (r,t)) r t ((G + a • U) (r,t))) 0 = 0) → ∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → U (r,t) = 0)) :
    ∃ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H ∧ Submission.Lib.CliffordReturn.Transverse H ∧ Submission.Lib.CliffordProfile.Solves 0 H ∧ Submission.Lib.CliffordReturn.Nondegenerate H := by
  obtain ⟨G,⟨⟨hs,ho⟩,⟨ht,he⟩,hq⟩,hk⟩ := h
  have hG : Submission.Lib.CliffordStrip.Regular G :=
    ⟨⟨hs,ho⟩,ht,fun z hz hr => he z.1 z.2 hr hz.1 hz.2⟩
  refine ⟨Submission.Lib.CliffordGraph.profile (Submission.Lib.CliffordAngularProfile.change G),
    Submission.Lib.CliffordAngularProfile.solution hG (fun z hz => hq _ _ hz.1 hz.2) ?_ signed_factor⟩
  intro U hU htest z hz
  exact hk U ⟨hU.smooth,hU.odd⟩ (fun r t hr hd => htest (r,t) ⟨hr,hd⟩)
    z.1 z.2 hz.1 hz.2

end Submission.Lib.CliffordEven
