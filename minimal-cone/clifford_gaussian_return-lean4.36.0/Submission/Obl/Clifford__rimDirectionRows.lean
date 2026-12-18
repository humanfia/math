import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordRim
import Submission.Lib.CliffordRimJets
import Submission.Obl.Clifford__rimDirectionRows.Direction

set_option autoImplicit false

theorem Submission.Clifford.rimDirectionRows :
     ∀ o : Submission.Lib.CliffordGauge.Point, o.2 = 0 →
    ∀ L : Submission.Lib.CliffordRim.Law, Submission.Lib.CliffordRim.Regular L o →
    ∀ M : ℝ, ∃ U ∈ nhds (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n →
    ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Submission.Lib.CliffordGauge.Point, ∀ e : ℝ, (p,e) ∈ U → 0 ≤ p.2 → 0 < e →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) V y) → Submission.Lib.CliffordRimJets.Size 3 V p M → Submission.Lib.CliffordRimJets.Size (n+2) V p K →
    ∀ W : Submission.Lib.CliffordProfile.Profile, (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) W y) → (∀ᶠ y in nhdsWithin p {z : Submission.Lib.CliffordGauge.Point | 0 ≤ z.2}, Submission.Lib.CliffordRim.Law.linear L e t V W y = 0) → Submission.Lib.CliffordRimJets.Remainder L (e^2) t (e • V) W p n C :=
  Submission.Obl.Clifford__rimDirectionRows.Direction.direction
