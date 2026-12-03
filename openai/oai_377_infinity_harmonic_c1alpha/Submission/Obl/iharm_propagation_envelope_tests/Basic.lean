import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_fit_compactness.ParameterBounds

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def Penv (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))

noncomputable def Menv (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))

def Growth (f : E × ℝ → ℝ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ),
    ‖x‖ ≤ K → |t| ≤ K → |f (x, t)| ≤ G * K * (1 + Real.log K) ^ 2

/-- Subquadratic growth uniformly on bounded time sets in the time domain. -/
def Subquadratic (f : E × ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (x : E) (t : ℝ), t ∈ I → |t| ≤ B → |f (x, t)| ≤ ε * ‖x‖ ^ 2 + A

/-- Every fit at a fixed radius has bounded parameters in a fixed box. -/
theorem fit_parameters_bounded {C : ℝ} {v : E × ℝ → ℝ}
    (hC : 0 ≤ C) (hg : Growth v) :
    ∀ B r : ℝ, 0 < r → ∃ Γ : ℝ, ∀ z : E × ℝ,
      ‖z.1‖ ≤ B → |z.2| ≤ B → ∀ (p : E) (a : ℝ),
      iharm_fit_compactness.Fit C v z.1 z.2 r p a → ‖p‖ ≤ Γ ∧ |a| ≤ Γ := by
  obtain ⟨G, hG, hg⟩ := hg
  intro B r hr
  let K : ℝ := 2 + |B| + r
  have hK : 2 ≤ K := by dsimp [K]; linarith [abs_nonneg B]
  let M : ℝ := G * K * (1 + Real.log K) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨2 * (C + 2 * M / r) + 2 * (C + 2 * M / r) ^ 2 + 1, ?_⟩
  intro z hz ht p a hp
  have hb : ‖p‖ + |a| ≤ 2 * (C + 2 * M / r) + 2 * (C + 2 * M / r) ^ 2 + 1 := by
    apply hp.parameter_bound_of_box hC hM hr
    intro u l hu hl
    apply hg K hK
    · calc
        ‖z.1 + u‖ ≤ ‖z.1‖ + ‖u‖ := norm_add_le _ _
        _ ≤ K := by dsimp [K]; linarith [le_abs_self B]
    · calc
        |z.2 + l| ≤ |z.2| + |l| := abs_add_le _ _
        _ ≤ K := by dsimp [K]; linarith [le_abs_self B]
  constructor
  · linarith [abs_nonneg a]
  · linarith [norm_nonneg p]

/-- The initial mixed slope is the average of the two supplied slope limits. -/
theorem mixed_slope_tendsto {P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ}
    {v W : E × ℝ → ℝ} {J : ℝ → E × ℝ → ℝ} {H : ℝ}
    (hcontact : W (0, 1) = v (0, 1))
    (hp : Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r)
      (𝓝[>] 0) (𝓝 H))
    (hm : Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r)
      (𝓝[>] 0) (𝓝 H))
    (hJ : ∀ ε z, J ε z = (P ε W z - M ε v z) / (2 * ε)) :
    Tendsto (fun ε : ℝ => J ε (0, 1)) (𝓝[>] 0) (𝓝 H) := by
  have hh := (hp.add hm).div_const 2
  have he (r : ℝ) : J r (0, 1) =
      (((P r W (0, 1) - W (0, 1)) / r) +
        ((v (0, 1) - M r v (0, 1)) / r)) / 2 := by
    rw [hJ, hcontact]
    ring
  simpa only [he, add_self_div_two] using hh

end Submission.Obl.iharm_propagation_envelope_tests
