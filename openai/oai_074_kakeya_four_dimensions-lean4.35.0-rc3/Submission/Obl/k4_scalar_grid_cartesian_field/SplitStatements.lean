-- From this LOT obligation o230, session x0841, commit21977637,
-- Submission/Obl/k4_scalar_grid_cartesian_field/SplitStatements.lean.
import Submission.Obl.k4_scalar_grid_cartesian_field.FieldFromReady

namespace Submission.Obl.k4_scalar_grid_cartesian_field

open MeasureTheory Set Filter MvPolynomial

/- These expanded predicates expose only scalar data and conjunctions. Their
frozen versions in split.json use lambdas and Mathlib types, with no local
structure or definition in their statements. The records are used only by
the checked glue. -/

def coreInput (M : ℕ) (N : ℝ) (Λ : ℝ) (h : ℝ) (a : ℝ) (y₀ : ℝ) (εT : ℝ) (rT : ℝ) (B : ℝ) (L : ℝ) (ξ : ℝ) (δv : ℝ) (δs : ℝ) (ρ : Measure Incidence) (θ : Measure Trajectory) (ν : Measure Trajectory) (π : Measure ℝ) (E : Set Incidence) (S₀ : Set Incidence) (A : Set Trajectory) (G : (Fin 3 → ℤ) → Fin 2 → ℝ) : Prop :=
  (2 ≤ N) ∧
    (1 ≤ Λ) ∧
    (0 < h) ∧
    (h ≤ 1) ∧
    (0 ≤ a) ∧
    (a + h ≤ 1) ∧
    (εT = N ^ (-rT)) ∧
    (0 < ξ) ∧
    (0 < δv) ∧
    (0 < δs) ∧
    (h ^ M ≤ εT) ∧
    (Λ * N ^ (-L) ≤ εT) ∧
    (Λ ^ 2 * N ^ (-1 : ℝ) ≤ εT) ∧
    (Λ ^ 4 * ξ ≤ εT) ∧
    (Λ ^ 2 * δv ≤ ξ) ∧
    (Λ ^ 4 * N ^ (-B) ≤ ξ * h) ∧
    (1 ≤ Λ * δs) ∧
    (δs ≤ 1) ∧
    (IsFiniteMeasure ρ) ∧
    (IsFiniteMeasure θ) ∧
    (SigmaFinite ν) ∧
    (IsProbabilityMeasure π) ∧
    (MeasurableSet E) ∧
    (MeasurableSet S₀) ∧
    (MeasurableSet A) ∧
    (S₀ ⊆ E) ∧
    (S₀ ⊆ {p | p.1 ∈ A ∧ p.2 ∈ Icc a (a + h)}) ∧
    (0 < ρ S₀) ∧
    (ρ.restrict S₀ ≤ ENNReal.ofReal Λ • ν.prod volume) ∧
    (ENNReal.ofReal h * ν A ≤ ENNReal.ofReal Λ * ρ S₀) ∧
    ((θ.prod volume).restrict E ≤ ENNReal.ofReal Λ • ρ.restrict E) ∧
    (ρ.restrict E ≤ ENNReal.ofReal Λ • (θ.prod volume).restrict E) ∧
    (∀ l ∈ A, ∀ e, |l.2 e| ≤ Λ) ∧
    (∀ l ∈ A, ∀ t ∈ Icc a (a + h), |scalarY l t - y₀| ≤ Λ * h) ∧
    (∀ l ∈ A, ∀ l' ∈ A, ∀ t ∈ Icc a (a + h), ∀ t' ∈ Icc a (a + h),
    |scalarX l t - scalarX l' t'| ≤ Λ * N ^ (-1 : ℝ) +
      Λ / h * (|t - t'| + |scalarY l t - scalarY l' t'|)) ∧
    (∀ p ∈ E, (∀ e, |G (physCube N B p) e| ≤ Λ) ∧
    |p.1.2 3 + 2 * p.2 * p.1.2 4 - G (physCube N B p) 0 -
      G (physCube N B p) 1 * p.1.2 1| ≤ Λ * N ^ (-L)) ∧
    (∀ q : Fin 3 → ℤ, ({w : Fin 2 → ℤ | ρ.restrict E
    {p | physCube N rT p = q ∧ rowBin N rT (G (physCube N B p)) = w} ≠ 0}.ncard : ℝ) ≤ Λ) ∧
    (∀ (q : Fin 3 → ℤ) (c : ℤ),
    16 * ρ.restrict S₀ {p | physCube N B p = q ∧ ⌊p.1.2 1 / δs⌋ = c} ≤
      ρ.restrict S₀ {p | physCube N B p = q}) ∧
    (∀ (q : Fin 3 → ℤ) (c : ℤ),
    ρ.restrict S₀ {p | physCube N B p = q ∧ ⌊p.1.2 1 / δv⌋ = c} ≤
      ENNReal.ofReal Λ * ρ.restrict S₀ {p | physCube N B p = q} * π {w | ⌊w / δv⌋ = c}) ∧
    (∀ p ∈ S₀, ∃ P : Fin 2 → Polynomial ℝ,
    (∀ e, (P e).natDegree ≤ M ∧ ∀ i, |(P e).coeff i| ≤ Λ) ∧
    (∀ e, |G (physCube N B p) e - (P e).eval p.2| ≤ h ^ M) ∧
    ENNReal.ofReal (h / Λ) ≤ volume {t | (p.1, t) ∈ E ∧ t ∈ Icc a (a + h) ∧
      ∀ e, |G (physCube N B (p.1, t)) e - (P e).eval t| ≤ h ^ M}) ∧
    (∀ c : Fin 2 → ℤ, ρ.restrict S₀
    {p | ∀ e, ⌊normalizedBase h ![a, y₀] p e / ξ⌋ = c e} ≤
      ENNReal.ofReal (Λ * ξ ^ 2) * ρ S₀)

def readyInput (data : Data) (k M : ℕ) (Λ B R : ℝ) : Prop :=
  ∃ (i : Fin (data.n k 1)) (cN : ℝ) (cΛ : ℝ) (ch : ℝ) (ca : ℝ) (cy₀ : ℝ) (cεT : ℝ) (crT : ℝ) (cB : ℝ) (cL : ℝ) (cξ : ℝ) (cδv : ℝ) (cδs : ℝ) (cρ : Measure Incidence) (cθ : Measure Trajectory) (cν : Measure Trajectory) (cπ : Measure ℝ) (cE : Set Incidence) (cS₀ : Set Incidence) (cA : Set Trajectory) (cG : (Fin 3 → ℤ) → Fin 2 → ℝ),
    coreInput M cN cΛ ch ca cy₀ cεT crT cB cL cξ cδv cδs cρ cθ cν cπ cE cS₀ cA cG ∧
    (cN = data.N k) ∧
    (cΛ = Λ) ∧
    (cρ = data.ρ k (data.γ k 1 i)) ∧
    (cν = data.ν k (data.γ k 1 i)) ∧
    (cπ = data.π k (data.γ k 1 i)) ∧
    (ch = packetLength data k) ∧
    ((![ca, cy₀] : Fin 2 → ℝ) = originalOrigin data k i) ∧
    (cB = B) ∧
    (cεT = data.N k ^ (-1 : ℝ) * packetLength data k ^ (-(3 : ℝ) / 4)) ∧
    (cεT ≤ data.N k ^ (-(1 : ℝ) / 8)) ∧
    (cν cA = data.ν k (data.γ k 1 i) (data.A k 1 i)) ∧
    (cA ⊆ data.A k 1 i) ∧
    (data.K k ≤ Λ) ∧
    (∀ q : Fin 2 → ℤ, cρ.restrict cS₀
    {p | (fun e : Fin 2 => (⌊normalizedBase (packetLength data k) (originalOrigin data k i) p e /
      data.N k ^ (-10 : ℝ)⌋ : ℤ)) = q} ≤
      ENNReal.ofReal ((Λ * packetLength data k) * data.N k ^ (-20 : ℝ)) *
        data.ν k (data.γ k 1 i) (data.A k 1 i)) ∧
    ∃ (fine_cells : Finset (Fin 3 → ℤ)),
    (∀ᵐ p ∂cρ.restrict cS₀, physCube (data.N k) B p ∈ fine_cells) ∧
    (ENNReal.ofReal ((data.N k ^ (-B)) ^ (2 + data.d)) * fine_cells.card ≤
    ENNReal.ofReal Λ * (ENNReal.ofReal (packetLength data k) *
      data.ν k (data.γ k 1 i) (data.A k 1 i))) ∧
    (∀ r : ℝ, R⁻¹ ≤ r → r ≤ R → ∀ (q : Fin 3 → ℤ) (c : ℤ),
    cρ.restrict cS₀ {p | physCube (data.N k) B p = q ∧
      p.1.2 1 ∈ vel data k r c} ≤
      ENNReal.ofReal (Λ * (data.N k ^ (-B)) ^ (2 + data.d)) *
        data.π k (data.γ k 1 i) (vel data k r c)) ∧
    (∀ r : ℝ, R⁻¹ ≤ r → r ≤ R → ∀ c : ℤ,
    data.π k (data.γ k 1 i) (vel data k r c) ≤ ENNReal.ofReal (Λ * data.N k ^ (-data.S * r))) ∧
    (∀ w : ℝ,
    data.N k ^ (-1 : ℝ) * packetLength data k ^ ((1 : ℝ) / 8) ≤ w →
    w ≤ data.N k ^ (-1 : ℝ) →
    (activeCodes (cρ.restrict cS₀) (fun p =>
      ((fun e : Fin 2 => (⌊normalizedBase (packetLength data k) (originalOrigin data k i) p e /
        data.N k ^ (-10 : ℝ)⌋ : ℤ)), (⌊scalarX p.1 p.2 / w⌋ : ℤ)))).Finite ∧
    ((activeCodes (cρ.restrict cS₀) (fun p =>
      ((fun e : Fin 2 => (⌊normalizedBase (packetLength data k) (originalOrigin data k i) p e /
        data.N k ^ (-10 : ℝ)⌋ : ℤ)), (⌊scalarX p.1 p.2 / w⌋ : ℤ)))).ncard : ℝ) ≤
      Λ * data.N k ^ (20 : ℝ) * (data.N k ^ (-1 : ℝ) / w) ^ data.d)

theorem ready_of_input {data : Data} {k M : ℕ} {Λ B R : ℝ}
    (ho : ∀ i : Fin (data.n k 1), OriginalPacketFacts data k i)
    (h : readyInput data k M Λ B R) : Nonempty (ReadyPacket data k M Λ B R) := by
  rcases h with ⟨i, cN, cΛ, ch, ca, cy₀, cεT, crT, cB, cL, cξ, cδv, cδs, cρ, cθ, cν, cπ, cE, cS₀, cA, cG, hc, r_original_N, r_original_Λ, r_original_ρ, r_original_ν, r_original_π, r_original_h, r_original_origin, r_original_B, r_original_error, r_error_bound, r_original_prior, r_assignment_subset, r_original_budget, r_base_ceiling, fine_cells, r_fine_cover, r_fine_budget, r_original_joint_cap, r_angular_cap, r_joint_support⟩
  rcases hc with ⟨h_hN, h_hΛ, h_hh, h_hh_one, h_ha, h_ha_one, h_hεT, h_hξ, h_hδv, h_hδs, h_fit_precision, h_graph_precision, h_layer_precision, h_base_precision, h_velocity_precision, h_fine_precision, h_separation_budget, h_separation_small, h_finite_ρ, h_finite_θ, h_sigma_ν, h_probability_π, h_measurable_E, h_measurable_S₀, h_measurable_A, h_subset_E, h_subset_packet, h_positive_mass, h_original_density, h_original_mass, h_lower_graph_density, h_upper_graph_density, h_coefficient_bound, h_base_bound, h_hidden_layer, h_graph_bound, h_coarse_lists, h_separation, h_palette, h_qualified, h_base_ceiling⟩
  exact ⟨{
    i := i
    core := {
      N := cN
      Λ := cΛ
      h := ch
      a := ca
      y₀ := cy₀
      εT := cεT
      rT := crT
      B := cB
      L := cL
      ξ := cξ
      δv := cδv
      δs := cδs
      ρ := cρ
      θ := cθ
      ν := cν
      π := cπ
      E := cE
      S₀ := cS₀
      A := cA
      G := cG
      hN := h_hN
      hΛ := h_hΛ
      hh := h_hh
      hh_one := h_hh_one
      ha := h_ha
      ha_one := h_ha_one
      hεT := h_hεT
      hξ := h_hξ
      hδv := h_hδv
      hδs := h_hδs
      fit_precision := h_fit_precision
      graph_precision := h_graph_precision
      layer_precision := h_layer_precision
      base_precision := h_base_precision
      velocity_precision := h_velocity_precision
      fine_precision := h_fine_precision
      separation_budget := h_separation_budget
      separation_small := h_separation_small
      finite_ρ := h_finite_ρ
      finite_θ := h_finite_θ
      sigma_ν := h_sigma_ν
      probability_π := h_probability_π
      measurable_E := h_measurable_E
      measurable_S₀ := h_measurable_S₀
      measurable_A := h_measurable_A
      subset_E := h_subset_E
      subset_packet := h_subset_packet
      positive_mass := h_positive_mass
      original_density := h_original_density
      original_mass := h_original_mass
      lower_graph_density := h_lower_graph_density
      upper_graph_density := h_upper_graph_density
      coefficient_bound := h_coefficient_bound
      base_bound := h_base_bound
      hidden_layer := h_hidden_layer
      graph_bound := h_graph_bound
      coarse_lists := h_coarse_lists
      separation := h_separation
      palette := h_palette
      qualified := h_qualified
      base_ceiling := h_base_ceiling
    }
    original := ho i
    original_N := r_original_N
    original_Λ := r_original_Λ
    original_ρ := r_original_ρ
    original_ν := r_original_ν
    original_π := r_original_π
    original_h := r_original_h
    original_origin := r_original_origin
    original_B := r_original_B
    original_error := r_original_error
    error_bound := r_error_bound
    original_prior := r_original_prior
    assignment_subset := r_assignment_subset
    original_budget := r_original_budget
    base_ceiling := r_base_ceiling
    fine_cells := fine_cells
    fine_cover := r_fine_cover
    fine_budget := r_fine_budget
    original_joint_cap := r_original_joint_cap
    angular_cap := r_angular_cap
    joint_support := r_joint_support
  }⟩

theorem input_of_ready {data : Data} {k M : ℕ} {Λ B R : ℝ}
    (p : ReadyPacket data k M Λ B R) : readyInput data k M Λ B R := by
  exact ⟨p.i, p.core.N, p.core.Λ, p.core.h, p.core.a, p.core.y₀, p.core.εT, p.core.rT, p.core.B, p.core.L, p.core.ξ, p.core.δv, p.core.δs, p.core.ρ, p.core.θ, p.core.ν, p.core.π, p.core.E, p.core.S₀, p.core.A, p.core.G, ⟨p.core.hN, p.core.hΛ, p.core.hh, p.core.hh_one, p.core.ha, p.core.ha_one, p.core.hεT, p.core.hξ, p.core.hδv, p.core.hδs, p.core.fit_precision, p.core.graph_precision, p.core.layer_precision, p.core.base_precision, p.core.velocity_precision, p.core.fine_precision, p.core.separation_budget, p.core.separation_small, p.core.finite_ρ, p.core.finite_θ, p.core.sigma_ν, p.core.probability_π, p.core.measurable_E, p.core.measurable_S₀, p.core.measurable_A, p.core.subset_E, p.core.subset_packet, p.core.positive_mass, p.core.original_density, p.core.original_mass, p.core.lower_graph_density, p.core.upper_graph_density, p.core.coefficient_bound, p.core.base_bound, p.core.hidden_layer, p.core.graph_bound, p.core.coarse_lists, p.core.separation, p.core.palette, p.core.qualified, p.core.base_ceiling⟩, p.original_N, p.original_Λ, p.original_ρ, p.original_ν, p.original_π, p.original_h, p.original_origin, p.original_B, p.original_error, p.error_bound, p.original_prior, p.assignment_subset, p.original_budget, p.base_ceiling, p.fine_cells, p.fine_cover, p.fine_budget, p.original_joint_cap, p.angular_cap, p.joint_support⟩

noncomputable def preparationStatement (data : Data) : Prop :=
  baseHyp data → capHyp data → packetHyp data →
  ∀ (H₀ : ℕ → ℝ)
    (θ : (k : ℕ) → Fin (data.W k) → MeasureTheory.Measure (ℕ × (Fin 5 → ℝ)))
    (E₀ : (k : ℕ) → Fin (data.W k) → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)),
  prepData data H₀ θ E₀ → qualOracle data E₀ →
  ∃ (M : ℕ) (Λ : ℕ → ℝ) (B : ℝ), 2 ≤ M ∧ subpower data Λ ∧ 20 ≤ B ∧
    ∀ R : ℝ, 1 < R → ∀ᶠ k in Filter.atTop, readyInput data k M (Λ k) B R

theorem field_of_preparation_and_core
    (hc : ∀ M : ℕ, 2 ≤ M → CartesianCoreStatement M)
    (hp : MultilinearKakeya → ∀ data : Data, scaleHyp data → preparationStatement data) :
    MultilinearKakeya → ∀ data : Data, scaleHyp data → FieldTheorem data := by
  intro hmk data hs hb hcap hpacket H₀ θ E₀ hprep hqual
  obtain ⟨M, Λ, B, hM, hΛ, hB, hready⟩ := hp hmk data hs hb hcap hpacket H₀ θ E₀ hprep hqual
  apply field_of_ready_packets data hs M (hc M hM) Λ hΛ B hB
  intro R hR
  filter_upwards [hready R hR, original_packet_facts_eventually data hs hb hpacket] with k hk ho
  exact ready_of_input ho hk

end Submission.Obl.k4_scalar_grid_cartesian_field
