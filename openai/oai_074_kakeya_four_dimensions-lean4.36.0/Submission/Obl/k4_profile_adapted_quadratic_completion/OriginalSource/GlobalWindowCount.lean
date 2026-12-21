import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GlobalBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoarseWindowCount

/-!
The large-amplitude endpoint of the original band count uses the actual
WORLD quadratic's global depth-zero support. Its bound is independent of
every class-window center and radius, including windows larger than one.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

theorem actual_original_zero_depth_cardinality {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (j : ℕ) (τ : ℝ) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hω : 0 < d.ω k w)
    (hfloor : ∀ b ∈ Q, ENNReal.ofReal θ *
      originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (region : Set Base) (hregion : MeasurableSet region)
    (hvolume : volume region ≤ ENNReal.ofReal (C * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3))
    (hgood : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b), basePoint z ∈ region ∧
      d.g k w 0 (observation (d.B k w) 1 z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) :
    (Q.card : ℝ) ≤ (64 * p.κ ^ 2 * (d.K k) ^ 2 * C / θ) *
      d.N k ^ (d.f (p.r j) - d.f 0 + τ + 2 * δ₀ * d.L) := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hq : 0 < ((2 : ℝ) ^ p.T j)⁻¹ := by positivity
  have hC' : 0 ≤ (64 * (d.K k) ^ 2) * C := by positivity
  have hlow := original_reference_card_lower hp hN j w Q hlevel hworld
  have hcap := actual_original_zero_depth_mass_cap hd k w τ
    (ρ.restrict (⋃ b ∈ Q, events b)) (Measure.restrict_le_self.trans hρ) region hregion hgood
  rw [Measure.restrict_apply_univ] at hcap
  have hfloorSum : ENNReal.ofReal θ *
      (∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) ≤
        ENNReal.ofReal p.κ * ρ (⋃ b ∈ Q, events b) := by
    calc
      _ = ∑ b ∈ Q, ENNReal.ofReal θ * originalReference p (d.ω k) (d.ν k) b := Finset.mul_sum ..
      _ ≤ ∑ b ∈ Q, ρ (events b) := Finset.sum_le_sum (fun b hb => hfloor b hb)
      _ ≤ _ := sum_marked_original_events_le hp j w ρ Q events hlevel hworld hevents hsub
  have hfiber : ENNReal.ofReal (64 * (d.K k) ^ 2) *
      ENNReal.ofReal (C * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3) =
        ENNReal.ofReal (((64 * (d.K k) ^ 2) * C) * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hfinal : (Q.card : ℝ) ≤ (p.κ ^ 2 * ((64 * (d.K k) ^ 2) * C) / θ) *
      d.N k ^ (d.f (p.r j) - d.f 0 + τ + 2 * (δ₀ * d.L)) := by
    apply count_of_weighted_capacity (fine := d.f (p.r j)) (coarse := d.f 0)
      (τ := τ) (error := δ₀ * d.L) (count := Q.card) hN0 hκ hθ hω hq hC'
    calc
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal p.κ *
          ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := by
        simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal θ)) hlow
      _ = ENNReal.ofReal p.κ * (ENNReal.ofReal θ *
          ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := by ring
      _ ≤ ENNReal.ofReal p.κ * (ENNReal.ofReal p.κ * ρ (⋃ b ∈ Q, events b)) :=
        mul_le_mul' le_rfl hfloorSum
      _ ≤ ENNReal.ofReal p.κ * (ENNReal.ofReal p.κ *
          (((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) *
            ENNReal.ofReal (64 * (d.K k) ^ 2)) * volume region)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hcap)
      _ = (ENNReal.ofReal p.κ) ^ 2 *
          ((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) *
            (ENNReal.ofReal (64 * (d.K k) ^ 2) * volume region)) := by ring
      _ ≤ (ENNReal.ofReal p.κ) ^ 2 *
          ((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) *
            (ENNReal.ofReal (64 * (d.K k) ^ 2) *
              ENNReal.ofReal (C * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hvolume))
      _ = _ := by rw [hfiber]
  convert hfinal using 1 <;> congr 1 <;> ring

theorem actual_original_coarse_cell_zero_depth_cardinality {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (parent : Fin p.C) (j : ℕ) (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ = originalClockLength p parent)
    (code : Fin 3 → ℤ) {K : ℝ} (hK : 0 ≤ K) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hanchors : ∀ b ∈ Q, ∃ z ∈ p.packet b, z.1 ∈ p.assigned parent ∧
      ‖planarVelocity z.1‖ ≤ K ∧ ∀ i : Fin 3,
        ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i)
    {θ : ℝ} (hθ : 0 < θ) (hω : 0 < d.ω k w)
    (hfloor : ∀ b ∈ Q, ENNReal.ofReal θ *
      originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (hprofile : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
      d.g k w 0 (observation (d.B k w) 1 z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) :
    (Q.card : ℝ) ≤
      (64 * p.κ ^ 2 * (d.K k) ^ 2 * originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K / θ) *
        d.N k ^ (d.f (p.r j) - d.f 0 + τ + 2 * δ₀ * d.L) := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  let F := originalPlankFrame p parent
  let A := originalCoarseCellRadius (d.N k) δ₀ d.L p.κ K
  let region := F.obsBase ⁻¹' nativeCellBox D code A
  have hregion : MeasurableSet region :=
    (nativeCellBox_measurable D code A).preimage F.measurable_obsBase
  have hvolume := original_parent_coarse_region_volume hp hN parent D hD hclock code hK
  have hC : 0 ≤ originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K := by
    dsimp [originalCoarseCellVolumeFactor, originalCoarseCellRadius]
    positivity
  apply actual_original_zero_depth_cardinality hd k w hp j τ ρ hρ Q events
    hlevel hworld hevents hsub hθ hC hω hfloor region hregion hvolume
  have hU : MeasurableSet (⋃ b ∈ Q, events b) :=
    MeasurableSet.biUnion Q.countable_toSet hevents
  filter_upwards [ae_restrict_mem hU, hprofile] with z hz hprof
  obtain ⟨b, hb, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨anchor, hanchor, hparent, hvel, hcode⟩ := hanchors b hb
  have hclock' : (D : ℝ) * originalClockLength p b = originalClockLength p parent := by
    simpa only [originalClockLength, hlevel b hb] using hclock
  have hzp := hp.counted_support b z (hsub b hb hz)
  have hreg : basePoint z ∈ region := original_packet_in_parent_coarse_cell hp hN
    parent b D hD hclock' code anchor hanchor hparent hvel hcode z ⟨hzp.2.1, hzp.2.2.1⟩
  exact ⟨hreg, hprof⟩

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
