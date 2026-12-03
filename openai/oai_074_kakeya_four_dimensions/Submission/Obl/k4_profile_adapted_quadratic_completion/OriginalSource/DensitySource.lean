/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/DensitySource.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/DensitySource.lean.
   Original-law support and reference floors are retained before any group selection. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourcePreparation
import Submission.Lib.K4ScalarCoreTools.Finalization.ListMultiplicity
import Submission.Obl.k4_balanced_native_packet_transport.UWE.DensityPreparedLaw

/-! Fixed-grid density deletion on the actual tagged original atlas source. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

abbrev ProblemData := Submission.Obl.k4_balanced_native_packet_transport.UWE.Problem

theorem problemData_valid_iff (d : ProblemData) (S η : ℝ) :
    d.Valid S η ↔ Problem d.N d.K d.L d.d S η d.W d.ω d.ν d.E d.P d.B d.f d.g d.G :=
  Iff.rfl

def AtlasData.worldEvent {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (V : Fin W → Set Incidence) : Set (Fin a.n × Incidence) :=
  {z | z.2 ∈ V (p.world (a.original z.1))}

theorem AtlasData.worldEvent_measurable {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (V : Fin W → Set Incidence) (hV : ∀ w, MeasurableSet (V w)) :
    MeasurableSet (a.worldEvent V) := by
  have heq : a.worldEvent V = ⋃ b, {b} ×ˢ V (p.world (a.original b)) := by
    ext z
    simp only [worldEvent, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · exact fun hz => ⟨z.1, rfl, hz⟩
    · rintro ⟨b, hb, hz⟩
      simpa only [hb] using hz
  rw [heq]
  exact MeasurableSet.iUnion (fun b => (measurableSet_singleton b).prod (hV _))

section Source

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include ha in
theorem AtlasData.Valid.source_bad_mass
    (hH : ∀ w, MeasurableSet (H w))
    (Bad : Fin W → Set Incidence) (hBad : ∀ w, MeasurableSet (Bad w)) :
    a.originalSourceLaw ω ν H {z | z.2 ∈ Bad (p.world (a.original z.1))} ≤
      ENNReal.ofReal (Nk ^ α) *
        ∑ w, ENNReal.ofReal (ω w) * (((ν w).prod volume).restrict (E w)) (Bad w) := by
  classical
  let C : Fin W → Fin a.n → Set Incidence := fun w b =>
    if p.world (a.original b) = w then a.counted b ∩ H w else ∅
  have hC (w : Fin W) (b : Fin a.n) : MeasurableSet (C w b) := by
    dsimp only [C]
    split_ifs
    · exact (ha.counted_measurable b).inter (hH w)
    · exact MeasurableSet.empty
  have hCE (w : Fin W) (b : Fin a.n) : C w b ⊆ E w := by
    intro z hz
    dsimp only [C] at hz
    split_ifs at hz with hw
    · have hc := (ha.2.2.2.2.2.2.2.2.1 b).2.1
      have hsup := hc.2.2.2.2.2.2.2.2.2.2.1 z hz.1
      simpa only [hw] using hsup.1
    · exact False.elim hz
  have hknown (w : Fin W) (b : Fin a.n) :
      ∀ᵐ z ∂(((ν w).prod volume).restrict (E w)).restrict (C w b),
        b ∈ a.lists w (observation (B w) (delta Nk L) z) := by
    filter_upwards [ae_restrict_mem (hC w b)] with z hz
    dsimp only [C] at hz
    split_ifs at hz with hw
    · have hc := (ha.2.2.2.2.2.2.2.2.1 b).2.1
      have hh := hc.2.2.2.2.2.2.2.2.2.2.2 z hz.1
      simpa only [hw] using hh
    · exact False.elim hz
  have hcard (w : Fin W) (z : Incidence) :
      ((a.lists w (observation (B w) (delta Nk L) z)).card : ENNReal) ≤
        ENNReal.ofReal (Nk ^ α) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (ha.2.2.2.2.2.2.2.1 w _)
  have hsum (w : Fin W) :
      (∑ b, (((ν w).prod volume).restrict (E w)).restrict (C w b)) ≤
        ENNReal.ofReal (Nk ^ α) • ((ν w).prod volume).restrict (E w) :=
    Submission.Lib.K4ScalarCoreTools.Finalization.sum_restrict_le_smul_of_list
      _ (C w) (hC w) (fun z => a.lists w (observation (B w) (delta Nk L) z))
      (hknown w) _ (hcard w)
  have hbound (w : Fin W) :
      (∑ b, ((ν w).prod volume) (C w b ∩ Bad w)) ≤
        ENNReal.ofReal (Nk ^ α) * (((ν w).prod volume).restrict (E w)) (Bad w) := by
    have hh := hsum w (Bad w)
    rw [Measure.smul_apply, smul_eq_mul] at hh
    rw [Measure.coe_finsetSum] at hh
    have heq (b : Fin a.n) : Bad w ∩ C w b ∩ E w = C w b ∩ Bad w := by
      exact Set.ext (fun z => by
        constructor
        · exact fun hz => ⟨hz.1.2, hz.1.1⟩
        · exact fun hz => ⟨⟨hz.2,hz.1⟩,hCE w b hz.1⟩)
    simpa only [Finset.sum_apply, Measure.restrict_apply (hBad w),
      Measure.restrict_apply ((hBad w).inter (hC w _)), heq] using hh
  have hmeas : MeasurableSet {z : Fin a.n × Incidence |
      z.2 ∈ Bad (p.world (a.original z.1))} := by
    have heq : {z : Fin a.n × Incidence | z.2 ∈ Bad (p.world (a.original z.1))} =
        ⋃ b, {b} ×ˢ Bad (p.world (a.original b)) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      constructor
      · exact fun hz => ⟨z.1, rfl, hz⟩
      · rintro ⟨b, hb, hz⟩
        simpa only [hb] using hz
    rw [heq]
    exact MeasurableSet.iUnion (fun b => (measurableSet_singleton b).prod (hBad _))
  have hsource :
      a.originalSourceLaw ω ν H {z | z.2 ∈ Bad (p.world (a.original z.1))} =
        ∑ w, ENNReal.ofReal (ω w) * ∑ b, ((ν w).prod volume) (C w b ∩ Bad w) := by
    unfold AtlasData.originalSourceLaw
    rw [Measure.sum_apply _ hmeas, tsum_fintype]
    have hterm (b : Fin a.n) :
        (ENNReal.ofReal (ω (p.world (a.original b))) •
          Measure.map (fun z : Incidence => (b,z))
            (((ν (p.world (a.original b))).prod volume).restrict
              (a.counted b ∩ H (p.world (a.original b)))))
            {z | z.2 ∈ Bad (p.world (a.original z.1))} =
        ∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (C w b ∩ Bad w) := by
      have hmap : Measurable (fun z : Incidence => (b,z)) := measurable_const.prodMk measurable_id
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmap hmeas]
      change ENNReal.ofReal (ω (p.world (a.original b))) *
        (((ν (p.world (a.original b))).prod volume).restrict
          (a.counted b ∩ H (p.world (a.original b)))) (Bad (p.world (a.original b))) = _
      rw [Measure.restrict_apply (hBad _)]
      have heq : (∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (C w b ∩ Bad w)) =
          ENNReal.ofReal (ω (p.world (a.original b))) *
            ((ν (p.world (a.original b))).prod volume)
              ((a.counted b ∩ H (p.world (a.original b))) ∩ Bad (p.world (a.original b))) := by
        calc
          _ = ENNReal.ofReal (ω (p.world (a.original b))) *
              ((ν (p.world (a.original b))).prod volume)
                (C (p.world (a.original b)) b ∩ Bad (p.world (a.original b))) := by
            apply Finset.sum_eq_single (p.world (a.original b))
            · intro w _ hw
              simp [C, Ne.symm hw]
            · simp
          _ = _ := by simp only [C, ite_eq_left rfl]
      rw [heq]
      congr 2
      ac_rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
  rw [hsource, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  calc
    _ ≤ ENNReal.ofReal (ω w) *
        (ENNReal.ofReal (Nk ^ α) * (((ν w).prod volume).restrict (E w)) (Bad w)) :=
      mul_le_mul' le_rfl (hbound w)
    _ = _ := by ac_rfl

end Source

/-- The remaining quarter of the source floor pays for completing references
after the density masks have been removed. -/
def densityFloorCutoff (Nk κ α : ℝ) (m : ℕ) : ENNReal :=
  ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 64) /
    (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ))

section JointPreparation

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
/-- Delete an actual original-world exception before applying simultaneous
full-reference floors. Both properties hold for the same retained law. -/
theorem exists_prepared_original_source_avoiding (hNk : 0 < Nk) (hm : 0 < m)
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1)
    (hH : ∀ w, MeasurableSet (H w))
    (Bad : Fin W → Set Incidence) (hBad : ∀ w, MeasurableSet (Bad w))
    (hcost : ENNReal.ofReal (Nk ^ α) *
        (∑ w, ENNReal.ofReal (ω w) * (((ν w).prod volume).restrict (E w)) (Bad w)) ≤
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64)) :
    ∃ ρ : Measure (Fin a.n × Incidence),
      ρ ≤ (a.originalSourceLaw ω ν H).restrict (a.worldEvent Bad)ᶜ ∧
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) ≤ ρ univ ∧
      (∀ᵐ z ∂ρ, z.2 ∈ a.counted z.1 ∩ H (p.world (a.original z.1)) ∧
        z.2 ∉ Bad (p.world (a.original z.1))) ∧
      ∀ z : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α),
        ρ (originalPairEvent z) = 0 ∨
        densityFloorCutoff Nk p.κ α m * originalReference p ω ν z.1 ≤
          ρ (originalPairEvent z) := by
  let μ := a.originalSourceLaw ω ν H
  let Good := (a.worldEvent Bad)ᶜ
  have hbad := a.worldEvent_measurable Bad hBad
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hbudget0 : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ 0 := by
    apply ne_of_gt
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hbudgetTop : ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfloorcost : densityFloorCutoff Nk p.κ α m *
      (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) =
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) :=
    ENNReal.div_mul_cancel hbudget0 hbudgetTop
  obtain ⟨ρ, hρ, hmass, hfloor⟩ := exists_complete_original_floors hp ha hNk.le hν hω hω1
    (μ.restrict Good) (densityFloorCutoff Nk p.κ α m)
  rw [hfloorcost] at hmass
  have hdrop : μ univ ≤ (μ.restrict Good) univ +
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 64) := by
    rw [Measure.restrict_apply_univ]
    calc
      μ univ = μ Good + μ (a.worldEvent Bad) := by
        simpa only [Good, add_comm] using (measure_add_measure_compl hbad).symm
      _ ≤ _ := add_le_add le_rfl ((ha.source_bad_mass hH Bad hBad).trans hcost)
  have hsource : ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) +
      ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) ≤ μ univ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    convert ha.originalSourceLaw_mass using 1
    congr 1
    ring
  have hchain : μ univ ≤ ρ univ + ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 32) := by
    apply hdrop.trans
    apply (add_le_add hmass le_rfl).trans
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    convert le_rfl using 1
    congr 2
    ring
  refine ⟨ρ, hρ,
    ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsource.trans hchain), ?_, hfloor⟩
  have hsupp := (ae_mono (hρ.trans Measure.restrict_le_self))
    (ha.originalSourceLaw_supported hH)
  have hgood := (ae_mono hρ) (ae_restrict_mem hbad.compl)
  filter_upwards [hsupp, hgood] with z hz hg
  exact ⟨hz, hg⟩

end JointPreparation

/-- Quantitative room for density deletion, uniformly over the path slack. -/
theorem density_loss_power_budget {N c α κ : ℝ} (hN : 1 ≤ N) (hc : 0 < c)
    (hα : α ≤ c / 8) (hκ : 0 < κ) (hκN : κ ≤ N ^ (c / 8))
    (hlarge : 64 ≤ N ^ (c / 2)) :
    ENNReal.ofReal (N ^ α) * ENNReal.ofReal (N ^ (-c)) ≤
      ENNReal.ofReal (N ^ (-α) * κ⁻¹ / 64) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hreal : 64 * κ * (N ^ α * N ^ (-c)) ≤ N ^ (-α) := by
    calc
      _ ≤ N ^ (c / 2) * N ^ (c / 8) * (N ^ α * N ^ (-c)) := by
        gcongr
      _ = N ^ (c / 2 + c / 8 + α - c) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have heq : N ^ (-α) * κ⁻¹ / 64 = N ^ (-α) / (64 * κ) := by ring
  rw [heq]
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hreal])

/-- The finite density grid is fixed before its exceptional exponent and
the admissible atlas/path tolerances are chosen. -/
theorem eventual_density_mask_budget {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    (R U : Finset ℝ) (hR : ∀ r ∈ R, 0 ≤ r ∧ r ≤ d.L)
    (hU : ∀ u ∈ U, 0 < u ∧ u ≤ η * d.L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ σ : ℝ, 0 < σ ∧
      ∀ᶠ k in atTop, ∀ α κ : ℝ, α ≤ a₀ → 0 < κ → κ ≤ d.N k ^ σ →
        ENNReal.ofReal (d.N k ^ α) *
          (∑ w, ENNReal.ofReal (d.ω k w) * d.incidenceMeasure k w
            (Submission.Obl.k4_balanced_native_packet_transport.UWE.densityPreparationBad
              d S R U τ k w)) ≤
          ENNReal.ofReal (d.N k ^ (-α) * κ⁻¹ / 64) := by
  obtain ⟨c, hc, hbad⟩ := hd.finite_density_preparation R U hR hU hτ
  have hlarge : ∀ᶠ k in atTop, 64 ≤ d.N k ^ (c / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < c / 2)).comp hd.2.1).eventually
      (eventually_ge_atTop 64)
  refine ⟨c / 8, by positivity, c / 8, by positivity, ?_⟩
  filter_upwards [hbad, hlarge] with k hbk hlk
  intro α κ hα hκ hκN
  exact (mul_le_mul' le_rfl hbk).trans
    (density_loss_power_budget (by linarith only [hd.1 k]) hc hα hκ hκN hlk)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
