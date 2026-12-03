import Submission.Obl.E197__stationary_half_arcs_null_on_band.ReflectionTies
import Submission.Obl.E197__stationary_half_arcs_null_on_band.CarryBalance

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open MeasureTheory Set Filter Function
open scoped Topology ENNReal
noncomputable section

def compatible {S : Type*} [AddCommGroup S] (A : Set S) (s t : S) : Prop :=
  s ∈ A ∧ t ∈ A ∧ s+s-t ∈ A ∧ t+t-s ∈ A

theorem compatible_symm {S : Type*} [AddCommGroup S] {A : Set S} {s t : S} :
    compatible A s t ↔ compatible A t s := by unfold compatible; tauto

section Sampling

variable {K S : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

omit [CompactSpace S] in
theorem measurableSet_compatible {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet {z : S × S | compatible A z.1 z.2} :=
  (measurable_fst hA).inter <| (measurable_snd hA).inter <|
    (((measurable_fst.add measurable_fst).sub measurable_snd) hA).inter
      (((measurable_snd.add measurable_snd).sub measurable_fst) hA)

theorem pos_measure_compatible (σ : Measure S) [σ.IsAddHaarMeasure]
    {A : Set S} (hA : MeasurableSet A) (hp : 0 < σ A) :
    0 < σ.prod σ {p | compatible A p.1 p.2} := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hno := Measure.ae_ae_of_ae_prod <| (measurePreserving_prod_add_swap σ σ).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp hz)
  let P (d : S) := 0 < σ {x ∈ A | x+d ∈ A ∧ x+d+d ∈ A ∧ x-d ∈ A}
  have hstep : ∃ᵐ d ∂σ, P d := frequently_ae_iff.mpr (Measure.measure_pos_of_mem_nhds σ
    (eventually_pos_four_ladders σ hA hp)).ne'
  obtain ⟨d,hd,hno⟩ := (hstep.and_eventually hno).exists
  apply hd.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with x hx h
  apply hx
  exact ⟨h.1,h.2.1,by simpa only [show x+x-(x+d) = x-d by abel] using h.2.2.2,
    by simpa only [show x+d+(x+d)-x = x+d+d by abel] using h.2.2.1⟩

/-- Haar-almost every point of a measurable set sees positive mass in every small
neighbourhood along a compact group action, even if this action has proper image. -/
theorem ae_support_translated_preimage (μ : Measure K) [μ.IsAddHaarMeasure]
    (σ : Measure S) [σ.IsAddHaarMeasure] (f : K →+ S) (hf : Continuous f)
    {A : Set S} (hA : MeasurableSet A) :
    ∀ᵐ s ∂σ, s ∈ A → (0 : K) ∈ (μ.restrict ((fun d ↦ s+f d) ⁻¹' A)).support := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric K
  let D (s : S) := (fun d ↦ s+f d) ⁻¹' A
  have hD (s : S) : MeasurableSet (D s) := (measurable_const.add hf.measurable) hA
  have pos (V : Set K) (hV : IsOpen V) (hz : 0 ∈ V) :
      ∀ᵐ s ∂σ, s ∈ A → 0 < μ (V ∩ D s) := by
    let P (s : S) := s ∈ A → 0 < μ (V ∩ D s)
    have hP : MeasurableSet {s | P s} := by
      let E := {z : S × K | z.2 ∈ V ∧ z.1+f z.2 ∈ A}
      have hE : MeasurableSet E := (measurable_snd hV.measurableSet).inter
        ((measurable_fst.add (hf.measurable.comp measurable_snd)) hA)
      exact hA.imp (measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := μ) hE))
    have hpair : ∀ᵐ s ∂σ, ∀ᵐ p ∂μ, P (s + f p) := by
      refine .of_forall fun s ↦ ?_
      have hsup : ∀ᵐ p ∂μ, p ∈ D s → p ∈ (μ.restrict (D s)).support :=
        (ae_restrict_iff' (hD s)).mp (μ.restrict (D s)).support_mem_ae
      filter_upwards [hsup] with p hp hs
      let U := (fun x : K ↦ x-p) ⁻¹' V
      have hu : IsOpen U := hV.preimage (continuous_id.sub continuous_const)
      have hm := (Measure.mem_support_iff_forall p).mp (hp hs) U
        (hu.mem_nhds (by change p-p ∈ V; simpa using hz))
      rw [Measure.restrict_apply hu.measurableSet] at hm
      have hshift := (measurePreserving_add_left μ p).measure_preimage
        (hu.measurableSet.inter (hD s)).nullMeasurableSet
      have heq : (fun x : K ↦ p+x) ⁻¹' (U ∩ D s) = V ∩ D (s+f p) := by
        ext x
        change ((p+x-p ∈ V ∧ s+f (p+x) ∈ A) ↔ (x ∈ V ∧ s+f p+f x ∈ A))
        simp [add_assoc]
      exact (heq ▸ hshift).symm ▸ hm
    obtain ⟨p,hp⟩ := ((Measure.ae_ae_comm (p := fun s p ↦ P (s+f p))
      ((measurable_fst.add (hf.measurable.comp measurable_snd)) hP)).mp hpair).exists
    have hmap := (ae_map_iff (measurable_add_const (f p)).aemeasurable hP).mpr hp
    rwa [(measurePreserving_add_right σ (f p)).map_eq] at hmap
  let U (n : ℕ) := Metric.ball (0 : K) (1/((n:ℝ)+1))
  have hu (n : ℕ) := pos (U n) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  filter_upwards [ae_all_iff.mpr hu] with s hs ha
  apply Metric.nhds_basis_ball_inv_nat_succ.mem_measureSupport.mpr
  intro n _
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  exact hs n ha

end Sampling
end
end Submission.Obl.E197__stationary_half_arcs_null_on_band
