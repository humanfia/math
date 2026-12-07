/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/FlatOriginalSource.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/FlatOriginalSource.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeClock
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeEntryNumerics
import Submission.Obl.k4_critical_derivative_evaluation_lists.ParentProof.DensityRestriction

/-! Product-restriction sources below the prepared original law. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_critical_switching_state_preparation.Pruning

noncomputable section

/-- Flattening a dominated source costs only a square of its original
floor. The trajectory reference is unchanged, and the resulting law
remains below the source, so all prepared caps descend to it. -/
theorem exists_flat_original_subsource_of_budget {X : Type*} [MeasurableSpace X]
    (prior : Measure X) [IsFiniteMeasure prior]
    (μ : Measure (X × ℝ)) [IsFiniteMeasure μ] (hdom : μ ≤ prior.prod volume)
    (U : Set (X × ℝ)) (hU : MeasurableSet U) (hsupp : ∀ᵐ z ∂μ, z ∈ U)
    (R : ENNReal) (hRtop : R ≠ ⊤) (hR : (prior.prod volume) U ≤ R)
    {β : ℝ} (hβ : 0 ≤ β) (hfloor : ENNReal.ofReal β * R ≤ μ univ) :
    ∃ E ⊆ U, MeasurableSet E ∧
      ENNReal.ofReal (β/2) • (prior.prod volume).restrict E ≤ μ ∧
      ENNReal.ofReal (β^2/4) * R ≤
        (ENNReal.ofReal (β/2) • (prior.prod volume).restrict E) univ := by
  obtain ⟨h,hh,hbound,hrep⟩ := exists_bounded_density prior μ (C₀ := 1)
    (by simp) (by simpa only [one_smul] using hdom)
  obtain ⟨E,hE,hEU,-,hflat,hbad⟩ :=
    Submission.Obl.k4_critical_derivative_evaluation_lists.ParentProof.density_level_restriction
      (prior.prod volume) μ h hh hrep.symm U hU (ENNReal.ofReal (β/2))
  refine ⟨E,hEU,hE,hflat.trans Measure.restrict_le_self,?_⟩
  have hcut : 0 ≤ β/2 := by positivity
  have hμU : μ U = μ univ := by
    apply measure_congr
    filter_upwards [hsupp] with z hz
    exact propext (iff_true_intro hz)
  have hdouble : ENNReal.ofReal β = ENNReal.ofReal (β/2)+ENNReal.ofReal (β/2) := by
    rw [← ENNReal.ofReal_add hcut hcut]
    congr 1
    ring
  have hmass : ENNReal.ofReal (β/2)*R ≤ μ E := by
    apply ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRtop)
    calc
      _ = ENNReal.ofReal β * R := by rw [hdouble,add_mul]
      _ ≤ μ univ := hfloor
      _ = μ U := hμU.symm
      _ ≤ μ (U ∩ E)+μ (U \ E) := measure_le_inter_add_sdiff μ U E
      _ ≤ μ E+ENNReal.ofReal (β/2)*R :=
        add_le_add (measure_mono inter_subset_right)
          (hbad.trans (mul_le_mul' le_rfl hR))
  have hsquare : ENNReal.ofReal (β^2/4) = ENNReal.ofReal (β/2)*ENNReal.ofReal (β/2) := by
    rw [← ENNReal.ofReal_mul hcut]
    congr 1
    ring
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,hsquare,mul_assoc]
  exact mul_le_mul' le_rfl (hmass.trans (hdom E))

/-- The unit-time form keeps precisely the full trajectory reference. -/
theorem exists_flat_original_subsource {X : Type*} [MeasurableSpace X]
    (prior : Measure X) [IsFiniteMeasure prior]
    (μ : Measure (X × ℝ)) [IsFiniteMeasure μ] (hdom : μ ≤ prior.prod volume)
    (U : Set (X × ℝ)) (hU : MeasurableSet U) (hunit : U ⊆ univ ×ˢ Icc (0:ℝ) 1)
    (hsupp : ∀ᵐ z ∂μ, z ∈ U) {β : ℝ} (hβ : 0 ≤ β)
    (hfloor : ENNReal.ofReal β * prior univ ≤ μ univ) :
    ∃ E ⊆ U, MeasurableSet E ∧
      ENNReal.ofReal (β/2) • (prior.prod volume).restrict E ≤ μ ∧
      ENNReal.ofReal (β^2/4) * prior univ ≤
        (ENNReal.ofReal (β/2) • (prior.prod volume).restrict E) univ := by
  apply exists_flat_original_subsource_of_budget prior μ hdom U hU hsupp
    (prior univ) (measure_ne_top prior univ) ?_ hβ hfloor
  calc
    _ ≤ (prior.prod volume) (univ ×ˢ Icc (0:ℝ) 1) := measure_mono hunit
    _ = _ := by simp [Measure.prod_prod,Real.volume_Icc]

section Native

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν Ev B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- The physical-time form uses the full original trajectory assignment
and the packet's unchanged time factor. It can feed the affine-line MK3
count directly. -/
theorem exists_flat_physical_subsource (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b))) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume)
    (A : Set Incidence) (hA : MeasurableSet A) (hAb : A ⊆ p.counted b)
    (hsupp : ∀ᵐ z ∂ρ, z ∈ A) {β : ℝ} (hβ : 0 ≤ β)
    (hfloor : ENNReal.ofReal β * originalReference p ω ν b ≤ ρ univ) :
    let prior := ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).restrict (p.assigned b)
    ∃ G ⊆ A, MeasurableSet G ∧
      ENNReal.ofReal (β/2) • (prior.prod volume).restrict G ≤ ρ ∧
      ENNReal.ofReal (β^2/4) * originalReference p ω ν b ≤
        (ENNReal.ofReal (β/2) • (prior.prod volume).restrict G) univ := by
  letI := hν
  let prior := ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).restrict (p.assigned b)
  letI : IsFiniteMeasure prior := by
    constructor
    simp only [prior,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let block := Icc ((p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b))
    (((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
  have hAt : A ⊆ univ ×ˢ block := fun z hz =>
    ⟨mem_univ _,(hp.counted_support b z (hAb hz)).2.2.1⟩
  have hρA : ρ.restrict (p.assigned b ×ˢ univ) = ρ :=
    Measure.restrict_eq_self_of_ae_mem (hsupp.mono (fun z hz =>
      ⟨(hp.counted_support b z (hAb hz)).2.1,mem_univ _⟩))
  have hdom : ρ ≤ prior.prod volume := by
    calc
      ρ = ρ.restrict (p.assigned b ×ˢ univ) := hρA.symm
      _ ≤ (ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume).restrict
          (p.assigned b ×ˢ univ) := Measure.restrict_mono_measure hρ _
      _ = _ := by
        simp only [prior,Measure.restrict_smul,Measure.prod_smul_left,
          Measure.restrict_prod_eq_prod_univ]
  have hblock : (prior.prod volume) (univ ×ˢ block) = originalReference p ω ν b := by
    rw [Measure.prod_prod]
    simp only [prior,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      block,Real.volume_Icc,originalReference_eq]
    rw [show ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b)-
        (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b)=((2:ℝ)^p.T (p.lev b))⁻¹ by ring]
    ac_rfl
  have hRtop : originalReference p ω ν b ≠ ⊤ := by
    rw [originalReference_eq]
    finiteness
  have hbudget : (prior.prod volume) A ≤ originalReference p ω ν b :=
    (measure_mono hAt).trans_eq hblock
  have hmass : ρ univ ≤ originalReference p ω ν b := by
    calc
      ρ univ = ρ A := by
        apply measure_congr
        filter_upwards [hsupp] with z hz using propext (iff_true_intro hz).symm
      _ ≤ (prior.prod volume) A := hdom A
      _ ≤ _ := hbudget
  letI : IsFiniteMeasure ρ := ⟨hmass.trans_lt (lt_top_iff_ne_top.mpr hRtop)⟩
  exact exists_flat_original_subsource_of_budget prior ρ hdom A hA hsupp
    (originalReference p ω ν b) hRtop hbudget hβ hfloor

include hp in
/-- Flattening in the packet's actual clock keeps its full original
trajectory reference, with no selected trajectory prior. -/
theorem exists_flat_native_subsource (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b))) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume)
    (A : Set Incidence) (hA : MeasurableSet A) (hAb : A ⊆ p.counted b)
    (hsupp : ∀ᵐ z ∂ρ, z ∈ A) {β : ℝ} (hβ : 0 ≤ β)
    (hfloor : ENNReal.ofReal β * originalReference p ω ν b ≤ ρ univ) :
    ∃ G : Set Incidence, MeasurableSet G ∧
      G ⊆ (nativeClockEncoding p b).symm ⁻¹' A ∩ (univ ×ˢ Icc (0:ℝ) 1) ∧
      ENNReal.ofReal (β/2) • ((nativeTrajectoryReference p ω ν b).prod volume).restrict G ≤
        ρ.map (nativeClockEncoding p b) ∧
      ENNReal.ofReal (β^2/4) * originalReference p ω ν b ≤
        (ENNReal.ofReal (β/2) •
          ((nativeTrajectoryReference p ω ν b).prod volume).restrict G) univ := by
  letI := hν
  let prior := nativeTrajectoryReference p ω ν b
  let μ := ρ.map (nativeClockEncoding p b)
  let U := (nativeClockEncoding p b).symm ⁻¹' A ∩ (univ ×ˢ Icc (0:ℝ) 1)
  have hprior : prior univ ≠ ⊤ := by
    rw [nativeTrajectoryReference_mass,originalReference_eq]
    finiteness
  letI : IsFiniteMeasure prior := ⟨lt_top_iff_ne_top.mpr hprior⟩
  have hdom : μ ≤ prior.prod volume := native_clock_domination hp b hν ρ hρ
    (hsupp.mono (fun _ hz => hAb hz))
  have hU : MeasurableSet U :=
    (hA.preimage (nativeClockEncoding p b).symm.measurable).inter
      (MeasurableSet.univ.prod measurableSet_Icc)
  have hμU : ∀ᵐ z ∂μ, z ∈ U := by
    apply (ae_map_iff (nativeClockEncoding p b).measurable.aemeasurable hU).mpr
    filter_upwards [hsupp] with z hz
    exact ⟨by simpa only [mem_preimage,MeasurableEquiv.symm_apply_apply] using hz,
      counted_nativeClock_mem_unit hp b z (hAb hz)⟩
  have hmass : μ univ ≤ prior univ := by
    calc
      μ univ = μ U := by
        apply measure_congr
        filter_upwards [hμU] with z hz using propext (iff_true_intro hz).symm
      _ ≤ (prior.prod volume) U := hdom U
      _ ≤ (prior.prod volume) (univ ×ˢ Icc (0:ℝ) 1) := measure_mono inter_subset_right
      _ = _ := by simp [Measure.prod_prod,Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨hmass.trans_lt (lt_top_iff_ne_top.mpr hprior)⟩
  have hf : ENNReal.ofReal β * prior univ ≤ μ univ := by
    simpa only [prior,nativeTrajectoryReference_mass,μ,
      Measure.map_apply (nativeClockEncoding p b).measurable MeasurableSet.univ,preimage_univ]
      using hfloor
  obtain ⟨G,hGU,hG,hGdom,hGfloor⟩ := exists_flat_original_subsource prior μ hdom
    U hU inter_subset_right hμU hβ hf
  exact ⟨G,hG,hGU,hGdom,by simpa only [prior,nativeTrajectoryReference_mass] using hGfloor⟩

end Native

section Prepared

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- The same prepared floor also supplies a flat source in physical
time, against the full original trajectory assignment. -/
theorem PreparedDensitySource.exists_flat_physical_packet
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (hH : ∀ w, MeasurableSet (H w)) (hm : 0 < m)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) {K : ℝ}
    (hK : 1 ≤ K) (hmK : 64*(m:ℝ) ≤ K) (hκK : p.κ ≤ K) (hαK : d.N k^α ≤ K) :
    let β := (K^4)⁻¹
    let prior := ENNReal.ofReal (d.ω k (p.world b.1)) •
      (d.ν k (p.world b.1)).restrict (p.assigned b.1)
    ∃ G ⊆ (a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1,
      MeasurableSet G ∧ ENNReal.ofReal (β/2) • (prior.prod volume).restrict G ≤
        q.packetLaw b.2 b.1 ∧
      ENNReal.ofReal (β^2/4) * originalReference p (d.ω k) (d.ν k) b.1 ≤
        (ENNReal.ofReal (β/2) • (prior.prod volume).restrict G) univ := by
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk : 0 < d.N k := by linarith only [hd.1 k]
  have hK0 : 0 < K := by linarith
  have hβ := densityFloorCutoff_envelope hNk
    (zero_lt_one.trans_le hp.one_le_slack) hm hK hmK hκK hαK
  have hfloor := mul_le_mul' hβ (le_rfl :
    originalReference p (d.ω k) (d.ν k) b.1 ≤ originalReference p (d.ω k) (d.ν k) b.1)
  apply exists_flat_physical_subsource hp b.1 ((hdata k).2.2.2.1 _).1
    (q.packetLaw b.2 b.1) (q.packetLaw_world_domination ha b)
    ((a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1)
    (((ha.counted_measurable _).inter (hH _)).inter (hp.counted_measurable _))
    inter_subset_right (q.packetLaw_actual_support hp ha hH b) (by positivity)
  exact hfloor.trans ((q.packetLaw_floors hp b).resolve_left hb)

include hd hp ha in
/-- Every nonzero prepared pair has an actual product-restriction
subsource before any intercept selection. The sole envelope supplies its
floor from the prepared density cutoff. -/
theorem PreparedDensitySource.exists_flat_native_packet
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (hH : ∀ w, MeasurableSet (H w)) (hm : 0 < m)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) {K : ℝ}
    (hK : 1 ≤ K) (hmK : 64*(m:ℝ) ≤ K) (hκK : p.κ ≤ K) (hαK : d.N k^α ≤ K) :
    let β := (K^4)⁻¹
    ∃ G : Set Incidence, MeasurableSet G ∧
      G ⊆ (nativeClockEncoding p b.1).symm ⁻¹'
        ((a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1) ∩
          (univ ×ˢ Icc (0:ℝ) 1) ∧
      ENNReal.ofReal (β/2) •
        ((nativeTrajectoryReference p (d.ω k) (d.ν k) b.1).prod volume).restrict G ≤
          (q.packetLaw b.2 b.1).map (nativeClockEncoding p b.1) ∧
      ENNReal.ofReal (β^2/4) * originalReference p (d.ω k) (d.ν k) b.1 ≤
        (ENNReal.ofReal (β/2) •
          ((nativeTrajectoryReference p (d.ω k) (d.ν k) b.1).prod volume).restrict G) univ := by
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk : 0 < d.N k := by linarith only [hd.1 k]
  have hK0 : 0 < K := by linarith
  have hβ := densityFloorCutoff_envelope hNk
    (zero_lt_one.trans_le hp.one_le_slack) hm hK hmK hκK hαK
  have hfloor := mul_le_mul' hβ (le_rfl :
    originalReference p (d.ω k) (d.ν k) b.1 ≤ originalReference p (d.ω k) (d.ν k) b.1)
  apply exists_flat_native_subsource hp b.1 ((hdata k).2.2.2.1 _).1
    (q.packetLaw b.2 b.1) (q.packetLaw_world_domination ha b)
    ((a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1)
    (((ha.counted_measurable _).inter (hH _)).inter (hp.counted_measurable _))
    inter_subset_right (q.packetLaw_actual_support hp ha hH b) (by positivity)
  exact hfloor.trans ((q.packetLaw_floors hp b).resolve_left hb)

end Prepared

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
