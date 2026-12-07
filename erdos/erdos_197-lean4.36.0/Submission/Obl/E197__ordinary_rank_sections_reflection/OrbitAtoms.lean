import Submission.Obl.E197__ordinary_rank_sections_reflection.Orbits
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.FibreRankSlices Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open scoped ENNReal Submission.Lib.FibreRankSlices
noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def atomWeight (m : Model) (c : Bool) (z : Base) : ℝ≥0∞ :=
  min (ENNReal.ofReal (weight m.law m.haar c z)) 1

def rankAtom (m : Model) (c : Bool) : Kernel Base ℝ where
  toFun z := atomWeight m c z • Measure.dirac (phaseRank m c z)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    exact (((measurable_phaseWeight m c).ennreal_ofReal.min measurable_const).mul
      ((Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (measurable_phaseRank m c))))

theorem rankAtom_univ (m : Model) (c : Bool) (z : Base) : rankAtom m c z univ = atomWeight m c z := by
  change (atomWeight m c z • Measure.dirac (phaseRank m c z)) univ = _
  simp

theorem rankAtom_off (m : Model) (c : Bool) (z : Base) (r : ℝ) :
    rankAtom m c z {r}ᶜ = if phaseRank m c z = r then 0 else atomWeight m c z := by
  change (atomWeight m c z • Measure.dirac (phaseRank m c z)) {r}ᶜ = _
  by_cases hr : phaseRank m c z = r <;> simp [hr]

theorem rankAtom_singleton (m : Model) (c : Bool) (z : Base) (r : ℝ) :
    rankAtom m c z {r} = if phaseRank m c z = r then atomWeight m c z else 0 := by
  change (atomWeight m c z • Measure.dirac (phaseRank m c z)) {r} = _
  by_cases hr : phaseRank m c z = r <;> simp [hr]

theorem atomWeight_pos (m : Model) (c : Bool) (z : Base) :
    0 < atomWeight m c z ↔ 0 < weight m.law m.haar c z := by
  simp [atomWeight, lt_min_iff]

theorem ae_rankAtom {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) : ∀ᵐ z ∂baseLaw m.haar, rankKernel m.law c z = rankAtom m c z := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  have hbase : (m.law : Measure Entry).fst = baseLaw m.haar := hm.1.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [rankKernel_eq_weighted hbase c,
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hm c).1] with z hz hd
  let w := ENNReal.ofReal (weight m.law m.haar c z)
  have hle : w ≤ 1 := by
    have hu := rankKernel_univ_le m.law c z
    simpa [hz,w] using hu
  change rankKernel m.law c z = min w 1 • Measure.dirac _
  rw [min_eq_left hle, hz]
  by_cases hpos : 0 < weight m.law m.haar c z
  · rw [hd hpos]
  · simp [w, ENNReal.ofReal_of_nonpos (le_of_not_gt hpos)]

abbrev orbitSite (m : Model) (v : m.group) (x : ℝ) (k : ordinaryKernel m) : Base :=
  (x, (v : Phase) + k)

theorem measurable_orbitSite (m : Model) (v : m.group) (x : ℝ) :
    Measurable (orbitSite m v x) := measurable_const.prodMk (measurable_const.add measurable_subtype_coe)

/-- The exceptional set of the full conditional ranks is Haar-null on almost
every translated kernel fibre. -/
theorem ae_along_orbits {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    (ν : Measure (ordinaryKernel m)) [IsProbabilityMeasure ν] {P : Base → Prop}
    (hP : ∀ᵐ u ∂baseLaw m.haar, P u) :
    ∀ᵐ (v : m.group) ∂groupMeasure m, ∀ᵐ x ∂expMeasure 1, ∀ᵐ k ∂ν, P (orbitSite m v x k) := by
  let : IsProbabilityMeasure (groupMeasure m) :=
    Submission.Lib.OrdinaryResidueCells.isProbabilityMeasure_comap_haar hm
  let : (groupMeasure m).IsAddHaarMeasure := group_invariant hm
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let μ := (expMeasure 1).prod (groupMeasure m)
  have hlift : MeasurePreserving (liftBase m) μ (baseLaw m.haar) :=
    (MeasurePreserving.id _).prod (group_preserving hm)
  have hp (k : ordinaryKernel m) : MeasurePreserving (fun z : ℝ × m.group ↦
      orbitSite m z.2 z.1 k) μ (baseLaw m.haar) :=
    hlift.comp ((MeasurePreserving.id _).prod (measurePreserving_add_right _ (kernelInclusion m k)))
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hsite : Measurable (fun z : ordinaryKernel m × (ℝ × m.group) ↦ orbitSite m z.2.2 z.2.1 z.1) :=
    measurable_snd.fst.prodMk ((measurable_subtype_coe.comp measurable_snd.snd).add
      (measurable_subtype_coe.comp measurable_fst))
  have hfree : ∀ᵐ z ∂μ, ∀ᵐ k ∂ν, orbitSite m z.2 z.1 k ∉ N :=
    (Measure.ae_ae_comm (p := fun k (z : ℝ × m.group) ↦ orbitSite m z.2 z.1 k ∉ N) (hsite hN.compl)).mp
      (.of_forall fun k ↦ (hp k).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hnull))
  have h := Measure.ae_ae_of_ae_prod (p := fun z : m.group × ℝ ↦ ∀ᵐ k ∂ν, orbitSite m z.1 z.2 k ∉ N)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfree)
  exact h.mono fun v hv ↦ hv.mono fun x hx ↦ hx.mono fun k hk ↦ Classical.byContradiction fun hn ↦
    hk (hsub hn)

def orbitAtom (m : Model) (v : m.group) (c : Bool) (x : ℝ) : Kernel (ordinaryKernel m) ℝ :=
  (rankAtom m c).comap (orbitSite m v x) (measurable_orbitSite m v x)

/-- The projected kernel is the Haar average of the weighted full-phase atoms. -/
theorem orbit_rankAtoms {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) (ν : Measure (ordinaryKernel m)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    ∀ᵐ (v : m.group) ∂groupMeasure m, ∀ᵐ x ∂expMeasure 1, ∀ c : Bool,
      profile (projectLaw m.ordinaryCoordinate m.law) (ordinaryProjection m v) c x =
        ν.bind (orbitAtom m v c x) := by
  have hatom := ae_along_orbits hm.1 ν (ae_all_iff.mpr (ae_rankAtom he hm))
  filter_upwards [orbit_rankKernels hm.1 ν, hatom] with v hv hA
  filter_upwards [hv, hA] with x hx ha c
  exact (hx c).trans (Measure.bind_congr_right (ha.mono fun k hk ↦ hk c))

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
