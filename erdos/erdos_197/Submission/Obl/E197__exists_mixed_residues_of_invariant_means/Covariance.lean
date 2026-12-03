import Submission.Lib.ResidueMeans
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Invariance

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open Submission.Lib.RankInheritance
open scoped ENNReal Topology
noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private theorem map_density_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext B hB
  rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB), withDensity_apply _ hB,
    setLIntegral_map hB hf hg]
  rfl

private def newCoords (t : ℝ) (u : ℝ × Phase) := (u.1/t, u.2)
private def oldCoords (t : ℝ) (u : ℝ × Phase) := (t*u.1,u.2)

private theorem measurable_newCoords (t : ℝ) : Measurable (newCoords t) :=
  (measurable_fst.div_const _).prodMk measurable_snd
private theorem measurable_oldCoords (t : ℝ) : Measurable (oldCoords t) :=
  (measurable_fst.const_mul _).prodMk measurable_snd

private theorem old_new {t : ℝ} (ht : t ≠ 0) (u : ℝ × Phase) :
    oldCoords t (newCoords t u) = u := by
  simp [oldCoords, newCoords, ht, mul_div_cancel₀]

private def dilateBase (t : ℝ) (μ : Measure (ℝ × Phase)) :=
  (μ.withDensity (fun u ↦ dilationDensity t u.1)).map (newCoords t)

private theorem dilateBase_density {t : ℝ} (ht : t ≠ 0) (μ : Measure (ℝ × Phase))
    {f : ℝ × Phase → ℝ≥0∞} (hf : Measurable f) :
    dilateBase t (μ.withDensity f) = (dilateBase t μ).withDensity (f ∘ oldCoords t) := by
  let h (u : ℝ × Phase) := dilationDensity t u.1
  have hm : Measurable h := (measurable_dilationDensity t).comp measurable_fst
  change ((μ.withDensity f).withDensity h).map _ = ((μ.withDensity h).map _).withDensity _
  rw [← map_density_comp _ (measurable_newCoords t) (hf.comp (measurable_oldCoords t))]
  have he : (f ∘ oldCoords t) ∘ newCoords t = f := by funext u; simp [Function.comp, old_new ht]
  rw [he, ← withDensity_mul μ hf hm, ← withDensity_mul μ hm hf, mul_comm]

private def layerCoord (i : ℕ → ℕ) (u : Entry) : ℝ × Phase := (u.1.1, project i u.1.2)

private theorem measurable_layerCoord (i : ℕ → ℕ) : Measurable (layerCoord i) :=
  measurable_fst.fst.prodMk ((measurable_project i).comp measurable_fst.snd)

private def colours (C : Set Bool) : Set Entry := {u | u.2.1 ∈ C}

private theorem measurable_colours (C : Set Bool) : MeasurableSet (colours C) :=
  measurable_snd.fst MeasurableSet.of_discrete

private theorem map_project_colours (i : ℕ → ℕ) (P : Law) (C : Set Bool) :
    ((projectLaw i P : Measure Entry).restrict (colours C)).map Prod.fst =
      ((P : Measure Entry).restrict (colours C)).map (layerCoord i) := by
  change (Measure.restrict (Measure.map (projectEntry i) _) _).map _ = _
  rw [Measure.restrict_map (measurable_projectEntry _) (measurable_colours _),
    Measure.map_map measurable_fst (measurable_projectEntry _)]
  rfl

private theorem dilate_colour_marginal {P Q : Law} {t : ℝ} (hQ : (Q : Measure Entry) = dilate t P)
    (i : ℕ → ℕ) (C : Set Bool) :
    ((projectLaw i Q : Measure Entry).restrict (colours C)).map Prod.fst =
      dilateBase t (((projectLaw i P : Measure Entry).restrict (colours C)).map Prod.fst) := by
  let g := layerCoord i
  let h (u : ℝ × Phase) := dilationDensity t u.1
  have hh : Measurable h := (measurable_dilationDensity t).comp measurable_fst
  rw [map_project_colours, map_project_colours, hQ, ← map_dilatedEntry,
    Measure.restrict_map (measurable_dilatedEntry _ _) (measurable_colours _),
    Measure.map_map (measurable_layerCoord _) (measurable_dilatedEntry _ _)]
  change (((P : Measure Entry).withDensity (h ∘ g)).restrict (colours C)).map (newCoords t ∘ g) =
    ((((P : Measure Entry).restrict (colours C)).map g).withDensity h).map (newCoords t)
  rw [restrict_withDensity (measurable_colours C), ← Measure.map_map (measurable_newCoords _)
    (measurable_layerCoord _), map_density_comp _ (measurable_layerCoord _) hh]

private theorem dilateBase_fixed {P Q : Law} {t : ℝ} (hQ : (Q : Measure Entry) = dilate t P)
    (i : ℕ → ℕ) {μ : Measure (ℝ × Phase)}
    (hP : (projectLaw i P : Measure Entry).map Prod.fst = μ)
    (hN : (projectLaw i Q : Measure Entry).map Prod.fst = μ) :
    dilateBase t μ = μ := by
  have h := dilate_colour_marginal hQ i univ
  simpa only [show colours univ = univ from rfl, Measure.restrict_univ, hP, hN] using h.symm

theorem ae_weight_dilate {P Q : Law} {t : ℝ} (ht : 0 < t) (hQ : (Q : Measure Entry) = dilate t P)
    (i : ℕ → ℕ) {haar : Measure Phase} [IsFiniteMeasure haar]
    (hP : (projectLaw i P : Measure Entry).map Prod.fst = (expMeasure 1).prod haar)
    (hN : (projectLaw i Q : Measure Entry).map Prod.fst = (expMeasure 1).prod haar) (c : Bool) :
    ∀ᵐ u ∂(expMeasure 1).prod haar,
      weight (projectLaw i Q) haar c u = weight (projectLaw i P) haar c (t*u.1,u.2) := by
  let μ := (expMeasure 1).prod haar
  let ν (R : Law) := (layerRanks (projectLaw i R) c).fst
  have hac : ν P ≪ μ := by
    dsimp only [ν, μ]
    rw [fst_layerRanks, ← hP]
    exact (Measure.map_mono Measure.restrict_le_self measurable_fst).absolutelyContinuous
  have hn : ν Q = dilateBase t (ν P) := by
    simp only [ν, fst_layerRanks]
    exact dilate_colour_marginal hQ i {c}
  let f := (ν P).rnDeriv μ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hfix : dilateBase t μ = μ := dilateBase_fixed hQ i hP hN
  have hν : ν Q = μ.withDensity (f ∘ oldCoords t) := by
    calc ν Q = dilateBase t (ν P) := hn
         _ = dilateBase t (μ.withDensity f) := by rw [Measure.withDensity_rnDeriv_eq _ _ hac]
         _ = _ := (dilateBase_density ht.ne' _ hf).trans (by rw [hfix])
  have h := Measure.rnDeriv_withDensity μ (hf.comp (measurable_oldCoords t))
  rw [← hν] at h
  exact h.mono fun _ he ↦ congrArg ENNReal.toReal he

/-- Every joint representative of the frozen weight is covariant under the
retained system's doubling map. -/
theorem weightCovariant_of_isOrdinaryWeight {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hm : m.Realizes e) (hr : X.Retained m e) {c : Bool} {w : X.states × ℝ × Phase → ℝ}
    (hw : Submission.Lib.ResidueMeans.IsOrdinaryWeight X m c w) :
    Submission.Lib.ResidueMeans.WeightCovariant X m.ordinaryHaar w := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  let μ := (expMeasure 1).prod m.ordinaryHaar
  apply Eventually.of_forall
  intro P
  have hbase := state_ordinary_base hm hr P
  have hstep := state_ordinary_base hm hr (X.step P)
  have hfix := dilateBase_fixed (hr.2.2 P).1 m.ordinaryCoordinate hbase hstep
  have hfun : oldCoords 2 ∘ newCoords 2 = id := funext (old_new (by norm_num))
  have hqmp : QuasiMeasurePreserving (oldCoords 2) μ μ := by
    refine ⟨(measurable_oldCoords _).aemeasurable, ?_⟩
    calc μ.map (oldCoords 2) = (dilateBase 2 μ).map (oldCoords 2) := by rw [hfix]
         _ = μ.withDensity (fun u ↦ dilationDensity 2 u.1) := by
           rw [dilateBase, Measure.map_map (measurable_oldCoords _) (measurable_newCoords _),
             hfun, Measure.map_id]
         _ ≪ μ := withDensity_absolutelyContinuous _ _
  have hu : ∀ᵐ u ∂μ, w (X.step P,u) = w (P,oldCoords 2 u) := by
    filter_upwards [hw.2.2 (X.step P), hqmp.ae (hw.2.2 P),
      ae_weight_dilate (by norm_num : (0:ℝ) < 2) (hr.2.2 P).1 m.ordinaryCoordinate hbase hstep c]
      with u hn ho hc using hn.trans (hc.trans ho.symm)
  exact Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ w (X.step P,z.2,z.1) = w (P,2*z.2,z.1))
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu)

theorem jointWeight_isOrdinaryWeight {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hm : m.Realizes e) (hr : X.Retained m e) (c : Bool) :
    Submission.Lib.ResidueMeans.IsOrdinaryWeight X m c (jointWeight X m c) := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  exact ⟨measurable_jointWeight _ _ _, jointWeight_mem_unit _ _ _,
    fun P ↦ jointWeight_eq _ _ P _ (state_ordinary_base hm hr P)⟩

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
