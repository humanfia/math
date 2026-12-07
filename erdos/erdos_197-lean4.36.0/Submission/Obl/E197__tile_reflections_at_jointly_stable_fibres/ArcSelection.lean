import Submission.Lib.LayerHalfArcs
import Submission.Lib.PhaseFlows.Slopes

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open MeasureTheory Set Function Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFlows
noncomputable section

abbrev Angle := AddCircle (1 : ℝ)
abbrev Character := ℕ →₀ ℤ

def openHalf : Set Angle := ((↑) : ℝ → Angle) '' Ioo (0 : ℝ) (1/2)

theorem isOpen_openHalf : IsOpen openHalf := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Distinct cuts have an open interval on which the two half-arcs disagree. -/
theorem exists_open_difference {a b : Angle} (hab : a ≠ b) :
    ∃ D : Set Angle, IsOpen D ∧ D.Nonempty ∧ ∀ z ∈ D, z-a ∈ openHalf ∧ z-b ∉ openHalf := by
  let d : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (a-b)).val
  have hd := (AddCircle.equivIco (1 : ℝ) 0 (a-b)).property
  have hcoe : (d : Angle) = a-b := AddCircle.coe_equivIco
  have hpos : 0 < d := lt_of_le_of_ne hd.1 (fun h ↦ by
    apply hab
    apply sub_eq_zero.mp
    rw [← hcoe, ← h, AddCircle.coe_zero])
  have hlt : d < 1 := by simpa [d] using hd.2
  let D := (fun z : Angle ↦ z-a) ⁻¹' openHalf ∩
    (fun z : Angle ↦ z-b) ⁻¹' (((↑) : ℝ → Angle) '' Ioo (1/2 : ℝ) 1)
  refine ⟨D, (isOpen_openHalf.preimage (continuous_sub_right a)).inter
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage (continuous_sub_right b)), ?_, ?_⟩
  · obtain ⟨t, hlo, hhi⟩ := exists_between (show max 0 (1/2-d) < min (1/2) (1-d) from
      max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith)))
    obtain ⟨ht₀, ht₁⟩ := max_lt_iff.mp hlo
    obtain ⟨ht₂, ht₃⟩ := lt_min_iff.mp hhi
    refine ⟨(t : Angle)+a, ⟨t, ⟨ht₀, ht₂⟩, by abel⟩,
      t+d, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_add, hcoe]
    abel
  · rintro z ⟨hz, t, ht, he⟩
    refine ⟨hz, ?_⟩
    rintro ⟨u, hu, he'⟩
    have ht' : t ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu' : u ∈ Ico (0 : ℝ) (0+1) := ⟨hu.1.le, by linarith [hu.2]⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico ht' hu').mp (he.trans he'.symm)
    linarith [ht.1, hu.2]

/-- Full support of a character marginal suffices for uniqueness of the oriented cut. -/
theorem arcAt_cut_unique {m : Model} {s : Phase} {x : ℝ} {γ : Character} {a b : Angle}
    (hpos : ((fibreLaw m s).map (characterValue γ)).IsOpenPosMeasure)
    (ha : ArcAt m s x γ a) (hb : ArcAt m s x γ b) : a = b := by
  by_contra h
  obtain ⟨D, ho, hn, hD⟩ := exists_open_difference h
  apply ho.measure_ne_zero ((fibreLaw m s).map (characterValue γ)) hn
  rw [Measure.map_apply (continuous_characterValue γ).measurable ho.measurableSet]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha, hb] with p hp hq hpD
  obtain ⟨hin, hout⟩ := hD _ hpD
  change weight _ _ _ _ = openHalf.indicator _ _ at hp hq
  rw [indicator_of_mem hin] at hp
  rw [indicator_of_notMem hout] at hq
  linarith

/-- Each arc equation is Borel in the layer and cut parameters. -/
theorem measurableSet_arcAt (m : Model) (s : Phase) (γ : Character) :
    MeasurableSet {q : ℝ × Angle | ArcAt m s q.1 γ q.2} := by
  let ν := fibreLaw m s
  let : IsProbabilityMeasure ν := by dsimp only [ν, fibreLaw]; infer_instance
  let bad := {z : (ℝ × Angle) × Phase |
    weight m.law m.haar false (z.1.1,z.2) ≠
      openHalf.indicator (fun _ ↦ (1:ℝ)) (characterValue γ z.2-z.1.2)}
  have hw : Measurable (weight m.law m.haar false) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hbad : MeasurableSet bad :=
    (measurableSet_eq_fun (hw.comp (measurable_fst.fst.prodMk measurable_snd))
      ((measurable_const.indicator isOpen_openHalf.measurableSet).comp
        (((continuous_characterValue γ).measurable.comp measurable_snd).sub measurable_fst.snd))).compl
  have hm := (measurable_measure_prodMk_left (ν := ν) hbad) (measurableSet_singleton 0)
  exact hm

/-- For a countable family of Borel graphs with at most one cut per layer and
graph, both the chosen index and cut can be taken measurable. -/
theorem measurable_cut_selection (P : ℕ → ℝ → Angle → Prop)
    (hgraph : ∀ n, MeasurableSet {q : ℝ × Angle | P n q.1 q.2})
    (huniq : ∀ n x a b, P n x a → P n x b → a = b) :
    ∃ (index : ℝ → ℕ) (cut : ℝ → Angle), Measurable index ∧ Measurable cut ∧
      ∀ x, (∃ n a, P n x a) → P (index x) x (cut x) := by
  classical
  let graph (n : ℕ) := {q : ℝ × Angle | P n q.1 q.2}
  let π (n : ℕ) (q : graph n) := q.1.1
  have hinj (n : ℕ) : InjOn Prod.fst (graph n) := by
    rintro ⟨x,a⟩ ha ⟨y,b⟩ hb (h : x = y)
    subst y
    exact Prod.ext rfl (huniq n x a b ha hb)
  have hemb (n : ℕ) : MeasurableEmbedding (π n) :=
    continuous_fst.continuousOn.measurableEmbedding (hgraph n) (hinj n)
  obtain ⟨cuts, hc, he⟩ : ∃ cuts : ℕ → ℝ → Angle, (∀ n, Measurable (cuts n)) ∧
      ∀ n (z : graph n), cuts n (π n z) = z.1.2 := by
    choose cuts hc he using fun n ↦ (hemb n).exists_measurable_extend
      (measurable_subtype_coe.snd : Measurable (fun q : graph n ↦ q.1.2)) (fun _ ↦ inferInstance)
    exact ⟨cuts, hc, fun n z ↦ congrFun (he n) z⟩
  let D (n : ℕ) := range (π n)
  have hD (n : ℕ) : MeasurableSet (D n) := (hemb n).measurableSet_range
  let good := ⋃ n, D n
  let Q (n : ℕ) (x : ℝ) := x ∈ D n ∨ x ∉ good
  have hQ (x : ℝ) : ∃ n, Q n x := by
    by_cases h : x ∈ good
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  have hmQ (n : ℕ) : MeasurableSet {x | Q n x} := (hD n).union (MeasurableSet.iUnion hD).compl
  let i (x : ℝ) := Nat.find (hQ x)
  refine ⟨i, fun x ↦ cuts (i x) x, measurable_find hQ hmQ, Measurable.find hc hmQ hQ, ?_⟩
  rintro x ⟨n,a,ha⟩
  have hg : x ∈ good := mem_iUnion.mpr ⟨n, ⟨⟨(x,a),ha⟩,rfl⟩⟩
  obtain ⟨z,hz⟩ := (Nat.find_spec (hQ x)).resolve_right (not_not.mpr hg)
  let j := i x
  change π j z = x at hz
  change P j x (cuts j x)
  rw [← hz, he j z]
  exact z.2

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
