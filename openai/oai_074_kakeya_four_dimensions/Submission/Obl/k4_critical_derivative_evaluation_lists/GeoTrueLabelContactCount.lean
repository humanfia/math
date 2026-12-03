import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoContactVolume
import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoContactGrid
import Submission.Obl.k4_critical_derivative_evaluation_lists.CoefficientSubbinLists

/- Adapted from this LOT tree, obligation o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/TrueLabelContactCount.lean (namespace and imports renamed only). -/

/-! Count every true label meeting one group using its frozen original
whole-domain witnesses and a common fourth-power contact volume. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal Classical

theorem true_label_contact_count
    {Y I : Type*} [MeasurableSpace Y] [DecidableEq I]
    (μ : Measure Y) [IsFiniteMeasure μ] (point : Y → Fin 3 → ℝ) (hpointm : Measurable point)
    (S : Finset I) (witness : I → Set Y) (c : I → Fin 5 → ℝ) (p : Fin 3 → ℝ)
    (m h K D a d : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hK : 1 ≤ K)
    (ha : 0 < a) (hD : D ≤ h ^ 2) (hm : |m| ≤ 1) (hv : |p 2| ≤ K)
    (hdisj : (↑S : Set I).PairwiseDisjoint witness)
    (hmeas : ∀ i ∈ S, MeasurableSet (witness i))
    (hfloor : ∀ i ∈ S, ENNReal.ofReal (h ^ 4 * a ^ d / K) ≤ μ (witness i))
    (hcap : μ.map point ≤ ENNReal.ofReal K • (volume : Measure (Fin 3 → ℝ)))
    (hpoint : ∀ i ∈ S, ∀ y ∈ witness i, point y ∈ horizontalTrueBox (c i) m h K)
    (hc : ∀ i ∈ S, |c i 1| ≤ K)
    (hcenter : ∀ i ∈ S, |c i 3 + c i 0 + m * c i 1| ≤ K * h)
    (htilt : ∀ i ∈ S, |c i 4 - m| ≤ K * h)
    (hcontact : ∀ i ∈ S, ∃ q ∈ horizontalTrueBox (c i) m h K,
      |q 1 - referenceZ p (q 0)| ≤ K * D ∧ |q 2 - referenceY p (q 0)| ≤ K * D) :
    (S.card : ℝ) ≤ 1024 * K ^ 5 / a ^ d := by
  have hKpos : 0 < K := by linarith
  have had : 0 < a ^ d := Real.rpow_pos_of_pos ha _
  let Box := contactOuterBox m p h (8 * K * h) (32 * K ^ 2 * h ^ 2)
  have hBox : MeasurableSet Box := (measurePreserving_contactCoordinates m p).measurable measurableSet_Icc
  have hsub : ∀ i ∈ S, witness i ⊆ point ⁻¹' Box := by
    intro i hi
    obtain ⟨q, hq, hqZ, hqY⟩ := hcontact i hi
    intro y hy
    have hpt := hpoint i hi y hy
    have hbounds := horizontalTrueBox_common_contact (c i) p q m h K D
      hh hh1 hK hD hm (hc i hi) hv (hcenter i hi) (htilt i hi) hq hqZ hqY (point y) hpt
    exact (mem_contactOuterBox_iff _ _ _ _ _ _).mpr ⟨hpt.1, hbounds⟩
  have hmass : μ (point ⁻¹' Box) ≤ ENNReal.ofReal (1024 * K ^ 4 * h ^ 4) := by
    calc
      _ = μ.map point Box := (Measure.map_apply hpointm hBox).symm
      _ ≤ (ENNReal.ofReal K • (volume : Measure (Fin 3 → ℝ))) Box := hcap Box
      _ = _ := by
        rw [Measure.smul_apply, smul_eq_mul, volume_contactOuterBox m p h _ _ hh.le
          (by positivity) (by positivity), ← ENNReal.ofReal_mul hKpos.le]
        congr 1
        ring
  have hmassreal : μ.real (point ⁻¹' Box) ≤ 1024 * K ^ 4 * h ^ 4 := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1024 * K ^ 4 * h ^ 4)] using hr
  have hθ : 0 < h ^ 4 * a ^ d / K := by positivity
  have hcount := old_cell_count_in_container μ S witness (point ⁻¹' Box) hdisj hmeas hsub
    (h ^ 4 * a ^ d / K) hθ (by
      intro i hi
      have hr := ENNReal.toReal_mono (measure_ne_top μ (witness i)) (hfloor i hi)
      simpa only [measureReal_def, ENNReal.toReal_ofReal hθ.le] using hr)
  refine hcount.trans ((div_le_div_of_nonneg_right hmassreal hθ.le).trans_eq ?_)
  field_simp [hh.ne', hKpos.ne', had.ne']

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
