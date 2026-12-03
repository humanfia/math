import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoTrueLabelContactCount
import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoContinuousJointCap

/- Adapted from this LOT tree, obligation o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/TrueLabelJointCapCount.lean (namespace and imports renamed only). -/

/-! Original whole-domain witness counting from the finite joint caps at
one sufficiently fine mesh. No global base-density ceiling is assumed. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal Classical

theorem true_label_contact_count_of_joint_caps
    {Y I : Type*} [MeasurableSpace Y] [DecidableEq I]
    (μ : Measure Y) [IsFiniteMeasure μ] (point : Y → Fin 3 → ℝ) (value : Y → ℝ)
    (hpointm : Measurable point) (hvaluem : Measurable value)
    (S : Finset I) (witness : I → Set Y) (c : I → Fin 5 → ℝ) (p : Fin 3 → ℝ)
    (m h K D a d δ C : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hK : 1 ≤ K)
    (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hδh : δ ≤ h / 2) (hδh2 : δ ≤ h ^ 2)
    (hD : D ≤ h ^ 2) (hm : |m| ≤ 1) (hv : |p 2| ≤ K)
    (hp : |p 0 + m * p 2| ≤ 2 * K)
    (hdisj : (↑S : Set I).PairwiseDisjoint witness)
    (hmeas : ∀ i ∈ S, MeasurableSet (witness i))
    (hfloor : ∀ i ∈ S, ENNReal.ofReal (h ^ 4 * a ^ d / K) ≤ μ (witness i))
    (hvalue : ∀ i ∈ S, ∀ y ∈ witness i, |value y| ≤ K)
    (hcap : ∀ (j : Fin 3 → ℤ) (n : ℤ),
      μ {y | baseGridCode δ (point y) = j ∧ ⌊value y⌋ = n} ≤
        ENNReal.ofReal (C * δ ^ 3))
    (hpoint : ∀ i ∈ S, ∀ y ∈ witness i, point y ∈ horizontalTrueBox (c i) m h K)
    (hc : ∀ i ∈ S, |c i 1| ≤ K)
    (hcenter : ∀ i ∈ S, |c i 3 + c i 0 + m * c i 1| ≤ K * h)
    (htilt : ∀ i ∈ S, |c i 4 - m| ≤ K * h)
    (hcontact : ∀ i ∈ S, ∃ q ∈ horizontalTrueBox (c i) m h K,
      |q 1 - referenceZ p (q 0)| ≤ K * D ∧ |q 2 - referenceY p (q 0)| ≤ K * D) :
    (S.card : ℝ) ≤ 4194304 * C * K ^ 5 / a ^ d := by
  have hKpos : 0 < K := by linarith
  have hK0 : 0 ≤ K := hKpos.le
  have had : 0 < a ^ d := Real.rpow_pos_of_pos ha _
  let U := ⋃ i ∈ S, witness i
  have hU : MeasurableSet U := by
    exact Finset.measurableSet_biUnion _ hmeas
  have hsub (i : I) (hi : i ∈ S) : witness i ⊆ U := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hy⟩⟩
  have hpt : ∀ y ∈ U,
      point y ∈ contactOuterBox m p h (8 * K * h) (32 * K ^ 2 * h ^ 2) := by
    intro y hy
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hi, hyi⟩ := Set.mem_iUnion.mp hyi
    obtain ⟨q, hq, hqZ, hqY⟩ := hcontact i hi
    have hpointi := hpoint i hi y hyi
    have hb := horizontalTrueBox_common_contact (c i) p q m h K D
      hh hh1 hK hD hm (hc i hi) hv (hcenter i hi) (htilt i hi) hq hqZ hqY
      (point y) hpointi
    exact (mem_contactOuterBox_iff _ _ _ _ _ _).mpr ⟨hpointi.1, hb⟩
  have hmass : μ U ≤ ENNReal.ofReal (4194304 * C * K ^ 4 * h ^ 4) := by
    have hδh' : δ ≤ h := hδh.trans (by linarith)
    have hKA : 2 * (2 * K) * δ ≤ 8 * K * h := by
      nlinarith only [mul_le_mul_of_nonneg_left hδh' hK0, mul_nonneg hK0 hh.le]
    have hKB : 3 * (2 * K) * δ ≤ 32 * K ^ 2 * h ^ 2 := by
      have hK2 : K ≤ K ^ 2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hδh2 hK0,
        mul_le_mul_of_nonneg_right hK2 (sq_nonneg h), mul_nonneg hK0 (sq_nonneg h)]
    have hh' := original_joint_cap_contact_rectangle μ U hU point value
      (fun _ => ()) () hpointm hvaluem measurable_const (0 : Fin 4 → ℝ) p
      m h (8 * K * h) (32 * K ^ 2 * h ^ 2) (2 * K) 0 δ 1 C 1 1
      hh.le (by positivity) (by positivity) (by linarith) (by norm_num) hC
      (by norm_num) (by norm_num) hδ (by norm_num) hδh hKA hKB hm (hv.trans (by linarith)) hp
      (by intro i; simp) (by simpa using hK0) hpt (by
        intro y hy
        obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
        obtain ⟨hi, hyi⟩ := Set.mem_iUnion.mp hyi
        simpa [affineBaseEval] using (hvalue i hi y hyi).trans (by linarith : K ≤ 2 * (2 * K)))
      (by intro y hy; rfl) (by
        intro j n
        simpa only [div_one, and_true, mul_one] using hcap j n)
    convert hh' using 1
    congr 1
    ring
  have hmassreal : μ.real U ≤ 4194304 * C * K ^ 4 * h ^ 4 := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa only [measureReal_def, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ 4194304 * C * K ^ 4 * h ^ 4)] using hr
  have hθ : 0 < h ^ 4 * a ^ d / K := by positivity
  have hcount := old_cell_count_in_container μ S witness U hdisj hmeas hsub
    (h ^ 4 * a ^ d / K) hθ (by
      intro i hi
      have hr := ENNReal.toReal_mono (measure_ne_top μ (witness i)) (hfloor i hi)
      simpa only [measureReal_def, ENNReal.toReal_ofReal hθ.le] using hr)
  refine hcount.trans ((div_le_div_of_nonneg_right hmassreal hθ.le).trans_eq ?_)
  field_simp [hh.ne', hKpos.ne', had.ne']

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
