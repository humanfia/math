-- Adapted from: here:o289 (LOT obligation o289 `k4_profile_adapted_potential_completion`,
-- session x1047, origin/x1047 6e5ed6a3, file
-- Submission/Obl/k4_profile_adapted_potential_completion/BreadthTriples.lean; written by x1047).
-- Only the namespace changed (to Submission.Lib.K4NativeBaseKakeya.BreadthTriples).
import Mathlib

/-!
# Breadth gives transverse direction triples (x1047)

Input for the trilinear Kakeya step (LA-3, audit with x1051 on o289) in the form consumed by the
accepted `Submission.Lib.K4ContinuousKakeya.Incidence.incidence_kakeya` (its `hsucc`).

Velocities are planar vectors `v : ℝ × ℝ`; a space-time line with velocity `v` has unit
direction `dirOf v = (1, v₁, v₂) / √(1 + v₁² + v₂²)` in `EuclideanSpace ℝ (Fin 3)`.

* `le_triple_measure`: if every strip of half-width `η` around a line misses mass at least `c'`
  of a finite planar measure `π` (breadth), then the triples spanning doubled area
  `|cross (v₂ - v₁) (v₃ - v₁)| ≥ η²` carry `π³`-mass at least `c'² π univ`.
* `pi_tripleSetPi`: the same set measured by `Measure.pi (fun _ : Fin 3 => π)`.
* `det_dirOf`, `abs_det_dirOf_ge`: `det (dirOf vᵢ) = cross (v₂ - v₁) (v₃ - v₁) / ∏ √(1 + |vᵢ|²)`,
  hence `≥ η² / (1 + V²)^{3/2}` on triples of velocities of norm at most `V`.
* `le_pi_det`: for a finite measure `ρ` (e.g. the incidences of one cell), a measurable velocity
  map `V` bounded by `Vmax` on a set `Γ`, and breadth of the velocity law of `ρ|Γ`, the
  `Fin 3`-product mass of triples from `Γ` with `|det (dirOf (V ωᵢ))| ≥ η² / (1 + Vmax²)^{3/2}`
  is at least `c'² ρ Γ`.
-/

namespace Submission.Lib.K4NativeBaseKakeya.BreadthTriples

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The planar cross product. -/
def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

lemma continuous_cross : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => cross p.1 p.2 := by
  unfold cross; fun_prop

/-- The open strip of half-width `η` around the line through `p` with direction `u`. -/
def strip (p u : ℝ × ℝ) (η : ℝ) : Set (ℝ × ℝ) := {v | |cross u (v - p)| < η}

lemma measurableSet_strip (p u : ℝ × ℝ) (η : ℝ) : MeasurableSet (strip p u η) := by
  apply measurableSet_lt _ measurable_const
  unfold cross
  fun_prop

/-- `|cross u w| ≤ ‖u‖₂ ‖w‖₂` written with Euclidean coordinates. -/
lemma abs_cross_le (u w : ℝ × ℝ) :
    |cross u w| ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  unfold cross
  nlinarith [sq_nonneg (u.1 * w.1 + u.2 * w.2)]

/-- The Euclidean length of a planar vector. -/
def elen (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)

lemma elen_nonneg (w : ℝ × ℝ) : 0 ≤ elen w := Real.sqrt_nonneg _

lemma cross_smul_left (a : ℝ) (u w : ℝ × ℝ) : cross (a • u) w = a * cross u w := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The triple set: triples spanning a triangle of doubled area at least `η²`. -/
def tripleSet (η : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  {q | η ^ 2 ≤ |cross (q.2.1 - q.1) (q.2.2 - q.1)|}

lemma measurableSet_tripleSet (η : ℝ) : MeasurableSet (tripleSet η) := by
  apply measurableSet_le measurable_const
  unfold cross
  fun_prop

/-- **Breadth gives transverse triples.** If no strip of half-width `η` around any line carries
more than the mass `π univ - c'` (i.e. every strip complement has mass at least `c'`), then the
triples spanning doubled area at least `η²` have product mass at least `c'² π univ`. -/
theorem le_triple_measure (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] {η : ℝ} (hη : 0 < η)
    (c' : ℝ≥0∞)
    (hbreadth : ∀ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → c' ≤ π (strip p u η)ᶜ) :
    c' ^ 2 * π univ ≤ (π.prod (π.prod π)) (tripleSet η) := by
  -- far second points
  set A : ℝ × ℝ → Set (ℝ × ℝ) := fun v1 => {v2 | η ≤ elen (v2 - v1)} with hA
  have hAm : ∀ v1, MeasurableSet (A v1) := fun v1 =>
    measurableSet_le measurable_const (by unfold elen; fun_prop)
  have hA_mass : ∀ v1, c' ≤ π (A v1) := by
    intro v1
    refine le_trans (hbreadth v1 (1, 0) (by norm_num)) (measure_mono ?_)
    intro v hv
    simp only [Set.mem_compl_iff, strip, Set.mem_ofPred_eq, not_lt] at hv
    simp only [hA, Set.mem_ofPred_eq]
    refine le_trans hv ?_
    have h := abs_cross_le (1, 0) (v - v1)
    simpa [elen] using h
  -- for a far pair, the third points off the strip
  have hB : ∀ v1 v2, v2 ∈ A v1 → c' ≤ π {v3 | η ^ 2 ≤ |cross (v2 - v1) (v3 - v1)|} := by
    intro v1 v2 hv2
    simp only [hA, Set.mem_ofPred_eq] at hv2
    have hlen : 0 < elen (v2 - v1) := lt_of_lt_of_le hη hv2
    set u : ℝ × ℝ := (elen (v2 - v1))⁻¹ • (v2 - v1) with hu
    have hunit : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      have hsq : elen (v2 - v1) ^ 2 = (v2 - v1).1 ^ 2 + (v2 - v1).2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      simp only [hu, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith [hsq]
    refine le_trans (hbreadth v1 u hunit) (measure_mono ?_)
    intro v3 hv3
    simp only [Set.mem_compl_iff, strip, Set.mem_ofPred_eq, not_lt] at hv3
    simp only [Set.mem_ofPred_eq]
    have hdecomp : v2 - v1 = elen (v2 - v1) • u := by
      simp only [hu, smul_smul, mul_inv_cancel₀ hlen.ne', one_smul]
    rw [hdecomp, cross_smul_left, abs_mul, abs_of_pos hlen, sq]
    exact mul_le_mul hv2 hv3 hη.le (elen_nonneg _)
  -- integrate
  have hS := measurableSet_tripleSet η
  rw [Measure.prod_apply hS]
  calc c' ^ 2 * π univ = ∫⁻ _v1, c' ^ 2 ∂π := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ v1, (π.prod π) (Prod.mk v1 ⁻¹' tripleSet η) ∂π := by
      refine lintegral_mono fun v1 => ?_
      have hS1 : MeasurableSet (Prod.mk v1 ⁻¹' tripleSet η) := measurable_prodMk_left hS
      rw [Measure.prod_apply hS1]
      calc c' ^ 2 = c' * c' := sq c'
        _ ≤ c' * π (A v1) := by gcongr; exact hA_mass v1
        _ = ∫⁻ v2 in A v1, c' ∂π := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ v2 in A v1, π (Prod.mk v2 ⁻¹' (Prod.mk v1 ⁻¹' tripleSet η)) ∂π := by
          refine setLIntegral_mono' (hAm v1) fun v2 hv2 => ?_
          refine le_trans (hB v1 v2 hv2) (le_of_eq ?_)
          rfl
        _ ≤ ∫⁻ v2, π (Prod.mk v2 ⁻¹' (Prod.mk v1 ⁻¹' tripleSet η)) ∂π :=
          setLIntegral_le_lintegral _ _

/-- The triple set on `Fin 3`-indexed families. -/
def tripleSetPi (η : ℝ) : Set (Fin 3 → ℝ × ℝ) := {w | η ^ 2 ≤ |cross (w 1 - w 0) (w 2 - w 0)|}

lemma measurableSet_tripleSetPi (η : ℝ) : MeasurableSet (tripleSetPi η) := by
  apply measurableSet_le measurable_const
  unfold cross
  fun_prop

/-- The `Fin 3` product measure of the triple set equals its iterated binary product measure. -/
theorem pi_tripleSetPi (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (η : ℝ) :
    Measure.pi (fun _ : Fin 3 => π) (tripleSetPi η) = (π.prod (π.prod π)) (tripleSet η) := by
  -- peel off the first coordinate
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => π) 0
  set T : Set ((ℝ × ℝ) × (Fin 2 → ℝ × ℝ)) :=
    {q | η ^ 2 ≤ |cross (q.2 0 - q.1) (q.2 1 - q.1)|} with hT
  have hTm : MeasurableSet T := by
    apply measurableSet_le measurable_const
    unfold cross
    fun_prop
  have hpre : MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ × ℝ) 0 ⁻¹' T = tripleSetPi η := by
    ext w
    simp [hT, tripleSetPi, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rfl
  rw [← hpre, h1.measure_preimage hTm.nullMeasurableSet]
  -- the second factor
  have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 => π)
  rw [Measure.prod_apply hTm, Measure.prod_apply (measurableSet_tripleSet η)]
  refine lintegral_congr fun a => ?_
  set T' : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | η ^ 2 ≤ |cross (q.1 - a) (q.2 - a)|} with hT'
  have hT'm : MeasurableSet T' := by
    apply measurableSet_le measurable_const
    unfold cross
    fun_prop
  have hpre2 : MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ × ℝ) ⁻¹' T' = Prod.mk a ⁻¹' T := by
    ext f
    simp [hT', hT, MeasurableEquiv.piFinTwo_apply]
  have hslice : Prod.mk a ⁻¹' tripleSet η = T' := by
    ext q
    simp [hT', tripleSet]
  rw [← hpre2, h2.measure_preimage hT'm.nullMeasurableSet, hslice]

/-- The unit direction of the space-time line with velocity `v`. -/
def dirOf (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + v.1 ^ 2 + v.2 ^ 2))⁻¹ • WithLp.toLp 2 ![1, v.1, v.2]

lemma dirOf_apply (v : ℝ × ℝ) (k : Fin 3) :
    dirOf v k = (Real.sqrt (1 + v.1 ^ 2 + v.2 ^ 2))⁻¹ * ![1, v.1, v.2] k := by
  simp [dirOf]

lemma norm_dirOf (v : ℝ × ℝ) : ‖dirOf v‖ = 1 := by
  have hq : 0 < 1 + v.1 ^ 2 + v.2 ^ 2 := by positivity
  have hpos : 0 < Real.sqrt (1 + v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_pos.2 hq
  have hsq : Real.sqrt (1 + v.1 ^ 2 + v.2 ^ 2) ^ 2 = 1 + v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hq.le
  have hn : ‖(WithLp.toLp 2 ![1, v.1, v.2] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (1 + v.1 ^ 2 + v.2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three, sq_abs]
  rw [dirOf, norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- The determinant of three unit space-time directions is the planar cross product of the
velocity differences, divided by the three normalisations. -/
lemma det_dirOf (w : Fin 3 → ℝ × ℝ) :
    Matrix.det (Matrix.of fun i k : Fin 3 => dirOf (w i) k) =
      cross (w 1 - w 0) (w 2 - w 0) /
        ∏ i : Fin 3, Real.sqrt (1 + (w i).1 ^ 2 + (w i).2 ^ 2) := by
  have hpos : ∀ i, 0 < Real.sqrt (1 + (w i).1 ^ 2 + (w i).2 ^ 2) :=
    fun i => Real.sqrt_pos.2 (by positivity)
  simp only [Matrix.det_fin_three, Matrix.of_apply, dirOf_apply, Fin.prod_univ_three]
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp
  ring

lemma abs_det_dirOf_ge (w : Fin 3 → ℝ × ℝ) {V : ℝ}
    (hV : ∀ i, (w i).1 ^ 2 + (w i).2 ^ 2 ≤ V ^ 2) :
    |cross (w 1 - w 0) (w 2 - w 0)| / (Real.sqrt (1 + V ^ 2)) ^ 3 ≤
      |Matrix.det (Matrix.of fun i k : Fin 3 => dirOf (w i) k)| := by
  rw [det_dirOf, abs_div]
  have hpos : ∀ i, 0 < Real.sqrt (1 + (w i).1 ^ 2 + (w i).2 ^ 2) :=
    fun i => Real.sqrt_pos.2 (by positivity)
  have hle : ∀ i, Real.sqrt (1 + (w i).1 ^ 2 + (w i).2 ^ 2) ≤ Real.sqrt (1 + V ^ 2) :=
    fun i => Real.sqrt_le_sqrt (by linarith [hV i])
  have hprod_pos : 0 < ∏ i : Fin 3, Real.sqrt (1 + (w i).1 ^ 2 + (w i).2 ^ 2) :=
    Finset.prod_pos fun i _ => hpos i
  rw [abs_of_pos hprod_pos]
  apply div_le_div_of_nonneg_left (abs_nonneg _) hprod_pos
  rw [Fin.prod_univ_three]
  calc Real.sqrt (1 + (w 0).1 ^ 2 + (w 0).2 ^ 2) * Real.sqrt (1 + (w 1).1 ^ 2 + (w 1).2 ^ 2) *
        Real.sqrt (1 + (w 2).1 ^ 2 + (w 2).2 ^ 2)
      ≤ Real.sqrt (1 + V ^ 2) * Real.sqrt (1 + V ^ 2) * Real.sqrt (1 + V ^ 2) :=
        mul_le_mul (mul_le_mul (hle 0) (hle 1) (hpos 1).le (Real.sqrt_nonneg _)) (hle 2)
          (hpos 2).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = Real.sqrt (1 + V ^ 2) ^ 3 := by ring

/-- **Breadth gives transverse unit-direction triples.** Let `ρ` be a finite measure (e.g. the
incidences of a cell), `Γ` a measurable set on which the velocity `V` is bounded by `Vmax`,
and suppose the velocity law of `ρ` on `Γ` has every strip complement of mass at least `c'`.
Then the triples from `Γ` whose unit space-time directions have determinant at least
`η² / (1 + Vmax²)^{3/2}` have `Fin 3`-product mass at least `c'² ρ Γ`. -/
theorem le_pi_det {β : Type*} [MeasurableSpace β] (ρ : Measure β) [IsFiniteMeasure ρ]
    (V : β → ℝ × ℝ) (hV : Measurable V) (Γ : Set β) {Vmax : ℝ}
    (hbound : ∀ x ∈ Γ, (V x).1 ^ 2 + (V x).2 ^ 2 ≤ Vmax ^ 2) {η : ℝ} (hη : 0 < η)
    (c' : ℝ≥0∞)
    (hbreadth : ∀ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      c' ≤ ((ρ.restrict Γ).map V) (strip p u η)ᶜ) :
    c' ^ 2 * ρ Γ ≤ Measure.pi (fun _ : Fin 3 => ρ)
      {ω | (∀ i, ω i ∈ Γ) ∧ η ^ 2 / (Real.sqrt (1 + Vmax ^ 2)) ^ 3 ≤
        |Matrix.det (Matrix.of fun i k : Fin 3 => dirOf (V (ω i)) k)|} := by
  set π := (ρ.restrict Γ).map V with hπ
  have hπuniv : π univ = ρ Γ := by
    rw [hπ, Measure.map_apply hV MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
  have hVω : Measurable (fun ω : Fin 3 → β => fun i => V (ω i)) :=
    measurable_pi_iff.mpr fun i => hV.comp (measurable_pi_apply i)
  have hS : MeasurableSet ((fun ω : Fin 3 → β => fun i => V (ω i)) ⁻¹' tripleSetPi η) :=
    hVω (measurableSet_tripleSetPi η)
  calc c' ^ 2 * ρ Γ = c' ^ 2 * π univ := by rw [hπuniv]
    _ ≤ (π.prod (π.prod π)) (tripleSet η) := le_triple_measure π hη c' hbreadth
    _ = Measure.pi (fun _ : Fin 3 => π) (tripleSetPi η) := (pi_tripleSetPi π η).symm
    _ = (Measure.pi (fun _ : Fin 3 => ρ.restrict Γ)).map (fun ω i => V (ω i))
          (tripleSetPi η) := by
        rw [hπ, ← Measure.pi_map_pi (fun _ => hV.aemeasurable)]
    _ = Measure.pi (fun _ : Fin 3 => ρ.restrict Γ)
          ((fun ω : Fin 3 → β => fun i => V (ω i)) ⁻¹' tripleSetPi η) := by
        rw [Measure.map_apply hVω (measurableSet_tripleSetPi η)]
    _ = (Measure.pi (fun _ : Fin 3 => ρ)).restrict (Set.univ.pi fun _ => Γ)
          ((fun ω : Fin 3 → β => fun i => V (ω i)) ⁻¹' tripleSetPi η) := by
        rw [Measure.restrict_pi_pi]
    _ = Measure.pi (fun _ : Fin 3 => ρ)
          (((fun ω : Fin 3 → β => fun i => V (ω i)) ⁻¹' tripleSetPi η) ∩
            Set.univ.pi fun _ => Γ) := Measure.restrict_apply hS
    _ ≤ _ := by
        apply measure_mono
        intro ω hω
        obtain ⟨h1, h2⟩ := hω
        simp only [Set.mem_preimage, tripleSetPi, Set.mem_ofPred_eq] at h1
        simp only [Set.mem_univ_pi] at h2
        refine ⟨h2, ?_⟩
        have hb : ∀ i, (V (ω i)).1 ^ 2 + (V (ω i)).2 ^ 2 ≤ Vmax ^ 2 := fun i => hbound _ (h2 i)
        refine le_trans ?_ (abs_det_dirOf_ge (fun i => V (ω i)) hb)
        apply div_le_div_of_nonneg_right h1 (by positivity)

end

end Submission.Lib.K4NativeBaseKakeya.BreadthTriples
