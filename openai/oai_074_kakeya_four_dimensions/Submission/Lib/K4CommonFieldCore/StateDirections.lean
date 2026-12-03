/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/StateDirections.lean. -/
import Submission.Lib.K4CommonFieldCore.FiniteFieldCodes
import Submission.Lib.K4CommonFieldCore.CodeDirections
import Submission.Lib.K4CommonFieldCore.FloorPalette

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped ENNReal Classical

noncomputable def fieldStateCode {α : Type*} (b v : α → ℝ) (v₀ δ e : ℝ)
    (f : α × ℝ → Fin 2 → ℝ) (p : α × ℝ) : Fin 4 → ℤ :=
  ![⌊p.2/δ⌋,⌊(b p.1+p.2*(v p.1-v₀))/δ⌋,⌊f p 0/e⌋,⌊f p 1/e⌋]

/-- The original conditional palette supplies two separated witness
directions on a dense whole-state restriction of the ORIGINAL measure.
Each selected state has actual witnesses in the full-measure good core. -/
theorem exists_field_state_directions {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) [IsProbabilityMeasure μ]
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (b v : α → ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (hb : Measurable b) (hv : Measurable v) (hf : Measurable f)
    (P : α × ℝ → Prop) {v₀ H δ e γ K B : ℝ}
    (hH : 1 ≤ H) (hδ : 0 < δ) (he : 0 < e) (hδe : δ ≤ e)
    (hraw : ∀ l, |b l|+|v l|+|v₀| ≤ H)
    (hgood : ∀ᵐ p ∂μ, p.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, |f p i| ≤ H) ∧ P p)
    (hK : 0 < K)
    (hcap : ∀ (q : Fin 4 → ℤ) (j : ℤ),
      μ {p | fieldStateCode b v v₀ δ e f p=q ∧ ⌊v p.1/δ⌋=j} ≤
        ENNReal.ofReal K*μ {p | fieldStateCode b v v₀ δ e f p=q}*
          π {w | ⌊w/δ⌋=j})
    (hB0 : 0 ≤ B) (hB : B < K⁻¹ ^ 2)
    (hthin : ∀ x : ℝ, π (Icc (x-(γ+δ)) (x+(γ+δ))) ≤ ENNReal.ofReal B) :
    ∃ (G : Set (α × ℝ)) (state : SimpleFunc (α × ℝ) (Fin 4 → ℤ))
      (vel : SimpleFunc (α × ℝ) ℤ) (keep : (Fin 4 → ℤ) → Prop) (j₁ j₂ : ℤ),
      MeasurableSet G ∧ μ.restrict G=μ ∧
      (∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, |f p i| ≤ H) ∧ P p) ∧
      (∀ p ∈ G, state p=fieldStateCode b v v₀ δ e f p) ∧
      (∀ p, vel p=⌊v p.1/δ⌋) ∧
      γ ≤ |δ*(j₁ : ℝ)-δ*(j₂ : ℝ)| ∧
      ENNReal.ofReal (K⁻¹ ^ 2-B) ≤ μ {p | keep (state p)} ∧
      ∀ q, keep q → ∃ p₁ ∈ G, ∃ p₂ ∈ G,
        state p₁=q ∧ state p₂=q ∧ ⌊v p₁.1/δ⌋=j₁ ∧ ⌊v p₂.1/δ⌋=j₂ := by
  obtain ⟨G,state,vel,hGm,hGμ,hG,hstate,hvel⟩ :=
    exists_finite_field_codes μ b v f hb hv hf P hH hδ he hδe hraw hgood
  have hGae : ∀ᵐ p ∂μ, p ∈ G := by
    rw [← hGμ]
    exact ae_restrict_mem hGm
  have hst (q : Fin 4 → ℤ) : μ {p | state p=q} =
      μ {p | fieldStateCode b v v₀ δ e f p=q} := by
    apply measure_congr
    filter_upwards [hGae] with p hp
    simp only [hstate p hp,fieldStateCode]
  have hstjoint (q : Fin 4 → ℤ) (j : ℤ) : μ {p | state p=q ∧ vel p=j} =
      μ {p | fieldStateCode b v v₀ δ e f p=q ∧ ⌊v p.1/δ⌋=j} := by
    apply measure_congr
    filter_upwards [hGae] with p hp
    simp only [hstate p hp,hvel p,fieldStateCode]
  let w : ℤ → ℝ := fun j => (π {r | ⌊r/δ⌋=j}).toReal
  let R : (Fin 4 → ℤ) → ℤ → Prop := fun q j =>
    μ {p | p ∈ G ∧ state p=q ∧ vel p=j} ≠ 0
  let sep : ℤ → ℤ → Prop := fun j k => γ ≤ |δ*(j : ℝ)-δ*(k : ℝ)|
  have hcap' (q : Fin 4 → ℤ) (j : ℤ) : μ {p | state p=q ∧ vel p=j} ≤
      ENNReal.ofReal K*μ {p | state p=q}*ENNReal.ofReal (w j) := by
    rw [hstjoint,hst,show ENNReal.ofReal (w j)=π {r | ⌊r/δ⌋=j} from
      ENNReal.ofReal_toReal (measure_ne_top π _)]
    exact hcap q j
  have hcompat (q : Fin 4 → ℤ) (j : ℤ) (hz : μ {p | state p=q ∧ vel p=j} ≠ 0) : R q j := by
    have hh : μ {p | p ∈ G ∧ state p=q ∧ vel p=j} = μ {p | state p=q ∧ vel p=j} := by
      apply measure_congr
      filter_upwards [hGae] with p hp
      simp only [hp,true_and]
    exact fun hzero => hz (hh.symm.trans hzero)
  have hnear (j : ℤ) (_hj : j ∈ vel.range) :
      (∑ k ∈ vel.range, w k*(if sep j k then 0 else 1)) ≤ B := by
    have hh := finite_floor_palette_near π (γ := γ) hδ vel.range (δ*(j : ℝ))
    have hthin' : (π (Icc (δ*(j : ℝ)-(γ+δ)) (δ*(j : ℝ)+(γ+δ)))).toReal ≤ B := by
      have h := ENNReal.toReal_mono (by finiteness) (hthin (δ*(j : ℝ)))
      simpa only [ENNReal.toReal_ofReal hB0] using h
    apply le_trans ?_ (hh.trans hthin')
    apply Finset.sum_le_sum
    intro k _
    dsimp only [w,sep]
    rw [abs_sub_comm (δ*(j : ℝ)) (δ*(k : ℝ))]
  obtain ⟨j₁,_,j₂,_,hsep,hmass⟩ := simple_code_two_direction_witnesses μ state vel w R sep
    hK (fun j _ => ENNReal.toReal_nonneg) (finite_floor_palette_sum π δ vel.range)
    hcap' hcompat hB0 hB hnear
  refine ⟨G,state,vel,(fun q => R q j₁ ∧ R q j₂),j₁,j₂,hGm,hGμ,hG,hstate,hvel,hsep,hmass,?_⟩
  intro q hq
  obtain ⟨p₁,hp₁⟩ := nonempty_of_measure_ne_zero hq.1
  obtain ⟨p₂,hp₂⟩ := nonempty_of_measure_ne_zero hq.2
  exact ⟨p₁,hp₁.1,p₂,hp₂.1,hp₁.2.1,hp₂.2.1,
    (hvel p₁).symm.trans hp₁.2.2,(hvel p₂).symm.trans hp₂.2.2⟩

end Submission.Lib.K4CommonFieldCore
