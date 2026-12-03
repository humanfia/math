/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/CommonAffineAt.lean. -/
import Submission.Lib.K4CommonFieldCore.FieldScales
import Submission.Lib.K4CommonFieldCore.BilinearFromWitnesses
import Submission.Lib.K4CommonFieldCore.BilinearTransfer
import Submission.Lib.K4CommonFieldCore.NearAxisExclusion
import Submission.Lib.K4CommonFieldCore.AffineFieldReturn

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal Classical

private theorem axis_bound_of_velocity_bin {b v v₀ H δ : ℝ} {j : ℤ}
    (hH : 1 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hraw : |b|+|v|+|v₀| ≤ H)
    (hj : ⌊v/δ⌋=j) : |δ*(j : ℝ)-v₀| ≤ 2*H := by
  have hround : |v-δ*(j : ℝ)| ≤ δ := by simpa only [hj] using scaled_floor_error hδ v
  calc _ ≤ |δ*(j : ℝ)-v|+|v-v₀| := abs_sub_le _ _ _
    _ ≤ δ+(|v|+|v₀|) := add_le_add (by simpa only [abs_sub_comm] using hround) (abs_sub _ _)
    _ ≤ 2*H := by linarith [abs_nonneg b]

private theorem actual_grid_box {α : Type*} (p : FieldScales) (hp : p.Valid)
    (b v : α → ℝ) (v₀ : ℝ) {u w : ℝ} (hgap : p.γ ≤ |u-w|)
    (hu : |u| ≤ 2*p.H) (hw : |w| ≤ 2*p.H)
    (hraw : ∀ l, |b l|+|v l|+|v₀| ≤ p.H) (z : α × ℝ) (htime : z.2 ∈ Icc (0 : ℝ) 1) :
    |gridX u w z.2 (b z.1+z.2*(v z.1-v₀))| ≤ 2*p.B ∧
      |gridY u w z.2 (b z.1+z.2*(v z.1-v₀))| ≤ 2*p.B := by
  have hH0 : 0 ≤ p.H := zero_le_one.trans hp.H_lower
  have ht : |z.2| ≤ 2*p.H := by rw [abs_of_nonneg htime.1]; linarith [htime.2,hp.H_lower]
  have hz : |b z.1+z.2*(v z.1-v₀)| ≤ 2*p.H := by
    calc _ ≤ |b z.1|+|z.2| * |v z.1-v₀| := by
          simpa only [abs_mul] using abs_add_le (b z.1) (z.2*(v z.1-v₀))
      _ ≤ |b z.1|+1*(|v z.1|+|v₀|) := add_le_add le_rfl
          (mul_le_mul (by rw [abs_of_nonneg htime.1]; exact htime.2)
            (abs_sub _ _) (abs_nonneg _) zero_le_one)
      _ ≤ 2*p.H := by simpa only [one_mul] using (show |b z.1|+(|v z.1|+|v₀|) ≤ 2*p.H by
          linarith [hraw z.1])
  have hh := grid_coordinates_bound (by positivity : 0 ≤ 2*p.H)
    (by positivity : 0 ≤ 2*p.H) hp.direction_gap_pos hgap hu hw ht hz
  exact ⟨hh.1.trans (hp.box_budget.trans (by linarith [hp.box_pos])),
    hh.2.trans (hp.box_budget.trans (by linarith [hp.box_pos]))⟩

/-- Complete analytic common-field construction at any valid numerical
scales. Only choosing the scales and comparing powers remain outside. -/
theorem common_affine_at_of_valid {α : Type*} [MeasurableSpace α]
    (p : FieldScales) (hp : p.Valid)
    (ν : Measure α) [IsProbabilityMeasure ν]
    (μ : Measure (α × ℝ)) [IsProbabilityMeasure μ] (π : Measure ℝ) [IsProbabilityMeasure π]
    (b v : α → ℝ) (v₀ : ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (hb : Measurable b) (hv : Measurable v) (hf : Measurable f)
    (menu : (ℤ × ℤ) → Finset (Fin 3 → ℝ))
    (hraw : ∀ l, |b l|+|v l|+|v₀| ≤ p.H)
    (hdom : μ ≤ ENNReal.ofReal p.H • (ν.prod volume))
    (htime : ∀ᵐ z ∂μ, z.2 ∈ Icc (0 : ℝ) 1)
    (hfbound : ∀ᵐ z ∂μ, ∀ i, |f z i| ≤ p.H)
    (hmenuCard : ∀ c, ((menu c).card : ℝ) ≤ p.H)
    (hmenuBound : ∀ c, ∀ z ∈ menu c, ∀ i, |z i| ≤ p.H)
    (hfit : ∀ᵐ z ∂μ, ∃ a ∈ menu (⌊b z.1/p.χb⌋,⌊v z.1/p.χv⌋),
      |f z 0-a 0-a 1*z.2| ≤ p.H*p.e ∧ |f z 1-a 2| ≤ p.H*p.e)
    (hposition : ∀ q : Fin 2 → ℤ,
      μ {z | (![⌊z.2/p.δ⌋,⌊(b z.1+z.2*(v z.1-v₀))/p.δ⌋] : Fin 2 → ℤ)=q} ≤
        ENNReal.ofReal (p.H*p.δ^2))
    (hpalette : ∀ (q : Fin 4 → ℤ) (j : ℤ),
      μ {z | fieldStateCode b v v₀ p.δ p.e f z=q ∧ ⌊v z.1/p.δ⌋=j} ≤
        ENNReal.ofReal p.H*μ {z | fieldStateCode b v v₀ p.δ p.e f z=q}*
          π {w | ⌊w/p.δ⌋=j})
    (hthinDir : ∀ x : ℝ, π (Icc (x-(p.γ+p.δ)) (x+(p.γ+p.δ))) ≤ ENNReal.ofReal p.bdir)
    (hthinFar : ∀ x : ℝ, π (Icc (x-(p.r+2*p.δ)) (x+(p.r+2*p.δ))) ≤ ENNReal.ofReal p.bfar) :
    ∃ z : Fin 4 → ℝ, (∀ i, |z i| ≤ p.coefficientBound) ∧
      ENNReal.ofReal (p.m/2) ≤ μ {q |
        |f q 0-(z 0+z 1*q.2+z 2*(b q.1+q.2*(v q.1-v₀)))| ≤ p.finalError ∧ |f q 1-z 3| ≤ p.E} := by
  have hH0 : 0 ≤ p.H := zero_le_one.trans hp.H_lower
  have hH : 0 < p.H := zero_lt_one.trans_le hp.H_lower
  let P (z : α × ℝ) := ∃ a ∈ menu (⌊b z.1/p.χb⌋,⌊v z.1/p.χv⌋),
    |f z 0-a 0-a 1*z.2| ≤ p.H*p.e ∧ |f z 1-a 2| ≤ p.H*p.e
  have hgood : ∀ᵐ z ∂μ, z.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, |f z i| ≤ p.H) ∧ P z := by
    filter_upwards [htime,hfbound,hfit] with z ht hb hf
    exact ⟨ht,hb,hf⟩
  obtain ⟨G,state,vel,keep,j₀,j₁,hGm,hGμ,hG,hstate,hvel,hgap,hmass,hwitness⟩ :=
    exists_field_state_directions μ π b v f hb hv hf P hp.H_lower hp.delta_pos hp.error_pos
      (hp.fine_mesh.trans hp.grid_error) hraw hgood hH hpalette hp.near_direction_nonneg
      hp.near_direction_small hthinDir
  let u : ℝ := p.δ*(j₀ : ℝ)-v₀
  let w : ℝ := p.δ*(j₁ : ℝ)-v₀
  have hgap' : p.γ ≤ |u-w| := by
    convert hgap using 1
    congr 1
    ring
  have hdensity : 0 < p.density := sub_pos.mpr hp.near_direction_small
  have hmass0 : μ {z | keep (state z)} ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr hdensity).trans_le hmass)
  obtain ⟨z₀,hz₀⟩ := nonempty_of_measure_ne_zero hmass0
  obtain ⟨z₁,hz₁,z₂,hz₂,_,_,hv₁,hv₂⟩ := hwitness (state z₀) hz₀
  have hu : |u| ≤ 2*p.H := axis_bound_of_velocity_bin hp.H_lower hp.delta_pos hp.delta_le_one (hraw z₁.1) hv₁
  have hw : |w| ≤ 2*p.H := axis_bound_of_velocity_bin hp.H_lower hp.delta_pos hp.delta_le_one (hraw z₂.1) hv₂
  have hnear (z : α × ℝ) (j : ℤ) (hj : ⌊v z.1/p.δ⌋=j) :
      |v z.1-((p.δ*(j : ℝ)-v₀)+v₀)| ≤ p.δ := by
    simpa only [sub_add_cancel,hj] using scaled_floor_error hp.delta_pos (v z.1)
  have hW₀ (q : Fin 4 → ℤ) (hq : keep q) : ∃ z ∈ G,
      fieldStateCode b v v₀ p.δ p.e f z=q ∧ |v z.1-(u+v₀)| ≤ p.δ := by
    obtain ⟨z,hz,z',hz',hs,_,hvl,_⟩ := hwitness q hq
    exact ⟨z,hz,(hstate z hz).symm.trans hs,hnear z j₀ hvl⟩
  have hW₁ (q : Fin 4 → ℤ) (hq : keep q) : ∃ z ∈ G,
      fieldStateCode b v v₀ p.δ p.e f z=q ∧ |v z.1-(w+v₀)| ≤ p.δ := by
    obtain ⟨z',hz',z,hz,_,hs,_,hvl⟩ := hwitness q hq
    exact ⟨z,hz,(hstate z hz).symm.trans hs,hnear z j₁ hvl⟩
  have hGtime : ∀ z ∈ G, z.2 ∈ Icc (0 : ℝ) 1 := fun z hz => (hG z hz).1
  obtain ⟨β,c,hβ,hc,hmB⟩ := bilinear_field_of_transverse_witnesses μ b v f state keep G hGm hGμ
    menu hdensity hp.H_lower (by linarith [hp.H_lower] : 2 ≤ 2*p.H) hp.box_pos hH hp.interpolation_bound_lower
    hp.direction_gap_pos hgap' hu hw hp.delta_pos hp.delta_le_one hp.grid_mesh_pos hp.anchor_gap_pos
    hp.error_pos hp.fine_mesh hp.grid_error hp.grid_box hp.chart_b_pos hp.chart_v_pos hp.chart_mesh
    hp.velocity_mesh hp.box_budget hp.coefficient_budget hmass hraw hGtime hstate hposition
    hmenuCard hmenuBound (fun z hz => (hG z hz).2.2) hW₀ hW₁ hp.interpolation_budget
  have hβ' (i : Fin 4) : |β i| ≤ p.Kβ := (hβ i).trans hp.beta_budget
  have hc' : |c| ≤ p.Kβ := hc.trans hp.constant_budget
  let keepField (q : Fin 4 → ℤ) := keep q ∧
    |p.e*(q 2 : ℝ)-bilinearValue β (stateSnapX u w p.δ p.ω q) (stateSnapY u w p.δ p.ω q)| ≤
      p.snapError ∧ |p.e*(q 3 : ℝ)-c| ≤ 7*p.rowError
  have hmassField : ENNReal.ofReal p.m ≤ μ {z | keepField (state z)} :=
    (ENNReal.ofReal_le_ofReal hp.mass_floor).trans hmB
  have hGae : ∀ᵐ z ∂μ, z ∈ G := by rw [← hGμ]; exact ae_restrict_mem hGm
  have hst (q : Fin 4 → ℤ) : μ {z | state z=q}=μ {z | fieldStateCode b v v₀ p.δ p.e f z=q} := by
    apply measure_congr
    filter_upwards [hGae] with z hz
    simp only [hstate z hz]
  have hpalette' (q : Fin 4 → ℤ) (j : ℤ) : μ {z | state z=q ∧ vel z=j} ≤
      ENNReal.ofReal p.H*μ {z | state z=q}*π {w | ⌊w/p.δ⌋=j} := by
    have hjoint : μ {z | state z=q ∧ vel z=j}=
        μ {z | fieldStateCode b v v₀ p.δ p.e f z=q ∧ ⌊v z.1/p.δ⌋=j} := by
      apply measure_congr
      filter_upwards [hGae] with z hz
      simp only [hstate z hz,hvel z]
    rw [hjoint,hst]
    exact hpalette q j
  let S : Set (α × ℝ) := {z | keepField (state z) ∧ z ∈ G ∧
    p.r < |v z.1-(u+v₀)| ∧ p.r < |v z.1-(w+v₀)|}
  have hSm : MeasurableSet S := by
    have hkeep := state.measurableSet_preimage {q | keepField q}
    have hfar₀ : MeasurableSet {z : α × ℝ | p.r < |v z.1-(u+v₀)|} :=
      measurableSet_lt measurable_const (((hv.comp measurable_fst).sub_const _).abs)
    have hfar₁ : MeasurableSet {z : α × ℝ | p.r < |v z.1-(w+v₀)|} :=
      measurableSet_lt measurable_const (((hv.comp measurable_fst).sub_const _).abs)
    convert hkeep.inter (hGm.inter (hfar₀.inter hfar₁)) using 1
    ext z
    rfl
  have hSmass : ENNReal.ofReal (p.m/2) ≤ μ S :=
    whole_state_two_axis_exclusion μ state vel (fun z => v z.1) π keepField G hGm hGμ
      hp.delta_pos hH0 hp.near_axis_nonneg hp.mass_pos hvel hpalette'
      (hthinFar (u+v₀)) (hthinFar (w+v₀)) hp.half_budget hmassField
  have hrep (q : Fin 4 → ℤ) (hq : keep q) :
      |stateGridX u w p.δ q| ≤ p.B ∧ |stateGridY u w p.δ q| ≤ p.B := by
    obtain ⟨z,hz,hqz,_⟩ := hW₀ q hq
    have hh := state_grid_coordinates_bound b v v₀ f hp.H_lower (by positivity : 0 ≤ 2*p.H)
      hp.direction_gap_pos hgap' hu hw hp.delta_pos hp.delta_le_one hp.error_pos
      (hGtime z hz) (hraw z.1) hqz
    exact ⟨hh.1.trans hp.box_budget,hh.2.trans hp.box_budget⟩
  have hsnaps (q : Fin 4 → ℤ) (hq : keep q) :
      |stateSnapX u w p.δ p.ω q| ≤ 2*p.B ∧ |stateSnapY u w p.δ p.ω q| ≤ 2*p.B := by
    have hh := hrep q hq
    exact ⟨(floor_snap_abs_le hp.grid_mesh_pos hh.1).trans (by linarith [hp.grid_box]),
      (floor_snap_abs_le hp.grid_mesh_pos hh.2).trans (by linarith [hp.grid_box])⟩
  have hactual (z : α × ℝ) (hz : z ∈ S) :
      |f z 0-bilinearValue β (gridX u w z.2 (b z.1+z.2*(v z.1-v₀)))
        (gridY u w z.2 (b z.1+z.2*(v z.1-v₀)))| ≤ p.E ∧ |f z 1-c| ≤ p.E := by
    have hcoords := actual_grid_box p hp b v v₀ hgap' hu hw hraw z (hGtime z hz.2.1)
    have hsnap := hsnaps (state z) hz.1.1
    have hh := field_fit_of_snapped_state_fit b v v₀ f β hp.delta_pos hp.grid_mesh_pos hp.error_pos
      (by positivity : 0 ≤ 2*p.H) hp.direction_gap_pos (zero_le_one.trans hp.beta_bound_lower)
      (mul_nonneg (by norm_num) hp.box_pos.le) hgap' hu hw (hstate z hz.2.1).symm hβ'
      hcoords.1 hcoords.2 hsnap.1 hsnap.2 hz.1.2.1 hz.1.2.2
    exact ⟨hh.1.trans hp.actual_error_budget,hh.2.trans hp.second_error_budget⟩
  exact affine_field_of_original_bilinear_fit ν μ b v v₀ f S hSm β c
    (fun l => menu (⌊b l/p.χb⌋,⌊v l/p.χv⌋)) hp.direction_gap_pos hgap' hp.far_radius_pos
    hH (div_pos hp.mass_pos (by norm_num)) hp.H_lower hp.beta_bound_lower hp.actual_error_nonneg
    (mul_nonneg hH0 hp.error_pos.le) (hu.trans hp.axes_budget) (hw.trans hp.axes_budget)
    hβ' hc' hdom hSmass (fun z hz => hGtime z hz.2.1) (fun z hz => hz.2.2.1.le)
    (fun z hz => hz.2.2.2.le) (fun z hz => actual_grid_box p hp b v v₀ hgap' hu hw hraw z
      (hGtime z hz.2.1)) hactual (fun l => hmenuCard _)
    (fun z hz => by obtain ⟨a,ha,ha₀,_⟩ := (hG z hz.2.1).2.2; exact ⟨a,ha,ha₀⟩)

end Submission.Lib.K4CommonFieldCore
