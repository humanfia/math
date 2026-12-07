-- Adapted from o003/x0008, 57d68a2, Submission/Obl/Disk__nontrivialFundamentalGroup/FarDomain.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarChart

/-!
# Compact coordinate domains for the one-point end

A chart records a finite anchor distinct from the escaping vertex. Its
compact domain controls the other three positions and the length of the
auxiliary chord. Positive gap parameters recover the original configurations.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Set Function
open scoped ContDiff

noncomputable section

structure FarSector where
  projection : ℝ × ℝ
  order : Equiv.Perm (Fin 4)
  ranks : Equiv.Perm (Fin 3)
  far : Fin 4
  anchor : Fin 4
  distinct : anchor ≠ far

namespace FarSector

variable (c : FarSector)

def auxiliary : Total → Total := configurationChart c.projection.1 c.order c.ranks

def position (k : Fin 4) (x : Total) : E := vertex (c.auxiliary x) k

theorem position_eq (k : Fin 4) (x : Total) : c.position k x =
    sectorPosition c.projection.1 c.ranks (vertex x 0) (chartRatios x) (chartCoordinates x) (c.order.symm k) := by
  simp only [position,auxiliary,configurationChart,vertex_packConfiguration]

theorem smooth_auxiliary : ContDiff ℝ ∞ c.auxiliary := contDiff_configurationChart _ _ _

theorem smooth_position (k : Fin 4) : ContDiff ℝ ∞ (c.position k) := (contDiff_vertex k).comp c.smooth_auxiliary

def toConfiguration : Total → Total := openFarChart c.far c.anchor ∘ c.auxiliary

@[simp] theorem base_eq (x : Total) : parameter (c.toConfiguration x) = parameter x := by
  simp only [toConfiguration,Function.comp_apply,parameter_openFar,auxiliary,configurationChart,parameter_packConfiguration]

theorem vertex_far (x : Total) : vertex (c.toConfiguration x) c.far =
    spatialInversion (c.position c.far x - c.position c.anchor x) := by
  simp [toConfiguration,vertex_openFar,position]

theorem vertex_near {k : Fin 4} (hk : k ≠ c.far) (x : Total) :
    vertex (c.toConfiguration x) k = c.position k x := by
  simp [toConfiguration,vertex_openFar,position,hk]

/-- Compact closure, with near positions bounded and far inverse norm
at most the reciprocal of the requested distance. -/
def box (R M : ℝ) : Set Total :=
  chartBox c.projection (R+1) ∩
    {x | (∀ k : {k : Fin 4 // k ≠ c.far}, ‖c.position k.val x‖ ≤ R) ∧
      ‖c.position c.far x - c.position c.anchor x‖ ≤ M⁻¹}

theorem compact_box (R M : ℝ) : IsCompact (c.box R M) := by
  apply (chartBox_isCompact _ _).inter_right
  change IsClosed ({x | ∀ k : {k : Fin 4 // k ≠ c.far}, ‖c.position k.val x‖ ≤ R} ∩
    {x | ‖c.position c.far x - c.position c.anchor x‖ ≤ M⁻¹})
  apply IsClosed.inter _ (isClosed_le ((c.smooth_position _).continuous.sub (c.smooth_position _).continuous).norm continuous_const)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_le (c.smooth_position k.val).continuous.norm continuous_const

def domain (R M : ℝ) : Set Total := c.box R M ∩ chartDomain c.projection (R+1)

theorem measurable_domain (R M : ℝ) : MeasurableSet (c.domain R M) :=
  (c.compact_box R M).measurableSet.inter (chartDomain_measurableSet _ _)

theorem domain_positive {R M : ℝ} {x : Total} (hx : x ∈ c.domain R M) : ∀ l, 0 < chartRatios x l := hx.2.2

theorem auxiliary_mem {R M : ℝ} {x : Total} (hx : x ∈ c.domain R M) : c.auxiliary x ∈ configurations :=
  configurationChart_mem _ _ _ (chartBox_base hx.1.1) (c.domain_positive hx)

theorem smoothAt_toConfiguration {R M : ℝ} {x : Total} (hx : x ∈ c.domain R M) :
    ContDiffAt ℝ ∞ c.toConfiguration x :=
  (smoothAt_openFarChart _ _ ((c.auxiliary_mem hx).2.ne c.distinct.symm)).comp x c.smooth_auxiliary.contDiffAt

theorem injOn_toConfiguration (R M : ℝ) : InjOn c.toConfiguration (c.domain R M) := by
  intro x hx y hy h
  exact configurationChart_inj _ _ _ hx.2.2 hy.2.2 ((openFarChart_injective c.distinct) h)

theorem norm_far_lower {R M : ℝ} (hM : 0 < M) {x : Total} (hx : x ∈ c.domain R M) :
    M ≤ ‖vertex (c.toConfiguration x) c.far‖ := by
  rw [c.vertex_far,norm_spatialInversion]
  have hn := (c.auxiliary_mem hx).2.ne c.distinct.symm
  exact (le_inv_comm₀ hM (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mpr hx.1.2.2

theorem configuration_mem {R M : ℝ} (hM : 0 < M) (hRM : R < M) {x : Total} (hx : x ∈ c.domain R M) :
    c.toConfiguration x ∈ configurations := by
  refine ⟨by rw [c.base_eq]; exact chartBox_base hx.1.1,?_⟩
  have hn {k : Fin 4} (hk : k ≠ c.far) : vertex (c.toConfiguration x) k ≠ vertex (c.toConfiguration x) c.far := by
    intro he
    have hv := congrArg norm he
    rw [c.vertex_near hk] at hv
    linarith [hx.1.2.1 ⟨k,hk⟩, c.norm_far_lower hM hx]
  intro k l he
  by_cases hk : k = c.far <;> by_cases hl : l = c.far
  · exact hk.trans hl.symm
  · exact False.elim (hn hl (he.symm.trans (congrArg _ hk)))
  · exact False.elim (hn hk (he.trans (congrArg _ hl)))
  · rw [c.vertex_near hk,c.vertex_near hl] at he
    exact (c.auxiliary_mem hx).2 he

/-- The distinguished displacement towards the auxiliary fourth vertex
is a smooth nonzero vector times one of the three gap scales. -/
theorem exists_vector_factor : ∃ (m : Fin 3) (v : Total → E), ContDiff ℝ ∞ v ∧
    (∀ x, (∀ l, 0 ≤ chartRatios x l) → v x ≠ 0) ∧ ∀ x,
    c.position c.far x - c.position c.anchor x = sectorScale c.ranks (chartRatios x) m • v x := by
  obtain ⟨m,v,hs,hn,he⟩ := exists_smooth_sector_chord c.projection.1 c.ranks (fun x ↦ vertex x 0)
    contDiff_chartRatios contDiff_chartCoordinates (c.order.symm.injective.ne c.distinct)
  exact ⟨m,v,hs,hn,fun x ↦ by simpa only [c.position_eq] using he x⟩

end FarSector

/-- A finite set of scalar projections suffices also at infinity. Every
configuration having one vertex past M and the remaining three within R
is represented in one of the corresponding compactified ends. -/
theorem finite_far_cover : ∃ charts : Finset (ℝ × ℝ), ∀ (R M : ℝ) (z : Total) (i : Fin 4),
    1 ≤ M → z ∈ configurations → M ≤ ‖vertex z i‖ → (∀ k ≠ i, ‖vertex z k‖ ≤ R) →
    ∃ s ∈ charts, ∃ (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (a : {a : Fin 4 // a ≠ i}),
      let c : FarSector := ⟨s,π,ρ,i,a.val,a.prop⟩
      z ∈ c.toConfiguration '' c.domain R M := by
  obtain ⟨charts,hcharts⟩ := finite_chart_image_cover
  refine ⟨charts,?_⟩
  intro R M z i hM hz hfar hnear
  obtain ⟨a,ha,hz'⟩ := exists_bounded_closeFar hz i (hM.trans hfar) hnear
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hcharts (R+1) hz')
  obtain ⟨hs,h⟩ := mem_iUnion.mp hs
  obtain ⟨π,h⟩ := mem_iUnion.mp h
  obtain ⟨ρ,x,hx,he⟩ := mem_iUnion.mp h
  let c : FarSector := ⟨s,π,ρ,i,a,ha⟩
  have haux : c.auxiliary x = closeFarChart i a z := he
  refine ⟨s,hs,π,ρ,⟨a,ha⟩,x,⟨⟨hx.1,?_,?_⟩,hx⟩,?_⟩
  · intro k
    change ‖vertex (c.auxiliary x) k.val‖ ≤ R
    rw [haux,vertex_closeFar,ite_eq_right k.prop]
    exact hnear k.val k.prop
  · change ‖vertex (c.auxiliary x) i - vertex (c.auxiliary x) a‖ ≤ M⁻¹
    rw [haux,vertex_closeFar,vertex_closeFar,ite_eq_left rfl,ite_eq_right ha,add_sub_cancel_left,norm_spatialInversion]
    exact inv_anti₀ (zero_lt_one.trans_le hM) hfar
  · change openFarChart i a (c.auxiliary x) = z
    rw [haux,open_closeFar ha]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
