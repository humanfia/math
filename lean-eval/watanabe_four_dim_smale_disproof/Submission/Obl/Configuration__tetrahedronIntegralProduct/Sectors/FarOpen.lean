import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarCylinder
import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

/-! # The open domain of an end chart -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open WeightedStokes CylinderSector Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section
variable (c : FarSector) {p q : SmoothLoop} (H : SmoothFamily p q)

abbrev sectorBox (D : ℝ) := openBox (cylinderLower D) (cylinderUpper D)

theorem sectorBox_open (D : ℝ) : IsOpen (sectorBox D) :=
  isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)

theorem valid_box {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) : c.sector.valid x :=
  coordinateSector_valid _ _ _ ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩

theorem positive_box {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) (l) : 0 < c.sector.ratios x l := by
  rw [coordinateSector_ratios]
  simpa only [cylinderLower_slot] using (hx (cylinderRatioSlots l) trivial).1

def raw (k : Fin 4) (x : Coord 19) : E := vertex (cylinderSpace (c.decode x)) k

theorem smoothAt_raw (k : Fin 4) {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) :
    ContDiffAt ℝ ∞ (c.raw k) x :=
  (contDiff_vertex k).contDiffAt.comp x (smooth_cylinderSpace.contDiffAt.comp x
    (c.smoothAt_decode (c.valid_box hx) (c.positive_box hx)))

theorem norm_raw_far {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) :
    ‖c.raw c.far x‖ = (c.invLength x)⁻¹ := by
  rw [raw,c.farPoint_eq _ (c.positive_box hx),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (c.invLength_pos (c.valid_box hx) (c.positive_box hx))),
    c.norm_direction (c.valid_box hx),mul_one]

/-- Conditions for agreement with the actual propagator and Cartesian weights.
The margin on the long chord makes its logarithmic cutoff identically one. -/
def chartOpen (R D : ℝ) : Set (Coord 19) :=
  {x | x ∈ sectorBox D ∧ R < ‖c.raw c.far x‖ ∧ ∀ k ≠ c.far,
    Real.exp 1 + ‖c.sector.point k x‖ < ‖c.raw c.far x‖ ∧
    2 * ‖c.transformed H k x‖ < ‖c.raw c.far x‖}

theorem isOpen_chartOpen (R D : ℝ) : IsOpen (c.chartOpen H R D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hR,hc⟩
  have hY := (c.smoothAt_raw c.far hx).continuousAt.norm
  have hh (k : Fin 4) : ∀ᶠ y in 𝓝 x, k ≠ c.far →
      Real.exp 1 + ‖c.sector.point k y‖ < ‖c.raw c.far y‖ ∧ 2 * ‖c.transformed H k y‖ < ‖c.raw c.far y‖ := by
    by_cases hk : k = c.far
    · simp [hk]
    · have h₁ := ((continuousAt_const.add (c.sector.smooth_point k).continuous.continuousAt.norm).eventually_lt
          hY (hc k hk).1)
      have h₂ := ((continuousAt_const.mul (c.smooth_transformed H k).continuous.continuousAt.norm).eventually_lt
          hY (hc k hk).2)
      filter_upwards [h₁,h₂] with y hy hz using fun _ ↦ ⟨hy,hz⟩
  filter_upwards [(sectorBox_open D).mem_nhds hx,hY.eventually_const_lt hR,
    Finset.univ.eventually_all.mpr (fun k _ ↦ hh k)] with y hy hY hy'
  exact ⟨hy,hY,fun k ↦ hy' k (Finset.mem_univ _)⟩

theorem injOn_decode (D : ℝ) : InjOn c.decode (sectorBox D) := by
  intro x hx y hy he
  have ht := congrArg (fun z : Coord 19 ↦ z 0) he
  have hs := congrArg cylinderSpace he
  rw [c.space_decode,c.space_decode] at hs
  have hz := configurationChart_inj c.projection.1 c.order c.ranks (x₁ := cylinderSpace x) (x₂ := cylinderSpace y) (c.positive_box hx) (c.positive_box hy)
    ((openFarChart_injective c.distinct) hs)
  calc
    x = cylinderPack (x 0) (cylinderSpace x) := (cylinderPack_eta _).symm
    _ = cylinderPack (y 0) (cylinderSpace y) := congrArg₂ cylinderPack ht hz
    _ = y := cylinderPack_eta _

theorem measurable_image (R D : ℝ) : MeasurableSet (c.decode '' c.chartOpen H R D) :=
  (c.isOpen_chartOpen H R D).measurableSet.image_of_continuousOn_injOn
    (fun _ hx ↦ (c.smoothAt_decode (c.valid_box hx.1) (c.positive_box hx.1)).continuousAt.continuousWithinAt)
    ((c.injOn_decode D).mono (fun _ hx ↦ hx.1))

@[simp] theorem base_decode (x : Coord 19) : parameter (cylinderSpace (c.decode x)) = c.sector.base x := by
  rw [space_decode,c.base_eq]
  rfl

theorem raw_injective {R D : ℝ} {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    Function.Injective (fun k ↦ c.raw k x) := by
  have hn (k : Fin 4) (hk : k ≠ c.far) : c.raw k x ≠ c.raw c.far x := by
    apply ne_of_apply_ne norm
    rw [raw,c.nearPoint_eq hk]
    linarith [(hx.2.2 k hk).1,Real.exp_pos 1]
  intro i j hij
  by_cases hi : i = c.far
  · subst i
    exact (by_contra (fun hj ↦ (hn j (Ne.symm hj)) hij.symm))
  by_cases hj : j = c.far
  · subst j
    exact False.elim (hn i hi hij)
  by_contra hs
  exact (c.sector.points_separated hs (c.valid_box hx.1) (c.positive_box hx.1))
    ((c.nearPoint_eq hi x).symm.trans (hij.trans (c.nearPoint_eq hj x)))

theorem image_subset (R D : ℝ) : c.decode '' c.chartOpen H R D ⊆ cylinderConfigurations := by
  rintro _ ⟨x,hx,rfl⟩
  have hv := c.valid_box hx.1
  refine ⟨hv.1,?_,c.raw_injective H hx⟩
  change parameter (cylinderSpace (c.decode x)) ∈ square
  rw [base_decode]
  exact hv.2.1

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector
