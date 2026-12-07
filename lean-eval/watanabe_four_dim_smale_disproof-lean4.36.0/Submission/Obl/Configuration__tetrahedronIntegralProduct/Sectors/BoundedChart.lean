-- Adapted from o003/x0008, 0994ff3, Submission/Obl/Disk__nontrivialFundamentalGroup/BoundedChart.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Sectors

/-!
# Euclidean charts for bounded configurations

Use two base coordinates, four center coordinates, three gap parameters and
nine transverse direction coordinates. The positive part of each compact
parameter box maps injectively to the eighteen-dimensional configuration space.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral
open Set Function
open scoped ContDiff

noncomputable section

/-- Pack four ordered vertices in the coordinate convention of the integral. -/
def packConfiguration (a : Base) (y : Fin 4 → E) : Total :=
  WithLp.toLp 2 (Fin.addCases (m := 2) (n := 16) (![a.1,a.2]) (fun k ↦
    let ij := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm k
    y ij.1 ij.2))

@[simp] theorem parameter_packConfiguration (a : Base) (y : Fin 4 → E) :
    parameter (packConfiguration a y) = a := rfl

@[simp] theorem vertex_packConfiguration (a : Base) (y : Fin 4 → E) (i : Fin 4) :
    vertex (packConfiguration a y) i = y i := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

theorem packConfiguration_eta (z : Total) : packConfiguration (parameter z) (vertex z) = z := by
  ext j
  fin_cases j <;> rfl

def chartRatios (z : Total) (l : Fin 3) : ℝ := z ⟨6 + l.val, by omega⟩

def chartCoordinates (z : Total) (l j : Fin 3) : ℝ := z ⟨9 + 3 * l.val + j.val, by omega⟩

abbrev ChartData := Base × E × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)

/-- Pack the center, scale ratios and transverse directions as Euclidean coordinates. -/
def packChart (d : ChartData) : Total :=
  WithLp.toLp 2 (Fin.addCases (m := 2) (n := 16) (![d.1.1,d.1.2])
    (Fin.addCases (m := 4) (n := 12) (fun i ↦ d.2.1 i)
      (Fin.addCases (m := 3) (n := 9) d.2.2.1 (fun k ↦
        let lj := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm k
        d.2.2.2 lj.1 lj.2))))

@[simp] theorem parameter_packChart (d : ChartData) : parameter (packChart d) = d.1 := rfl

@[simp] theorem center_packChart (d : ChartData) : vertex (packChart d) 0 = d.2.1 := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ratios_packChart (d : ChartData) : chartRatios (packChart d) = d.2.2.1 := by
  funext l
  fin_cases l <;> rfl

@[simp] theorem coordinates_packChart (d : ChartData) : chartCoordinates (packChart d) = d.2.2.2 := by
  funext l j
  fin_cases l <;> fin_cases j <;> rfl

theorem packChart_eta (z : Total) : packChart (parameter z,vertex z 0,chartRatios z,chartCoordinates z) = z := by
  ext j
  fin_cases j <;> rfl

theorem contDiff_packChart : ContDiff ℝ ∞ packChart := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> dsimp [packChart,Fin.addCases,finProdFinEquiv] <;> fun_prop

theorem contDiff_chartRatios (l : Fin 3) : ContDiff ℝ ∞ (fun z ↦ chartRatios z l) := by
  unfold chartRatios
  fun_prop

theorem contDiff_chartCoordinates (l j : Fin 3) : ContDiff ℝ ∞ (fun z ↦ chartCoordinates z l j) := by
  unfold chartCoordinates
  fun_prop

theorem contDiff_parameter : ContDiff ℝ ∞ parameter := by unfold parameter; fun_prop

theorem contDiff_vertex (i : Fin 4) : ContDiff ℝ ∞ (fun z ↦ vertex z i) := by unfold vertex; fun_prop

/-- The sector chart in the coordinates used by the tetrahedron density. -/
def configurationChart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (z : Total) : Total :=
  packConfiguration (parameter z) (fun i ↦ sectorPosition t ρ (vertex z 0)
    (chartRatios z) (chartCoordinates z) (π.symm i))

theorem contDiff_configurationChart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    ContDiff ℝ ∞ (configurationChart t π ρ) := by
  let y (i : Fin 4) (z : Total) :=
    sectorPosition t ρ (vertex z 0) (chartRatios z) (chartCoordinates z) (π.symm i)
  have hy (i) : ContDiff ℝ ∞ (y i) :=
    contDiff_sectorPosition t ρ (contDiff_vertex 0) contDiff_chartRatios contDiff_chartCoordinates _
  let u (z : Total) : Total := packConfiguration (parameter z) (fun i ↦ y i z)
  change ContDiff ℝ ∞ u
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.addCases (m := 2) (n := 16) (fun l ↦ ?_) (fun k ↦ ?_) i
  · fin_cases l <;> change ContDiff ℝ ∞ (fun z : Total ↦ z _) <;> fun_prop
  · let ij := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm k
    simpa only [u, packConfiguration, WithLp.ofLp_toLp, Fin.addCases_right] using
      (contDiff_piLp 2).mp (hy ij.1) ij.2

private def positiveChart : Set Total := {z | ∀ l, 0 < chartRatios z l}

theorem configurationChart_inj (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    InjOn (configurationChart t π ρ) positiveChart := by
  intro x hx y _ he
  have hab : parameter x = parameter y := by
    simpa only [configurationChart, parameter_packConfiguration] using congrArg parameter he
  have hv (i) := congrArg (fun z ↦ vertex z (π i)) he
  simp only [configurationChart,vertex_packConfiguration,Equiv.symm_apply_apply] at hv
  obtain ⟨hb,hr,hq⟩ := sectorPosition_inj t ρ hx hv
  rw [← packChart_eta x, ← packChart_eta y, hab, hb, hr, hq]

private theorem sector_vertices_injective (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    {r : Fin 3 → ℝ} (hr : ∀ l, 0 < r l) (q : Fin 3 → Fin 3 → ℝ) :
    Injective (sectorPosition t ρ b r q) := by
  have hne {i j : Fin 4} (h : i < j) : sectorPosition t ρ b r q i ≠ sectorPosition t ρ b r q j := by
    intro he
    have hx := sectorChord_factorization t ρ b r q h
    rw [he,sub_self] at hx
    exact (smul_ne_zero (sectorScale_pos ρ hr _).ne' (sectorChord_ne_zero t ρ (fun l ↦ (hr l).le) q h)) hx.symm
  exact fun _ _ h ↦ (le_of_not_gt fun h' ↦ hne h' h.symm).antisymm (le_of_not_gt fun h' ↦ hne h' h)

theorem configurationChart_mem (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) {z : Total}
    (hb : parameter z ∈ square) (hz : ∀ l, 0 < chartRatios z l) : configurationChart t π ρ z ∈ configurations := by
  refine ⟨hb,?_⟩
  intro i j h
  apply π.symm.injective
  apply sector_vertices_injective t ρ (vertex z 0) hz (chartCoordinates z)
  simpa only [configurationChart, vertex_packConfiguration] using h

/-- Compact coordinate box allowing all collision strata for a bounded configuration. -/
def chartBox (s : ℝ × ℝ) (B : ℝ) : Set Total :=
  packChart '' (square ×ˢ Metric.closedBall (0 : E) B ×ˢ
    Set.Icc (0 : Fin 3 → ℝ) (![‖chordProjection s.1‖ * (2 * B),1,1]) ×ˢ
    Set.Icc (fun _ _ : Fin 3 ↦ -s.2) (fun _ _ ↦ s.2))

theorem chartBox_isCompact (s : ℝ × ℝ) (B : ℝ) : IsCompact (chartBox s B) :=
  ((isCompact_Icc.prod isCompact_Icc).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod isCompact_Icc))).image contDiff_packChart.continuous

theorem chartBox_base {s : ℝ × ℝ} {B : ℝ} {x : Total} (hx : x ∈ chartBox s B) : parameter x ∈ square := by
  obtain ⟨d,hd,rfl⟩ := hx
  exact hd.1

theorem chartBox_ratios {s : ℝ × ℝ} {B : ℝ} {x : Total} (hx : x ∈ chartBox s B) :
    ∀ l, 0 ≤ chartRatios x l := by
  obtain ⟨d,hd,rfl⟩ := hx
  intro l
  rw [ratios_packChart]
  exact hd.2.2.1.1 l

def chartDomain (s : ℝ × ℝ) (B : ℝ) : Set Total := chartBox s B ∩ positiveChart

theorem chartDomain_measurableSet (s : ℝ × ℝ) (B : ℝ) : MeasurableSet (chartDomain s B) :=
  (chartBox_isCompact s B).measurableSet.inter <| by
    change MeasurableSet {z | ∀ l, 0 < chartRatios z l}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l ↦ (isOpen_lt continuous_const (contDiff_chartRatios l).continuous).measurableSet

/-- Configurations with all four vertices in a fixed ball, including those
arbitrarily close to any collision pattern. -/
def boundedConfigurations (B : ℝ) : Set Total :=
  {z | z ∈ configurations ∧ ∀ i, ‖vertex z i‖ ≤ B}

/-- For each bound the positive parts of finitely many compact charts cover
the bounded configuration locus. -/
theorem finite_chart_image_cover : ∃ charts : Finset (ℝ × ℝ), ∀ B : ℝ,
    boundedConfigurations B ⊆ ⋃ s ∈ charts, ⋃ (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      configurationChart s.1 π ρ '' chartDomain s B := by
  obtain ⟨charts, hcover⟩ := bounded_sector_cover
  refine ⟨charts,?_⟩
  intro B z hz
  obtain ⟨s,hs,π,ρ,b,r,q,_,hb,hr,hr₁,hr₂,hr₀,hq,he⟩ :=
    hcover B (vertex z) hz.1.2 hz.2
  let d : ChartData := (parameter z,b,r,q)
  have hd : packChart d ∈ chartBox s B := by
    refine ⟨d, ⟨hz.1.1,?_,⟨?_,?_⟩,?_,?_⟩,rfl⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm,d] using hb
    · exact fun l ↦ (hr l).le
    · intro l
      fin_cases l <;> assumption
    · exact fun l j ↦ (abs_lt.mp (hq l j)).1.le
    · exact fun l j ↦ (abs_lt.mp (hq l j)).2.le
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,mem_iUnion.mpr ⟨π,mem_iUnion.mpr ⟨ρ,
    packChart d,⟨hd,?_⟩,?_⟩⟩⟩⟩
  · change ∀ l, 0 < chartRatios (packChart d) l
    simpa only [ratios_packChart] using hr
  · simp only [configurationChart, parameter_packChart,center_packChart,ratios_packChart,coordinates_packChart]
    apply Eq.trans _ (packConfiguration_eta z)
    apply congrArg (packConfiguration (parameter z))
    funext i
    simpa [d] using he (π.symm i)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
