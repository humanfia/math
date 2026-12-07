import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O073.ExteriorCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.CoordinateLocalization
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.DiskCharts

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:13-31, lib 73afa41051ce.
/-- A single witness to the local image-chart condition. -/
structure ImmersionChart (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (z : Disk) where
  U : Set Disk
  O : Set Y
  φ : OpenPartialHomeomorph E (ℂ × ℝ)
  open_U : IsOpen U
  mem_U : z ∈ U
  inj_d : InjOn d U
  mapsTo : MapsTo d U O
  open_O : IsOpen O
  mem_O : d z ∈ O
  inj_q : InjOn q O
  source : q '' O = φ.source
  smooth : ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source
  smooth_symm : ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target
  interior : ‖(z : ℂ)‖ < 1 → ∀ x ∈ O, x ∈ d '' U ↔ (φ (q x)).2 = 0
  boundary : ‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
    (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
    (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersedCharts.nonempty_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:33-36, lib 73afa41051ce.
theorem ImmersedCharts.nonempty_chart {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hd : ImmersedCharts q ρ d) (z : Disk) : Nonempty (ImmersionChart q ρ d z) := by
  obtain ⟨U, O, φ, hU, hzU, hi, hm, hO, hzO, hq, hs, hφ, hφs, hint, hbd⟩ := hd z
  exact ⟨⟨U, O, φ, hU, hzU, hi, hm, hO, hzO, hq, hs, hφ, hφs, hint, hbd⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension
variable {Y : Type*} [TopologicalSpace Y]
namespace ImmersionChart
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk}
variable (C : ImmersionChart q ρ d z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.mem_source, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:42-44, lib 73afa41051ce.
lemma mem_source {x : Y} (hx : x ∈ C.O) : q x ∈ C.φ.source := by
  rw [← C.source]
  exact ⟨x, hx, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.continuousOn_coordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:46-48, lib 73afa41051ce.
lemma continuousOn_coordinates (hq : Continuous q) :
    ContinuousOn (fun x => C.φ (q x)) C.O :=
  C.φ.continuousOn.comp hq.continuousOn (fun _ hx => C.mem_source hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.continuous_parameter_coordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:50-53, lib 73afa41051ce.
lemma continuous_parameter_coordinates (hq : Continuous q) :
    Continuous (fun v : C.U => C.φ (q (d v))) :=
  C.φ.continuousOn.comp_continuous (hq.comp (d.continuous.comp continuous_subtype_val))
    (fun v => C.mem_source (C.mapsTo v.property))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.coordinate_injective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:55-63, lib 73afa41051ce.
/-- The two-dimensional coordinate is injective on a flattened sheet. -/
lemma coordinate_injective (ht : ∀ v : C.U, (C.φ (q (d v))).2 = 0) :
    Function.Injective (fun v : C.U => (C.φ (q (d v))).1) := by
  intro v w hvw
  apply Subtype.ext
  apply C.inj_d v.property w.property
  apply C.inj_q (C.mapsTo v.property) (C.mapsTo w.property)
  apply C.φ.injOn (C.mem_source (C.mapsTo v.property)) (C.mem_source (C.mapsTo w.property))
  exact Prod.ext hvw ((ht v).trans (ht w).symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.halfCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:65-67, lib 73afa41051ce.
/-- Real coordinates whose first coordinate is minus the complex real part. -/
def halfCoordinates (v : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v.re, v.im]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.continuous_halfCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:69-71, lib 73afa41051ce.
lemma continuous_halfCoordinates : Continuous halfCoordinates := by
  unfold halfCoordinates
  fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.boundaryCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:73-77, lib 73afa41051ce.
/-- Boundary charts are open embeddings of their parameter patches in a half-plane. -/
def boundaryCoordinates (hz : ‖(z : ℂ)‖ = 1) : C.U → EuclideanHalfSpace 2 := fun v =>
  pairHalfSpaceHomeomorph ⟨(-(C.φ (q (d v))).1.re, (C.φ (q (d v))).1.im), by
    have hv := ((C.boundary hz (d v) (C.mapsTo v.property)).1.mp ⟨v, v.property, rfl⟩).2
    exact neg_nonneg.mpr hv⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.isOpenEmbedding_boundaryCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:82-100, lib 73afa41051ce.
lemma isOpenEmbedding_boundaryCoordinates (hq : Continuous q)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ = 1) : IsOpenEmbedding (C.boundaryCoordinates hz) := by
  have ht (v : C.U) : (C.φ (q (d v))).2 = 0 :=
    ((C.boundary hz (d v) (C.mapsTo v.property)).1.mp ⟨v, v.property, rfl⟩).1
  have hc : Continuous (C.boundaryCoordinates hz) := by
    exact pairHalfSpaceHomeomorph.continuous.comp
      (((Complex.continuous_re.comp (C.continuous_parameter_coordinates hq).fst).neg.prodMk
        (Complex.continuous_im.comp (C.continuous_parameter_coordinates hq).fst)).subtype_mk _)
  have hi : Function.Injective (C.boundaryCoordinates hz) := by
    intro v w hvw
    have hp := congrArg Subtype.val (pairHalfSpaceHomeomorph.injective hvw)
    apply C.coordinate_injective ht
    exact Complex.ext (neg_injective (congrArg Prod.fst hp)) (congrArg Prod.snd hp)
  apply isOpenEmbedding_disk_halfSpace C.open_U hc hi
  intro v
  change -(C.φ (q (d v))).1.re = 0 ↔ ‖(v.1 : ℂ)‖ = 1
  rw [neg_eq_zero]
  exact (C.boundary hz (d v) (C.mapsTo v.property)).2.symm.trans (hzero v)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.localize_boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:102-112, lib 73afa41051ce.
/-- A boundary sheet may be localized to an arbitrarily small parameter neighborhood. -/
theorem localize_boundary (hq : Continuous q)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ = 1) {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ W : Set Y, IsOpen W ∧ d z ∈ W ∧ W ⊆ C.O ∧
      ∀ y ∈ W, y ∈ d '' C.U ↔ y ∈ d '' (C.U ∩ N) := by
  exact exists_coordinate_localization (F := EuclideanSpace ℝ (Fin 2))
    (S := {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0}) C.open_O C.mapsTo (C.boundaryCoordinates hz)
    (C.isOpenEmbedding_boundaryCoordinates hq hzero hz)
    (fun y => halfCoordinates (C.φ (q y)).1)
    (continuous_halfCoordinates.comp_continuousOn (C.continuousOn_coordinates hq).fst)
    (fun v => by ext i; fin_cases i <;> rfl) C.mem_U hN hzN

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.localize_interior, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:114-152, lib 73afa41051ce.
/-- Interior image charts have the same parameter-localization property. -/
theorem localize_interior (hq : Continuous q) (hρ : Continuous ρ)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ < 1) {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ W : Set Y, IsOpen W ∧ d z ∈ W ∧ W ⊆ C.O ∧
      ∀ y ∈ W, y ∈ d '' C.U ↔ y ∈ d '' (C.U ∩ N) := by
  let V : Set Disk := C.U ∩ {w | ‖(w : ℂ)‖ < 1}
  have hV : IsOpen V := C.open_U.inter (isOpen_lt continuous_subtype_val.norm continuous_const)
  have hVsub : V ⊆ C.U := inter_subset_left
  let g : V → ℂ := fun v => (C.φ (q (d v))).1
  have hc : Continuous g := (C.continuous_parameter_coordinates hq).fst.comp
    (continuous_inclusion hVsub)
  have ht (v : C.U) : (C.φ (q (d v))).2 = 0 :=
    (C.interior hz (d v) (C.mapsTo v.property)).mp ⟨v, v.property, rfl⟩
  have hi : Function.Injective g :=
    (C.coordinate_injective ht).comp (Set.inclusion_injective hVsub)
  have hg : IsOpenEmbedding g := isOpenEmbedding_disk_plane hV (fun _ hw => hw.2) hc hi
  let g' : V → (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).symm ∘ g
  have hg' : IsOpenEmbedding g' := (Homeomorph.Set.univ ℂ).symm.isOpenEmbedding.comp hg
  obtain ⟨W, hW, hzW, hWO, hloc⟩ := exists_coordinate_localization C.open_O
    (C.mapsTo.mono_left hVsub) g' hg' (fun y => (C.φ (q y)).1)
    (C.continuousOn_coordinates hq).fst (fun _ => rfl) (show z ∈ V from ⟨C.mem_U, hz⟩) hN hzN
  let W' := W ∩ {y | ρ (q y) ≠ 0}
  have hW' : IsOpen W' := hW.inter ((isClosed_eq (hρ.comp hq) continuous_const).isOpen_compl)
  have hzW' : d z ∈ W' := ⟨hzW, fun heq => hz.ne ((hzero z).mp heq)⟩
  refine ⟨W', hW', hzW', fun _ hy => hWO hy.1, ?_⟩
  intro y hy
  constructor
  · rintro ⟨v, hv, hvy⟩
    have hvi : ‖(v : ℂ)‖ < 1 := by
      have hvle : ‖(v : ℂ)‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
      apply lt_of_le_of_ne hvle
      intro heq
      exact hy.2 (hvy ▸ (hzero v).mpr heq)
    obtain ⟨w, hw, hwy⟩ := (hloc y hy.1).mp ⟨v, ⟨hv, hvi⟩, hvy⟩
    exact ⟨w, ⟨hw.1.1, hw.2⟩, hwy⟩
  · rintro ⟨v, hv, hvy⟩
    exact ⟨v, hv.1, hvy⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.localize, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:154-163, lib 73afa41051ce.
/-- A sheet's image may be localized to any open parameter neighborhood. -/
theorem localize (hq : Continuous q) (hρ : Continuous ρ)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ W : Set Y, IsOpen W ∧ d z ∈ W ∧ W ⊆ C.O ∧
      ∀ y ∈ W, y ∈ d '' C.U ↔ y ∈ d '' (C.U ∩ N) := by
  by_cases hz : ‖(z : ℂ)‖ = 1
  · exact C.localize_boundary hq hzero hz hN hzN
  · apply C.localize_interior hq hρ hzero _ hN hzN
    exact lt_of_le_of_ne (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property) hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.exists_restrict_coordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:165-204, lib 73afa41051ce.
/-- Restricting the parameter patch retains exactly the smooth-image chart
conditions, including the neat boundary formula. -/
theorem exists_restrict_coordinates (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ C' : ImmersionChart q ρ d z, C'.U ⊆ N ∧ C'.O ⊆ C.O ∧ (C'.φ : E → ℂ × ℝ) = C.φ := by
  obtain ⟨W, hW, hzW, hWO, hloc⟩ := C.localize hq.continuous hρ hzero hN hzN
  let U' := (C.U ∩ N) ∩ d ⁻¹' W
  have hU' : IsOpen U' := (C.open_U.inter hN).inter (hW.preimage d.continuous)
  have hqW : IsOpen (q '' W) := hq.isOpenMap W hW
  have hsub : q '' W ⊆ C.φ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact C.mem_source (hWO hx)
  let ψ := C.φ.restrOpen (q '' W) hqW
  have hsource : ψ.source = q '' W := inter_eq_right.mpr hsub
  have himage (y : Y) (hy : y ∈ W) : y ∈ d '' U' ↔ y ∈ d '' C.U := by
    constructor
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, hv.1.1, hvy⟩
    · intro h
      obtain ⟨v, hv, hvy⟩ := (hloc y hy).mp h
      exact ⟨v, ⟨hv, by change d v ∈ W; rwa [hvy]⟩, hvy⟩
  let C' : ImmersionChart q ρ d z := {
    U := U'
    O := W
    φ := ψ
    open_U := hU'
    mem_U := ⟨⟨C.mem_U, hzN⟩, hzW⟩
    inj_d := C.inj_d.mono (fun _ hv => hv.1.1)
    mapsTo := fun _ hv => hv.2
    open_O := hW
    mem_O := hzW
    inj_q := C.inj_q.mono hWO
    source := hsource.symm
    smooth := C.smooth.mono inter_subset_left
    smooth_symm := C.smooth_symm.mono inter_subset_left
    interior := fun hz y hy => (himage y hy).trans (C.interior hz y (hWO hy))
    boundary := fun hz y hy =>
      ⟨(himage y hy).trans (C.boundary hz y (hWO hy)).1, (C.boundary hz y (hWO hy)).2⟩ }
  exact ⟨C', fun _ hv => hv.1.2, hWO, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.exists_restrict, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:206-211, lib 73afa41051ce.
theorem exists_restrict (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1)
    {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ C' : ImmersionChart q ρ d z, C'.U ⊆ N ∧ C'.O ⊆ C.O := by
  obtain ⟨C', hN', hO', _⟩ := C.exists_restrict_coordinates hq hρ hzero hN hzN
  exact ⟨C', hN', hO'⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.restrictAmbient, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:213-245, lib 73afa41051ce.
/-- Restrict an image chart to an ambient open neighborhood. -/
def restrictAmbient (hq : IsLocalHomeomorph q) {W : Set Y}
    (hW : IsOpen W) (hzW : d z ∈ W) (hWO : W ⊆ C.O) : ImmersionChart q ρ d z := by
  let U' := C.U ∩ d ⁻¹' W
  have hqW : IsOpen (q '' W) := hq.isOpenMap W hW
  have hsub : q '' W ⊆ C.φ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact C.mem_source (hWO hx)
  let ψ := C.φ.restrOpen (q '' W) hqW
  have hsource : ψ.source = q '' W := inter_eq_right.mpr hsub
  have himage (y : Y) (hy : y ∈ W) : y ∈ d '' U' ↔ y ∈ d '' C.U := by
    constructor
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, hv.1, hvy⟩
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, ⟨hv, by change d v ∈ W; rwa [hvy]⟩, hvy⟩
  exact {
    U := U'
    O := W
    φ := ψ
    open_U := C.open_U.inter (hW.preimage d.continuous)
    mem_U := ⟨C.mem_U, hzW⟩
    inj_d := C.inj_d.mono inter_subset_left
    mapsTo := fun _ hv => hv.2
    open_O := hW
    mem_O := hzW
    inj_q := C.inj_q.mono hWO
    source := hsource.symm
    smooth := C.smooth.mono inter_subset_left
    smooth_symm := C.smooth_symm.mono inter_subset_left
    interior := fun hz y hy => (himage y hy).trans (C.interior hz y (hWO hy))
    boundary := fun hz y hy =>
      ⟨(himage y hy).trans (C.boundary hz y (hWO hy)).1, (C.boundary hz y (hWO hy)).2⟩ }

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.DoubleChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:248-254, lib 73afa41051ce.
/-- Two smooth sheets whose parameter patches exhaust the ambient neighborhood. -/
structure DoubleChart (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (z w : Disk) where
  first : ImmersionChart q ρ d z
  second : ImmersionChart q ρ d w
  same_open : first.O = second.O
  disjoint : Disjoint first.U second.U
  cover : d ⁻¹' first.O = first.U ∪ second.U

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.GoodImmersion.nonempty_doubleChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Charts.lean:256-292, lib 73afa41051ce.
/-- A compact at-most-double smooth-image immersion has complete two-sheet
charts at every collision, before any transversality assertion is imposed. -/
theorem GoodImmersion.nonempty_doubleChart {requireEssential : Bool} [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} (hd : GoodImmersion q ρ d requireEssential)
    (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    {z w : Disk} (hne : z ≠ w) (heq : d z = d w) : Nonempty (DoubleChart q ρ d z w) := by
  obtain ⟨U, V, hU, hV, hzU, hwV, hdis⟩ := t2_separation hne
  obtain ⟨Cz⟩ := hd.2.2.2.nonempty_chart z
  obtain ⟨Cw⟩ := hd.2.2.2.nonempty_chart w
  obtain ⟨C₁, hC₁, _⟩ := Cz.exists_restrict hq hρ hd.2.1 hU hzU
  obtain ⟨C₂, hC₂, _⟩ := Cw.exists_restrict hq hρ hd.2.1 hV hwV
  have hdis' : Disjoint C₁.U C₂.U := hdis.mono hC₁ hC₂
  let O := (C₁.O ∩ C₂.O) \ d '' (C₁.U ∪ C₂.U)ᶜ
  have hO : IsOpen O := (C₁.open_O.inter C₂.open_O).inter
    (((C₁.open_U.union C₂.open_U).isClosed_compl.isCompact.image d.continuous).isClosed.isOpen_compl)
  have hzO : d z ∈ O := by
    refine ⟨⟨C₁.mem_O, heq.symm ▸ C₂.mem_O⟩, ?_⟩
    rintro ⟨v, hv, hvz⟩
    rcases hd.1 z w v heq hvz.symm with h | h | h
    · exact hne h
    · exact hv (Or.inl (h ▸ C₁.mem_U))
    · exact hv (Or.inr (h ▸ C₂.mem_U))
  let D₁ := C₁.restrictAmbient hq hO hzO (fun _ hx => hx.1.1)
  let D₂ := C₂.restrictAmbient hq hO (show d w ∈ O from heq ▸ hzO) (fun _ hx => hx.1.2)
  have hcover : d ⁻¹' O = D₁.U ∪ D₂.U := by
    change d ⁻¹' O = (C₁.U ∩ d ⁻¹' O) ∪ (C₂.U ∩ d ⁻¹' O)
    ext v
    constructor
    · intro hv
      have huv : v ∈ C₁.U ∪ C₂.U := by
        by_contra hn
        exact hv.2 ⟨v, hn, rfl⟩
      rcases huv with hu | hu
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
    · rintro (hv | hv) <;> exact hv.2
  exact ⟨⟨D₁, D₂, rfl, hdis'.mono inter_subset_left inter_subset_left, hcover⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
