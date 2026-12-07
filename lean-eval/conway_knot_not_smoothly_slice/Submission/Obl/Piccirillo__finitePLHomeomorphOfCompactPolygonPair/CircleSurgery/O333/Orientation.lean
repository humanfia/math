import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingCurves
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingJordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Side

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientS, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:40-49, lib 73afa41051ce.
/-- The linear involution `(ζ, t) ↦ (ζ.re + t i, ζ.im)` exchanging the planes `{t = 0}` and
`{Im ζ = 0}`. (The same map as `sideSwap` in `Side.lean` of this tree, defined here again.) -/
noncomputable def orientS : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v.1.re, v.2⟩, v.1.im)
      invFun := fun v => (⟨v.1.re, v.2⟩, v.1.im)
      map_add' := fun v w => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      map_smul' := fun c v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      left_inv := fun v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      right_inv := fun v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientS_apply, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:51-51, lib 73afa41051ce.
theorem orientS_apply (v : ℂ × ℝ) : orientS v = (⟨v.1.re, v.2⟩, v.1.im) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientS_orientS, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:53-54, lib 73afa41051ce.
theorem orientS_orientS (v : ℂ × ℝ) : orientS (orientS v) = v := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientT, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:56-63, lib 73afa41051ce.
/-- The coordinates `(Re ζ, Im ζ, t)` of `ℂ × ℝ`. -/
noncomputable def orientT : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.re, v.1.im, v.2]
  invFun f := (⟨f 0, f 1⟩, f 2)
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientT_symm_single_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:65-66, lib 73afa41051ce.
theorem orientT_symm_single_zero : orientT.symm (Pi.single 0 1) = ((1 : ℂ), (0 : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [orientT]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientT_symm_single_one, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:68-69, lib 73afa41051ce.
theorem orientT_symm_single_one : orientT.symm (Pi.single 1 1) = (Complex.I, (0 : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [orientT]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientT_symm_single_two, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:71-72, lib 73afa41051ce.
theorem orientT_symm_single_two : orientT.symm (Pi.single 2 1) = ((0 : ℂ), (1 : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [orientT]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_det_eq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:74-87, lib 73afa41051ce.
/-- The determinant of an endomorphism of `ℂ × ℝ` in the coordinates `(Re, Im, t)`. -/
theorem orient_det_eq (f : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) :
    LinearMap.det f =
      (f (1, 0)).1.re * (f (Complex.I, 0)).1.im * (f (0, 1)).2
      - (f (1, 0)).1.re * (f (0, 1)).1.im * (f (Complex.I, 0)).2
      - (f (Complex.I, 0)).1.re * (f (1, 0)).1.im * (f (0, 1)).2
      + (f (Complex.I, 0)).1.re * (f (0, 1)).1.im * (f (1, 0)).2
      + (f (0, 1)).1.re * (f (1, 0)).1.im * (f (Complex.I, 0)).2
      - (f (0, 1)).1.re * (f (Complex.I, 0)).1.im * (f (1, 0)).2 := by
  rw [← LinearMap.det_conj f orientT, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, orientT_symm_single_zero, orientT_symm_single_one,
    orientT_symm_single_two]
  simp [orientT]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_det_block, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:89-94, lib 73afa41051ce.
/-- A map preserving the planes `{t = 0}` and `{Im = 0}` has a triangular determinant. -/
theorem orient_det_block (f : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) (h1 : (f (1, 0)).1.im = 0)
    (h2 : (f (1, 0)).2 = 0) (h3 : (f (Complex.I, 0)).2 = 0) (h4 : (f (0, 1)).1.im = 0) :
    LinearMap.det f = (f (1, 0)).1.re * (f (Complex.I, 0)).1.im * (f (0, 1)).2 := by
  rw [orient_det_eq, h1, h2, h3, h4]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_det_S, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:96-99, lib 73afa41051ce.
theorem orient_det_S :
    LinearMap.det ((orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) = -1 := by
  rw [orient_det_eq]
  simp [orientS_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_finrank, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:101-103, lib 73afa41051ce.
theorem orient_finrank : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ E := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
    finrank_euclideanSpace_fin]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientJ, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:105-106, lib 73afa41051ce.
/-- A fixed identification of `ℂ × ℝ` with `E`, used to measure orientations. -/
noncomputable def orientJ : (ℂ × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq orient_finrank

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
section Charts
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:114-133, lib 73afa41051ce.
/-- An interior normal crossing chart: the two sheets `U` and `V` are `{t = 0}` and `{Im = 0}`.
The crossing point is not recorded. -/
structure OrientChart (q : Y → E) (d : C(Disk, Y)) where
  U : Set Disk
  V : Set Disk
  O : Set Y
  φ : OpenPartialHomeomorph E (ℂ × ℝ)
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  disjoint_UV : Disjoint U V
  injOn_U : InjOn d U
  injOn_V : InjOn d V
  cover : d ⁻¹' O = U ∪ V
  isOpen_O : IsOpen O
  injOn_q : InjOn q O
  source_eq : q '' O = φ.source
  smooth : ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source
  smooth_symm : ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target
  sheet_U : ∀ x ∈ O, x ∈ d '' U ↔ (φ (q x)).2 = 0
  sheet_V : ∀ x ∈ O, x ∈ d '' V ↔ (φ (q x)).1.im = 0

end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
section Charts
variable {Y : Type*} [TopologicalSpace Y]
namespace OrientChart
variable {q : Y → E} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.mem_O, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:139-141, lib 73afa41051ce.
theorem mem_O (c : OrientChart q d) {y : Disk} (hy : y ∈ c.U ∪ c.V) : d y ∈ c.O := by
  have : y ∈ d ⁻¹' c.O := by rw [c.cover]; exact hy
  exact this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.mem_source, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:143-146, lib 73afa41051ce.
theorem mem_source (c : OrientChart q d) {y : Disk} (hy : y ∈ c.U ∪ c.V) :
    q (d y) ∈ c.φ.source := by
  rw [← c.source_eq]
  exact mem_image_of_mem q (c.mem_O hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.snd_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:148-150, lib 73afa41051ce.
theorem snd_eq_zero (c : OrientChart q d) {y : Disk} (hy : y ∈ c.U) :
    (c.φ (q (d y))).2 = 0 :=
  (c.sheet_U (d y) (c.mem_O (Or.inl hy))).mp ⟨y, hy, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.im_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:152-154, lib 73afa41051ce.
theorem im_eq_zero (c : OrientChart q d) {y : Disk} (hy : y ∈ c.V) :
    (c.φ (q (d y))).1.im = 0 :=
  (c.sheet_V (d y) (c.mem_O (Or.inr hy))).mp ⟨y, hy, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.axis, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:156-162, lib 73afa41051ce.
/-- At a double point with first parameter in `U` and second in `V`, the chart image lies on
the crossing axis. -/
theorem axis (c : OrientChart q d) {y w : Disk} (hy : y ∈ c.U) (hw : w ∈ c.V)
    (hyw : d y = d w) : c.φ (q (d y)) = (((c.φ (q (d y))).1.re : ℂ), 0) := by
  have h2 := c.snd_eq_zero hy
  have h1 : (c.φ (q (d y))).1.im = 0 := by rw [hyw]; exact c.im_eq_zero hw
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [h1, h2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.swap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:164-182, lib 73afa41051ce.
/-- The same chart with the roles of the two sheets exchanged. -/
noncomputable def swap (c : OrientChart q d) : OrientChart q d where
  U := c.V
  V := c.U
  O := c.O
  φ := c.φ.transHomeomorph orientS.toHomeomorph
  isOpen_U := c.isOpen_V
  isOpen_V := c.isOpen_U
  disjoint_UV := c.disjoint_UV.symm
  injOn_U := c.injOn_V
  injOn_V := c.injOn_U
  cover := by rw [c.cover, union_comm]
  isOpen_O := c.isOpen_O
  injOn_q := c.injOn_q
  source_eq := c.source_eq
  smooth := orientS.contDiff.comp_contDiffOn c.smooth
  smooth_symm := c.smooth_symm.comp orientS.symm.contDiff.contDiffOn fun _ hv => hv
  sheet_U := fun x hx => c.sheet_V x hx
  sheet_V := fun x hx => c.sheet_U x hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.swap_apply, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:184-184, lib 73afa41051ce.
theorem swap_apply (c : OrientChart q d) (x : E) : c.swap.φ x = orientS (c.φ x) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.hasFDerivAt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:186-188, lib 73afa41051ce.
theorem hasFDerivAt (c : OrientChart q d) {x : E} (hx : x ∈ c.φ.source) :
    HasFDerivAt c.φ (fderiv ℝ c.φ x) x :=
  ((c.smooth.contDiffAt (c.φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.differentiableAt_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:190-192, lib 73afa41051ce.
theorem differentiableAt_symm (c : OrientChart q d) {v : ℂ × ℝ} (hv : v ∈ c.φ.target) :
    DifferentiableAt ℝ c.φ.symm v :=
  (c.smooth_symm.contDiffAt (c.φ.open_target.mem_nhds hv)).differentiableAt (by simp)

end OrientChart
end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
section Charts
variable {Y : Type*} [TopologicalSpace Y]
namespace OrientChart
variable {q : Y → E} {d : C(Disk, Y)}
section T2
variable [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.sheet_isEmbedding, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:198-224, lib 73afa41051ce.
/-- The first sheet is embedded by its chart coordinates onto `φ.target ∩ {t = 0}`.
(Adapted from the proof of `side_sign` in `Side.lean` of this tree.) -/
theorem sheet_isEmbedding (hq : IsLocalHomeomorph q) (c : OrientChart q d) :
    IsEmbedding (c.U.domRestrict (fun y => c.φ (q (d y)))) ∧
      range (c.U.domRestrict (fun y => c.φ (q (d y)))) = c.φ.target ∩ {v | v.2 = 0} := by
  have hmaps : MapsTo d c.U c.O := fun y hy => c.mem_O (Or.inl hy)
  have hdU : IsEmbedding (c.U.domRestrict d) :=
    isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap c.isOpen_V c.disjoint_UV
      c.cover c.injOn_U
  have hqo : IsOpenEmbedding (c.O.domRestrict q) :=
    (hq.comp c.isOpen_O.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      c.injOn_q.injective
  let a : c.U → c.O := fun y => ⟨d y, hmaps y.property⟩
  have ha : IsEmbedding a := hdU.codRestrict c.O fun y => hmaps y.property
  have hsrc : ∀ y : c.U, c.O.domRestrict q (a y) ∈ c.φ.source := fun y =>
    c.mem_source (Or.inl y.property)
  refine ⟨c.φ.isOpenEmbedding_restrict.isEmbedding.comp
      ((hqo.isEmbedding.comp ha).codRestrict c.φ.source hsrc), ?_⟩
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨c.φ.map_source (hsrc y), c.snd_eq_zero y.property⟩
  · rintro ⟨hvT, hv2⟩
    obtain ⟨x, hxO, hqx⟩ := c.source_eq.symm ▸ c.φ.map_target hvT
    have heq : c.φ (q x) = v := by rw [hqx]; exact c.φ.right_inv hvT
    obtain ⟨y, hyU, rfl⟩ := (c.sheet_U x hxO).mpr (heq ▸ hv2)
    exact ⟨⟨y, hyU⟩, heq⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.OrientChart.eventually_sheet, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:226-248, lib 73afa41051ce.
/-- Every point of the plane `{t = 0}` near the image of a point of the first sheet comes
from a nearby point of the sheet. -/
theorem eventually_sheet (hq : IsLocalHomeomorph q) (c : OrientChart q d) {y₀ : Disk}
    (hy₀ : y₀ ∈ c.U) {N : Set Disk} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ ζ in 𝓝 (c.φ (q (d y₀))).1, ∃ y ∈ N, y ∈ c.U ∧ c.φ (q (d y)) = (ζ, 0) := by
  obtain ⟨hemb, hrange⟩ := c.sheet_isEmbedding hq
  set ι := c.U.domRestrict (fun y => c.φ (q (d y))) with hι
  have h1 : (Subtype.val ⁻¹' N : Set c.U) ∈ 𝓝 (⟨y₀, hy₀⟩ : c.U) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  rw [hemb.isInducing.nhds_eq_comap] at h1
  obtain ⟨W, hW, hWN⟩ := h1
  have hp : c.φ (q (d y₀)) = ((c.φ (q (d y₀))).1, 0) :=
    Prod.ext rfl (c.snd_eq_zero hy₀)
  have hcont : Tendsto (fun ζ : ℂ => (ζ, (0 : ℝ))) (𝓝 (c.φ (q (d y₀))).1)
      (𝓝 (c.φ (q (d y₀)))) := by
    rw [hp]
    exact (continuous_id.prodMk continuous_const).continuousAt
  have hT : c.φ.target ∈ 𝓝 (c.φ (q (d y₀))) :=
    c.φ.open_target.mem_nhds (c.φ.map_source (c.mem_source (Or.inl hy₀)))
  filter_upwards [hcont hW, hcont hT] with ζ hζW hζT
  have hmem : (ζ, (0 : ℝ)) ∈ range ι := by rw [hrange]; exact ⟨hζT, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y.1, hWN (show ι y ∈ W by rw [hy]; exact hζW), y.2, hy⟩

end T2
end OrientChart
end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
section Charts
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:258-260, lib 73afa41051ce.
/-- The transition map from the coordinates of `c₁` to those of `c₂`. -/
noncomputable def orientTrans (c₁ c₂ : OrientChart q d) : ℂ × ℝ → ℂ × ℝ :=
  fun v => c₂.φ (c₁.φ.symm v)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_apply_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:262-264, lib 73afa41051ce.
theorem orientTrans_apply_chart (c₁ c₂ : OrientChart q d) {x : E} (hx : x ∈ c₁.φ.source) :
    orientTrans c₁ c₂ (c₁.φ x) = c₂.φ x := by
  simp only [orientTrans, c₁.φ.left_inv hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_hasFDerivAt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:266-274, lib 73afa41051ce.
theorem orientTrans_hasFDerivAt (c₁ c₂ : OrientChart q d) {x : E} (hx₁ : x ∈ c₁.φ.source)
    (hx₂ : x ∈ c₂.φ.source) :
    HasFDerivAt (orientTrans c₁ c₂) (fderiv ℝ (orientTrans c₁ c₂) (c₁.φ x)) (c₁.φ x) := by
  apply DifferentiableAt.hasFDerivAt
  have h1 := c₁.differentiableAt_symm (c₁.φ.map_source hx₁)
  have h2 : DifferentiableAt ℝ c₂.φ (c₁.φ.symm (c₁.φ x)) := by
    rw [c₁.φ.left_inv hx₁]
    exact (c₂.hasFDerivAt hx₂).differentiableAt
  exact h2.comp (c₁.φ x) h1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_swap_hasFDerivAt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:276-285, lib 73afa41051ce.
/-- The derivative of the transition map between swapped charts. -/
theorem orientTrans_swap_hasFDerivAt (c₁ c₂ : OrientChart q d) {v : ℂ × ℝ}
    {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)} (hM : HasFDerivAt (orientTrans c₁ c₂) M v) :
    HasFDerivAt (orientTrans c₁.swap c₂.swap)
      ((orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)).comp (M.comp (orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ))))
      (orientS v) := by
  have hM' : HasFDerivAt (orientTrans c₁ c₂) M (orientS (orientS v)) := by
    rw [orientS_orientS]; exact hM
  have h := (orientS.hasFDerivAt).comp (orientS v) (hM'.comp (orientS v) orientS.hasFDerivAt)
  exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDet, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:287-290, lib 73afa41051ce.
/-- The orientation determinant of a chart at a point. -/
noncomputable def orientDet (c : OrientChart q d) (x : E) : ℝ :=
  LinearMap.det (((fderiv ℝ c.φ x).comp (orientJ : (ℂ × ℝ) →L[ℝ] E) :
    (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDet_trans, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:292-304, lib 73afa41051ce.
theorem orientDet_trans (c₁ c₂ : OrientChart q d) {x : E} (hx₁ : x ∈ c₁.φ.source)
    {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)}
    (hM : HasFDerivAt (orientTrans c₁ c₂) M (c₁.φ x)) :
    orientDet c₂ x = LinearMap.det (M : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) * orientDet c₁ x := by
  have h2 : HasFDerivAt (orientTrans c₁ c₂ ∘ c₁.φ) (M.comp (fderiv ℝ c₁.φ x)) x :=
    hM.comp x (c₁.hasFDerivAt hx₁)
  have h3 : (orientTrans c₁ c₂ ∘ c₁.φ) =ᶠ[𝓝 x] c₂.φ := by
    filter_upwards [c₁.φ.open_source.mem_nhds hx₁] with x' hx'
    exact orientTrans_apply_chart c₁ c₂ hx'
  have h4 : fderiv ℝ c₂.φ x = M.comp (fderiv ℝ c₁.φ x) := (h2.congr_of_eventuallyEq h3.symm).fderiv
  unfold orientDet
  rw [h4, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDet_ne_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:306-333, lib 73afa41051ce.
theorem orientDet_ne_zero (c : OrientChart q d) {x : E} (hx : x ∈ c.φ.source) :
    orientDet c x ≠ 0 := by
  have hD := c.hasFDerivAt hx
  have hD' : HasFDerivAt c.φ.symm (fderiv ℝ c.φ.symm (c.φ x)) (c.φ x) :=
    (c.differentiableAt_symm (c.φ.map_source hx)).hasFDerivAt
  have h1 : HasFDerivAt (c.φ.symm ∘ c.φ) ((fderiv ℝ c.φ.symm (c.φ x)).comp (fderiv ℝ c.φ x)) x :=
    hD'.comp x hD
  have h2 : (c.φ.symm ∘ c.φ) =ᶠ[𝓝 x] id := by
    filter_upwards [c.φ.open_source.mem_nhds hx] with x' hx'
    exact c.φ.left_inv hx'
  have h3 : (fderiv ℝ c.φ.symm (c.φ x)).comp (fderiv ℝ c.φ x) = ContinuousLinearMap.id ℝ E :=
    (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id x)
  set A : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) := (fderiv ℝ c.φ x).comp (orientJ : (ℂ × ℝ) →L[ℝ] E)
  set B : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
    (orientJ.symm : E →L[ℝ] (ℂ × ℝ)).comp (fderiv ℝ c.φ.symm (c.φ x))
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun L : E →L[ℝ] E => L (orientJ v)) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp [A, B, this]
  have hdet : LinearMap.det (B : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) *
      LinearMap.det (A : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) = 1 := by
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hBA]
    exact LinearMap.det_id
  intro h0
  unfold orientDet at h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDet_swap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:335-340, lib 73afa41051ce.
theorem orientDet_swap (c : OrientChart q d) (x : E) :
    orientDet c.swap x = -orientDet c x := by
  have hfun : (c.swap.φ : E → ℂ × ℝ) = orientS ∘ c.φ := rfl
  unfold orientDet
  rw [hfun, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, orient_det_S, neg_one_mul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientSideSign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:344-348, lib 73afa41051ce.
/-- `κ` is the side sign of `P` at `z` on the first sheet of `c`: near `z`, `P` is the half-plane
`κ Im > 0` of the sheet. -/
def orientSideSign (P : Set Disk) (c : OrientChart q d) (z : Disk) (κ : ℝ) : Prop :=
  (κ = 1 ∨ κ = -1) ∧ ∃ N : Set Disk, IsOpen N ∧ z ∈ N ∧
    ∀ y ∈ N, y ∈ c.U → (y ∈ P ↔ 0 < κ * (c.φ (q (d y))).1.im)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDirSign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:350-354, lib 73afa41051ce.
/-- `μ` is the direction sign at `t` of the coordinate `Re` along the crossing curve,
parametrized by `γ`. -/
def orientDirSign (γ : ℝ → collisionPairs id d) (c : OrientChart q d) (t μ : ℝ) : Prop :=
  (μ = 1 ∨ μ = -1) ∧ ∃ ε > 0,
    StrictMonoOn (fun s => μ * (c.φ (q (d (γ s).1.1))).1.re) (Ioo (t - ε) (t + ε))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_eventually_sign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:356-367, lib 73afa41051ce.
theorem orient_eventually_sign {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (ha : a ≠ 0) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < a * r * (f r - f 0) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  have h2 : Tendsto (fun r => a * slope f 0 r) (𝓝[≠] 0) (𝓝 (a * a)) := h.const_mul a
  have h3 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < a * slope f 0 r :=
    h2.eventually (lt_mem_nhds (mul_self_pos.mpr ha))
  filter_upwards [h3, self_mem_nhdsWithin] with r hr hr0
  rw [slope_def_field, sub_zero] at hr
  have hr0' : r ≠ 0 := hr0
  have : a * r * (f r - f 0) = (a * ((f r - f 0) / r)) * (r * r) := by field_simp
  rw [this]
  exact mul_pos hr (mul_self_pos.mpr hr0')

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_sign_alg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:369-381, lib 73afa41051ce.
theorem orient_sign_alg {κ₁ κ₂ β s g : ℝ} (hκ₁ : κ₁ = 1 ∨ κ₁ = -1) (hκ₂ : κ₂ = 1 ∨ κ₂ = -1)
    (hs : 0 < s) (hβg : 0 < β * s * g) (hiff : 0 < κ₁ * s ↔ 0 < κ₂ * g) :
    0 < β * κ₁ * κ₂ := by
  have hβg' : 0 < β * g := by nlinarith
  rcases hκ₁ with rfl | rfl <;> rcases hκ₂ with rfl | rfl
  · have := hiff.mp (by linarith); nlinarith
  · have := hiff.mp (by linarith); nlinarith
  · have : ¬ (0 < 1 * g) := fun h => by have := hiff.mpr h; linarith
    rw [not_lt] at this
    nlinarith
  · have : ¬ (0 < -1 * g) := fun h => by have := hiff.mpr h; linarith
    rw [not_lt] at this
    nlinarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_sign_alg', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:383-386, lib 73afa41051ce.
theorem orient_sign_alg' {μ₁ μ₂ α r e : ℝ} (hμ₁ : μ₁ = 1 ∨ μ₁ = -1) (hμ₂ : μ₂ = 1 ∨ μ₂ = -1)
    (h1 : 0 < μ₁ * r) (h2 : 0 < μ₂ * e) (h3 : 0 < α * r * e) : 0 < α * μ₁ * μ₂ := by
  have h4 := mul_pos h1 h2
  rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> nlinarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_hasDerivAt_line, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:388-391, lib 73afa41051ce.
/-- The line through `v` in direction `w`. -/
theorem orient_hasDerivAt_line (v w : ℂ × ℝ) :
    HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_hasDerivAt_comp_line, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:393-397, lib 73afa41051ce.
theorem orient_hasDerivAt_comp_line {f : ℂ × ℝ → ℂ × ℝ} {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)}
    {v : ℂ × ℝ} (hM : HasFDerivAt f M v) (w : ℂ × ℝ) (L : (ℂ × ℝ) →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ => L (f (v + s • w))) (L (M w)) 0 := by
  have hM0 : HasFDerivAt f M (v + (0 : ℝ) • w) := by simpa using hM
  exact L.hasFDerivAt.comp_hasDerivAt 0 (hM0.comp_hasDerivAt 0 (orient_hasDerivAt_line v w))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_snd_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:399-421, lib 73afa41051ce.
/-- The transition map preserves the first sheet, so its derivative preserves `{t = 0}`. -/
theorem orientTrans_snd_eq_zero [T2Space Y] (hq : IsLocalHomeomorph q) (c₁ c₂ : OrientChart q d)
    {z : Disk} (hz₁ : z ∈ c₁.U) (hz₂ : z ∈ c₂.U) {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)}
    (hM : HasFDerivAt (orientTrans c₁ c₂) M (c₁.φ (q (d z)))) (w : ℂ) : (M (w, 0)).2 = 0 := by
  set p := c₁.φ (q (d z)) with hp
  have hp2 : p.2 = 0 := c₁.snd_eq_zero hz₁
  have h1 := orient_hasDerivAt_comp_line hM (w, 0) (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have h2 : (fun s : ℝ => (ContinuousLinearMap.snd ℝ ℂ ℝ)
      (orientTrans c₁ c₂ (p + s • ((w, 0) : ℂ × ℝ)))) =ᶠ[𝓝 0] fun _ => 0 := by
    have hsheet := c₁.eventually_sheet hq hz₁ (c₂.isOpen_U.mem_nhds hz₂)
    have htend : Tendsto (fun s : ℝ => p.1 + s • w) (𝓝 0) (𝓝 p.1) := by
      have : Continuous (fun s : ℝ => p.1 + s • w) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [htend hsheet] with s hs
    obtain ⟨y, hy₂, hy₁, hy⟩ := hs
    have : p + s • ((w, 0) : ℂ × ℝ) = c₁.φ (q (d y)) := by
      rw [hy]
      refine Prod.ext ?_ ?_
      · simp
      · simp [hp2]
    rw [this, orientTrans_apply_chart c₁ c₂ (c₁.mem_source (Or.inl hy₁))]
    exact c₂.snd_eq_zero hy₂
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_side, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:423-473, lib 73afa41051ce.
/-- Side signs of two charts at a common point of the crossing curve on the first sheet. -/
theorem orientTrans_side [T2Space Y] (hq : IsLocalHomeomorph q) {P : Set Disk}
    (c₁ c₂ : OrientChart q d) {z : Disk} (hz₁ : z ∈ c₁.U) (hz₂ : z ∈ c₂.U)
    (him₁ : (c₁.φ (q (d z))).1.im = 0) (him₂ : (c₂.φ (q (d z))).1.im = 0)
    {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)} (hM : HasFDerivAt (orientTrans c₁ c₂) M (c₁.φ (q (d z))))
    (hβ : (M (Complex.I, 0)).1.im ≠ 0) {κ₁ κ₂ : ℝ}
    (h₁ : orientSideSign P c₁ z κ₁) (h₂ : orientSideSign P c₂ z κ₂) :
    0 < (M (Complex.I, 0)).1.im * κ₁ * κ₂ := by
  obtain ⟨hκ₁, N₁, hN₁, hzN₁, hP₁⟩ := h₁
  obtain ⟨hκ₂, N₂, hN₂, hzN₂, hP₂⟩ := h₂
  set p := c₁.φ (q (d z)) with hp
  have hp2 : p.2 = 0 := c₁.snd_eq_zero hz₁
  set L : (ℂ × ℝ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) with hL
  have hgd := orient_hasDerivAt_comp_line hM (Complex.I, 0) L
  set g : ℝ → ℝ := fun s => L (orientTrans c₁ c₂ (p + s • ((Complex.I, 0) : ℂ × ℝ))) with hg
  have hLM : L (M (Complex.I, 0)) = (M (Complex.I, 0)).1.im := rfl
  rw [hLM] at hgd
  have hg0 : g 0 = 0 := by
    simp only [hg, zero_smul, add_zero]
    rw [orientTrans_apply_chart c₁ c₂ (c₁.mem_source (Or.inl hz₁))]
    exact him₂
  have hsign := orient_eventually_sign hgd hβ
  have hsheet := c₁.eventually_sheet hq hz₁ (N := N₁ ∩ N₂ ∩ c₂.U)
    (inter_mem (inter_mem (hN₁.mem_nhds hzN₁) (hN₂.mem_nhds hzN₂)) (c₂.isOpen_U.mem_nhds hz₂))
  have htend : Tendsto (fun s : ℝ => p.1 + s • Complex.I) (𝓝[>] 0) (𝓝 p.1) := by
    have : Continuous (fun s : ℝ => p.1 + s • Complex.I) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.tendsto 0)
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun x hx => ne_of_gt hx
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hsign' : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (M (Complex.I, 0)).1.im * r * (g r - g 0) :=
    hmono hsign
  have hsheet' := htend.eventually hsheet
  obtain ⟨s, hs0, hsg, hsy⟩ := (hpos.and (hsign'.and hsheet')).exists
  obtain ⟨y, ⟨⟨hyN₁, hyN₂⟩, hy₂⟩, hy₁, hy⟩ := hsy
  have hs0' : (0 : ℝ) < s := hs0
  have hyp : c₁.φ (q (d y)) = p + s • ((Complex.I, 0) : ℂ × ℝ) := by
    rw [hy]
    refine Prod.ext ?_ ?_
    · simp
    · simp [hp2]
  have him : (c₁.φ (q (d y))).1.im = s := by
    rw [hyp]
    simp [him₁]
  have hg2 : (c₂.φ (q (d y))).1.im = g s := by
    rw [← orientTrans_apply_chart c₁ c₂ (c₁.mem_source (Or.inl hy₁)), hyp]
    rfl
  have hiff : 0 < κ₁ * s ↔ 0 < κ₂ * g s := by
    rw [← hg2, ← him]
    exact (hP₁ y hyN₁ hy₁).symm.trans (hP₂ y hyN₂ hy₂)
  rw [hg0, sub_zero] at hsg
  exact orient_sign_alg hκ₁ hκ₂ hs0' hsg hiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_continuousAt_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:475-481, lib 73afa41051ce.
theorem orient_continuousAt_chart (hq : IsLocalHomeomorph q) (c : OrientChart q d)
    {γ : ℝ → collisionPairs id d} (hγ : Continuous γ) {t : ℝ} (ht : (γ t).1.1 ∈ c.U ∪ c.V) :
    ContinuousAt (fun s => c.φ (q (d (γ s).1.1))) t := by
  have h1 : ContinuousAt c.φ (q (d (γ t).1.1)) := c.φ.continuousAt (c.mem_source ht)
  have h2 : Continuous (fun s => q (d (γ s).1.1)) :=
    hq.continuous.comp (d.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp hγ)))
  exact ContinuousAt.comp (f := fun s => q (d (γ s).1.1)) h1 h2.continuousAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_eventually_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:483-490, lib 73afa41051ce.
theorem orient_eventually_mem {γ : ℝ → collisionPairs id d} (hγ : Continuous γ) {t : ℝ}
    {A B : Set Disk} (hA : IsOpen A) (hB : IsOpen B) (h1 : (γ t).1.1 ∈ A) (h2 : (γ t).1.2 ∈ B) :
    ∀ᶠ s in 𝓝 t, (γ s).1.1 ∈ A ∧ (γ s).1.2 ∈ B := by
  have c1 : Continuous (fun s => (γ s).1.1) := continuous_fst.comp (continuous_subtype_val.comp hγ)
  have c2 : Continuous (fun s => (γ s).1.2) := continuous_snd.comp (continuous_subtype_val.comp hγ)
  have e1 : ∀ᶠ s in 𝓝 t, (γ s).1.1 ∈ A := c1.continuousAt.preimage_mem_nhds (hA.mem_nhds h1)
  have e2 : ∀ᶠ s in 𝓝 t, (γ s).1.2 ∈ B := c2.continuousAt.preimage_mem_nhds (hB.mem_nhds h2)
  exact e1.and e2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientTrans_dir, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:492-564, lib 73afa41051ce.
/-- Direction signs of two charts along the crossing curve. -/
theorem orientTrans_dir (hq : IsLocalHomeomorph q) {γ : ℝ → collisionPairs id d}
    (hγ : Continuous γ) (c₁ c₂ : OrientChart q d) {t : ℝ} (h₁U : (γ t).1.1 ∈ c₁.U)
    (h₁V : (γ t).1.2 ∈ c₁.V) (h₂U : (γ t).1.1 ∈ c₂.U) {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)}
    (hM : HasFDerivAt (orientTrans c₁ c₂) M (c₁.φ (q (d (γ t).1.1))))
    (hα : (M (1, 0)).1.re ≠ 0) {μ₁ μ₂ : ℝ}
    (h₁ : orientDirSign γ c₁ t μ₁) (h₂ : orientDirSign γ c₂ t μ₂) :
    0 < (M (1, 0)).1.re * μ₁ * μ₂ := by
  obtain ⟨hμ₁, ε₁, hε₁, hm₁⟩ := h₁
  obtain ⟨hμ₂, ε₂, hε₂, hm₂⟩ := h₂
  set p := c₁.φ (q (d (γ t).1.1)) with hp
  set L : (ℂ × ℝ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) with hL
  have hfd := orient_hasDerivAt_comp_line hM (1, 0) L
  set f : ℝ → ℝ := fun r => L (orientTrans c₁ c₂ (p + r • (((1 : ℂ), (0 : ℝ)) : ℂ × ℝ))) with hf
  have hLM : L (M (1, 0)) = (M (1, 0)).1.re := rfl
  rw [hLM] at hfd
  have hsign := orient_eventually_sign hfd hα
  set a₁ : ℝ → ℝ := fun s => (c₁.φ (q (d (γ s).1.1))).1.re with ha₁
  set a₂ : ℝ → ℝ := fun s => (c₂.φ (q (d (γ s).1.1))).1.re with ha₂
  have hrel : ∀ s, (γ s).1.1 ∈ c₁.U → (γ s).1.2 ∈ c₁.V → (γ s).1.1 ∈ c₂.U →
      a₂ s = f (a₁ s - a₁ t) := by
    intro s hs₁ hs₂ hs₃
    have e1 := c₁.axis hs₁ hs₂ (γ s).2.2
    have e0 := c₁.axis h₁U h₁V (γ t).2.2
    have : p + (a₁ s - a₁ t) • (((1 : ℂ), (0 : ℝ)) : ℂ × ℝ) = c₁.φ (q (d (γ s).1.1)) := by
      rw [e1, hp, e0]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [ha₁]
    simp only [hf, this, orientTrans_apply_chart c₁ c₂ (c₁.mem_source (Or.inl hs₁))]
    rfl
  have hf0 : a₂ t = f 0 := by simpa using hrel t h₁U h₁V h₂U
  have hcont : ContinuousAt a₁ t :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.comp
      (orient_continuousAt_chart hq c₁ hγ (Or.inl h₁U))
  have hr : Tendsto (fun s => a₁ s - a₁ t) (𝓝[>] t) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun s => a₁ s - a₁ t) (𝓝 t) (𝓝 (a₁ t - a₁ t)) :=
        hcont.tendsto.sub tendsto_const_nhds
      rw [sub_self] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · have hI : Ioo t (t + ε₁) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hI] with s hs
      have hlt := hm₁ ⟨by linarith [hs.1], by linarith [hs.1]⟩ ⟨by linarith [hs.1], hs.2⟩ hs.1
      intro h0
      have h0' : a₁ s - a₁ t = 0 := h0
      have : a₁ s = a₁ t := by linarith
      simp only [ha₁] at hlt this
      rw [this] at hlt
      exact lt_irrefl _ hlt
  have hval := orient_eventually_mem hγ c₁.isOpen_U c₁.isOpen_V h₁U h₁V
  have hval2 := orient_eventually_mem hγ c₂.isOpen_U isOpen_univ h₂U (mem_univ (γ t).1.2)
  have hI₁ : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t (t + ε₁) := Ioo_mem_nhdsGT (by linarith)
  have hI₂ : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t (t + ε₂) := Ioo_mem_nhdsGT (by linarith)
  have hval' : ∀ᶠ s in 𝓝[>] t, (γ s).1.1 ∈ c₁.U ∧ (γ s).1.2 ∈ c₁.V :=
    nhdsWithin_le_nhds hval
  have hval2' : ∀ᶠ s in 𝓝[>] t, (γ s).1.1 ∈ c₂.U ∧ (γ s).1.2 ∈ univ :=
    nhdsWithin_le_nhds hval2
  obtain ⟨s, hs₁, hs₂, ⟨hv1, hv2⟩, ⟨hv3, -⟩, hsg⟩ := (hI₁.and (hI₂.and
    (hval'.and (hval2'.and (hr.eventually hsign))))).exists
  have e1 : 0 < μ₁ * (a₁ s - a₁ t) := by
    have := hm₁ (show t ∈ Ioo (t - ε₁) (t + ε₁) from ⟨by linarith, by linarith⟩)
      (show s ∈ Ioo (t - ε₁) (t + ε₁) from ⟨by linarith [hs₁.1], hs₁.2⟩) hs₁.1
    simp only at this
    rw [mul_sub]
    linarith
  have e2 : 0 < μ₂ * (f (a₁ s - a₁ t) - f 0) := by
    rw [← hrel s hv1 hv2 hv3, ← hf0]
    have := hm₂ (show t ∈ Ioo (t - ε₂) (t + ε₂) from ⟨by linarith, by linarith⟩)
      (show s ∈ Ioo (t - ε₂) (t + ε₂) from ⟨by linarith [hs₂.1], hs₂.2⟩) hs₂.1
    simp only at this
    rw [mul_sub]
    linarith
  exact orient_sign_alg' hμ₁ hμ₂ e1 e2 hsg

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_swapM_apply, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:566-568, lib 73afa41051ce.
theorem orient_swapM_apply (M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) (v : ℂ × ℝ) :
    ((orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)).comp (M.comp (orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)))) v =
      orientS (M (orientS v)) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientS_one, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:570-571, lib 73afa41051ce.
theorem orientS_one : orientS ((1 : ℂ), (0 : ℝ)) = ((1 : ℂ), (0 : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [orientS_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientS_I, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:573-574, lib 73afa41051ce.
theorem orientS_I : orientS (Complex.I, (0 : ℝ)) = ((0 : ℂ), (1 : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [orientS_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_chart_indep, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:576-643, lib 73afa41051ce.
/-- The sign `δ κ λ μ` does not depend on the chart. -/
theorem orient_chart_indep [T2Space Y] (hq : IsLocalHomeomorph q) {P : Set Disk}
    {γ : ℝ → collisionPairs id d} (hγ : Continuous γ) (c₁ c₂ : OrientChart q d) {t : ℝ}
    (h₁U : (γ t).1.1 ∈ c₁.U) (h₁V : (γ t).1.2 ∈ c₁.V) (h₂U : (γ t).1.1 ∈ c₂.U)
    (h₂V : (γ t).1.2 ∈ c₂.V) {κ₁ l₁ μ₁ κ₂ l₂ μ₂ : ℝ}
    (hκ₁ : orientSideSign P c₁ (γ t).1.1 κ₁) (hl₁ : orientSideSign P c₁.swap (γ t).1.2 l₁)
    (hμ₁ : orientDirSign γ c₁ t μ₁)
    (hκ₂ : orientSideSign P c₂ (γ t).1.1 κ₂) (hl₂ : orientSideSign P c₂.swap (γ t).1.2 l₂)
    (hμ₂ : orientDirSign γ c₂ t μ₂) :
    0 < (orientDet c₁ (q (d (γ t).1.1)) * κ₁ * l₁ * μ₁) *
      (orientDet c₂ (q (d (γ t).1.1)) * κ₂ * l₂ * μ₂) := by
  have hzw : d (γ t).1.1 = d (γ t).1.2 := (γ t).2.2
  have hx₁ : q (d (γ t).1.1) ∈ c₁.φ.source := c₁.mem_source (Or.inl h₁U)
  have hx₂ : q (d (γ t).1.1) ∈ c₂.φ.source := c₂.mem_source (Or.inl h₂U)
  set M := fderiv ℝ (orientTrans c₁ c₂) (c₁.φ (q (d (γ t).1.1))) with hMdef
  have hM : HasFDerivAt (orientTrans c₁ c₂) M (c₁.φ (q (d (γ t).1.1))) :=
    orientTrans_hasFDerivAt c₁ c₂ hx₁ hx₂
  have hM' : HasFDerivAt (orientTrans c₁.swap c₂.swap)
      ((orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)).comp (M.comp (orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ))))
      (c₁.swap.φ (q (d (γ t).1.2))) := by
    rw [← hzw, c₁.swap_apply]
    exact orientTrans_swap_hasFDerivAt c₁ c₂ hM
  -- the derivative of the transition map preserves both sheets
  have e1 : (M (1, 0)).2 = 0 := orientTrans_snd_eq_zero hq c₁ c₂ h₁U h₂U hM 1
  have e2 : (M (Complex.I, 0)).2 = 0 := orientTrans_snd_eq_zero hq c₁ c₂ h₁U h₂U hM Complex.I
  have e3 : (M (1, 0)).1.im = 0 := by
    have := orientTrans_snd_eq_zero hq c₁.swap c₂.swap h₁V h₂V hM' 1
    rw [orient_swapM_apply, orientS_one] at this
    exact this
  have e4 : (M (0, 1)).1.im = 0 := by
    have := orientTrans_snd_eq_zero hq c₁.swap c₂.swap h₁V h₂V hM' Complex.I
    rw [orient_swapM_apply, orientS_I] at this
    exact this
  have hdetM : LinearMap.det (M : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) =
      (M (1, 0)).1.re * (M (Complex.I, 0)).1.im * (M (0, 1)).2 :=
    orient_det_block (M : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) e3 e1 e2 e4
  have hdet2 := orientDet_trans c₁ c₂ hx₁ hM
  have hne2 := orientDet_ne_zero c₂ hx₂
  have hne1 := orientDet_ne_zero c₁ hx₁
  rw [hdet2, hdetM] at hne2 ⊢
  have hα : (M (1, 0)).1.re ≠ 0 := fun h => hne2 (by simp [h])
  have hβ : (M (Complex.I, 0)).1.im ≠ 0 := fun h => hne2 (by simp [h])
  have hγ' : (M (0, 1)).2 ≠ 0 := fun h => hne2 (by simp [h])
  -- the three sign relations
  have him₁ : (c₁.φ (q (d (γ t).1.1))).1.im = 0 := by rw [hzw]; exact c₁.im_eq_zero h₁V
  have him₂ : (c₂.φ (q (d (γ t).1.1))).1.im = 0 := by rw [hzw]; exact c₂.im_eq_zero h₂V
  have hκ := orientTrans_side hq c₁ c₂ h₁U h₂U him₁ him₂ hM hβ hκ₁ hκ₂
  have him₁' : (c₁.swap.φ (q (d (γ t).1.2))).1.im = 0 := by
    show (c₁.φ (q (d (γ t).1.2))).2 = 0
    rw [← hzw]; exact c₁.snd_eq_zero h₁U
  have him₂' : (c₂.swap.φ (q (d (γ t).1.2))).1.im = 0 := by
    show (c₂.φ (q (d (γ t).1.2))).2 = 0
    rw [← hzw]; exact c₂.snd_eq_zero h₂U
  have hγ'' : (((orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)).comp
      (M.comp (orientS : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)))) (Complex.I, 0)).1.im ≠ 0 := by
    rw [orient_swapM_apply, orientS_I]; exact hγ'
  have hl := orientTrans_side hq c₁.swap c₂.swap h₁V h₂V him₁' him₂' hM' hγ'' hl₁ hl₂
  rw [orient_swapM_apply, orientS_I] at hl
  have hl' : 0 < (M (0, 1)).2 * l₁ * l₂ := hl
  have hμ := orientTrans_dir hq hγ c₁ c₂ h₁U h₁V h₂U hM hα hμ₁ hμ₂
  have key : orientDet c₁ (q (d (γ t).1.1)) * κ₁ * l₁ * μ₁ *
      ((M (1, 0)).1.re * (M (Complex.I, 0)).1.im * (M (0, 1)).2 *
        orientDet c₁ (q (d (γ t).1.1)) * κ₂ * l₂ * μ₂) =
      (orientDet c₁ (q (d (γ t).1.1)) * orientDet c₁ (q (d (γ t).1.1))) *
        (((M (Complex.I, 0)).1.im * κ₁ * κ₂) * ((M (0, 1)).2 * l₁ * l₂) *
          ((M (1, 0)).1.re * μ₁ * μ₂)) := by ring
  rw [key]
  exact mul_pos (mul_self_pos.mpr hne1) (mul_pos (mul_pos hκ hl') hμ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_exists_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:647-652, lib 73afa41051ce.
theorem orient_exists_chart {ρ : E → ℝ} (hn : NormalCrossings q ρ d) (v : collisionPairs id d)
    (hv : ‖(v.1.1 : ℂ)‖ < 1) : ∃ c : OrientChart q d, v.1.1 ∈ c.U ∧ v.1.2 ∈ c.V := by
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover, hO, -, hqi, hsource, -,
    hφ, hφinv, hint, -⟩ := hn v.1.1 v.1.2 v.2.1 v.2.2
  exact ⟨⟨U, V, O, φ, hU, hV, hdis, hiU, hiV, hcover, hO, hqi, hsource, hφ, hφinv,
    fun x hx => (hint hv x hx).1, fun x hx => (hint hv x hx).2⟩, hzU, hwV⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_exists_dirSign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:654-707, lib 73afa41051ce.
theorem orient_exists_dirSign [T2Space Y] {ρ : E → ℝ} (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) {γ : ℝ → collisionPairs id d} (hγ : Continuous γ)
    (hγinj : ∀ s₁ s₂, γ s₁ = γ s₂ → ∃ m : ℤ, s₁ = s₂ + m * (2 * Real.pi))
    (c : OrientChart q d) {t : ℝ} (h1 : (γ t).1.1 ∈ c.U) (h2 : (γ t).1.2 ∈ c.V) :
    ∃ μ, orientDirSign γ c t μ := by
  obtain ⟨ε₀, hε₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (orient_eventually_mem hγ c.isOpen_U c.isOpen_V h1 h2)
  set ε := min ε₀ Real.pi with hεdef
  have hε : 0 < ε := lt_min hε₀ Real.pi_pos
  have hε1 : ε ≤ ε₀ := min_le_left _ _
  have hε2 : ε ≤ Real.pi := min_le_right _ _
  have hvalid : ∀ s ∈ Ioo (t - ε) (t + ε), (γ s).1.1 ∈ c.U ∧ (γ s).1.2 ∈ c.V := by
    intro s hs
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set a : ℝ → ℝ := fun s => (c.φ (q (d (γ s).1.1))).1.re with ha
  have hcont : ContinuousOn a (Ioo (t - ε) (t + ε)) := fun s hs =>
    ((Complex.continuous_re.comp continuous_fst).continuousAt.comp
      (orient_continuousAt_chart hq c hγ (Or.inl (hvalid s hs).1))).continuousWithinAt
  have hinj : InjOn a (Ioo (t - ε) (t + ε)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨hu₁, hv₁⟩ := hvalid s₁ hs₁
    obtain ⟨hu₂, hv₂⟩ := hvalid s₂ hs₂
    have e1 := c.axis hu₁ hv₁ (γ s₁).2.2
    have e2 := c.axis hu₂ hv₂ (γ s₂).2.2
    have h3 : c.φ (q (d (γ s₁).1.1)) = c.φ (q (d (γ s₂).1.1)) := by
      rw [e1, e2]
      simp only [ha] at heq
      rw [heq]
    have h4 : q (d (γ s₁).1.1) = q (d (γ s₂).1.1) :=
      c.φ.injOn (c.mem_source (Or.inl hu₁)) (c.mem_source (Or.inl hu₂)) h3
    have h5 : d (γ s₁).1.1 = d (γ s₂).1.1 :=
      c.injOn_q (c.mem_O (Or.inl hu₁)) (c.mem_O (Or.inl hu₂)) h4
    have h6 : (γ s₁).1.1 = (γ s₂).1.1 := c.injOn_U hu₁ hu₂ h5
    have h7 : γ s₁ = γ s₂ := hd.collision_fst_isEmbedding.injective h6
    obtain ⟨m, hm⟩ := hγinj s₁ s₂ h7
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlt : |(m : ℝ)| < 1 := by
      have hm' : (m : ℝ) * (2 * Real.pi) = s₁ - s₂ := by linarith
      rw [abs_lt]
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      · by_contra hc
        push Not at hc
        nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    rw [hm, hm0]
    simp
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hcont hinj with hmono | hanti
  · exact ⟨1, Or.inl rfl, ε, hε, fun s₁ hs₁ s₂ hs₂ h => by simpa using hmono hs₁ hs₂ h⟩
  · exact ⟨-1, Or.inr rfl, ε, hε, fun s₁ hs₁ s₂ hs₂ h => by simpa using hanti hs₁ hs₂ h⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientInside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:709-712, lib 73afa41051ce.
/-- The inside of the Jordan curve of first parameters of the component of `zw`, as a set of
parameters. -/
def orientInside (d : C(Disk, Y)) (zw : collisionPairs id d) : Set Disk :=
  {y | Complex.orthonormalBasisOneI.repr (y : ℂ) ∈ _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.inside (componentCurve d zw)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientOutside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:714-716, lib 73afa41051ce.
/-- The outside of the Jordan curve of first parameters, as a set of parameters. -/
def orientOutside (d : C(Disk, Y)) (zw : collisionPairs id d) : Set Disk :=
  {y | Complex.orthonormalBasisOneI.repr (y : ℂ) ∈ _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.outside (componentCurve d zw)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_mem_closure_preimage, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:718-734, lib 73afa41051ce.
theorem orient_mem_closure_preimage {X : Set (EuclideanSpace ℝ (Fin 2))} {z : Disk}
    (hz : ‖(z : ℂ)‖ < 1) (h : Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ closure X) :
    z ∈ closure {y : Disk | Complex.orthonormalBasisOneI.repr (y : ℂ) ∈ X} := by
  rw [mem_closure_iff]
  intro o ho hzo
  obtain ⟨o', ho', rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp ho
  set l := Complex.orthonormalBasisOneI.repr
  have hW : IsOpen (l.symm ⁻¹' (o' ∩ Metric.ball 0 1)) :=
    (ho'.inter Metric.isOpen_ball).preimage l.symm.continuous
  have hzW : l (z : ℂ) ∈ l.symm ⁻¹' (o' ∩ Metric.ball 0 1) := by
    simp only [mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨hzo, by simpa using hz⟩
  obtain ⟨p, hpW, hpX⟩ := mem_closure_iff.mp h _ hW hzW
  have hp1 : l.symm p ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hpW.2
  refine ⟨⟨l.symm p, hp1⟩, hpW.1, ?_⟩
  show l (l.symm p) ∈ X
  simpa using hpX

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_exists_sideSign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:736-801, lib 73afa41051ce.
theorem orient_exists_sideSign [T2Space Y] {ρ : E → ℝ} (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (zw : collisionPairs id d)
    (hint : ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1)
    {v : collisionPairs id d} (hv : v ∈ connectedComponent zw) (c : OrientChart q d)
    (h1 : v.1.1 ∈ c.U) : ∃ κ, orientSideSign (orientInside d zw) c v.1.1 κ := by
  have : LocallyConnectedSpace (collisionPairs id d) := hn.locallyConnected_collisionPairs hq hd
  have hKopen : IsOpen (connectedComponent zw) := isOpen_connectedComponent
  obtain ⟨M₀, hM₀, hM₀K⟩ := hd.collision_fst_isEmbedding.isInducing.isOpen_iff.mp hKopen
  have hJ := hn.componentCurve_isJordan hq hd zw hint
  have hsep := _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.jordan_curve_isSeparating hJ
  set C := componentCurve d zw with hC
  set l := Complex.orthonormalBasisOneI.repr with hl
  have hlc : Continuous (fun y : Disk => l (y : ℂ)) := l.continuous.comp continuous_subtype_val
  have hmemC : ∀ y : Disk, l (y : ℂ) ∈ C ↔ ∃ u ∈ connectedComponent zw, u.1.1 = y := by
    intro y
    constructor
    · rintro ⟨u, hu, hul⟩
      exact ⟨u, hu, Subtype.ext (l.injective hul)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hzC : l (v.1.1 : ℂ) ∈ C := (hmemC _).mpr ⟨v, hv, rfl⟩
  have hz1 : ‖(v.1.1 : ℂ)‖ < 1 := hint v hv
  have hvM : v.1.1 ∈ M₀ := by
    have : v ∈ (fun zw : collisionPairs id d => zw.1.1) ⁻¹' M₀ := by rw [hM₀K]; exact hv
    exact this
  have hsides : ∀ y ∈ c.U ∩ M₀, (c.φ (q (d y))).1.im ≠ 0 →
      y ∈ orientInside d zw ∪ orientOutside d zw := by
    rintro y ⟨hyU, -⟩ him
    have hyC : l (y : ℂ) ∉ C := by
      intro hC'
      obtain ⟨u, -, rfl⟩ := (hmemC _).mp hC'
      have hu12 : d u.1.1 = d u.1.2 := u.2.2
      have hu2 : u.1.2 ∈ c.U ∪ c.V := by
        have : d u.1.2 ∈ c.O := by rw [← hu12]; exact c.mem_O (Or.inl hyU)
        have : u.1.2 ∈ d ⁻¹' c.O := this
        rwa [c.cover] at this
      rcases hu2 with hu2U | hu2V
      · exact u.2.1 (c.injOn_U hyU hu2U hu12)
      · exact him (by rw [hu12]; exact c.im_eq_zero hu2V)
    have : l (y : ℂ) ∈ _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.inside C ∪ _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.outside C := by
      rw [_root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.inside_union_outside]; exact hyC
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcurve : ∀ y ∈ c.U ∩ M₀, (c.φ (q (d y))).1.im = 0 →
      y ∉ orientInside d zw ∧ y ∉ orientOutside d zw := by
    rintro y ⟨hyU, hyM⟩ him
    obtain ⟨y', hy'V, hy'⟩ := (c.sheet_V (d y) (c.mem_O (Or.inl hyU))).mpr him
    have hne : y ≠ y' := fun h => disjoint_left.mp c.disjoint_UV hyU (h ▸ hy'V)
    let u : collisionPairs id d := ⟨(y, y'), hne, hy'.symm⟩
    have huK : u ∈ connectedComponent zw := by rw [← hM₀K]; exact hyM
    have hyC : l (y : ℂ) ∈ C := (hmemC y).mpr ⟨u, huK, rfl⟩
    exact ⟨fun h => h.1 hyC, fun h => h.1 hyC⟩
  have hzP : v.1.1 ∈ closure (orientInside d zw) := by
    have h' : l (v.1.1 : ℂ) ∈ frontier (_root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.inside C) := by
      rw [hsep.frontier_inside]; exact hzC
    exact orient_mem_closure_preimage hz1 (frontier_subset_closure h')
  have hzQ : v.1.1 ∈ closure (orientOutside d zw) := by
    have h' : l (v.1.1 : ℂ) ∈ frontier (_root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.outside C) := by
      rw [hsep.frontier_outside]; exact hzC
    exact orient_mem_closure_preimage hz1 (frontier_subset_closure h')
  obtain ⟨κ, hκ, N, hN, hzN, -, hNP⟩ := side_sign hq c.isOpen_U c.isOpen_V h1 c.disjoint_UV
    c.injOn_U c.cover c.isOpen_O c.injOn_q c.source_eq c.sheet_U
    (hsep.isOpen_inside.preimage hlc) (hsep.isOpen_outside.preimage hlc)
    (_root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.disjoint_inside_outside.preimage _) (hM₀.mem_nhds hvM) hsides hcurve hzP hzQ
  exact ⟨κ, hκ, N, hN, hzN, fun y hy _ => (hNP y hy).1⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientInv, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:805-810, lib 73afa41051ce.
/-- `s` is the orientation sign at `t`: for some chart valid at `γ t`, `s` has the sign of
`δ κ λ μ`. -/
def orientInv (q : Y → E) (P : Set Disk) (γ : ℝ → collisionPairs id d) (t s : ℝ) : Prop :=
  (s = 1 ∨ s = -1) ∧ ∃ c : OrientChart q d, (γ t).1.1 ∈ c.U ∧ (γ t).1.2 ∈ c.V ∧
    ∃ κ l μ : ℝ, orientSideSign P c (γ t).1.1 κ ∧ orientSideSign P c.swap (γ t).1.2 l ∧
      orientDirSign γ c t μ ∧ 0 < s * (orientDet c (q (d (γ t).1.1)) * κ * l * μ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientInv_unique, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:812-826, lib 73afa41051ce.
theorem orientInv_unique [T2Space Y] (hq : IsLocalHomeomorph q) {P : Set Disk}
    {γ : ℝ → collisionPairs id d} (hγ : Continuous γ) {t s₁ s₂ : ℝ}
    (h₁ : orientInv q P γ t s₁) (h₂ : orientInv q P γ t s₂) : s₁ = s₂ := by
  obtain ⟨hs₁, c₁, h₁U, h₁V, κ₁, l₁, μ₁, hκ₁, hl₁, hμ₁, hp₁⟩ := h₁
  obtain ⟨hs₂, c₂, h₂U, h₂V, κ₂, l₂, μ₂, hκ₂, hl₂, hμ₂, hp₂⟩ := h₂
  have h := orient_chart_indep hq hγ c₁ c₂ h₁U h₁V h₂U h₂V hκ₁ hl₁ hμ₁ hκ₂ hl₂ hμ₂
  have h3 := mul_pos hp₁ hp₂
  have h4 : 0 < s₁ * s₂ := by
    have : s₁ * (orientDet c₁ (q (d (γ t).1.1)) * κ₁ * l₁ * μ₁) *
        (s₂ * (orientDet c₂ (q (d (γ t).1.1)) * κ₂ * l₂ * μ₂)) =
        (s₁ * s₂) * ((orientDet c₁ (q (d (γ t).1.1)) * κ₁ * l₁ * μ₁) *
          (orientDet c₂ (q (d (γ t).1.1)) * κ₂ * l₂ * μ₂)) := by ring
    rw [this] at h3
    exact pos_of_mul_pos_left h3 h.le
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> first | rfl | norm_num at h4

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientDet_continuousAt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:828-835, lib 73afa41051ce.
theorem orientDet_continuousAt (c : OrientChart q d) {x : E} (hx : x ∈ c.φ.source) :
    ContinuousAt (orientDet c) x := by
  have h1 : ContinuousAt (fderiv ℝ c.φ) x :=
    (c.smooth.continuousOn_fderiv_of_isOpen c.φ.open_source (by exact_mod_cast le_top)).continuousAt
      (c.φ.open_source.mem_nhds hx)
  have h2 : ContinuousAt (fun x => (fderiv ℝ c.φ x).comp (orientJ : (ℂ × ℝ) →L[ℝ] E)) x :=
    h1.clm_comp continuousAt_const
  exact ContinuousLinearMap.continuous_det.continuousAt.comp h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientInv_eventually, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:837-862, lib 73afa41051ce.
theorem orientInv_eventually (hq : IsLocalHomeomorph q) {P : Set Disk}
    {γ : ℝ → collisionPairs id d} (hγ : Continuous γ) {t s : ℝ} (h : orientInv q P γ t s) :
    ∀ᶠ t' in 𝓝 t, orientInv q P γ t' s := by
  obtain ⟨hs, c, h1, h2, κ, l, μ, ⟨hκ, N₁, hN₁, hzN₁, hP₁⟩, ⟨hl, N₂, hN₂, hzN₂, hP₂⟩,
    ⟨hμ, ε, hε, hm⟩, hpos⟩ := h
  have hval := orient_eventually_mem hγ c.isOpen_U c.isOpen_V h1 h2
  have hN := orient_eventually_mem hγ hN₁ hN₂ hzN₁ hzN₂
  have hI : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (t - ε) (t + ε) := Ioo_mem_nhds (by linarith) (by linarith)
  have hdet : ContinuousAt (fun t' => orientDet c (q (d (γ t').1.1))) t := by
    have h2' : Continuous (fun s => q (d (γ s).1.1)) :=
      hq.continuous.comp (d.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp hγ)))
    exact ContinuousAt.comp (f := fun s => q (d (γ s).1.1))
      (orientDet_continuousAt c (c.mem_source (Or.inl h1))) h2'.continuousAt
  have hcont : ContinuousAt (fun t' => s * (orientDet c (q (d (γ t').1.1)) * κ * l * μ)) t :=
    continuousAt_const.mul (((hdet.mul continuousAt_const).mul continuousAt_const).mul
      continuousAt_const)
  have hpos' : ∀ᶠ t' in 𝓝 t, 0 < s * (orientDet c (q (d (γ t').1.1)) * κ * l * μ) :=
    hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [hval, hN, hI, hpos'] with t' ht'1 ht'2 ht' hpos''
  refine ⟨hs, c, ht'1.1, ht'1.2, κ, l, μ, ⟨hκ, N₁, hN₁, ht'2.1, hP₁⟩, ⟨hl, N₂, hN₂, ht'2.2, hP₂⟩,
    ⟨hμ, min (t' - (t - ε)) ((t + ε) - t'), lt_min (by linarith [ht'.1]) (by linarith [ht'.2]),
      hm.mono ?_⟩, hpos''⟩
  intro r hr
  constructor
  · linarith [hr.1, min_le_left (t' - (t - ε)) ((t + ε) - t')]
  · linarith [hr.2, min_le_right (t' - (t - ε)) ((t + ε) - t')]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orientInv_swap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:864-898, lib 73afa41051ce.
theorem orientInv_swap {P : Set Disk} {γ : ℝ → collisionPairs id d} {F : ℝ → ℝ}
    (hFc : Continuous F) (hFm : StrictMono F) (hγF : ∀ t, γ (F t) = collisionSwap (γ t))
    {t s : ℝ} (h : orientInv q P γ (F t) s) : orientInv q P γ t (-s) := by
  obtain ⟨hs, c, h1, h2, κ, l, μ, hκ, hl, ⟨hμ, ε, hε, hm⟩, hpos⟩ := h
  have e1 : (γ (F t)).1.1 = (γ t).1.2 := by rw [hγF]; rfl
  have e2 : (γ (F t)).1.2 = (γ t).1.1 := by rw [hγF]; rfl
  have hdt : d (γ t).1.1 = d (γ t).1.2 := (γ t).2.2
  have hx : q (d (γ (F t)).1.1) = q (d (γ t).1.1) := by rw [e1, hdt]
  rw [e1] at h1 hκ
  rw [e2] at h2 hl
  rw [hx] at hpos
  refine ⟨?_, c.swap, h2, h1, l, κ, μ, hl, hκ, ⟨hμ, ?_⟩, ?_⟩
  · rcases hs with rfl | rfl <;> norm_num
  · obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp hFc.continuousAt ε hε
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hlt => ?_⟩
    have hmem : ∀ r ∈ Ioo (t - δ) (t + δ), F r ∈ Ioo (F t - ε) (F t + ε) := by
      intro r hr
      have : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      have := hδF this
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    have := hm (hmem s₁ hs₁) (hmem s₂ hs₂) (hFm hlt)
    have key : ∀ r, (c.φ (q (d (γ (F r)).1.1))).1.re = (c.swap.φ (q (d (γ r).1.1))).1.re := by
      intro r
      have hdr : d (γ r).1.1 = d (γ r).1.2 := (γ r).2.2
      rw [hγF]
      show (c.φ (q (d (γ r).1.2))).1.re = (c.φ (q (d (γ r).1.1))).1.re
      rw [hdr]
    simpa only [key] using this
  · rw [orientDet_swap]
    have : -s * (-orientDet c (q (d (γ t).1.1)) * l * κ * μ) =
        s * (orientDet c (q (d (γ t).1.1)) * κ * l * μ) := by ring
    rw [this]
    exact hpos

end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.orient_circle_param, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:904-971, lib 73afa41051ce.
theorem orient_circle_param {Z : Type*} [TopologicalSpace Z] {K : Set Z} (e : K ≃ₜ Circle)
    (σ : Z → Z) (hσc : Continuous σ) (hσK : ∀ v ∈ K, σ v ∈ K) (hσσ : ∀ v, σ (σ v) = v)
    (hσfix : ∀ v, σ v ≠ v) :
    ∃ (γ : ℝ → Z) (F : ℝ → ℝ), Continuous γ ∧ (∀ t, γ t ∈ K) ∧
      (∀ s₁ s₂, γ s₁ = γ s₂ → ∃ m : ℤ, s₁ = s₂ + m * (2 * Real.pi)) ∧
      Continuous F ∧ StrictMono F ∧ ∀ t, γ (F t) = σ (γ t) := by
  let σK : K → K := fun v => ⟨σ v, hσK v v.2⟩
  have hσKc : Continuous σK := (hσc.comp continuous_subtype_val).subtype_mk _
  have hσKσK : ∀ v, σK (σK v) = v := fun v => Subtype.ext (hσσ v)
  let τ : Circle → Circle := fun z => e (σK (e.symm z))
  have hτc : Continuous τ := e.continuous.comp (hσKc.comp e.symm.continuous)
  have hττ : ∀ z, τ (τ z) = z := by
    intro z
    simp only [τ, Homeomorph.symm_apply_apply, hσKσK, Homeomorph.apply_symm_apply]
  have hτfix : ∀ z, τ z ≠ z := by
    intro z h
    apply hσfix (e.symm z : Z)
    have h' : σK (e.symm z) = e.symm z := by
      have := congrArg e.symm h
      simpa only [τ, Homeomorph.symm_apply_apply] using this
    exact congrArg Subtype.val h'
  let f : C(ℝ, Circle) := ⟨fun t => τ (Circle.exp t), hτc.comp Circle.exp.continuous⟩
  obtain ⟨F, ⟨-, hFlift⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (τ (Circle.exp 0) : ℂ)) (Circle.exp_arg _)
  have hF : ∀ t, Circle.exp (F t) = τ (Circle.exp t) := fun t => congrFun hFlift t
  have hFF0 : Circle.exp (F (F 0)) = 1 := by rw [hF, hF, hττ, Circle.exp_zero]
  let g : C(ℝ, Circle) := ⟨Circle.exp, Circle.exp.continuous⟩
  obtain ⟨G, -, hGuniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (F (F 0)) (by rw [hFF0]; exact Circle.exp_zero.symm)
  have h1 : F.comp F = G := hGuniq _ ⟨rfl, funext fun t => by simp [g, hF, hττ]⟩
  have h2 : (⟨fun t => t + F (F 0), by fun_prop⟩ : C(ℝ, ℝ)) = G :=
    hGuniq _ ⟨by simp, funext fun t => by simp [g, Circle.exp_add, hFF0]⟩
  have hFF : ∀ t, F (F t) = t + F (F 0) := fun t => by
    have := congrArg (fun H : C(ℝ, ℝ) => H t) (h1.trans h2.symm)
    simpa using this
  have hinj : Function.Injective F := by
    intro a b hab
    have := hFF a
    rw [hab, hFF b] at this
    linarith
  have hmono : StrictMono F := by
    rcases Continuous.strictMono_of_inj F.continuous hinj with h | h
    · exact h
    · exfalso
      set c := F 0 with hc
      have hpos : 0 < F (-(|c| + 1)) - (-(|c| + 1)) := by
        have := h (show -(|c| + 1) < 0 by linarith [abs_nonneg c])
        linarith [neg_abs_le c]
      have hneg : F (|c| + 1) - (|c| + 1) < 0 := by
        have := h (show (0 : ℝ) < |c| + 1 by linarith [abs_nonneg c])
        linarith [le_abs_self c]
      obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc' (f := fun t => F t - t)
        (show -(|c| + 1) ≤ |c| + 1 by linarith [abs_nonneg c])
        ((F.continuous.sub continuous_id).continuousOn) ⟨hneg.le, hpos.le⟩
      have hft : F t₀ = t₀ := by simp only at ht₀; linarith
      apply hτfix (Circle.exp t₀)
      rw [← hF, hft]
  refine ⟨fun t => (e.symm (Circle.exp t) : Z), F, ?_, fun t => (e.symm _).2, ?_, F.continuous,
    hmono, ?_⟩
  · exact continuous_subtype_val.comp (e.symm.continuous.comp Circle.exp.continuous)
  · intro s₁ s₂ h
    have : e.symm (Circle.exp s₁) = e.symm (Circle.exp s₂) := Subtype.ext h
    exact Circle.exp_eq_exp.mp (e.symm.injective this)
  · intro t
    show (e.symm (Circle.exp (F t)) : Z) = σ (e.symm (Circle.exp t))
    rw [hF]
    simp only [τ, Homeomorph.symm_apply_apply]
    rfl

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
section Main
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.swap_not_mem_component, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Orientation.lean:979-1022, lib 73afa41051ce.
theorem NormalCrossings.swap_not_mem_component {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (zw : collisionPairs id d) (hint : ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1) :
    collisionSwap zw ∉ connectedComponent zw := by
  intro hσ
  have hK : ∀ v ∈ connectedComponent zw, collisionSwap v ∈ connectedComponent zw := by
    intro v hv
    have h1 := collisionSwap.continuous.image_connectedComponent_subset zw (mem_image_of_mem _ hv)
    rwa [← connectedComponent_eq hσ] at h1
  obtain ⟨e⟩ := hn.component_circle hq hd zw hint
  -- adapted from `NormalCrossings.componentCurve_isJordan` (CrossingJordan.lean of this tree)
  let l := Complex.orthonormalBasisOneI.repr
  let e₀ : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    l.toHomeomorph.subtype (fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ l z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      simp only [Metric.mem_sphere, dist_zero_right, l.norm_map])
  obtain ⟨γ, F, hγc, hγK, hγinj, hFc, hFm, hγF⟩ := orient_circle_param (e.trans e₀.symm)
    collisionSwap collisionSwap.continuous hK (fun v => rfl) collisionSwap_ne
  set P := orientInside d zw with hP
  have hex : ∀ t, ∃ s, orientInv q P γ t s := by
    intro t
    have hvK := hγK t
    obtain ⟨c, h1, h2⟩ := orient_exists_chart hn (γ t) (hint _ hvK)
    obtain ⟨κ, hκ⟩ := orient_exists_sideSign hq hd hn zw hint hvK c h1
    obtain ⟨l, hl⟩ := orient_exists_sideSign hq hd hn zw hint (hK _ hvK) c.swap h2
    obtain ⟨μ, hμ⟩ := orient_exists_dirSign hq hd hγc hγinj c h1 h2
    have hne : orientDet c (q (d (γ t).1.1)) * κ * l * μ ≠ 0 := by
      have h0 := orientDet_ne_zero c (c.mem_source (Or.inl h1))
      have hκ0 : κ ≠ 0 := by rcases hκ.1 with h | h <;> rw [h] <;> norm_num
      have hl0 : l ≠ 0 := by rcases hl.1 with h | h <;> rw [h] <;> norm_num
      have hμ0 : μ ≠ 0 := by rcases hμ.1 with h | h <;> rw [h] <;> norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 hκ0) hl0) hμ0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, c, h1, h2, κ, l, μ, hκ, hl, hμ, by linarith⟩
    · exact ⟨1, Or.inl rfl, c, h1, h2, κ, l, μ, hκ, hl, hμ, by linarith⟩
  choose I hI using hex
  have hloc : IsLocallyConstant I := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [orientInv_eventually hq hγc (hI t)] with t' ht'
    exact orientInv_unique hq hγc (hI t') ht'
  have hsw := orientInv_unique hq hγc (orientInv_swap hFc hFm hγF (hI (F 0))) (hI 0)
  have hc : I (F 0) = I 0 := hloc.apply_eq_of_preconnectedSpace _ _
  rcases (hI 0).1 with h | h <;> linarith

end Main
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
