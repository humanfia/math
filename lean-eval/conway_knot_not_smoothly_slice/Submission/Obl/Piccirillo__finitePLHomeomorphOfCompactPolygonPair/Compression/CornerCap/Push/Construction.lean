-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/Construction.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.CornerDiffeomorph
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.CountableNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeOpen
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SheetNative
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SheetRepresentation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Sheets

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Metric Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_sheet_neat_disk, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Construction.lean:13-129, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff
/-- The sheet version of the relative neat disk construction, with no global
countability requirement on the ambient local homeomorphism. -/
theorem exists_sheet_neat_disk
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (q : Y → E) (ρ : E → ℝ)
    (ε : ℝ) (ψ : Y → ℝ) (g : C(Disk, Y))
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hρreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hψ : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    (hreg : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ∀ x ∈ e.target, ψ (e.symm x) = 0 → fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧
        (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x))
    (hV : IsCompact {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0})
    (hg : Function.Injective g)
    (hB : ∀ z : Disk, ψ (g z) ≤ 0 ∧ ε * ρ (q (g z)) ≤ 0 ∧
      (ψ (g z) = 0 ∨ ρ (q (g z)) = 0))
    (hK : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ψ (g z) = 0 ∧ ρ (q (g z)) = 0) :
    ∃ d : C(Disk, Y), Function.Injective d ∧
      (∀ z : Disk, ‖(z : ℂ)‖ = 1 → d z = g z) ∧
      (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ z : Disk, ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
        IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, x ∈ range d ↔ (φ (q x)).2 = 0) ∧
        (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
          (x ∈ range d ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
          (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨W, hW, hVW, hcount⟩ := exists_secondCountable_neighborhood hq hV
  let U : TopologicalSpace.Opens Y := ⟨W, hW⟩
  letI : SecondCountableTopology U := hcount
  letI : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E U
  let gU : C(Disk, U) := ⟨fun z => ⟨g z, hVW ⟨(hB z).1, (hB z).2.1⟩⟩,
    g.continuous.subtype_mk _⟩
  have hUne : Nonempty U := ⟨gU ⟨0, by simp⟩⟩
  let a : U → ℝ := fun x => ψ x.val
  let b : U → ℝ := fun x => ε * ρ (q x.val)
  have ha : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ a :=
    (contMDiff_of_smooth_sheets hq hψ).comp contMDiff_subtype_val
  have hb : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ b :=
    contMDiff_const.mul ((hρ.contMDiff.comp (contMDiff_developingMap hq)).comp contMDiff_subtype_val)
  have hrega : ∀ x, a x = 0 → mvfderiv (𝓘(ℝ, E)) a x ≠ 0 :=
    regular_scalar_on_open_sheets hq hψ (fun e he x hx hx0 => (hreg e he x hx hx0).1) U hUne
  have hregb : ∀ x, b x = 0 → mvfderiv (𝓘(ℝ, E)) b x ≠ 0 :=
    regular_height_on_open_sheets hq hρ hρreg ε hε0 U hUne
  have hV' : IsCompact {x : U | max (a x) (b x) ≤ 0} := by
    have hcompact := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hV
      (show {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0} ⊆ range (Subtype.val : U → Y) from
        fun y hy => ⟨⟨y, hVW hy⟩, rfl⟩)
    have heq : {x : U | max (a x) (b x) ≤ 0} =
        (Subtype.val : U → Y) ⁻¹' {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0} := by
      ext x
      change max (a x) (b x) ≤ (0 : ℝ) ↔ a x ≤ 0 ∧ b x ≤ 0
      exact max_le_iff
    rw [heq]
    exact hcompact
  have hcharts (x : U) (ha0 : a x = 0) (hb0 : b x = 0) :
      ∃ e : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) U ((ℝ × ℝ) × ℝ) ∞,
        x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y) := by
    have hρ0 : ρ (q x.val) = 0 := (mul_eq_zero.mp hb0).resolve_left hε0
    obtain ⟨e, hxe, he⟩ := exists_native_corner_chart hq hρ hψ (hρreg _ hρ0) (by
      intro c hc hxc
      have htarget : q x.val ∈ c.target := by rw [← hc x.val]; exact c.map_source hxc
      have hψ0 : ψ (c.symm (q x.val)) = 0 := by rw [← hc x.val, c.left_inv hxc]; exact ha0
      exact (hreg c hc (q x.val) htarget hψ0).2 hρ0)
    obtain ⟨e₁, hxe₁, he₁⟩ := exists_scaled_pair_chart e he ε hε0 hxe
    let L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
      ((LinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
    let e₂ := e₁.trans L.toDiffeomorph.toPartialDiffeomorph
    have hxe₂ : x.val ∈ e₂.source := ⟨hxe₁, mem_univ _⟩
    have he₂ (y : Y) (hy : y ∈ e₂.source) : (e₂ y).1 = (ψ y, ε * ρ (q y)) := by
      change ((e₁ y).1.2, (e₁ y).1.1) = _
      rw [he₁ y hy.1]
    refine ⟨restrictNativeChart e₂ U hUne, ?_, ?_⟩
    · simpa only [restrictNativeChart_source, mem_preimage] using hxe₂
    · intro y hy
      rw [restrictNativeChart_source] at hy
      exact he₂ y.val hy
  have hgU : Function.Injective gU := fun z w h => hg (congrArg Subtype.val h)
  have hBU (z : Disk) : max (a (gU z)) (b (gU z)) = 0 := by
    have hz := hB z
    change max (ψ (g z)) (ε * ρ (q (g z))) = 0
    rcases hz.2.2 with hψ0 | hρ0
    · rw [hψ0, max_eq_left hz.2.1]
    · rw [hρ0, mul_zero, max_eq_right hz.1]
  have hKU (z : Disk) (hz : ‖(z : ℂ)‖ = 1) : a (gU z) = 0 ∧ b (gU z) = 0 := by
    exact ⟨(hK z hz).1, by change ε * ρ (q (g z)) = 0; rw [(hK z hz).2, mul_zero]⟩
  obtain ⟨dU, hdU, hfix, hlevel, hchartsD⟩ := exists_native_neat_disk (by simp [E])
    ha hb hrega hregb hcharts hV' gU hgU hBU hKU
  let d : C(Disk, Y) := ⟨fun z => (dU z).val, continuous_subtype_val.comp dU.continuous⟩
  have hrange (x : U) : x.val ∈ range d ↔ x ∈ range dU := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  have hzero (x : U) : ρ (q x.val) = 0 ↔ b x = 0 := by
    dsimp [b]
    simp only [mul_eq_zero, hε0, false_or]
  refine ⟨d, fun z w h => hdU (Subtype.ext h),
    fun z hz => congrArg Subtype.val (hfix z hz),
    fun z => (hzero (dU z)).trans (hlevel z), ?_⟩
  intro z
  obtain ⟨e, hze, hi, he⟩ := hchartsD z
  obtain ⟨O, φ, hO, hzO, hqO, him, hφ, hφi, hrep⟩ :=
    exists_sheet_representation hq U e (dU z) hze
  refine ⟨O, φ, hO, hzO, hqO, him, hφ, hφi, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨w, rfl, hwe, hcoord⟩ := hrep x hx
    rw [hrange w, hcoord]
    exact hi hz w hwe
  · intro hz x hx
    obtain ⟨w, rfl, hwe, hcoord⟩ := hrep x hx
    rw [hrange w, hcoord, hzero w]
    exact he hz w hwe

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
