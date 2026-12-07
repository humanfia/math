import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_norm_lt_one_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:21-23, lib 73afa41051ce.
/-- A point of the closed disk lies in the open disk iff it is off the circle. -/
theorem transfer_norm_lt_one_iff (z : Disk) : ‖(z : ℂ)‖ < 1 ↔ ‖(z : ℂ)‖ ≠ 1 :=
  ⟨ne_of_lt, lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_mem_image_inter, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:26-33, lib 73afa41051ce.
omit [TopologicalSpace Y] [T2Space Y] in
/-- Cutting a sheet down to the preimage of an ambient set does not change its trace there. -/
theorem transfer_mem_image_inter {f : Disk → Y} {U : Set Disk} {O : Set Y} {x : Y}
    (hx : x ∈ O) : x ∈ f '' (U ∩ f ⁻¹' O) ↔ x ∈ f '' U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, ⟨hy, hx⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_exists_open_trace, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:35-40, lib 73afa41051ce.
/-- An open subset of the source of an embedded sheet is cut out by an ambient open set. -/
theorem transfer_exists_open_trace {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {U : Set A} (hf : IsEmbedding (U.domRestrict f)) {W : Set A} (hW : IsOpen W) :
    ∃ G : Set B, IsOpen G ∧ ∀ y ∈ U, (f y ∈ G ↔ y ∈ W) := by
  obtain ⟨G, hG, hpre⟩ := hf.isInducing.isOpen_iff.mp (hW.preimage continuous_subtype_val)
  exact ⟨G, hG, fun y hy => Set.ext_iff.mp hpre ⟨y, hy⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_restrOpen, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:43-60, lib 73afa41051ce.
omit [T2Space Y] in
/-- Restricting a chart to a smaller ambient open set keeps its regularity. -/
theorem transfer_restrOpen {q : Y → E} (hq : IsLocalHomeomorph q) {O O' : Set Y}
    (hO' : IsOpen O') (hsub : O' ⊆ O) {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (hinj : InjOn q O) (himg : q '' O = φ.source) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) :
    InjOn q O' ∧ q '' O' = (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')).source ∧
      ContDiffOn ℝ ∞ (φ.restrOpen (q '' O') (hq.isOpenMap _ hO'))
        (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')).source ∧
      ContDiffOn ℝ ∞ (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')).symm
        (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')).target := by
  have hsrc : (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')).source = q '' O' := by
    rw [OpenPartialHomeomorph.restrOpen_source, ← himg]
    exact inter_eq_self_of_subset_right (image_mono hsub)
  refine ⟨hinj.mono hsub, hsrc.symm, ?_, ?_⟩
  · rw [hsrc, OpenPartialHomeomorph.coe_restrOpen]
    exact hφ.mono ((image_mono hsub).trans himg.subset)
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm]
    exact hφs.mono inter_subset_left

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:64-72, lib 73afa41051ce.
/-- The chart conditions of a single sheet with image `S` at the parameter point `z`. -/
def TransferChart (q : Y → E) (ρ : E → ℝ) (z : Disk) (S O : Set Y)
    (φ : OpenPartialHomeomorph E (ℂ × ℝ)) : Prop :=
  InjOn q O ∧ q '' O = φ.source ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ S ↔ (φ (q x)).2 = 0)) ∧
    (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
      (x ∈ S ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferNormalChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:74-85, lib 73afa41051ce.
/-- The chart conditions of two crossing sheets with images `S`, `T` at the parameter point
`z`. -/
def TransferNormalChart (q : Y → E) (ρ : E → ℝ) (z : Disk) (S T O : Set Y)
    (φ : OpenPartialHomeomorph E (ℂ × ℝ)) : Prop :=
  InjOn q O ∧ q '' O = φ.source ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    (‖(z : ℂ)‖ < 1 → ∀ x ∈ O,
      (x ∈ S ↔ (φ (q x)).2 = 0) ∧ (x ∈ T ↔ (φ (q x)).1.im = 0)) ∧
    (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
      (x ∈ S ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (x ∈ T ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferChart.restrict, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:88-99, lib 73afa41051ce.
omit [T2Space Y] in
/-- Shrinking the ambient patch of a sheet chart. -/
theorem TransferChart.restrict {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q) {z : Disk}
    {S S' O O' : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (h : TransferChart q ρ z S O φ)
    (hO' : IsOpen O') (hsub : O' ⊆ O) (hS : ∀ x ∈ O', (x ∈ S' ↔ x ∈ S)) :
    TransferChart q ρ z S' O' (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')) := by
  obtain ⟨hinj, himg, hφ, hφs, hint, hbd⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := transfer_restrOpen hq hO' hsub hinj himg hφ hφs
  refine ⟨h1, h2, h3, h4, fun hz x hx => ?_, fun hz x hx => ?_⟩
  · rw [hS x hx]
    exact hint hz x (hsub hx)
  · rw [hS x hx]
    exact hbd hz x (hsub hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferNormalChart.restrict, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:102-114, lib 73afa41051ce.
omit [T2Space Y] in
/-- Shrinking the ambient patch of a crossing chart. -/
theorem TransferNormalChart.restrict {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q)
    {z : Disk} {S S' T T' O O' : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (h : TransferNormalChart q ρ z S T O φ) (hO' : IsOpen O') (hsub : O' ⊆ O)
    (hS : ∀ x ∈ O', (x ∈ S' ↔ x ∈ S)) (hT : ∀ x ∈ O', (x ∈ T' ↔ x ∈ T)) :
    TransferNormalChart q ρ z S' T' O' (φ.restrOpen (q '' O') (hq.isOpenMap _ hO')) := by
  obtain ⟨hinj, himg, hφ, hφs, hint, hbd⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := transfer_restrOpen hq hO' hsub hinj himg hφ hφs
  refine ⟨h1, h2, h3, h4, fun hz x hx => ?_, fun hz x hx => ?_⟩
  · rw [hS x hx, hT x hx]
    exact hint hz x (hsub hx)
  · rw [hS x hx, hT x hx]
    exact hbd hz x (hsub hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferChart.of_norm_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:117-124, lib 73afa41051ce.
omit [TopologicalSpace Y] [T2Space Y] in
/-- Sheet charts only see whether the parameter point lies on the circle. -/
theorem TransferChart.of_norm_iff {q : Y → E} {ρ : E → ℝ} {z z' : Disk} {S O : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (h : TransferChart q ρ z S O φ)
    (hnorm : ‖(z : ℂ)‖ = 1 ↔ ‖(z' : ℂ)‖ = 1) : TransferChart q ρ z' S O φ := by
  obtain ⟨hinj, himg, hφ, hφs, hint, hbd⟩ := h
  refine ⟨hinj, himg, hφ, hφs, fun hz => hint ?_, fun hz => hbd (hnorm.mpr hz)⟩
  rw [transfer_norm_lt_one_iff] at hz ⊢
  exact fun h1 => hz (hnorm.mp h1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TransferNormalChart.of_norm_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:127-134, lib 73afa41051ce.
omit [TopologicalSpace Y] [T2Space Y] in
/-- Crossing charts only see whether the parameter point lies on the circle. -/
theorem TransferNormalChart.of_norm_iff {q : Y → E} {ρ : E → ℝ} {z z' : Disk} {S T O : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (h : TransferNormalChart q ρ z S T O φ)
    (hnorm : ‖(z : ℂ)‖ = 1 ↔ ‖(z' : ℂ)‖ = 1) : TransferNormalChart q ρ z' S T O φ := by
  obtain ⟨hinj, himg, hφ, hφs, hint, hbd⟩ := h
  refine ⟨hinj, himg, hφ, hφs, fun hz => hint ?_, fun hz => hbd (hnorm.mpr hz)⟩
  rw [transfer_norm_lt_one_iff] at hz ⊢
  exact fun h1 => hz (hnorm.mp h1)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
section Partition
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_exists_partition₀, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:142-175, lib 73afa41051ce.
/-- A partitioned chart at every point, without size constraints. -/
theorem transfer_exists_partition₀ (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (z : Disk) :
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ Disjoint U V ∧ InjOn d U ∧ d ⁻¹' O = U ∪ V ∧
      IsOpen O ∧ d z ∈ O ∧ TransferChart q ρ z (d '' U) O φ := by
  by_cases hpart : ∃ w, w ≠ z ∧ d w = d z
  · obtain ⟨w, hwz, hdw⟩ := hpart
    obtain ⟨U, V, O, φ, hU, hV, hzU, -, hdis, hiU, -, hcover, hO, hzO, hinj, himg, -, hφ, hφs,
      hint, hbd⟩ := hn z w hwz.symm hdw.symm
    exact ⟨U, V, O, φ, hU, hV, hzU, hdis, hiU, hcover, hO, hzO, hinj, himg, hφ, hφs,
      fun hz x hx => (hint hz x hx).1, fun hz x hx => ⟨(hbd hz x hx).1, (hbd hz x hx).2.2⟩⟩
  · push Not at hpart
    obtain ⟨U₀, O₀, φ, hU₀, hzU₀, hiU₀, -, hO₀, hzO₀, hinj, himg, hφ, hφs, hint, hbd⟩ :=
      hd.2.2 z
    have hK : IsClosed (d '' U₀ᶜ) :=
      (hU₀.isClosed_compl.isCompact.image d.continuous).isClosed
    have hO : IsOpen (O₀ ∩ (d '' U₀ᶜ)ᶜ) := hO₀.inter hK.isOpen_compl
    have hzO : d z ∈ O₀ ∩ (d '' U₀ᶜ)ᶜ := by
      refine ⟨hzO₀, ?_⟩
      rintro ⟨y, hy, hyz⟩
      by_cases hyz' : y = z
      · exact hy (hyz' ▸ hzU₀)
      · exact hpart y hyz' hyz
    have hsub : d ⁻¹' (O₀ ∩ (d '' U₀ᶜ)ᶜ) ⊆ U₀ := by
      intro y hy
      by_contra hyU
      exact hy.2 ⟨y, hyU, rfl⟩
    have hcover : d ⁻¹' (O₀ ∩ (d '' U₀ᶜ)ᶜ) = (U₀ ∩ d ⁻¹' (O₀ ∩ (d '' U₀ᶜ)ᶜ)) ∪ ∅ := by
      rw [union_empty, inter_eq_self_of_subset_right hsub]
    exact ⟨_, ∅, _, _, hU₀.inter (hO.preimage d.continuous), isOpen_empty, ⟨hzU₀, hzO⟩,
      disjoint_empty _, hiU₀.mono inter_subset_left, hcover, hO, hzO,
      TransferChart.restrict hq ⟨hinj, himg, hφ, hφs, hint, hbd⟩ hO inter_subset_left
        (fun x hx => transfer_mem_image_inter hx)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_exists_partition, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:177-200, lib 73afa41051ce.
/-- A partitioned chart at every point, with the sheet patch inside a prescribed
neighbourhood and the ambient patch inside a prescribed open set. -/
theorem transfer_exists_partition (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (z : Disk) {N : Set Disk} (hN : N ∈ 𝓝 z) {O₀ : Set Y}
    (hO₀ : IsOpen O₀) (hzO₀ : d z ∈ O₀) :
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ U ⊆ N ∧ Disjoint U V ∧ InjOn d U ∧ d ⁻¹' O = U ∪ V ∧
      IsOpen O ∧ O ⊆ O₀ ∧ d z ∈ O ∧ TransferChart q ρ z (d '' U) O φ := by
  obtain ⟨U₀, V₀, O₁, φ, hU₀, hV₀, hzU₀, hdis, hiU₀, hcover, hO₁, hzO₁, hφ⟩ :=
    transfer_exists_partition₀ hq hd hn z
  have hemb := isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV₀ hdis hcover hiU₀
  obtain ⟨G, hG, hGiff⟩ := transfer_exists_open_trace hemb (isOpen_interior (s := N))
  have hO : IsOpen (O₁ ∩ O₀ ∩ G) := (hO₁.inter hO₀).inter hG
  have hzO : d z ∈ O₁ ∩ O₀ ∩ G :=
    ⟨⟨hzO₁, hzO₀⟩, (hGiff z hzU₀).mpr (mem_interior_iff_mem_nhds.mpr hN)⟩
  refine ⟨U₀ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G), V₀ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G), O₁ ∩ O₀ ∩ G, _,
    hU₀.inter (hO.preimage d.continuous), hV₀.inter (hO.preimage d.continuous), ⟨hzU₀, hzO⟩,
    ?_, hdis.mono inter_subset_left inter_subset_left, hiU₀.mono inter_subset_left, ?_, hO,
    fun x hx => hx.1.2, hzO,
    hφ.restrict hq hO (fun x hx => hx.1.1) (fun x hx => transfer_mem_image_inter hx)⟩
  · rintro y ⟨hyU, hyO⟩
    exact interior_subset ((hGiff y hyU).mp hyO.2)
  · rw [← union_inter_distrib_right, ← hcover]
    exact (inter_eq_self_of_subset_right (preimage_mono (show O₁ ∩ O₀ ∩ G ⊆ O₁ from fun _ hx => hx.1.1))).symm

end Partition
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_isOpen_image, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:222-226, lib 73afa41051ce.
/-- The image of an open embedding restricted to an open set is open. -/
theorem transfer_isOpen_image {N : Set Disk} {τ : Disk → Disk}
    (hτ : IsOpenEmbedding (N.domRestrict τ)) : IsOpen (τ '' N) := by
  rw [← range_domRestrict]
  exact hτ.isOpen_range

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_injOn, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:228-231, lib 73afa41051ce.
/-- An open embedding on `N` is injective on `N`. -/
theorem transfer_injOn {N : Set Disk} {τ : Disk → Disk}
    (hτ : IsOpenEmbedding (N.domRestrict τ)) : InjOn τ N := fun a ha b hb hab =>
  congrArg Subtype.val (hτ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.transfer_sheet_pullback, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:234-250, lib 73afa41051ce.
omit [TopologicalSpace Y] [T2Space Y] in
/-- Pulling a sheet patch inside `τ '' N` back along `τ`. -/
theorem transfer_sheet_pullback {d e : Disk → Y} {N U : Set Disk} {τ : Disk → Disk}
    (hτ : IsOpenEmbedding (N.domRestrict τ)) (heq : ∀ y ∈ N, e y = d (τ y)) (hN : IsOpen N)
    (hU : IsOpen U) (hUN : U ⊆ τ '' N) (hi : InjOn d U) :
    IsOpen (N ∩ τ ⁻¹' U) ∧ InjOn e (N ∩ τ ⁻¹' U) ∧ e '' (N ∩ τ ⁻¹' U) = d '' U := by
  refine ⟨(continuousOn_iff_continuous_domRestrict.mpr hτ.continuous).isOpen_inter_preimage
    hN hU, ?_, ?_⟩
  · intro a ha b hb hab
    rw [heq a ha.1, heq b hb.1] at hab
    exact transfer_injOn hτ ha.1 hb.1 (hi ha.2 hb.2 hab)
  · ext x
    constructor
    · rintro ⟨a, ⟨haN, haU⟩, rfl⟩
      exact ⟨τ a, haU, (heq a haN).symm⟩
    · rintro ⟨y, hyU, rfl⟩
      obtain ⟨a, haN, rfl⟩ := hUN hyU
      exact ⟨a, ⟨haN, hyU⟩, heq a haN⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.immersedChart_of_reparam, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:252-284, lib 73afa41051ce.
/-- An immersed chart of `d` at `τ z` gives one of `e` at `z` when `e = d ∘ τ` near `z`,
with ambient patch inside any prescribed open `O₀ ∋ e z`. -/
theorem immersedChart_of_reparam {q : Y → E} {ρ : E → ℝ} {d e : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    {z : Disk} {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) {τ : Disk → Disk}
    (hτ : IsOpenEmbedding (N.domRestrict τ)) (heq : ∀ y ∈ N, e y = d (τ y))
    (hnorm : ‖((τ z : Disk) : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1)
    {O₀ : Set Y} (hO₀ : IsOpen O₀) (hzO₀ : e z ∈ O₀) :
    ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ z ∈ U ∧ U ⊆ N ∧ InjOn e U ∧ MapsTo e U O ∧
      IsOpen O ∧ O ⊆ O₀ ∧ e z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) := by
  have hez : e z = d (τ z) := heq z hzN
  obtain ⟨U, V, O, φ, hU, -, hzU, hUN, -, hiU, hcover, hO, hOO₀, hzO, hφ⟩ :=
    transfer_exists_partition hq hd hn (τ z)
      ((transfer_isOpen_image hτ).mem_nhds (mem_image_of_mem τ hzN)) hO₀ (hez ▸ hzO₀)
  obtain ⟨hUe, hiUe, himage⟩ := transfer_sheet_pullback hτ heq hN hU hUN hiU
  have hmaps : MapsTo e (N ∩ τ ⁻¹' U) O := by
    intro a ha
    have h : τ a ∈ d ⁻¹' O := by
      rw [hcover]
      exact Or.inl ha.2
    rw [heq a ha.1]
    exact h
  have hφ' : TransferChart q ρ z (e '' (N ∩ τ ⁻¹' U)) O φ := by
    rw [himage]
    exact hφ.of_norm_iff hnorm
  exact ⟨N ∩ τ ⁻¹' U, O, φ, hUe, ⟨hzN, hzU⟩, inter_subset_left, hiUe, hmaps, hO, hOO₀,
    hez ▸ hzO, hφ'⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.normalChart_of_reparam, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Transfer.lean:286-371, lib 73afa41051ce.
/-- A normal-crossing chart of `d` at `(τ z, τ w)` gives one of `e` at `(z, w)` when `e = d ∘ τ`
on an open set `N ∋ z, w` containing all `e`-preimages of a prescribed open `O₀ ∋ e z`. -/
theorem normalChart_of_reparam {q : Y → E} {ρ : E → ℝ} {d e : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    {z w : Disk} (hzw : z ≠ w) (hezw : e z = e w)
    {N : Set Disk} (hN : IsOpen N) (hzN : z ∈ N) (hwN : w ∈ N) {τ : Disk → Disk}
    (hτ : IsOpenEmbedding (N.domRestrict τ)) (hτinj : Function.Injective τ)
    (heq : ∀ y ∈ N, e y = d (τ y)) (hnorm : ‖((τ z : Disk) : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1)
    {O₀ : Set Y} (hO₀ : IsOpen O₀) (hzO₀ : e z ∈ O₀) (hO₀N : e ⁻¹' O₀ ⊆ N) :
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ Disjoint U V ∧
      InjOn e U ∧ InjOn e V ∧ e ⁻¹' O = U ∪ V ∧
      IsOpen O ∧ e z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      φ (q (e z)) = (0, 0) ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0) ∧
        (x ∈ e '' V ↔ (φ (q x)).1.im = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (x ∈ e '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) := by
  have hez : e z = d (τ z) := heq z hzN
  have hew : e w = d (τ w) := heq w hwN
  have hdzw : d (τ z) = d (τ w) := hez.symm.trans (hezw.trans hew)
  obtain ⟨U₁, V₁, O₁, φ, hU₁, hV₁, hzU₁, hwV₁, hdis, hiU, hiV, hcover, hO₁, hzO₁, hinj, himg,
    h00, hφ, hφs, hint, hbd⟩ := hn (τ z) (τ w) (hτinj.ne hzw) hdzw
  have hφN : TransferNormalChart q ρ (τ z) (d '' U₁) (d '' V₁) O₁ φ :=
    ⟨hinj, himg, hφ, hφs, hint, hbd⟩
  -- Both sheets are embedded, so their parts over `τ '' N` are cut out by ambient open sets.
  have hτN := transfer_isOpen_image hτ
  obtain ⟨G₁, hG₁, hG₁iff⟩ := transfer_exists_open_trace
    (isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV₁ hdis hcover hiU) hτN
  obtain ⟨G₂, hG₂, hG₂iff⟩ := transfer_exists_open_trace
    (isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hU₁ hdis.symm
      (by rw [hcover, union_comm]) hiV) hτN
  have hO : IsOpen (O₁ ∩ O₀ ∩ G₁ ∩ G₂) := ((hO₁.inter hO₀).inter hG₁).inter hG₂
  have hzO : d (τ z) ∈ O₁ ∩ O₀ ∩ G₁ ∩ G₂ :=
    ⟨⟨⟨hzO₁, hez ▸ hzO₀⟩, (hG₁iff _ hzU₁).mpr (mem_image_of_mem τ hzN)⟩,
      hdzw ▸ (hG₂iff _ hwV₁).mpr (mem_image_of_mem τ hwN)⟩
  have hsub : O₁ ∩ O₀ ∩ G₁ ∩ G₂ ⊆ O₁ := fun x hx => hx.1.1.1
  -- The shrunk sheets of `d`.
  have hU₂N : U₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂) ⊆ τ '' N :=
    fun y hy => (hG₁iff y hy.1).mp hy.2.1.2
  have hV₂N : V₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂) ⊆ τ '' N :=
    fun y hy => (hG₂iff y hy.1).mp hy.2.2
  obtain ⟨hUe, hiUe, himU⟩ := transfer_sheet_pullback hτ heq hN
    (hU₁.inter (hO.preimage d.continuous)) hU₂N (hiU.mono inter_subset_left)
  obtain ⟨hVe, hiVe, himV⟩ := transfer_sheet_pullback hτ heq hN
    (hV₁.inter (hO.preimage d.continuous)) hV₂N (hiV.mono inter_subset_left)
  have hcov : e ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂) =
      (N ∩ τ ⁻¹' (U₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂))) ∪
        (N ∩ τ ⁻¹' (V₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂))) := by
    ext a
    constructor
    · intro ha
      have haN : a ∈ N := hO₀N ha.1.1.2
      have hda : d (τ a) ∈ O₁ ∩ O₀ ∩ G₁ ∩ G₂ := by
        rw [← heq a haN]
        exact ha
      have hda₁ : τ a ∈ d ⁻¹' O₁ := hda.1.1.1
      rw [hcover] at hda₁
      rcases hda₁ with h | h
      · exact Or.inl ⟨haN, h, hda⟩
      · exact Or.inr ⟨haN, h, hda⟩
    · rintro (⟨haN, -, hda⟩ | ⟨haN, -, hda⟩)
      · change e a ∈ O₁ ∩ O₀ ∩ G₁ ∩ G₂
        rw [heq a haN]
        exact hda
      · change e a ∈ O₁ ∩ O₀ ∩ G₁ ∩ G₂
        rw [heq a haN]
        exact hda
  have hφ' : TransferNormalChart q ρ z (e '' (N ∩ τ ⁻¹' (U₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂))))
      (e '' (N ∩ τ ⁻¹' (V₁ ∩ d ⁻¹' (O₁ ∩ O₀ ∩ G₁ ∩ G₂)))) (O₁ ∩ O₀ ∩ G₁ ∩ G₂)
      (φ.restrOpen (q '' (O₁ ∩ O₀ ∩ G₁ ∩ G₂)) (hq.isOpenMap _ hO)) := by
    rw [himU, himV]
    exact (hφN.restrict hq hO hsub (fun x hx => transfer_mem_image_inter hx)
      (fun x hx => transfer_mem_image_inter hx)).of_norm_iff hnorm
  obtain ⟨hinj', himg', hφ', hφs', hint', hbd'⟩ := hφ'
  refine ⟨_, _, O₁ ∩ O₀ ∩ G₁ ∩ G₂, φ.restrOpen (q '' (O₁ ∩ O₀ ∩ G₁ ∩ G₂)) (hq.isOpenMap _ hO),
    hUe, hVe, ⟨hzN, hzU₁, hzO⟩, ⟨hwN, hwV₁, (hdzw ▸ hzO : d (τ w) ∈ O₁ ∩ O₀ ∩ G₁ ∩ G₂)⟩, ?_, hiUe, hiVe, hcov, hO, hez ▸ hzO,
    hinj', himg', ?_, hφ', hφs', hint', hbd'⟩
  · exact disjoint_left.mpr fun a ha hb => disjoint_left.mp hdis ha.2.1 hb.2.1
  · rw [OpenPartialHomeomorph.coe_restrOpen, hez]
    exact h00

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
