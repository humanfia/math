
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chain
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Glue
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Interface

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:24-26, lib 73afa41051ce.
/-- The open model box `(-r, L + r) × (-r, r) × (-r, r)`. -/
def tubeBox (L r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-r) (L + r) ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_tubeBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:28-29, lib 73afa41051ce.
theorem isOpen_tubeBox (L r : ℝ) : IsOpen (tubeBox L r) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:31-74, lib 73afa41051ce.
/-- A smooth tube around the selected double arc, adapted to both sheets and the level. -/
structure TubeData {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) (ad : ArcData d) where
  L : ℝ
  r : ℝ
  L_pos : 0 < L
  r_pos : 0 < r
  τ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) Y
  source_eq : τ.source = tubeBox L r
  /-- Smoothness of the tube read through local inverses of `q`. -/
  smooth : ∀ y ∈ τ.target, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ O ⊆ τ.target ∧ InjOn q O ∧
    ∃ θ : OpenPartialHomeomorph E (ℝ × ℝ × ℝ), θ.source = q '' O ∧
      (∀ x ∈ O, θ (q x) = τ.symm x) ∧ ContDiffOn ℝ (↑(⊤ : ENat)) θ θ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) θ.symm θ.target
  Nα : Set Disk
  Nβ : Set Disk
  isOpen_Nα : IsOpen Nα
  isOpen_Nβ : IsOpen Nβ
  preimage_eq : d ⁻¹' τ.target = Nα ∪ Nβ
  disjoint_N : Disjoint Nα Nβ
  α_mem : ∀ t, ad.α t ∈ Nα
  β_mem : ∀ t, ad.β t ∈ Nβ
  injOn_α : InjOn d Nα
  injOn_β : InjOn d Nβ
  /-- `Nα` misses the side `D₃`. -/
  Nα_D₃ : ∀ z : Disk, 0 ≤ (z : ℂ).im → ad.eβ z ∉ Nα
  /-- `Nβ` misses the side `D₁`. -/
  Nβ_D₁ : ∀ z : Disk, (z : ℂ).im ≤ 0 → ad.eα z ∉ Nβ
  /-- The `α`-sheet is `c = 0`; its `D₁` side is `b > 0` and `α` itself is `b = 0`. -/
  sheet_α : ∀ z ∈ Nα, (τ.symm (d z)).2.2 = 0 ∧
    (0 < (τ.symm (d z)).2.1 ↔ (ad.eα.symm z : ℂ).im < 0) ∧
    ((τ.symm (d z)).2.1 = 0 ↔ (ad.eα.symm z : ℂ).im = 0)
  /-- The `β`-sheet is `b = 0`; its `D₃` side is `c > 0` and `β` itself is `c = 0`. -/
  sheet_β : ∀ z ∈ Nβ, (τ.symm (d z)).2.1 = 0 ∧
    (0 < (τ.symm (d z)).2.2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
    ((τ.symm (d z)).2.2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0)
  /-- Sheet points lie over the slab `0 ≤ a ≤ L`. -/
  height : ∀ z ∈ Nα ∪ Nβ, 0 ≤ (τ.symm (d z)).1 ∧ (τ.symm (d z)).1 ≤ L
  /-- The `α`-sheet fills the slab of the plane `c = 0`. -/
  fill_α : ∀ p ∈ tubeBox L r, p.2.2 = 0 → 0 ≤ p.1 → p.1 ≤ L → ∃ z ∈ Nα, d z = τ p
  /-- The `β`-sheet fills the slab of the plane `b = 0`. -/
  fill_β : ∀ p ∈ tubeBox L r, p.2.1 = 0 → 0 ≤ p.1 → p.1 ≤ L → ∃ z ∈ Nβ, d z = τ p
  /-- The level surface meets the box exactly in the walls `a = 0` and `a = L`. -/
  level : ∀ p ∈ tubeBox L r, ρ (q (τ p)) = 0 ↔ p.1 = 0 ∨ p.1 = L

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_exists_openPartialHomeomorph, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:76-90, lib 73afa41051ce.
/-- An injective map, continuous on an open set and mapping its open subsets to open sets, is an
open partial homeomorphism there. -/
theorem tubeAsm_exists_openPartialHomeomorph {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [Nonempty X] {f : X → Z} {s : Set X} (hs : IsOpen s)
    (hinj : InjOn f s) (hc : ContinuousOn f s)
    (ho : ∀ V ⊆ s, IsOpen V → IsOpen (f '' V)) :
    ∃ e : OpenPartialHomeomorph X Z, e.source = s ∧ e.target = f '' s ∧ ⇑e = f := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f s) hc ?_ hs,
    rfl, rfl, rfl⟩
  intro V hV
  have h1 : IsOpen (Subtype.val '' V) := hs.isOpenMap_subtype_val V hV
  have h2 : Subtype.val '' V ⊆ s := Subtype.coe_image_subset s V
  have h3 := ho _ h2 h1
  rw [Set.image_image] at h3
  exact h3

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_exists_tubeBox_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:92-119, lib 73afa41051ce.
/-- A thin box around `[0, L] × 0 × 0` lies in any open set containing that segment. -/
theorem tubeAsm_exists_tubeBox_subset {L : ℝ} (hL : 0 ≤ L) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (h : ∀ a ∈ Icc 0 L, ((a, 0) : ℝ × ℝ × ℝ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ tubeBox L r ⊆ U := by
  have hK : IsCompact (Icc (0 : ℝ) L ×ˢ ({0} : Set (ℝ × ℝ))) :=
    isCompact_Icc.prod isCompact_singleton
  have hKU : Icc (0 : ℝ) L ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_singleton_iff] at hb
    subst hb
    exact h a ha
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun p hp => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  obtain ⟨a, b, c⟩ := p
  simp only [tubeBox, mem_prod, mem_Ioo] at hp
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩ := hp
  have key : |a - max 0 (min a L)| < δ := by
    rw [abs_sub_lt_iff]
    rcases le_total a L with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total 0 a with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith
    · rw [min_eq_right h1, max_eq_right hL]; constructor <;> linarith
  refine ⟨(max 0 (min a L), (0, 0)), ⟨⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_lt key (max_lt ?_ ?_) <;> rw [sub_zero, abs_lt] <;> constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_local, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:121-143, lib 73afa41051ce.
/-- The local charts of a tube function: `F = θ ∘ q` on `O`. -/
theorem tubeAsm_local {Y : Type*} [TopologicalSpace Y] {q : Y → E} {F : Y → ℝ × ℝ × ℝ}
    (hq : IsLocalHomeomorph q) {O : Set Y} (hqO : InjOn q O)
    {θ : OpenPartialHomeomorph E (ℝ × ℝ × ℝ)} (hθs : θ.source = q '' O)
    (hθF : ∀ x ∈ O, θ (q x) = F x) :
    ContinuousOn F O ∧ InjOn F O ∧ ∀ V ⊆ O, IsOpen V → IsOpen (F '' V) := by
  have hmem : ∀ x ∈ O, q x ∈ θ.source := fun x hx => by
    rw [hθs]; exact mem_image_of_mem q hx
  refine ⟨?_, ?_, ?_⟩
  · have h : ContinuousOn (θ ∘ q) O :=
      θ.continuousOn.comp hq.continuous.continuousOn hmem
    exact h.congr (fun x hx => (hθF x hx).symm)
  · intro x hx y hy hxy
    rw [← hθF x hx, ← hθF y hy] at hxy
    exact hqO hx hy (θ.injOn (hmem x hx) (hmem y hy) hxy)
  · intro V hVO hV
    have : F '' V = θ '' (q '' V) := by
      rw [image_image]
      exact image_congr (fun x hx => (hθF x (hVO hx)).symm)
    rw [this]
    refine θ.isOpen_image_of_subset_source (hq.isOpenMap V hV) ?_
    rw [hθs]
    exact image_mono hVO

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_ivt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:145-153, lib 73afa41051ce.
/-- Intermediate values along the arc: every `(a, 0, 0)` with `0 ≤ a ≤ L` is some `F (γ s)`. -/
theorem tubeAsm_ivt {Y : Type*} [TopologicalSpace Y] {F : Y → ℝ × ℝ × ℝ}
    {γ : unitInterval → Y} {L : ℝ} (hc : Continuous fun s => (F (γ s)).1)
    (h2 : ∀ s, (F (γ s)).2 = 0) (h0 : (F (γ 0)).1 = 0) (h1 : (F (γ 1)).1 = L) :
    ∀ a ∈ Icc 0 L, ∃ s, F (γ s) = (a, 0) := by
  intro a ha
  rw [← h0, ← h1] at ha
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hc ha
  exact ⟨s, Prod.ext hs (h2 s)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_γ_mem_tubeBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:155-166, lib 73afa41051ce.
/-- Points of the arc lie over the slab `0 ≤ a ≤ L`, on the axis. -/
theorem tubeAsm_γ_mem_tubeBox {Y : Type*} {F : Y → ℝ × ℝ × ℝ}
    {γ : unitInterval → Y} {L r : ℝ} (hr : 0 < r)
    (h2 : ∀ s, (F (γ s)).2 = 0) (hmono : StrictMono fun s => (F (γ s)).1)
    (h0 : (F (γ 0)).1 = 0) (h1 : (F (γ 1)).1 = L) (t : unitInterval) :
    F (γ t) ∈ tubeBox L r := by
  have ha0 : 0 ≤ (F (γ t)).1 := h0 ▸ hmono.monotone unitInterval.nonneg'
  have haL : (F (γ t)).1 ≤ L := h1 ▸ hmono.monotone unitInterval.le_one'
  have hb := h2 t
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [hb]
  exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeAsm_exists_tube, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:168-209, lib 73afa41051ce.
/-- **The tube as an inverse**: a map `F`, continuous, open and locally injective on an open
neighbourhood `W` of the arc `γ`, with `F ∘ γ = (h, 0, 0)` for a strictly increasing `h` from
`0` to `L`, has an inverse on a thin box around `[0, L] × 0 × 0`. -/
theorem tubeAsm_exists_tube {Y : Type*} [TopologicalSpace Y] {F : Y → ℝ × ℝ × ℝ}
    {W : Set Y} {γ : unitInterval → Y} {L : ℝ} (hL : 0 ≤ L) (hW : IsOpen W)
    (hFc : ∀ y ∈ W, ContinuousAt F y) (hFo : ∀ V ⊆ W, IsOpen V → IsOpen (F '' V))
    (hFl : ∀ y ∈ W, ∃ u ∈ 𝓝 y, InjOn F u) (hγ : Continuous γ) (hγW : ∀ t, γ t ∈ W)
    (h2 : ∀ s, (F (γ s)).2 = 0) (hmono : StrictMono fun s => (F (γ s)).1)
    (h0 : (F (γ 0)).1 = 0) (h1 : (F (γ 1)).1 = L) :
    ∃ (r : ℝ) (τ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) Y), 0 < r ∧ τ.source = tubeBox L r ∧
      τ.target ⊆ W ∧ ⇑τ.symm = F ∧ ∀ t, γ t ∈ τ.target := by
  have : Nonempty Y := ⟨γ 0⟩
  have hFγ : Continuous fun s => F (γ s) :=
    continuous_iff_continuousAt.mpr fun t => (hFc _ (hγW t)).comp hγ.continuousAt
  have hinj : InjOn F (range γ) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    rw [hmono.injective (congrArg Prod.fst hst)]
  obtain ⟨W₂, hW₂, hγW₂, hinj₂⟩ := hinj.exists_isOpen_superset (isCompact_range hγ)
    (by rintro _ ⟨t, rfl⟩; exact hFc _ (hγW t))
    (by rintro _ ⟨t, rfl⟩; exact hFl _ (hγW t))
  have hW₃ : IsOpen (W₂ ∩ W) := hW₂.inter hW
  have hc₃ : ContinuousOn F (W₂ ∩ W) :=
    continuousOn_of_forall_continuousAt fun y hy => hFc y hy.2
  have hγ₃ : ∀ t, γ t ∈ W₂ ∩ W := fun t => ⟨hγW₂ (mem_range_self t), hγW t⟩
  obtain ⟨r, hr, hbox⟩ := tubeAsm_exists_tubeBox_subset hL (hFo _ inter_subset_right hW₃)
    (fun a ha => by
      obtain ⟨s, hs⟩ := tubeAsm_ivt (continuous_fst.comp hFγ) h2 h0 h1 a ha
      exact ⟨γ s, hγ₃ s, hs⟩)
  have hW₄ : IsOpen (W₂ ∩ W ∩ F ⁻¹' tubeBox L r) :=
    hc₃.isOpen_inter_preimage hW₃ (isOpen_tubeBox L r)
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := tubeAsm_exists_openPartialHomeomorph hW₄
    (hinj₂.mono (inter_subset_left.trans inter_subset_left)) (hc₃.mono inter_subset_left)
    (fun V hV hVo => hFo V (hV.trans (inter_subset_left.trans inter_subset_right)) hVo)
  refine ⟨r, Φ.symm, hr, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, hΦt, image_inter_preimage]
    exact inter_eq_right.mpr hbox
  · rw [OpenPartialHomeomorph.symm_target, hΦs]
    exact inter_subset_left.trans inter_subset_right
  · rw [OpenPartialHomeomorph.symm_symm, hΦ]
  · intro t
    rw [OpenPartialHomeomorph.symm_target, hΦs]
    exact ⟨hγ₃ t, tubeAsm_γ_mem_tubeBox hr h2 hmono h0 h1 t⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeFunction.tubeData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:214-341, lib 73afa41051ce.
/-- **Assembly**: a tube function gives a tube, the inverse of the tube function on a thin
box around `[0, L] × 0 × 0`. -/
theorem TubeFunction.tubeData {ad : ArcData d} {Gα Gβ : Set Disk} {F : Y → ℝ × ℝ × ℝ}
    {L : ℝ} (hq : IsLocalHomeomorph q) (hG : ArcNbhds ad Gα Gβ)
    (hF : TubeFunction q ρ d ad Gα Gβ F L) : Nonempty (TubeData q ρ d ad) := by
  choose O hO hγO hqO hθ hdO hL1 hL2 hL3 hS1 hS2 using hF.loc
  choose θ hθs hθF hθc hθc' using hθ
  have hloc : ∀ s, ContinuousOn F (O s) ∧ InjOn F (O s) ∧
      ∀ V ⊆ O s, IsOpen V → IsOpen (F '' V) :=
    fun s => tubeAsm_local hq (hqO s) (hθs s) (hθF s)
  have hmem : ∀ y ∈ ⋃ s, O s, ∃ s, y ∈ O s := fun y hy => mem_iUnion.mp hy
  have hFc : ∀ y ∈ ⋃ s, O s, ContinuousAt F y := by
    intro y hy
    obtain ⟨s, hs⟩ := hmem y hy
    exact (hloc s).1.continuousAt ((hO s).mem_nhds hs)
  have hFo : ∀ V ⊆ ⋃ s, O s, IsOpen V → IsOpen (F '' V) := by
    intro V hVW hV
    have : F '' V = ⋃ s, F '' (V ∩ O s) := by
      rw [← image_iUnion, ← inter_iUnion, inter_eq_left.mpr hVW]
    rw [this]
    exact isOpen_iUnion fun s => (hloc s).2.2 _ inter_subset_right (hV.inter (hO s))
  have hFl : ∀ y ∈ ⋃ s, O s, ∃ u ∈ 𝓝 y, InjOn F u := by
    intro y hy
    obtain ⟨s, hs⟩ := hmem y hy
    exact ⟨O s, (hO s).mem_nhds hs, (hloc s).2.1⟩
  obtain ⟨r, τ, hr, hsrc, htgt, hsymm, hγτ⟩ := tubeAsm_exists_tube hF.L_pos.le
    (isOpen_iUnion hO) hFc hFo hFl ad.continuous_γ (fun t => mem_iUnion.mpr ⟨t, hγO t⟩)
    hF.γ_snd hF.γ_mono hF.γ_zero hF.γ_one
  have hτO : ∀ y ∈ τ.target, ∃ s, y ∈ O s := fun y hy => hmem y (htgt hy)
  have hτF : ∀ y, τ.symm y = F y := fun y => congrFun hsymm y
  have hFτ : ∀ p ∈ tubeBox L r, F (τ p) = p := by
    intro p hp
    rw [← hτF]
    exact τ.left_inv (hsrc ▸ hp)
  have hτmem : ∀ p ∈ tubeBox L r, τ p ∈ τ.target := fun p hp => τ.map_source (hsrc ▸ hp)
  refine ⟨{
    L := L
    r := r
    L_pos := hF.L_pos
    r_pos := hr
    τ := τ
    source_eq := hsrc
    smooth := ?smooth
    Nα := d ⁻¹' τ.target ∩ Gα
    Nβ := d ⁻¹' τ.target ∩ Gβ
    isOpen_Nα := (τ.open_target.preimage d.continuous).inter hG.isOpen_α
    isOpen_Nβ := (τ.open_target.preimage d.continuous).inter hG.isOpen_β
    preimage_eq := ?preimage
    disjoint_N := hG.disjoint.mono inter_subset_right inter_subset_right
    α_mem := fun t => ⟨hγτ t, hG.α_mem t⟩
    β_mem := fun t => ⟨by rw [mem_preimage, ← ad.γ_eq_β]; exact hγτ t, hG.β_mem t⟩
    injOn_α := hG.injOn_α.mono inter_subset_right
    injOn_β := hG.injOn_β.mono inter_subset_right
    Nα_D₃ := fun z hz h => hG.D₃ z hz h.2
    Nβ_D₁ := fun z hz h => hG.D₁ z hz h.2
    sheet_α := ?sheetα
    sheet_β := ?sheetβ
    height := ?height
    fill_α := ?fillα
    fill_β := ?fillβ
    level := ?level }⟩
  case smooth =>
    intro y hy
    obtain ⟨s, hs⟩ := hτO _ hy
    refine ⟨O s ∩ τ.target, (hO s).inter τ.open_target, ⟨hs, hy⟩, inter_subset_right,
      (hqO s).mono inter_subset_left, ?_⟩
    have hopen : IsOpen (q '' (O s ∩ τ.target)) := hq.isOpenMap _ ((hO s).inter τ.open_target)
    refine ⟨(θ s).restrOpen _ hopen, ?_, ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source, hθs s]
      exact inter_eq_right.mpr (image_mono inter_subset_left)
    · intro x hx
      rw [OpenPartialHomeomorph.coe_restrOpen, hθF s x hx.1, hτF]
    · exact (hθc s).mono inter_subset_left
    · rw [OpenPartialHomeomorph.coe_restrOpen_symm]
      exact (hθc' s).mono inter_subset_left
  case preimage =>
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := hτO _ hz
      rcases hdO s hs with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  case sheetα =>
    intro z hz
    obtain ⟨s, hs⟩ := hτO _ hz.1
    obtain ⟨h1, h2, h3, -, -⟩ := hS1 s z hz.2 hs
    rw [hτF]
    exact ⟨h1, h2, h3⟩
  case sheetβ =>
    intro z hz
    obtain ⟨s, hs⟩ := hτO _ hz.1
    obtain ⟨h1, h2, h3, -, -⟩ := hS2 s z hz.2 hs
    rw [hτF]
    exact ⟨h1, h2, h3⟩
  case height =>
    rintro z (hz | hz)
    · obtain ⟨s, hs⟩ := hτO _ hz.1
      obtain ⟨-, -, -, h4, h5⟩ := hS1 s z hz.2 hs
      rw [hτF]
      exact ⟨h4, h5⟩
    · obtain ⟨s, hs⟩ := hτO _ hz.1
      obtain ⟨-, -, -, h4, h5⟩ := hS2 s z hz.2 hs
      rw [hτF]
      exact ⟨h4, h5⟩
  case fillα =>
    intro p hp hc ha0 haL
    obtain ⟨s, hs⟩ := hτO _ (hτmem p hp)
    rw [← hFτ p hp] at hc ha0 haL
    obtain ⟨z, hz, hdz⟩ := hL1 s (τ p) hs hc ha0 haL
    refine ⟨z, ⟨?_, hz⟩, hdz⟩
    rw [mem_preimage, hdz]
    exact hτmem p hp
  case fillβ =>
    intro p hp hb ha0 haL
    obtain ⟨s, hs⟩ := hτO _ (hτmem p hp)
    rw [← hFτ p hp] at hb ha0 haL
    obtain ⟨z, hz, hdz⟩ := hL2 s (τ p) hs hb ha0 haL
    refine ⟨z, ⟨?_, hz⟩, hdz⟩
    rw [mem_preimage, hdz]
    exact hτmem p hp
  case level =>
    intro p hp
    obtain ⟨s, hs⟩ := hτO _ (hτmem p hp)
    rw [hL3 s (τ p) hs, hFτ p hp]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_tubeData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/TubeData.lean:343-350, lib 73afa41051ce.
/-- A smooth adapted tube exists around the selected double arc. -/
theorem exists_tubeData (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ (↑(⊤ : ENat)) ρ)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (ad : ArcData d) :
    Nonempty (TubeData q ρ d ad) := by
  obtain ⟨Gα, Gβ, hG⟩ := exists_arcNbhds hd ad
  obtain ⟨c⟩ := exists_chainData hq hρ.continuous hd hn ad hG
  obtain ⟨F, L, hF⟩ := c.exists_tubeFunction hq hd hG
  exact hF.tubeData hq hG

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
