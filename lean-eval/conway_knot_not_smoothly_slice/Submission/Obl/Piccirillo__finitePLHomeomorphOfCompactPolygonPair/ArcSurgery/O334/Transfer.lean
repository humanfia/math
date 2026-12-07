
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.LocalReparam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:20-26, lib 73afa41051ce.
/-- A local reparametrization of the parameter disk on an open set `Ω`. -/
structure LocalReparam (σ : Disk → Disk) (Ω : Set Disk) : Prop where
  isOpen : IsOpen Ω
  continuousOn : ContinuousOn σ Ω
  injOn : InjOn σ Ω
  isOpen_image : ∀ U ⊆ Ω, IsOpen U → IsOpen (σ '' U)
  norm_iff : ∀ z ∈ Ω, ‖(σ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SheetChartAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:28-38, lib 73afa41051ce.
/-- The sheet chart condition of the frozen statement for a map `e` at a parameter `z₀`. -/
def SheetChartAt (q : Y → E) (ρ : E → ℝ) (e : C(Disk, Y)) (z₀ : Disk) : Prop :=
  ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
    IsOpen U ∧ z₀ ∈ U ∧ InjOn e U ∧ MapsTo e U O ∧
    IsOpen O ∧ e z₀ ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z₀ : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z₀ : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.immersedCharts_iff_sheetChartAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:40-41, lib 73afa41051ce.
theorem immersedCharts_iff_sheetChartAt (e : C(Disk, Y)) :
    ImmersedCharts q ρ e ↔ ∀ z₀, SheetChartAt q ρ e z₀ := Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.CrossingChartAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:43-58, lib 73afa41051ce.
/-- The normal crossing chart condition of the frozen statement at a double point. -/
def CrossingChartAt (q : Y → E) (ρ : E → ℝ) (e : C(Disk, Y)) (z w : Disk) : Prop :=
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
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.normalCrossings_iff_crossingChartAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:60-61, lib 73afa41051ce.
theorem normalCrossings_iff_crossingChartAt (e : C(Disk, Y)) :
    NormalCrossings q ρ e ↔ ∀ z w, z ≠ w → e z = e w → CrossingChartAt q ρ e z w := Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.IsSheetChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:65-75, lib 73afa41051ce.
/-- The body of `SheetChartAt`, with its witnesses as arguments. -/
private def IsSheetChart (q : Y → E) (ρ : E → ℝ) (e : C(Disk, Y)) (z₀ : Disk)
    (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)) : Prop :=
  IsOpen U ∧ z₀ ∈ U ∧ InjOn e U ∧ MapsTo e U O ∧
    IsOpen O ∧ e z₀ ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z₀ : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z₀ : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.IsCrossingChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:77-92, lib 73afa41051ce.
/-- The body of `CrossingChartAt`, with its witnesses as arguments. -/
private def IsCrossingChart (q : Y → E) (ρ : E → ℝ) (e : C(Disk, Y)) (z w : Disk)
    (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)) : Prop :=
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
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.transfer_norm_lt_one, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:95-97, lib 73afa41051ce.
omit [T2Space Y] in
private theorem transfer_norm_lt_one {z p : Disk} (h : ‖(z : ℂ)‖ = 1 ↔ ‖(p : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ < 1) : ‖(p : ℂ)‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.2) (fun hp => hz.ne (h.mpr hp))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_isOpen_preimage_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:99-110, lib 73afa41051ce.
/-- A point of `Y` whose whole fiber lies in an open set `G` has an open neighbourhood whose
preimage lies in `G` (the parameter disk is compact). -/
private theorem exists_isOpen_preimage_subset (f : C(Disk, Y)) {G : Set Disk} (hG : IsOpen G)
    {y : Y} (hy : ∀ k, f k = y → k ∈ G) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ f ⁻¹' O ⊆ G := by
  refine ⟨(f '' Gᶜ)ᶜ, (hG.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl,
    ?_, ?_⟩
  · rintro ⟨k, hk, hky⟩
    exact hk (hy k hky)
  · intro u hu
    by_contra huG
    exact hu ⟨u, huG, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sheetChartAt_of_isSheetChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:113-134, lib 73afa41051ce.
omit [T2Space Y] in
/-- A sheet chart of `d` at `p` gives one of `e` at `z₀`, once the sheet of `e` agrees with
that of `d` on a smaller ambient patch. -/
private theorem sheetChartAt_of_isSheetChart (hq : IsLocalHomeomorph q) {d e : C(Disk, Y)}
    {p z₀ : Disk} {U U' : Set Disk} {O O' : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (hc : IsSheetChart q ρ d p U O φ) (hU' : IsOpen U') (hz₀ : z₀ ∈ U') (hinj : InjOn e U')
    (hmaps : MapsTo e U' O') (hO' : IsOpen O') (hO'O : O' ⊆ O) (hz₀O : e z₀ ∈ O')
    (hsheet : ∀ x ∈ O', x ∈ e '' U' ↔ x ∈ d '' U)
    (hnorm : ‖(z₀ : ℂ)‖ = 1 ↔ ‖(p : ℂ)‖ = 1) :
    SheetChartAt q ρ e z₀ := by
  obtain ⟨-, -, -, -, -, -, hqi, hsource, hφ, hφs, hint, hbdry⟩ := hc
  have hqO' : IsOpen (q '' O') := hq.isOpenMap O' hO'
  have hsub : q '' O' ⊆ φ.source := by
    rw [← hsource]
    exact image_mono hO'O
  refine ⟨U', O', φ.restrOpen (q '' O') hqO', hU', hz₀, hinj, hmaps, hO', hz₀O,
    hqi.mono hO'O, (inter_eq_right.mpr hsub).symm, hφ.mono inter_subset_left,
    hφs.mono inter_subset_left, ?_, ?_⟩
  · intro hz x hx
    exact (hsheet x hx).trans (hint (transfer_norm_lt_one hnorm hz) x (hO'O hx))
  · intro hz x hx
    obtain ⟨h₁, h₂⟩ := hbdry (hnorm.mp hz) x (hO'O hx)
    exact ⟨(hsheet x hx).trans h₁, h₂⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossingChartAt_of_isCrossingChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:137-166, lib 73afa41051ce.
omit [T2Space Y] in
/-- A normal crossing chart of `d` at `(p, p')` gives one of `e` at `(z, w)`, once the two
sheets of `e` agree with those of `d` on a smaller ambient patch. -/
private theorem crossingChartAt_of_isCrossingChart (hq : IsLocalHomeomorph q)
    {d e : C(Disk, Y)} {p p' z w : Disk} {U V U' V' : Set Disk} {O O' : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (hc : IsCrossingChart q ρ d p p' U V O φ) (hU' : IsOpen U') (hV' : IsOpen V')
    (hz : z ∈ U') (hw : w ∈ V') (hdisj : Disjoint U' V') (hinjU : InjOn e U')
    (hinjV : InjOn e V') (hpre : e ⁻¹' O' = U' ∪ V') (hO' : IsOpen O') (hO'O : O' ⊆ O)
    (hzO : e z ∈ O') (hezp : e z = d p)
    (hsheetU : ∀ x ∈ O', x ∈ e '' U' ↔ x ∈ d '' U)
    (hsheetV : ∀ x ∈ O', x ∈ e '' V' ↔ x ∈ d '' V)
    (hnorm : ‖(z : ℂ)‖ = 1 ↔ ‖(p : ℂ)‖ = 1) :
    CrossingChartAt q ρ e z w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hqi, hsource, hφ0, hφ, hφs, hint, hbdry⟩ := hc
  have hqO' : IsOpen (q '' O') := hq.isOpenMap O' hO'
  have hsub : q '' O' ⊆ φ.source := by
    rw [← hsource]
    exact image_mono hO'O
  refine ⟨U', V', O', φ.restrOpen (q '' O') hqO', hU', hV', hz, hw, hdisj, hinjU, hinjV, hpre,
    hO', hzO, hqi.mono hO'O, (inter_eq_right.mpr hsub).symm, ?_, hφ.mono inter_subset_left,
    hφs.mono inter_subset_left, ?_, ?_⟩
  · show φ (q (e z)) = (0, 0)
    rw [hezp]
    exact hφ0
  · intro hz' x hx
    have h := hint (transfer_norm_lt_one hnorm hz') x (hO'O hx)
    exact ⟨(hsheetU x hx).trans h.1, (hsheetV x hx).trans h.2⟩
  · intro hz' x hx
    obtain ⟨h₁, h₂, h₃⟩ := hbdry (hnorm.mp hz') x (hO'O hx)
    exact ⟨(hsheetU x hx).trans h₁, (hsheetV x hx).trans h₂, h₃⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_isSheetChart_cover, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:169-204, lib 73afa41051ce.
omit [T2Space Y] in
/-- Every parameter `p` of `d` has a sheet chart `(U, O, φ)` together with an open set `V`
disjoint from `U` such that `U ∪ V` contains the whole fiber of `d` over `d p`: `V` is empty
at a simple point, and the other patch of the normal crossing chart at a double point. -/
private theorem exists_isSheetChart_cover (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (p : Disk) :
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsSheetChart q ρ d p U O φ ∧ IsOpen V ∧ Disjoint U V ∧
        ∀ k, d k = d p → k ∈ U ∪ V := by
  by_cases h : ∃ p', p' ≠ p ∧ d p' = d p
  · obtain ⟨p', hne, hdp⟩ := h
    obtain ⟨U, V, O, φ, hU, hV, hpU, -, hUV, hinjU, -, hpre, hO, hpO, hqi, hsource, -, hφ,
      hφs, hint, hbdry⟩ := hn p p' hne.symm hdp.symm
    have hfib : ∀ k, d k = d p → k ∈ U ∪ V := by
      intro k hk
      have hk' : k ∈ d ⁻¹' O := by
        show d k ∈ O
        rw [hk]
        exact hpO
      rwa [hpre] at hk'
    refine ⟨U, V, O, φ, ⟨hU, hpU, hinjU, ?_, hO, hpO, hqi, hsource, hφ, hφs, ?_, ?_⟩, hV, hUV,
      hfib⟩
    · intro u hu
      have hu' : u ∈ U ∪ V := Or.inl hu
      rw [← hpre] at hu'
      exact hu'
    · intro hp x hx
      exact (hint hp x hx).1
    · intro hp x hx
      exact ⟨(hbdry hp x hx).1, (hbdry hp x hx).2.2⟩
  · obtain ⟨U, O, φ, hc⟩ := hd.2.2.2 p
    refine ⟨U, ∅, O, φ, hc, isOpen_empty, disjoint_empty U, ?_⟩
    intro k hk
    by_cases hkp : k = p
    · rw [hkp]
      exact Or.inl hc.2.1
    · exact (h ⟨k, hkp, hk⟩).elim

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sheetChartAt_of_reparam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:206-247, lib 73afa41051ce.
/-- Sheet charts of `d` transfer through a local reparametrization. -/
theorem sheetChartAt_of_reparam (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) {e : C(Disk, Y)} {σ : Disk → Disk} {Ω : Set Disk}
    (hσ : LocalReparam σ Ω) (he : ∀ z ∈ Ω, e z = d (σ z)) {z₀ : Disk} (hz₀ : z₀ ∈ Ω) :
    SheetChartAt q ρ e z₀ := by
  obtain ⟨U, V, O, φ, hc, hV, hUV, hfib⟩ := exists_isSheetChart_cover hd hn (σ z₀)
  have hU : IsOpen U := hc.1
  have hpU : σ z₀ ∈ U := hc.2.1
  have hinjU : InjOn d U := hc.2.2.1
  have hO : IsOpen O := hc.2.2.2.2.1
  have hpO : d (σ z₀) ∈ O := hc.2.2.2.2.2.1
  -- the parameters of `e` near `z₀` that `σ` sends into the patch `U`
  have hA : IsOpen (Ω ∩ σ ⁻¹' U) := hσ.continuousOn.isOpen_inter_preimage hσ.isOpen hU
  have hz₀A : z₀ ∈ Ω ∩ σ ⁻¹' U := ⟨hz₀, hpU⟩
  -- an ambient neighbourhood of `d (σ z₀)` whose `d`-parameters are in `σ '' A ∪ V`
  obtain ⟨O₁, hO₁, hpO₁, hO₁G⟩ := exists_isOpen_preimage_subset d
    ((hσ.isOpen_image (Ω ∩ σ ⁻¹' U) inter_subset_left hA).union hV) (y := d (σ z₀)) (by
      intro k hk
      rcases hfib k hk with hkU | hkV
      · exact Or.inl ⟨z₀, hz₀A, (hinjU hkU hpU hk).symm⟩
      · exact Or.inr hkV)
  have hO' : IsOpen (O ∩ O₁) := hO.inter hO₁
  have hz₀O : e z₀ ∈ O ∩ O₁ := by
    rw [he z₀ hz₀]
    exact ⟨hpO, hpO₁⟩
  refine sheetChartAt_of_isSheetChart hq hc (U' := Ω ∩ σ ⁻¹' U ∩ e ⁻¹' (O ∩ O₁))
    (hA.inter (hO'.preimage e.continuous)) ⟨hz₀A, hz₀O⟩ ?_ (fun u hu => hu.2) hO'
    inter_subset_left hz₀O ?_ (hσ.norm_iff z₀ hz₀).symm
  · rintro u₁ ⟨⟨hu₁, hu₁U⟩, -⟩ u₂ ⟨⟨hu₂, hu₂U⟩, -⟩ h
    rw [he u₁ hu₁, he u₂ hu₂] at h
    exact hσ.injOn hu₁ hu₂ (hinjU hu₁U hu₂U h)
  · intro x hx
    constructor
    · rintro ⟨u, ⟨⟨hu, huU⟩, -⟩, rfl⟩
      exact ⟨σ u, huU, (he u hu).symm⟩
    · rintro ⟨v, hv, rfl⟩
      rcases hO₁G (show v ∈ d ⁻¹' O₁ from hx.2) with ⟨u, ⟨hu, huU⟩, rfl⟩ | hvV
      · refine ⟨u, ⟨⟨hu, huU⟩, ?_⟩, he u hu⟩
        show e u ∈ O ∩ O₁
        rw [he u hu]
        exact hx
      · exact (disjoint_left.mp hUV hv hvV).elim

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossingChartAt_of_reparam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Transfer.lean:249-356, lib 73afa41051ce.
/-- Normal crossing charts of `d` transfer to a double point of `e` whose two parameters
are reparametrized (possibly by different local reparametrizations), provided `e` has no
third parameter over that point. -/
theorem crossingChartAt_of_reparam (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) {e : C(Disk, Y)} {σ₁ σ₂ : Disk → Disk} {Ω₁ Ω₂ : Set Disk}
    (hσ₁ : LocalReparam σ₁ Ω₁) (hσ₂ : LocalReparam σ₂ Ω₂)
    (he₁ : ∀ z ∈ Ω₁, e z = d (σ₁ z)) (he₂ : ∀ z ∈ Ω₂, e z = d (σ₂ z))
    {z₀ w₀ : Disk} (hz₀ : z₀ ∈ Ω₁) (hw₀ : w₀ ∈ Ω₂) (hzw : z₀ ≠ w₀) (heq : e z₀ = e w₀)
    (hσne : σ₁ z₀ ≠ σ₂ w₀) (hfib : ∀ u, e u = e z₀ → u = z₀ ∨ u = w₀) :
    CrossingChartAt q ρ e z₀ w₀ := by
  have hez : e z₀ = d (σ₁ z₀) := he₁ z₀ hz₀
  have hdpp : d (σ₁ z₀) = d (σ₂ w₀) := hez.symm.trans (heq.trans (he₂ w₀ hw₀))
  obtain ⟨U, V, O, φ, hc⟩ := hn (σ₁ z₀) (σ₂ w₀) hσne hdpp
  have hU : IsOpen U := hc.1
  have hV : IsOpen V := hc.2.1
  have hpU : σ₁ z₀ ∈ U := hc.2.2.1
  have hp'V : σ₂ w₀ ∈ V := hc.2.2.2.1
  have hUV : Disjoint U V := hc.2.2.2.2.1
  have hinjU : InjOn d U := hc.2.2.2.2.2.1
  have hinjV : InjOn d V := hc.2.2.2.2.2.2.1
  have hpre : d ⁻¹' O = U ∪ V := hc.2.2.2.2.2.2.2.1
  have hO : IsOpen O := hc.2.2.2.2.2.2.2.2.1
  have hpO : d (σ₁ z₀) ∈ O := hc.2.2.2.2.2.2.2.2.2.1
  -- separate the two parameters of `e`
  obtain ⟨Nz, Nw, hNz, hNw, hzN, hwN, hN⟩ := t2_separation hzw
  have hA : IsOpen (Ω₁ ∩ σ₁ ⁻¹' U ∩ Nz) :=
    (hσ₁.continuousOn.isOpen_inter_preimage hσ₁.isOpen hU).inter hNz
  have hB : IsOpen (Ω₂ ∩ σ₂ ⁻¹' V ∩ Nw) :=
    (hσ₂.continuousOn.isOpen_inter_preimage hσ₂.isOpen hV).inter hNw
  have hzA : z₀ ∈ Ω₁ ∩ σ₁ ⁻¹' U ∩ Nz := ⟨⟨hz₀, hpU⟩, hzN⟩
  have hwB : w₀ ∈ Ω₂ ∩ σ₂ ⁻¹' V ∩ Nw := ⟨⟨hw₀, hp'V⟩, hwN⟩
  -- an ambient neighbourhood of the double point whose `d`-parameters are in `σ₁ '' A ∪ σ₂ '' B`
  obtain ⟨O₁, hO₁, hpO₁, hO₁G⟩ := exists_isOpen_preimage_subset d
    ((hσ₁.isOpen_image (Ω₁ ∩ σ₁ ⁻¹' U ∩ Nz) (inter_subset_left.trans inter_subset_left)
      hA).union
      (hσ₂.isOpen_image (Ω₂ ∩ σ₂ ⁻¹' V ∩ Nw) (inter_subset_left.trans inter_subset_left) hB))
    (y := d (σ₁ z₀)) (by
      intro k hk
      have hkO : k ∈ U ∪ V := by
        rw [← hpre]
        show d k ∈ O
        rw [hk]
        exact hpO
      rcases hkO with hkU | hkV
      · exact Or.inl ⟨z₀, hzA, (hinjU hkU hpU hk).symm⟩
      · exact Or.inr ⟨w₀, hwB, (hinjV hkV hp'V (hk.trans hdpp)).symm⟩)
  -- an ambient neighbourhood of the double point whose `e`-parameters are in `A ∪ B`
  obtain ⟨O₂, hO₂, hzO₂, hO₂G⟩ := exists_isOpen_preimage_subset e (hA.union hB) (y := e z₀) (by
      intro k hk
      rcases hfib k hk with h | h
      · rw [h]
        exact Or.inl hzA
      · rw [h]
        exact Or.inr hwB)
  have hO' : IsOpen (O ∩ O₁ ∩ O₂) := (hO.inter hO₁).inter hO₂
  have hzO : e z₀ ∈ O ∩ O₁ ∩ O₂ := by
    refine ⟨⟨?_, ?_⟩, hzO₂⟩
    · rw [hez]
      exact hpO
    · rw [hez]
      exact hpO₁
  have hwO : e w₀ ∈ O ∩ O₁ ∩ O₂ := by
    rw [← heq]
    exact hzO
  refine crossingChartAt_of_isCrossingChart hq hc
    (U' := Ω₁ ∩ σ₁ ⁻¹' U ∩ Nz ∩ e ⁻¹' (O ∩ O₁ ∩ O₂))
    (V' := Ω₂ ∩ σ₂ ⁻¹' V ∩ Nw ∩ e ⁻¹' (O ∩ O₁ ∩ O₂))
    (hA.inter (hO'.preimage e.continuous)) (hB.inter (hO'.preimage e.continuous))
    ⟨hzA, hzO⟩ ⟨hwB, hwO⟩ ?_ ?_ ?_ ?_ hO' (fun x hx => hx.1.1) hzO hez ?_ ?_
    (hσ₁.norm_iff z₀ hz₀).symm
  · exact hN.mono (fun u hu => hu.1.2) (fun u hu => hu.1.2)
  · rintro u₁ ⟨⟨⟨hu₁, hu₁U⟩, -⟩, -⟩ u₂ ⟨⟨⟨hu₂, hu₂U⟩, -⟩, -⟩ h
    rw [he₁ u₁ hu₁, he₁ u₂ hu₂] at h
    exact hσ₁.injOn hu₁ hu₂ (hinjU hu₁U hu₂U h)
  · rintro u₁ ⟨⟨⟨hu₁, hu₁V⟩, -⟩, -⟩ u₂ ⟨⟨⟨hu₂, hu₂V⟩, -⟩, -⟩ h
    rw [he₂ u₁ hu₁, he₂ u₂ hu₂] at h
    exact hσ₂.injOn hu₁ hu₂ (hinjV hu₁V hu₂V h)
  · ext u
    constructor
    · intro hu
      rcases hO₂G (show u ∈ e ⁻¹' O₂ from hu.2) with huA | huB
      · exact Or.inl ⟨huA, hu⟩
      · exact Or.inr ⟨huB, hu⟩
    · rintro (⟨-, hu⟩ | ⟨-, hu⟩)
      · exact hu
      · exact hu
  · intro x hx
    constructor
    · rintro ⟨u, ⟨⟨⟨hu, huU⟩, -⟩, -⟩, rfl⟩
      exact ⟨σ₁ u, huU, (he₁ u hu).symm⟩
    · rintro ⟨v, hv, rfl⟩
      rcases hO₁G (show v ∈ d ⁻¹' O₁ from hx.1.2) with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · refine ⟨u, ⟨hu, ?_⟩, he₁ u hu.1.1⟩
        show e u ∈ O ∩ O₁ ∩ O₂
        rw [he₁ u hu.1.1]
        exact hx
      · exact (disjoint_left.mp hUV hv hu.1.2).elim
  · intro x hx
    constructor
    · rintro ⟨u, ⟨⟨⟨hu, huV⟩, -⟩, -⟩, rfl⟩
      exact ⟨σ₂ u, huV, (he₂ u hu).symm⟩
    · rintro ⟨v, hv, rfl⟩
      rcases hO₁G (show v ∈ d ⁻¹' O₁ from hx.1.2) with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact (disjoint_left.mp hUV hu.1.2 hv).elim
      · refine ⟨u, ⟨hu, ?_⟩, he₂ u hu.1.1⟩
        show e u ∈ O ∩ O₁ ∩ O₂
        rw [he₂ u hu.1.1]
        exact hx

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
