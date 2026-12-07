import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Collisions

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.ImmersedCharts, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:12-22, lib 73afa41051ce.
/-- A local smooth sheet of a disk, including its neat boundary chart. -/
def ImmersedCharts (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  ∀ z : Disk, ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
    IsOpen U ∧ z ∈ U ∧ InjOn d U ∧ MapsTo d U O ∧
    IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.AtMostDouble, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:24-26, lib 73afa41051ce.
/-- Every fiber of a map has at most two points, without any cardinality convention. -/
def AtMostDouble {A B : Type*} (f : A → B) : Prop :=
  ∀ z w u : A, f z = f w → f z = f u → z = w ∨ z = u ∨ w = u

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.GoodImmersion, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:28-32, lib 73afa41051ce.
/-- The properties retained between double-curve surgeries. -/
def GoodImmersion (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  AtMostDouble d ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
    Essential q ρ d ∧ ImmersedCharts q ρ d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.GoodDisk.project_immersedCharts, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:34-65, lib 73afa41051ce.
/-- Projecting an embedded disk gives locally embedded smooth sheets. -/
theorem NeatCharts.project {q : Y → E} {p : X → Y} {ρ : E → ℝ}
    (hp : IsLocalHomeomorph p) {d : C(Disk, X)}
    (hi : Function.Injective d) (charts : NeatCharts (q ∘ p) ρ d) :
    ImmersedCharts q ρ ((⟨p, hp.continuous⟩ : C(X, Y)).comp d) := by
  intro z
  obtain ⟨O, φ, hO, hzO, hqi, hsource, hφ, hφs, hint, hbdry⟩ := charts z
  let U : Set Disk := d ⁻¹' O
  have hlocal : ∀ x ∈ O,
      p x ∈ ((⟨p, hp.continuous⟩ : C(X, Y)).comp d) '' U ↔ x ∈ range d := by
    intro x hx
    constructor
    · rintro ⟨w, hw, heq⟩
      refine ⟨w, hqi hw hx (congrArg q heq)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, hx, rfl⟩
  refine ⟨U, p '' O, φ, hO.preimage d.continuous, hzO, ?_, ?_, hp.isOpenMap O hO,
    ⟨d z, hzO, rfl⟩, ?_, ?_, hφ, hφs, ?_, ?_⟩
  · intro a ha b hb hab
    exact hi (hqi ha hb (congrArg q hab))
  · intro w hw
    exact ⟨d w, hw, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg p (hqi ha hb hab)
  · rw [← image_comp]
    exact hsource
  · intro hz y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hlocal x hx).trans (hint hz x hx)
  · intro hz y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨(hlocal x hx).trans (hbdry hz x hx).1, (hbdry hz x hx).2⟩

theorem GoodDisk.project_immersedCharts {q : Y → E} {p : X → Y} {ρ : E → ℝ}
    (hp : IsLocalHomeomorph p) {d : C(Disk, X)}
    (hd : GoodDisk (q ∘ p) ρ d) :
    ImmersedCharts q ρ ((⟨p, hp.continuous⟩ : C(X, Y)).comp d) :=
  hd.2.2.2.project hp hd.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.GoodDisk.project_goodImmersion, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:67-81, lib 73afa41051ce.
/-- The double-cover assumption supplies the no-triple condition after projection. -/
theorem GoodDisk.project_goodImmersion {q : Y → E} {p : X → Y} {ρ : E → ℝ}
    (hp : IsCoveringMapOn p (range p))
    (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2) {d : C(Disk, X)}
    (hd : GoodDisk (q ∘ p) ρ d) :
    GoodImmersion q ρ
      ((⟨p, (localHomeomorph_of_covering_range hp).continuous⟩ : C(X, Y)).comp d) := by
  refine ⟨?_, hd.2.1, hd.2.2.1,
    hd.project_immersedCharts (localHomeomorph_of_covering_range hp)⟩
  intro z w u hzw hzu
  by_cases h₁ : z = w
  · exact Or.inl h₁
  by_cases h₂ : z = u
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (no_triple_points hc hd.1 ⟨h₁, hzw⟩ ⟨h₂, hzu⟩))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.ImmersedCharts.to_neatCharts, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:83-115, lib 73afa41051ce.
/-- Once a locally embedded compact disk is globally injective, the local sheet
charts become charts of its whole image. -/
theorem ImmersedCharts.to_neatCharts [T2Space Y] {q : Y → E} {ρ : E → ℝ}
    {d : C(Disk, Y)} (hq : IsLocalHomeomorph q) (hd : ImmersedCharts q ρ d)
    (hi : Function.Injective d) : NeatCharts q ρ d := by
  intro z
  obtain ⟨U, O, φ, hU, hzU, hdi, hmap, hO, hzO, hqi, hsource, hφ, hφs, hint, hbdry⟩ := hd z
  let W := O \ d '' Uᶜ
  have hW : IsOpen W := hO.inter
    (((hU.isClosed_compl.isCompact).image d.continuous).isClosed.isOpen_compl)
  have hzW : d z ∈ W := by
    refine ⟨hzO, ?_⟩
    rintro ⟨w, hw, hwz⟩
    exact hw (hi hwz ▸ hzU)
  have hqW : IsOpen (q '' W) := hq.isOpenMap W hW
  have hsub : q '' W ⊆ φ.source := by
    rw [← hsource]
    exact image_mono sdiff_subset
  let ψ := φ.restrOpen (q '' W) hqW
  have hψsource : ψ.source = q '' W := inter_eq_right.mpr hsub
  have hlocal : ∀ x ∈ W, x ∈ range d ↔ x ∈ d '' U := by
    intro x hx
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, by by_contra hw; exact hx.2 ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨w, _, rfl⟩
      exact mem_range_self w
  refine ⟨W, ψ, hW, hzW, hqi.mono sdiff_subset, hψsource.symm,
    hφ.mono inter_subset_left, hφs.mono inter_subset_left, ?_, ?_⟩
  · intro hz x hx
    exact (hlocal x hx).trans (hint hz x hx.1)
  · intro hz x hx
    exact ⟨(hlocal x hx).trans (hbdry hz x hx.1).1, (hbdry hz x hx.1).2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.GoodImmersion.to_goodDisk, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean:117-120, lib 73afa41051ce.
theorem GoodImmersion.to_goodDisk [T2Space Y] {q : Y → E} {ρ : E → ℝ}
    {d : C(Disk, Y)} (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hi : Function.Injective d) : GoodDisk q ρ d :=
  ⟨hi, hd.2.1, hd.2.2.1, hd.2.2.2.to_neatCharts hq hi⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
