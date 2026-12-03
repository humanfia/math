import Submission.Obl.br3_ren_wang.WeightedChart.RectanglePointCells
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence
import Submission.Lib.BR3SampleSelection

namespace Submission.Obl.br3_ren_wang.WindowRectangles

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (lab roundGrid)
open scoped Classical

/-- Literal counts of raw keys control the entropy of their canonical
finite labels. Zero atoms and infinite raw key alphabets are allowed. -/
theorem conditional_lab_le_of_fiber_count
    {Ω Q I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [DecidableEq I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (κ : Ω → I) (query : Ω → Q) {C : ℝ} (hC : 0 < C)
    (hcount : ∀ q, (((univ.filter (fun ω => 0 < p ω ∧ query ω = q)).image κ).card : ℝ) ≤ C) :
    conditional (tableMeasure p) (lab κ) query ≤ Real.log C := by
  apply Submission.Lib.BR3SampleSelection.conditional_le_log_support p hp hprob
    (lab κ) query hC
  intro q
  have heq : (univ.filter (fun ω => 0 < p ω ∧ query ω = q)).image (lab κ) =
      ((univ.filter (fun ω => 0 < p ω ∧ query ω = q)).image κ).image (Function.invFun κ) := by
    rw [image_image]
    rfl
  rw [heq]
  exact (Nat.cast_le.mpr card_image_le).trans (hcount q)

/-- A strip bounds the actual rounded window-line ambiguity, also when
the window key records a spatial parent already determined by the query. -/
theorem conditional_pencil_window_entropy
    {Ω Q C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x l : Ω → Plane) (query : Ω → Q) (o : Q → Plane) (a b : Q → ℝ)
    (parent : Ω → C) (parentCode : Q → C)
    {r δ A : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hparent : ∀ ω, 0 < p ω → parent ω = parentCode (query ω))
    (hgeom : ∀ ω, 0 < p ω →
      |x ω 0 - o (query ω) 0| ≤ r ∧ |l ω 0 - a (query ω)| ≤ δ ∧
      |x ω 1 - a (query ω) * x ω 0 - b (query ω)| ≤ A * r * δ ∧
      |x ω 1 - l ω 0 * x ω 0 - l ω 1| ≤ r * δ) :
    conditional (tableMeasure p)
      (lab (fun ω => (parent ω, roundGrid (δ / 4) (pencilChart r (o (query ω)) (l ω)))))
      query ≤ Real.log (10 * (2 * A + 6)) := by
  apply conditional_lab_le_of_fiber_count p hp hprob _ query (by positivity)
  intro q
  obtain ⟨K, hK, hcover⟩ := exists_pencil_window_cover_of_strip
    (a := a q) (b := b q) hr hδ hA (o q)
  have hsub : (univ.filter (fun ω => 0 < p ω ∧ query ω = q)).image
      (fun ω => (parent ω, roundGrid (δ / 4) (pencilChart r (o (query ω)) (l ω)))) ⊆
      (({parentCode q} : Finset C).product K) := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hz
    obtain ⟨hpos, hquery⟩ := (mem_filter.mp hω).2
    have hg := hgeom ω hpos
    have hpar := hparent ω hpos
    rw [hquery] at hg hpar ⊢
    exact mem_product.mpr ⟨mem_singleton.mpr hpar,
      hcover (x ω) (l ω) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2⟩
  have hcard := Finset.card_product ({parentCode q} : Finset C) K
  rw [card_singleton, one_mul] at hcard
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans_eq hcard)).trans hK

/-- Spatial grid ambiguity in a thin chart rectangle, under any current
law on the original atoms. The observed grid is canonically coded. -/
theorem conditional_point_window_entropy
    {Ω Q : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x : Ω → Plane) (query : Ω → Q) (a b u : Q → ℝ)
    {r R A : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A)
    (hgeom : ∀ ω, 0 < p ω → |a (query ω)| ≤ 2 ∧ |x ω 0 - u (query ω)| ≤ R ∧
      |x ω 1 - a (query ω) * x ω 0 - b (query ω)| ≤ A * r) :
    conditional (tableMeasure p)
      (lab (fun ω (i : Fin 2) => ⌊x ω i / r⌋)) query ≤
      Real.log (9 * (4 * A + 9) * (R / r)) := by
  have hR : 0 < R := hr.trans_le hrR
  apply conditional_lab_le_of_fiber_count p hp hprob _ query (by positivity)
  intro q
  let E := univ.filter (fun ω => 0 < p ω ∧ query ω = q)
  by_cases hE : E.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hE
    obtain ⟨hpos, hquery⟩ := (mem_filter.mp hω₀).2
    have hg₀ := hgeom ω₀ hpos
    rw [hquery] at hg₀
    have hcount := point_cells_in_strip hr hrR hA hg₀.1 (E.image x) (by
      intro y hy
      obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
      obtain ⟨hpos, hquery⟩ := (mem_filter.mp hω).2
      simpa only [hquery] using (hgeom ω hpos).2)
    have heq : E.image (fun ω (i : Fin 2) => ⌊x ω i / r⌋) =
        ((E.image x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r)).image
          (fun z : ℤ × ℤ => fun i : Fin 2 => if i = 0 then z.1 else z.2) := by
      rw [image_image, image_image]
      apply image_congr
      intro ω _
      funext i
      fin_cases i <;> rfl
    change ((E.image (fun ω (i : Fin 2) => ⌊x ω i / r⌋)).card : ℝ) ≤ _
    rw [heq]
    exact (Nat.cast_le.mpr card_image_le).trans hcount
  · have heq : E = ∅ := not_nonempty_iff_eq_empty.mp hE
    change ((E.image _).card : ℝ) ≤ _
    rw [heq, image_empty, card_empty, Nat.cast_zero]
    positivity

end Submission.Obl.br3_ren_wang.WindowRectangles
