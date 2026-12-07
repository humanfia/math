import Submission.Obl.br3_rw_degree_controlled_collision_localization.PencilCounts
import Submission.Obl.br3_rw_degree_controlled_collision_localization.RepresentativeCounting

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (cells Upper)

/-- A single original representative for a zoom class, fixed for the entire
point cell. -/
noncomputable def sourceRep (L : Finset Plane) (a w : ℝ) (i : Fin 2 → ℤ)
    (c : ℤ × ℤ) : Plane := by
  classical
  exact if hc : ∃ l ∈ L, klass a w i l = c then hc.choose else 0

theorem sourceRep_spec {L : Finset Plane} {a w : ℝ} {i : Fin 2 → ℤ}
    {c : ℤ × ℤ} (hc : c ∈ L.image (klass a w i)) :
    sourceRep L a w i c ∈ L ∧ klass a w i (sourceRep L a w i c) = c := by
  classical
  have he : ∃ l ∈ L, klass a w i l = c := Finset.mem_image.mp hc
  simp only [sourceRep, dite_eq_left he]
  exact he.choose_spec

noncomputable def zoomRep (L : Finset Plane) (a w : ℝ) (i : Fin 2 → ℤ)
    (c : ℤ × ℤ) : Plane := lineZoom a i (sourceRep L a w i c)

theorem zoomRep_cell {L : Finset Plane} {a w : ℝ} {i : Fin 2 → ℤ}
    {c : ℤ × ℤ} (hc : c ∈ L.image (klass a w i)) :
    cells w (zoomRep L a w i c) = c := (sourceRep_spec hc).2

theorem zoomRep_injective {L : Finset Plane} {a w : ℝ} {i : Fin 2 → ℤ} :
    Set.InjOn (zoomRep L a w i) (L.image (klass a w i)) := by
  intro c hc c' hc' he
  rw [← zoomRep_cell hc, ← zoomRep_cell hc', he]

theorem zoomRep_close {L : Finset Plane} {a w : ℝ} {i : Fin 2 → ℤ}
    (hw : 0 < w) {l : Plane} (hl : l ∈ L) :
    dist (zoomRep L a w i (klass a w i l)) (lineZoom a i l) < 2 * w := by
  apply Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq hw
  exact zoomRep_cell (Finset.mem_image_of_mem _ hl)

theorem zoomRep_incident {ρ a : ℝ} {L : Finset Plane} {i : Fin 2 → ℤ}
    {x l : Plane} (hρ : 0 < ρ) (ha : 0 < a) (hx : pointTag a x = i)
    (hl : l ∈ L) (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pointZoom a i x 1 - zoomRep L a (ρ / (8 * a)) i
      (klass a (ρ / (8 * a)) i l) 0 * pointZoom a i x 0 -
      zoomRep L a (ρ / (8 * a)) i (klass a (ρ / (8 * a)) i l) 1| ≤
        ρ / (2 * a) := by
  have hw : 0 < ρ / (8 * a) := by positivity
  have hi := incident_of_klass_eq ha hw hx hinc
    (sourceRep_spec (Finset.mem_image_of_mem (klass a (ρ / (8 * a)) i) hl)).2
  change |pointZoom a i x 1 - zoomRep L a (ρ / (8 * a)) i
      (klass a (ρ / (8 * a)) i l) 0 * pointZoom a i x 0 -
      zoomRep L a (ρ / (8 * a)) i (klass a (ρ / (8 * a)) i l) 1| ≤ _ at hi
  have he : ρ / (4 * a) + 3 / 2 * (ρ / (8 * a)) ≤ ρ / (2 * a) := by
    field_simp
    nlinarith
  exact hi.trans he

/-- A same-class representative changes the final slope tag by at most one. -/
theorem zoomRep_slope_near {ρ a : ℝ} {L : Finset Plane} {i : Fin 2 → ℤ}
    {l : Plane} (hρ : 0 < ρ) (ha : 0 < a) (hl : l ∈ L) :
    slopeTag (ρ / a) l - 1 ≤ slopeTag (ρ / (2 * a))
        (zoomRep L a (ρ / (8 * a)) i (klass a (ρ / (8 * a)) i l)) ∧
    slopeTag (ρ / (2 * a))
        (zoomRep L a (ρ / (8 * a)) i (klass a (ρ / (8 * a)) i l)) ≤
      slopeTag (ρ / a) l + 1 := by
  have hw : 0 < ρ / (8 * a) := by positivity
  have hc := Submission.Lib.BR3TwoSided.Cells.coord_close_of_cell_eq hw
    (zoomRep_cell (Finset.mem_image_of_mem (klass a (ρ / (8 * a)) i) hl))
  have hwδ : ρ / (8 * a) ≤ ρ / (2 * a) := by
    have he : ρ / (8 * a) = ρ / (2 * a) / 4 := by field_simp; ring
    rw [he]
    have : 0 < ρ / (2 * a) := by positivity
    linarith
  have he := Submission.Lib.BR3TwoSided.Cells.floor_div_close
    (by positivity : 0 < ρ / (2 * a)) (hc.1.le.trans hwδ)
  change slopeTag (ρ / (2 * a)) (lineZoom a i l) - 1 ≤ _ ∧
    _ ≤ slopeTag (ρ / (2 * a)) (lineZoom a i l) + 1 at he
  rw [slopeTag_lineZoom hρ ha] at he
  exact he

/-- Heavy original classes have a separated representative subfamily. -/
theorem exists_heavy_separated_labels {T V L : Finset Plane}
    {a w M N A R : ℝ} {i : Fin 2 → ℤ}
    (hw : 0 < w) (hTL : T ⊆ L) (hVT : V ⊆ T)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hlabels : ((T.image (klass a w i)).card : ℝ) ≤ N)
    (hcap : ∀ c : ℤ × ℤ,
      ((T.filter (fun l => klass a w i l = c)).card : ℝ) ≤ A)
    (hret : R ≤ (V.card : ℝ)) (hsmall : M * N ≤ R / 2) :
    ∃ B : Finset (ℤ × ℤ),
      B ⊆ T.image (klass a w i) ∧
      (∀ c ∈ B, M ≤ ((T.filter (fun l => klass a w i l = c)).card : ℝ) ∧
        ∃ l ∈ V, klass a w i l = c) ∧
      R / 72 ≤ A * (B.image (zoomRep L a w i)).card ∧
      (∀ l ∈ B.image (zoomRep L a w i), ∀ l' ∈ B.image (zoomRep L a w i),
        l ≠ l' → 5 * w ≤ dist l l') := by
  classical
  obtain ⟨C, hCT, hC, hCret⟩ := original_heavy_classes T V (klass a w i)
    hVT hM hN hlabels hcap hret hsmall
  obtain ⟨B, hBC, hres, hcard⟩ := select_res6 C
  have hBT := hBC.trans hCT
  have hBL := hBT.trans (Finset.image_subset_image hTL)
  have hinj := (zoomRep_injective (L := L) (a := a) (w := w) (i := i)).mono hBL
  have hc : ((B.image (zoomRep L a w i)).card : ℝ) = B.card := by
    rw [Finset.card_image_of_injOn hinj]
  refine ⟨B, hBT, fun c hc => hC c (hBC hc), ?_, ?_⟩
  · rw [hc]
    have hb := mul_le_mul_of_nonneg_left hcard hA
    nlinarith
  · exact rep_sep6 hw hres (zoomRep L a w i) (fun c hc => zoomRep_cell (hBL hc))

end Submission.Obl.br3_rw_degree_controlled_collision_localization
