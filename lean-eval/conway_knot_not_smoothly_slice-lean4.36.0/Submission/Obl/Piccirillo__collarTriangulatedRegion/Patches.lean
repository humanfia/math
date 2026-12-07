import Submission.Obl.Piccirillo__collarTriangulatedRegion.Attach
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Bend

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set LeanEval.KnotTheory

noncomputable section

/-- Finite affine coordinates in which the region has a half-space germ throughout a box. -/
structure Patch (E : Set R3) where
  coord : R3 ≃ₜ Coordinates
  formulas : AffineCharts coord
  radius : ℝ
  pos : 0 < radius
  half : ∀ p ∈ patchBox radius, coord.symm p ∈ E ↔ 0 ≤ p.2
  edge : ∀ p ∈ patchBox radius, coord.symm p ∈ frontier E ↔ p.2 = 0

namespace Patch

variable {E : Set R3} (P : Patch E)

def height (x : R3) : ℝ := tent P.radius (P.coord x).1 (P.coord x).2

theorem nonneg (x : R3) : 0 ≤ P.height x := le_max_left ..
theorem continuous_height : Continuous P.height := (tent_cont _).comp P.coord.continuous
theorem height_formulas : Formulas P.height := (tent_formulas _).comp P.formulas.forward

private def ambient := P.coord.prodCongr (Homeomorph.refl ℝ)
def insertStrip := (P.ambient.trans (bend P.radius)).trans P.ambient.symm

theorem strip_formulas : AffineCharts P.insertStrip :=
  ((P.formulas.prodId.trans (bend_charts P.radius)).trans P.formulas.prodId.symm)

private theorem box_mem {h : R3 → ℝ} (hh : ∀ x, 0 ≤ h x) (p : Coordinates × ℝ)
    (hp : p.1 ∈ patchBox P.radius) :
    (P.coord.symm p.1, p.2) ∈ raised E h ↔ min p.1.2 p.2 = 0 ∧
      -h (P.coord.symm (p.1.1, 0)) ≤ p.1.2 - p.2 := by
  change (P.coord.symm p.1 ∈ E ∧ p.2 = 0 ∨ P.coord.symm p.1 ∈ frontier E ∧
    0 ≤ p.2 ∧ p.2 ≤ h (P.coord.symm p.1)) ↔ _
  rw [P.half p.1 hp, P.edge p.1 hp]
  have hn := hh (P.coord.symm (p.1.1,0))
  by_cases hz : p.1.2 = 0
  · have e : p.1 = (p.1.1,0) := Prod.ext rfl hz
    rw [congrArg (fun v => h (P.coord.symm v)) e, hz]
    grind
  · grind

private theorem bend_mem {h : R3 → ℝ} (hh : ∀ x, 0 ≤ h x) (p : Coordinates × ℝ) :
    (P.coord.symm ((bend P.radius p).1), (bend P.radius p).2) ∈
        raised E (fun x => h x + P.height x) ↔
      (P.coord.symm p.1,p.2) ∈ raised E h := by
  by_cases hp : p.1 ∈ patchBox P.radius
  · rw [P.box_mem (fun x => add_nonneg (hh x) (P.nonneg x)) _
      ((bend_box P.pos p).mpr hp), P.box_mem hh _ hp,
      bend_tangent, height, P.coord.apply_symm_apply]
    exact bend_interval P.pos p _ (hh _)
  · have e : P.height (P.coord.symm p.1) = 0 := by
      rw [height, P.coord.apply_symm_apply]
      exact tent_of_not_box P.pos hp
    rw [bend_fixed P.pos p hp]
    change (_ ∨ _ ∧ _ ∈ Icc 0 (_ + _)) ↔ (_ ∨ _ ∧ _ ∈ Icc 0 _)
    rw [e, add_zero]

/-- A local bend increases the collar height without changing its base region. -/
theorem strip_image {h : R3 → ℝ} (hh : ∀ x, 0 ≤ h x) :
    P.insertStrip '' raised E h = raised E (fun x => h x + P.height x) := by
  ext y
  obtain ⟨p,rfl⟩ := P.insertStrip.surjective y
  rw [P.insertStrip.injective.mem_set_image]
  obtain ⟨v,rfl⟩ := P.ambient.symm.surjective p
  change P.ambient.symm v ∈ _ ↔ P.ambient.symm (bend P.radius (P.ambient (P.ambient.symm v))) ∈ _
  rw [P.ambient.apply_symm_apply]
  exact (P.bend_mem hh v).symm

theorem strip_top (x : R3) (hx : x ∈ frontier E) (t : ℝ) (ht : 0 ≤ t) :
    P.insertStrip (x,t) = (x, t + P.height x) := by
  have hex : P.ambient (x,t) = (P.coord x,t) := rfl
  change P.ambient.symm (bend P.radius (P.ambient (x,t))) = _
  rw [hex]
  by_cases hp : P.coord x ∈ patchBox P.radius
  · have he : (P.coord x).2 = 0 := (P.edge _ hp).mp (by simpa using hx)
    have hp' : P.coord x = ((P.coord x).1,0) := Prod.ext rfl he
    have h := bend_top P.pos (P.coord x).1 ht
    rw [← hp'] at h
    rw [h]
    change (P.coord.symm (P.coord x), _) = _
    rw [P.coord.symm_apply_apply, height, he]
    rfl
  · have e := tent_of_not_box P.pos hp
    rw [bend_fixed P.pos _ hp]
    change (P.coord.symm (P.coord x), t) = _
    rw [P.coord.symm_apply_apply, height, e, add_zero]

end Patch

/-- The finite patch construction, before the roof is straightened to unit height. -/
structure VariableCollar (E : Set R3) (h : R3 → ℝ) where
  chart : (R3 × ℝ) ≃ₜ (R3 × ℝ)
  formulas : AffineCharts chart
  image_base : chart '' (E ×ˢ ({0} : Set ℝ)) = raised E h
  top_edge : ∀ x ∈ frontier E, chart (x,0) = (x,h x)

private def emptyCollar {E : Set R3} (hc : IsClosed E) : VariableCollar E (fun _ => 0) where
  chart := .refl _
  formulas := .refl
  image_base := by
    rw [show (⇑(Homeomorph.refl (R3 × ℝ))) = id from rfl, image_id]
    apply le_antisymm subset_union_left
    rintro p (hp | hp)
    · exact hp
    · exact ⟨hc.frontier_subset hp.1, le_antisymm hp.2.2 hp.2.1⟩
  top_edge := fun _ _ => rfl

private def addPatch {E : Set R3} {h : R3 → ℝ} (S : VariableCollar E h) (P : Patch E)
    (hh : ∀ x, 0 ≤ h x) : VariableCollar E (fun x => h x + P.height x) where
  chart := S.chart.trans P.insertStrip
  formulas := S.formulas.trans P.strip_formulas
  image_base := by
    change (P.insertStrip ∘ S.chart) '' _ = _
    rw [image_comp, S.image_base, P.strip_image hh]
  top_edge := fun x hx => by
    change P.insertStrip (S.chart (x,0)) = _
    rw [S.top_edge x hx, P.strip_top x hx _ (hh x)]

/-- A finite family of chart boxes covering the frontier inserts a strictly positive
height on the whole frontier. All coordinate changes are ambient and piecewise affine. -/
theorem positive_collar {E : Set R3} (hc : IsCompact E)
    (hp : ∀ x ∈ frontier E, ∃ P : Patch E, 0 < P.height x) :
    ∃ h : R3 → ℝ, Continuous h ∧ Formulas h ∧ (∀ x ∈ frontier E, 0 < h x) ∧
      Nonempty (VariableCollar E h) := by
  classical
  have hrec (s : Finset (Patch E)) : ∃ h : R3 → ℝ, Continuous h ∧ Formulas h ∧
      (∀ x, 0 ≤ h x) ∧ (∀ P ∈ s, ∀ x, P.height x ≤ h x) ∧ Nonempty (VariableCollar E h) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, continuous_const, Formulas.const 0, fun _ => le_rfl, by simp,
        ⟨emptyCollar hc.isClosed⟩⟩
    | insert P s _ ih =>
      obtain ⟨h, hcont, hf, hn, hle, ⟨S⟩⟩ := ih
      refine ⟨_, hcont.add P.continuous_height, hf.add P.height_formulas,
        fun x => add_nonneg (hn x) (P.nonneg x), ?_, ⟨addPatch S P hn⟩⟩
      rintro Q hQ x
      rcases Finset.mem_insert.mp hQ with rfl | hm
      · exact le_add_of_nonneg_left (hn x)
      · exact (hle Q hm x).trans (le_add_of_nonneg_right (P.nonneg x))
  let U (P : Patch E) := {x | 0 < P.height x}
  have hF := hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset
  obtain ⟨s, hs⟩ := hF.elim_finite_subcover U
    (fun P => isOpen_lt continuous_const P.continuous_height) (fun x hx =>
      let ⟨P, hP⟩ := hp x hx
      mem_iUnion.mpr ⟨P,hP⟩)
  obtain ⟨h, hcont, hf, _, hle, S⟩ := hrec s
  refine ⟨h, hcont, hf, fun x hx => ?_, S⟩
  obtain ⟨P, hP, he⟩ := mem_iUnion₂.mp (hs hx)
  exact lt_of_lt_of_le he (hle P hP x)

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
