-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlaneOrientation.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import ChallengeDeps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

theorem affine_height_add (height : R3 →ᵃ[ℝ] ℝ) (v : R3) (hv : height.linear v = 1)
    (x : R3) (t : ℝ) : height (x + t • v) = height x + t := by
  rw [add_comm x, ← vadd_eq_add, AffineMap.map_vadd, map_smul, hv]
  simp [vadd_eq_add, add_comm]

/-- Reflection along the given transverse direction fixes the level plane. -/
theorem affine_height_mirror (height : R3 →ᵃ[ℝ] ℝ) (v : R3) (hv : height.linear v = 1) :
    ∃ R : R3 ≃ₜ R3, AffineCharts R ∧ (∀ x, height x = 0 → R x = x) ∧
      ∀ x, height (R x) = -height x := by
  let B := (LinearMap.toSpanSingleton ℝ R3 v).toAffineMap.comp ((-2:ℝ) • height)
  let F := AffineMap.id ℝ R3 + B
  have eqF (x : R3) : F x = x + (-2*height x) • v := rfl
  have flip (x : R3) : height (F x) = -height x := by rw [eqF, affine_height_add height v hv]; ring
  have inv : Function.Involutive F := by
    intro x
    rw [eqF (F x),flip,eqF,add_assoc,← add_smul]
    simp
  let mirror : R3 ≃ₜ R3 :=
    ⟨⟨F,F,inv,inv⟩,F.continuous_of_finiteDimensional,F.continuous_of_finiteDimensional⟩
  exact ⟨mirror,⟨Formulas.affine F, Formulas.affine F⟩,
    fun x hx => by change F x = x; simp [eqF,hx],flip⟩

private theorem positive_side (height : R3 →ᵃ[ℝ] ℝ) (h : R3 ≃ₜ R3)
    (fix : ∀ x, height x = 0 → h x = x) {p : R3} (hp : 0 < height p)
    (hp' : 0 < height (h p)) {x : R3} (hx : 0 < height x) : 0 < height (h x) := by
  by_contra! he
  let U := height ⁻¹' Ioi (0 : ℝ)
  have cU : Convex ℝ U := Convex.affine_preimage height (convex_Ioi 0)
  obtain ⟨y,hy,hy'⟩ := cU.isPreconnected.intermediate_value (show x ∈ U from hx)
    (show p ∈ U from hp) (height.continuous_of_finiteDimensional.comp h.continuous).continuousOn
    (show 0 ∈ Icc (height (h x)) (height (h p)) from ⟨he,hp'.le⟩)
  have z : height y = 0 := h.injective (fix _ hy') ▸ hy'
  exact (show 0 < height y from hy).ne' z

/-- A global affine reflection normalizes the choice of side of a fixed plane.
It can be omitted when the original map preserves the positive side. -/
theorem orient_fixed_plane (height : R3 →ᵃ[ℝ] ℝ) (v : R3) (hv : height.linear v = 1)
    (h : R3 ≃ₜ R3) (fix : ∀ x, height x = 0 → h x = x) (p : R3) (hp : 0 < height p) :
    ∃ R : R3 ≃ₜ R3, AffineCharts R ∧ (∀ x, height x = 0 → R x = x) ∧
      ∀ x, 0 ≤ height ((h.trans R) x) ↔ 0 ≤ height x := by
  classical
  obtain ⟨mirror,cm,fm,flip⟩ := affine_height_mirror height v hv
  obtain ⟨R,cR,fR,pos⟩ : ∃ R : R3 ≃ₜ R3, AffineCharts R ∧
      (∀ x, height x = 0 → R x = x) ∧ 0 < height (R (h p)) := by
    rcases lt_trichotomy (height (h p)) 0 with hl | he | hr
    · exact ⟨mirror,cm,fm,(flip _).symm ▸ neg_pos.mpr hl⟩
    · exact (hp.ne' (h.injective (fix _ he) ▸ he)).elim
    · exact ⟨Homeomorph.refl R3,AffineCharts.refl,fun _ _ => rfl,hr⟩
  let g := h.trans R
  have fg (x : R3) (hx : height x = 0) : g x = x := by simp [g,fix x hx,fR x hx]
  have fi (x : R3) (hx : height x = 0) : g.symm x = x := g.symm_apply_eq.mpr (fg x hx).symm
  have fpos {x : R3} (hx : 0 < height x) := positive_side height g fg hp (show 0 < height (g p) from pos) hx
  have ipos {x : R3} (hx : 0 < height x) := positive_side height g.symm fi (p := g p) pos (by simpa using hp) hx
  refine ⟨R,cR,fR,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · rcases hx.eq_or_lt with he | hl
    · have h0 : height x = 0 := g.injective (fg _ he.symm) ▸ he.symm
      exact h0.ge
    · simpa only [g.symm_apply_apply] using (ipos (x := g x) hl).le
  · rcases hx.eq_or_lt with he | hl
    · change 0 ≤ height (g x)
      rwa [fg x he.symm]
    · exact (fpos hl).le

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
