-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/Germs.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/Germs.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import ChallengeDeps

open Set Filter Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The ambient finite-affine germ used in the relative straightening statement. -/
def Germ (f : X → Y) (x : X) : Prop :=
  ∃ F : Finset (X →ᵃ[ℝ] Y), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y

theorem germ_of_formulas {f : X → Y} (hf : Formulas f) (x : X) : Germ f x := by
  obtain ⟨F,h⟩ := hf
  exact ⟨F, .of_forall h⟩

theorem Germ.congr {f g : X → Y} {x : X} (hf : Germ f x) (he : f =ᶠ[𝓝 x] g) : Germ g x := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F, by filter_upwards [he,hF] with y e hy; rwa [← e]⟩

theorem Germ.comp {g : Y → Z} {f : X → Y} {x : X} (hg : Germ g (f x)) (hf : Germ f x)
    (hc : ContinuousAt f x) : Germ (g ∘ f) x := by
  classical
  obtain ⟨G,hG⟩ := hg
  obtain ⟨F,hF⟩ := hf
  refine ⟨Finset.image₂ AffineMap.comp G F, ?_⟩
  filter_upwards [hc hG,hF] with y hy hx
  obtain ⟨A,ha,ey⟩ := hy
  obtain ⟨B,hb,ex⟩ := hx
  exact ⟨A.comp B, Finset.mem_image₂.mpr ⟨A,ha,B,hb,rfl⟩, ey.trans (congrArg A ex)⟩

theorem Germ.select {f g u : X → Y} {x : X} (hf : Germ f x) (hg : Germ g x)
    (he : ∀ᶠ y in 𝓝 x, u y = f y ∨ u y = g y) : Germ u x := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨F ∪ G, ?_⟩
  filter_upwards [hF,hG,he] with y h₁ h₂ e
  rcases e with ef | eg
  · obtain ⟨A,ha,ev⟩ := h₁
    exact ⟨A,Finset.mem_union_left _ ha,ef.trans ev⟩
  · obtain ⟨B,hb,ev⟩ := h₂
    exact ⟨B,Finset.mem_union_right _ hb,eg.trans ev⟩

theorem isOpen_germ (f : X → Y) : IsOpen {x | Germ f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨F,hF⟩
  exact (eventually_eventually_nhds.mpr hF).mono fun y hy => ⟨F,hy⟩

/-- The part requiring modification is compact and lies in the allowed open set. -/
theorem compact_defect {f : X → Y} {D R U : Set X} (hD : IsCompact D) (hi : D \ R ⊆ U)
    (hr : ∀ x ∈ R, Germ f x) :
    IsCompact (D \ {x | Germ f x}) ∧ D \ {x | Germ f x} ⊆ U :=
  ⟨hD.diff (isOpen_germ f), fun x hx => hi ⟨hx.1, fun h => hx.2 (hr x h)⟩⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
