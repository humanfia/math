import Mathlib

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

section Modules

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- The values of a function select from a finite family of ambient affine maps. -/
def Formulas (f : X → Y) : Prop :=
  ∃ F : Finset (X →ᵃ[ℝ] Y), ∀ x, ∃ L ∈ F, f x = L x

namespace Formulas

theorem affine (A : X →ᵃ[ℝ] Y) : Formulas A := ⟨{A}, fun _ => ⟨A, by simp, rfl⟩⟩
theorem const (b : Y) : Formulas (fun _ : X => b) := affine (AffineMap.const ℝ X b)
theorem id : Formulas (id : X → X) := affine (AffineMap.id ℝ X)

theorem comp {g : Y → Z} {f : X → Y} (hg : Formulas g) (hf : Formulas f) :
    Formulas (g ∘ f) := by
  classical
  obtain ⟨G, hG⟩ := hg
  obtain ⟨F, hF⟩ := hf
  refine ⟨Finset.image₂ AffineMap.comp G F, fun x => ?_⟩
  obtain ⟨A, hA, hx⟩ := hF x
  obtain ⟨B, hB, hy⟩ := hG (f x)
  exact ⟨_, Finset.mem_image₂.mpr ⟨B, hB, A, hA, rfl⟩, hy.trans (congrArg B hx)⟩

theorem pair {f : X → Y} {g : X → Z} (hf : Formulas f) (hg : Formulas g) :
    Formulas (fun x => (f x, g x)) := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨Finset.image₂ AffineMap.prod F G, fun x => ?_⟩
  obtain ⟨A, ha, hx⟩ := hF x
  obtain ⟨B, hb, hy⟩ := hG x
  exact ⟨_, Finset.mem_image₂.mpr ⟨A, ha, B, hb, rfl⟩, Prod.ext hx hy⟩

theorem fst {f : X → Y × Z} (h : Formulas f) : Formulas (fun x => (f x).1) :=
  (affine (AffineMap.fst : Y × Z →ᵃ[ℝ] Y)).comp h

theorem snd {f : X → Y × Z} (h : Formulas f) : Formulas (fun x => (f x).2) :=
  (affine (AffineMap.snd : Y × Z →ᵃ[ℝ] Z)).comp h

theorem select {f g u : X → Y} (hf : Formulas f) (hg : Formulas g)
    (h : ∀ x, u x = f x ∨ u x = g x) : Formulas u := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F ∪ G, fun x => ?_⟩
  rcases h x with hx | hx
  · obtain ⟨A, hA, e⟩ := hF x
    exact ⟨A, Finset.mem_union_left _ hA, hx.trans e⟩
  · obtain ⟨A, hA, e⟩ := hG x
    exact ⟨A, Finset.mem_union_right _ hA, hx.trans e⟩

theorem min {f g : X → ℝ} (hf : Formulas f) (hg : Formulas g) :
    Formulas (fun x => min (f x) (g x)) := hf.select hg fun _ => min_choice _ _

theorem max {f g : X → ℝ} (hf : Formulas f) (hg : Formulas g) :
    Formulas (fun x => max (f x) (g x)) := hf.select hg fun _ => max_choice _ _

theorem add {f g : X → Y} (hf : Formulas f) (hg : Formulas g) :
    Formulas (fun x => f x + g x) := by
  exact (affine (((AffineMap.fst : Y × Y →ᵃ[ℝ] Y) + AffineMap.snd))).comp (hf.pair hg)

theorem sub {f g : X → Y} (hf : Formulas f) (hg : Formulas g) :
    Formulas (fun x => f x - g x) := by
  have hn : Formulas (fun x => -g x) :=
    (affine (-(LinearMap.id : Y →ₗ[ℝ] Y)).toAffineMap).comp hg
  simpa only [sub_eq_add_neg] using hf.add hn

theorem smul (c : ℝ) {f : X → Y} (hf : Formulas f) : Formulas (fun x => c • f x) :=
  (affine (c • (LinearMap.id : Y →ₗ[ℝ] Y)).toAffineMap).comp hf

theorem abs {f : X → ℝ} (hf : Formulas f) : Formulas (fun x => |f x|) := by
  simpa only [abs_eq_max_neg, zero_sub] using hf.max ((const 0).sub hf)

end Formulas
end Modules

/-- Both directions of the coordinate change have finite affine formulas. -/
structure AffineCharts {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₜ Y) : Prop where
  forward : Formulas e
  backward : Formulas e.symm

namespace AffineCharts

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem refl : AffineCharts (Homeomorph.refl X) := ⟨Formulas.id, Formulas.id⟩

theorem trans {e : X ≃ₜ Y} {d : Y ≃ₜ Z} (he : AffineCharts e) (hd : AffineCharts d) :
    AffineCharts (e.trans d) := ⟨hd.forward.comp he.forward, he.backward.comp hd.backward⟩

theorem symm {e : X ≃ₜ Y} (he : AffineCharts e) : AffineCharts e.symm :=
  ⟨he.backward, he.forward⟩

theorem prodId {e : X ≃ₜ Y} (he : AffineCharts e) :
    AffineCharts (e.prodCongr (Homeomorph.refl Z)) :=
  ⟨(he.forward.comp Formulas.id.fst).pair Formulas.id.snd,
    (he.backward.comp Formulas.id.fst).pair Formulas.id.snd⟩

end AffineCharts
end Submission.Obl.Piccirillo__collarTriangulatedRegion
