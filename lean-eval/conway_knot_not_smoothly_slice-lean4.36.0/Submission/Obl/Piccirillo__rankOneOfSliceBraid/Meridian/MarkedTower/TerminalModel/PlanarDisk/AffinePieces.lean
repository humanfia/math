-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/AffinePieces.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/AffinePieces.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/AffinePieces.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/AffinePieces.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.AffineImages
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.AffineInterpolation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.TraceContinuity

noncomputable section


section
open Set
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:17-22, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
/-- Finite affine simplex pieces; compatibility is supplied by the single map `f`. -/
def PiecewiseAffineOn (k : ℕ) (D : Set E) (f : E → F) : Prop :=
  ∃ S : Finset (Fin k → E),
    (∀ s ∈ S, AffineIndependent ℝ s) ∧
    (⋃ s ∈ S, convexHull ℝ (range s)) = D ∧
    ∀ s ∈ S, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (range s))


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.affine_left_inverse_on_hull, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:24-34, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
lemma affine_left_inverse_on_hull {ι : Type*} [Fintype ι] {s : ι → E}
    (hs : AffineIndependent ℝ s) (A : E →ᵃ[ℝ] F)
    (hA : InjOn A (convexHull ℝ (range s))) :
    ∃ B : F →ᵃ[ℝ] E, ∀ x ∈ convexHull ℝ (range s), B (A x) = x := by
  have hAs := Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine.affineIndependent_image_of_injOn hs A hA
  obtain ⟨B, hB⟩ := Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.Interpolation.exists_affine_interpolant hAs s
  refine ⟨B, ?_⟩
  have heq : EqOn (B.comp A) (AffineMap.id ℝ E) (range s) := by
    rintro _ ⟨i, rfl⟩
    exact hB i
  exact fun x hx => AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hx)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

section
open Set
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
namespace PiecewiseAffineOn
variable {k : ℕ} {D : Set E} {f : E → F}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn.congr, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:40-48, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] | namespace PiecewiseAffineOn | variable {k : ℕ} {D : Set E} {f : E → F}
lemma congr (hf : PiecewiseAffineOn k D f) {g : E → F} (h : EqOn g f D) :
    PiecewiseAffineOn k D g := by
  obtain ⟨S, hS, hcover, hA⟩ := hf
  refine ⟨S, hS, hcover, ?_⟩
  intro s hs
  obtain ⟨A, he⟩ := hA s hs
  refine ⟨A, fun x hx => (h ?_).trans (he hx)⟩
  rw [← hcover]
  exact mem_iUnion₂.mpr ⟨s, hs, hx⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn.continuousOn, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:50-53, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] | namespace PiecewiseAffineOn | variable {k : ℕ} {D : Set E} {f : E → F}
lemma continuousOn (hf : PiecewiseAffineOn k D f) : ContinuousOn f D := by
  obtain ⟨S, hS, hcover, hA⟩ := hf
  rw [← hcover]
  exact Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine.continuousOn_finite_affine_cover S f hA


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn.comp_affine, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:55-61, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] | namespace PiecewiseAffineOn | variable {k : ℕ} {D : Set E} {f : E → F}
lemma comp_affine (hf : PiecewiseAffineOn k D f) (A : F →ᵃ[ℝ] G) :
    PiecewiseAffineOn k D (A ∘ f) := by
  obtain ⟨S, hS, hcover, hA⟩ := hf
  refine ⟨S, hS, hcover, ?_⟩
  intro s hs
  obtain ⟨B, he⟩ := hA s hs
  exact ⟨A.comp B, fun x hx => congrArg A (he hx)⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn.inverse, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:63-102, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] | namespace PiecewiseAffineOn | variable {k : ℕ} {D : Set E} {f : E → F}
lemma inverse {g : F → E} (hf : PiecewiseAffineOn k D f) (hinj : InjOn f D)
    (hg : ∀ x ∈ D, g (f x) = x) : PiecewiseAffineOn k (f '' D) g := by
  classical
  obtain ⟨S, hS, hcover, hA⟩ := hf
  have hsub (s : Fin k → E) (hs : s ∈ S) : convexHull ℝ (range s) ⊆ D := by
    rw [← hcover]
    exact fun x hx => mem_iUnion₂.mpr ⟨s, hs, hx⟩
  have himage (s : Fin k → E) (hs : s ∈ S) :
      f '' convexHull ℝ (range s) = convexHull ℝ (range (f ∘ s)) := by
    obtain ⟨A, he⟩ := hA s hs
    exact Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine.image_hull_of_eqOn A he
  refine ⟨S.image (fun s => f ∘ s), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨A, he⟩ := hA s hs
    have hv : f ∘ s = A ∘ s := funext fun i => he (subset_convexHull ℝ _ (mem_range_self i))
    rw [hv]
    apply Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine.affineIndependent_image_of_injOn (hS s hs)
    intro x hx y hy hxy
    exact hinj (hsub s hs hx) (hsub s hs hy) ((he hx).trans (hxy.trans (he hy).symm))
  · rw [← hcover, image_iUnion]
    ext y
    simp only [mem_iUnion, Finset.mem_image, exists_prop, image_iUnion]
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, hy⟩
      exact ⟨s, hs, (himage s hs).symm ▸ hy⟩
    · rintro ⟨s, hs, hy⟩
      exact ⟨f ∘ s, ⟨s, hs, rfl⟩, (himage s hs) ▸ hy⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨A, he⟩ := hA s hs
    have hAi : InjOn A (convexHull ℝ (range s)) := by
      intro x hx y hy hxy
      exact hinj (hsub s hs hx) (hsub s hs hy) ((he hx).trans (hxy.trans (he hy).symm))
    obtain ⟨B, hB⟩ := affine_left_inverse_on_hull (hS s hs) A hAi
    refine ⟨B, ?_⟩
    intro y hy
    rw [← himage s hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hg x (hsub s hs hx), he hx, hB x hx]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PiecewiseAffineOn.finite_union, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/AffinePieces.lean:104-124, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] | namespace PiecewiseAffineOn | variable {k : ℕ} {D : Set E} {f : E → F}
lemma finite_union {ι : Type*} [Fintype ι] (D : ι → Set E) {f : E → F}
    (h : ∀ i, PiecewiseAffineOn k (D i) f) :
    PiecewiseAffineOn k (⋃ i, D i) f := by
  classical
  choose S hS hcover hA using h
  refine ⟨Finset.univ.biUnion S, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, his⟩ := Finset.mem_biUnion.mp hs
    exact hS i s his
  · ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, ⟨i, hs⟩, hx⟩
      exact ⟨i, (hcover i) ▸ mem_iUnion₂.mpr ⟨s, hs, hx⟩⟩
    · rintro ⟨i, hx⟩
      rw [← hcover i] at hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      exact ⟨s, ⟨i, hs⟩, hxs⟩
  · intro s hs
    obtain ⟨i, _, his⟩ := Finset.mem_biUnion.mp hs
    exact hA i s his

end PiecewiseAffineOn
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
