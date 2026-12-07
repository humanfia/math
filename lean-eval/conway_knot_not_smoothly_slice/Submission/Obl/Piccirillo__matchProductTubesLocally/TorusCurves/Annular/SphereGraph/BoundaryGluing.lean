-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/BoundaryGluing.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.FiniteGluing

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.restrict_subset_homeomorph, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/BoundaryGluing.lean:7-25, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set
/-- Restrict a homeomorphism of subsets, avoiding nested subtype coordinates. -/
def restrict_subset_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S A : Set X} {T B : Set Y} (e : S ≃ₜ T) (hA : A ⊆ S) (hB : B ⊆ T)
    (h : ∀ x : S, (x : X) ∈ A ↔ (e x : Y) ∈ B) : A ≃ₜ B where
  toFun x := ⟨e ⟨x, hA x.property⟩, (h _).mp x.property⟩
  invFun y := ⟨e.symm ⟨y, hB y.property⟩,
    (h _).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x, hA x.property⟩) : X) = x
    simp
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y, hB y.property⟩) : Y) = y
    simp
  continuous_toFun :=
    (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.glue_cells_on_boundary, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/BoundaryGluing.lean:27-70, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set
/-- Gluing cells whose overlaps lie in their boundaries. A single boundary
homeomorphism controls both the forward and inverse overlap identifications. -/
theorem glue_cells_on_boundary {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite ι]
    (S : ι → Set X) (T : ι → Set Y) (B : ι → Set X) (D : ι → Set Y)
    (hS : ∀ i, IsCompact (S i)) (hBS : ∀ i, B i ⊆ S i)
    (hSm : ∀ i j, i ≠ j → S i ∩ S j ⊆ B i ∩ B j)
    (hTm : ∀ i j, i ≠ j → T i ∩ T j ⊆ D i ∩ D j)
    (b : (⋃ i, B i) ≃ₜ (⋃ i, D i))
    (hb : ∀ i (x : ⋃ i, B i), (x : X) ∈ B i ↔ (b x : Y) ∈ D i)
    (e : ∀ i, S i ≃ₜ T i)
    (he : ∀ i x (hx : x ∈ B i),
      (e i ⟨x, hBS i hx⟩ : Y) = b ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩) :
    ∃ E : (⋃ i, S i) ≃ₜ (⋃ i, T i),
      ∀ i (x : S i), (E ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : Y) = e i x := by
  apply glue_finite_homeomorphs S T hS e
  · intro i j x hi hj
    by_cases hij : i = j
    · subst j
      rfl
    obtain ⟨hbi, hbj⟩ := hSm i j hij ⟨hi, hj⟩
    rw [he i x hbi, he j x hbj]
  · intro i j y hi hj
    by_cases hij : i = j
    · subst j
      rfl
    obtain ⟨hdi, hdj⟩ := hTm i j hij ⟨hi, hj⟩
    let y' : ⋃ i, D i := ⟨y, mem_iUnion.mpr ⟨i, hdi⟩⟩
    let x := b.symm y'
    have hbi : (x : X) ∈ B i := (hb i x).mpr (by
      dsimp only [x]
      simpa only [b.apply_symm_apply] using hdi)
    have hbj : (x : X) ∈ B j := (hb j x).mpr (by
      dsimp only [x]
      simpa only [b.apply_symm_apply] using hdj)
    have hei : e i ⟨x, hBS i hbi⟩ = ⟨y, hi⟩ := by
      apply Subtype.ext
      rw [he i x hbi]
      exact congrArg Subtype.val (b.apply_symm_apply y')
    have hej : e j ⟨x, hBS j hbj⟩ = ⟨y, hj⟩ := by
      apply Subtype.ext
      rw [he j x hbj]
      exact congrArg Subtype.val (b.apply_symm_apply y')
    rw [← hei, ← hej, (e i).symm_apply_apply, (e j).symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.homeomorph_mem_iff_of_restriction, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/BoundaryGluing.lean:72-89, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set
/-- Agreement with a homeomorphism of smaller subsets characterizes membership
in those subsets in both directions. -/
theorem homeomorph_mem_iff_of_restriction {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S A : Set X} {T B : Set Y} (e : S ≃ₜ T) (b : A ≃ₜ B)
    (hA : A ⊆ S)
    (he : ∀ x : A, (e ⟨x, hA x.property⟩ : Y) = b x) (x : S) :
    (x : X) ∈ A ↔ (e x : Y) ∈ B := by
  constructor
  · intro hx
    rw [he ⟨x, hx⟩]
    exact (b ⟨x, hx⟩).property
  · intro hx
    obtain ⟨z, hz⟩ := b.surjective ⟨e x, hx⟩
    have heq : e ⟨z, hA z.property⟩ = e x :=
      Subtype.ext ((he z).trans (congrArg Subtype.val hz))
    have hzx : (z : X) = x := congrArg Subtype.val (e.injective heq)
    exact hzx ▸ z.property

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

