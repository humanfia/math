import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyGoodModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (two_sided_power_section)
open AlgebraicGeometry CategoryTheory Limits MonObj GrpObj Kummer
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Lib.GeometricDivisors
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  (A B : AbelianScheme (Spec (.of R))) (f : A.group.X ⟶ B.group.X) [IsMonHom f]
  [AlgebraicGeometry.IsFinite f.left] [Surjective f.left]
set_option backward.isDefEq.respectTransparency false in
/-- Positive multiplication factors through any integral isogeny of abelian
schemes over a characteristic-zero DVR, in both directions. -/
theorem integral_power_section :
    ∃ n : ℕ, 0 < n ∧ ∃ g : B.group.X ⟶ A.group.X, IsMonHom g ∧
      f ≫ g = (𝟙 A.group.X : A.group.X ⟶ A.group.X)^n ∧
      g ≫ f = (𝟙 B.group.X : B.group.X ⟶ B.group.X)^n := by
  let K := FractionRing R
  let i := (test R K).hom
  let F := generic (R := R) K
  let Aₖ := baseChange i A
  let Bₖ := baseChange i B
  let q : Aₖ.group ⟶ Bₖ.group := F.mapGrp.map (Grp.homMk f)
  have sq := (base_change_square i f).flip
  have : AlgebraicGeometry.IsFinite q.hom.hom.left :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.IsFinite f.left)
  have : Surjective q.hom.hom.left :=
    MorphismProperty.of_isPullback sq (inferInstance : Surjective f.left)
  obtain ⟨n, hn, s, ht, hu⟩ := two_sided_power_section Aₖ Bₖ q
  obtain ⟨g, hg, he⟩ := extend_abelian_hom_over_dvr R K B A s.hom.hom
  have := A.proper
  have := B.proper
  have := A.smooth
  have := B.smooth
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  refine ⟨n, hn, g, hg, ?_, ?_⟩
  · apply base_change_hom_injective i
    change F.map (f ≫ g) = F.map ((𝟙 A.group.X)^n)
    rw [F.map_comp, he, show F.map f ≫ s.hom.hom = _ from hu]
    exact (congrArg (·^n) (F.map_id _).symm).trans (F.homMonoidHom.map_pow _ n).symm
  · apply base_change_hom_injective i
    change F.map (g ≫ f) = F.map ((𝟙 B.group.X)^n)
    rw [F.map_comp, he, show s.hom.hom ≫ F.map f = _ from ht]
    exact (congrArg (·^n) (F.map_id _).symm).trans (F.homMonoidHom.map_pow _ n).symm
/-- Isogenies on integral first-order points have trivial kernel. -/
theorem integral_tangent_injective : Function.Injective (mapJets R f) := by
  obtain ⟨n, hn, g, hg, he, _⟩ := integral_power_section A B f
  intro x y hxy
  apply pow_injective A.group.X n (Nat.cast_ne_zero.mpr hn.ne')
  apply Subtype.ext
  have eq := congrArg (fun t : jets B.group.X R ↦ t.val ≫ g) hxy
  change (x.val ≫ f) ≫ g = (y.val ≫ f) ≫ g at eq
  change x.val ^ n = y.val ^ n
  simpa only [Category.assoc, he, comp_pow, Category.comp_id] using eq
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
