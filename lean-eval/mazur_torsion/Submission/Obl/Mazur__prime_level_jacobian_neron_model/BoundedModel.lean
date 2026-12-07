import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SmoothTest
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.TranslatedCharts
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SmoothLocus
import Submission.Lib.EisensteinWeakDescent.FieldKernel
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory CartesianMonoidalCategory IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- The pointwise exponent of restriction to the generic point also works after
precomposing any generic morphism with an integral test section. -/
private theorem section_power {S T : Scheme} (i : T ⟶ S) {X G : Over S} [GrpObj G] (n : ℕ)
    (h : ∀ x : Over.mk i ⟶ G, ∃ b : 𝟙_ (Over S) ⟶ G, toUnit (Over.mk i) ≫ b = x ^ n)
    (q : (Over.pullback i).obj X ⟶ (Over.pullback i).obj G) (s : 𝟙_ (Over S) ⟶ X) :
    ∃ b : 𝟙_ (Over S) ⟶ G, (Over.pullback i).map s ≫ q ^ n = (Over.pullback i).map b := by
  let F := Over.pullback i
  let ε := Functor.LaxMonoidal.ε F
  let E := Lib.EisensteinWeakDescent.FieldKernel.fiberEquiv i G
  let y := ε ≫ F.map s ≫ q
  obtain ⟨b,hb⟩ := h (E.symm y)
  have hε : ε.left ≫ pullback.fst (𝟙 S) i = i := by
    change (Functor.LaxMonoidal.ε (Over.pullback i)).left ≫ _ = _
    rw [Over.ε_pullback_left, ← Category.comp_id (pullback.fst (𝟙 S) i), pullback.condition,
      IsIso.inv_hom_id_assoc]
  have hres : E.symm (ε ≫ F.map b) = toUnit (Over.mk i) ≫ b := by
    apply Over.OverMorphism.ext
    change (ε.left ≫ (F.map b).left) ≫ pullback.fst G.hom i = i ≫ b.left
    rw [Category.assoc, (base_change_square i b).w, ← Category.assoc]
    exact congrArg (· ≫ b.left) hε
  refine ⟨b, (cancel_epi ε).mp ?_⟩
  apply E.symm.injective
  rw [hres, hb, ← map_pow, ← comp_pow, ← comp_pow]
/-- A single power taking every generic point into the integral group suffices
to construct the full Néron model, provided the power map is quasi-finite. -/
theorem model_of_bounded_sections {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (A : AbelianScheme (Spec (.of ℚ))) (G : Grp (Over (Spec (.of R))))
    [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [IsCommMonObj G.X]
    (mark : (genericFiber (B := R) K).mapGrp.obj G ≅ (genericFiber (B := ℚ) K).mapGrp.obj A.group)
    [IsIntegral ((genericFiber (B := R) K).obj G.X).left]
    (n : ℕ) [LocallyQuasiFinite ((𝟙 G.X : G.X ⟶ G.X) ^ n).left]
    [IsFinite ((genericFiber (B := R) K).map ((𝟙 G.X : G.X ⟶ G.X) ^ n)).left]
    (h : ∀ x : Over.mk (genericPointMap R K) ⟶ G.X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ G.X,
      toUnit (Over.mk (genericPointMap R K)) ≫ b = x ^ n) : Nonempty (Model R K A) := by
  let i := genericPointMap R K
  let F := Over.pullback i
  let m := (𝟙 G.X : G.X ⟶ G.X) ^ n
  have : Smooth (F.obj G.X).hom := inferInstanceAs (Smooth (pullback.snd G.X.hom i))
  obtain ⟨Z, v, e, hv, _, hn, he⟩ := exists_finite_cover_model G.X (F.obj G.X) (F.map m)
  have : IsSeparated Z.hom := v.w ▸ inferInstanceAs (IsSeparated (v.left ≫ G.X.hom))
  have : QuasiCompact Z.hom := v.w ▸ inferInstanceAs (QuasiCompact (v.left ≫ G.X.hom))
  have : LocallyOfFiniteType Z.hom := v.w ▸ inferInstanceAs (LocallyOfFiniteType (v.left ≫ G.X.hom))
  apply model_of_smooth_locus A Z (e.symm ≪≫ (Grp.forget _).mapIso mark)
  · intro W hw a
    let q := a ≫ e.inv
    obtain ⟨b, hb⟩ := extend_of_sections R K W G.X (q ^ n) (section_power i n h q)
    have hpow : F.map m = (𝟙 (F.obj G.X)) ^ n :=
      (map_pow F.homMonoidHom (𝟙 G.X) n).trans (congrArg (· ^ n) (F.map_id _))
    have eq : a ≫ F.map v = F.map b := by
      rw [show F.map v = e.inv ≫ F.map m from by rw [← he, Iso.inv_hom_id_assoc]]
      rw [← Category.assoc, hpow, comp_pow, Category.comp_id]
      exact hb.symm
    obtain ⟨f, hf, -⟩ := extend_generic_lift v b a eq
    exact ⟨f, hf⟩
  · intro s
    obtain ⟨j, hj, _, hs⟩ := translated_chart K n v e he s
    have : Smooth (j.left ≫ Z.hom) := j.w ▸ ‹Smooth G.X.hom›
    rw [← hs]
    change (1 : 𝟙_ _ ⟶ G.X).left (closedPoint R) ∈ j.left ⁻¹ᵁ Z.hom.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
