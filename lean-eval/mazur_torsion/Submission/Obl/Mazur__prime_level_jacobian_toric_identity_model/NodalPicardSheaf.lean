import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GaloisSheaf
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open TotalPresheaf
noncomputable section
universe u
variable {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 S) ⟶ C) (D : FiberCondition C)
/-- Every test scheme has precisely the functions pulled back from that test. -/
def UniversallyScalar (C : Over S) := ∀ T : Over S,
  Mazur__abelian_hom_connected_finite_factor.IsoOnSections (PicardDescent.proj C T)
variable (scalar : UniversallyScalar C)
include scalar in
theorem isSheaf : Presheaf.IsSheaf Scheme.zariskiTopology (presheaf c D) := by
  classical
  rw [isSheaf_iff_isSheaf_of_type, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro Y P hP s hs
  obtain ⟨(𝒰 : Y.OpenCover), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hP
  let F := relFunctor c D
  let a (i : 𝒰.I₀) : Element F (𝒰.X i) := s (𝒰.f i) (.mk i)
  have compatible (i k : 𝒰.I₀) {B : Scheme} (f : B ⟶ 𝒰.X i) (g : B ⟶ 𝒰.X k)
      (h : f ≫ 𝒰.f i = g ≫ 𝒰.f k) : restrict F f (a i) = restrict F g (a k) :=
    hs f g (.mk i) (.mk k) h
  let t : Y ⟶ S := 𝒰.glueMorphisms (fun i => (a i).base)
    (fun i k => congrArg Element.base (compatible i k _ _ pullback.condition))
  have ht (i) : 𝒰.f i ≫ t = (a i).base := 𝒰.ι_glueMorphisms ..
  let T := Over.mk t
  let V (i) := Over.mk (𝒰.f i ≫ t)
  let j (i) : V i ⟶ T := Over.homMk (𝒰.f i)
  have openJ (i : 𝒰.I₀) : IsOpenImmersion (j i).left := inferInstanceAs (IsOpenImmersion (𝒰.f i))
  have cover (x : Y) : ∃ i, x ∈ (j i).left.opensRange := ⟨𝒰.idx x, 𝒰.covers x⟩
  have hp := scalar T
  let L (i) : classes c D (V i) := ofBase F (a i) (ht i).symm
  have hL (i) : element F (V i) (L i) = a i := element_ofBase F _ _
  have cmp (i k) (B : Over (S)) (f : B ⟶ V i) (g : B ⟶ V k)
      (h : f ≫ j i = g ≫ j k) : pull c D f (L i) = pull c D g (L k) := by
    apply element_inj F B
    change element F B (F.map f.op (L i)) = element F B (F.map g.op (L k))
    rw [← restrict_element, ← restrict_element, hL, hL]
    exact compatible i k _ _ (congrArg Over.Hom.left h)
  obtain ⟨M, hm, unique⟩ := glue c D j cover hp L cmp
  refine ⟨element F T M, ?_, ?_⟩
  · rintro _ _ ⟨i⟩
    change restrict F (j i).left (element F T M) = a i
    exact (restrict_element F (j i) M).trans ((congrArg (element F (V i)) (hm i)).trans (hL i))
  · intro z hz
    have hbase : z.base = t := 𝒰.hom_ext _ _ fun i =>
      (congrArg Element.base (hz (𝒰.f i) (.mk i))).trans (ht i).symm
    let N : classes c D T := ofBase F z hbase
    have hN : element F T N = z := element_ofBase F _ _
    rw [← hN]
    apply congrArg (element F T)
    refine unique N fun i => element_inj F (V i) ?_
    change element F (V i) (F.map (j i).op N) = _
    rw [← restrict_element, hN, hL]
    exact hz (𝒰.f i) (.mk i)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
