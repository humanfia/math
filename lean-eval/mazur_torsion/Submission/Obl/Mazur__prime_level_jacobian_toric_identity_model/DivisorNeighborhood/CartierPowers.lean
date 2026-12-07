import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
universe u
variable {X : Scheme.{u}}
theorem stalkIdeal_pow (I : X.IdealSheafData) (n : ℕ) (x : X) :
    stalkIdeal (I^n) x = (stalkIdeal I x)^n := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [stalkIdeal_fromSpec _ hU hx,stalkIdeal_fromSpec I hU hx,
    SectionIdeal.affine_ideal (I^n) ⟨U,hU⟩, SectionIdeal.affine_ideal I ⟨U,hU⟩,← Ideal.map_pow]
  rfl
def powerPresentation (E : CartierIdeal.Presentation X) (n : ℕ) : CartierIdeal.Presentation X where
  generator x := E.generator x ^ n
  regular x := (E.regular x).pow n
  U := E.U
  mem := E.mem
  sectionAt x := E.sectionAt x ^ n
  frame x := E.frame x ^ n
  equation x y hy := by
    change E.generator y ^ n * (E.frame x y).val ^ n = (X.presheaf.germ _ y hy).hom (E.sectionAt x ^ n)
    rw [← mul_pow,E.equation x y hy,map_pow]
theorem isCartier_pow (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I) (n : ℕ) :
    CartierIdeal.IsCartier (I^n) := by
  constructor
  · intro x
    obtain ⟨U,hx,s,hs⟩ := hI.1 x
    exact ⟨U,hx,s^n,fun y hy ↦ by rw [stalkIdeal_pow,hs y hy,Ideal.span_singleton_pow]; congr 2; exact (map_pow _ s n).symm⟩
  · intro x
    obtain ⟨g,hr,hg⟩ := hI.2 x
    exact ⟨g^n,hr.pow n,by rw [stalkIdeal_pow,hg,Ideal.span_singleton_pow]⟩
theorem lineClass_pow (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I) (n : ℕ) :
    CartierIdeal.lineClass (I^n) (isCartier_pow I hI n) = (CartierIdeal.lineClass I hI)^n := by
  let E := CartierIdeal.presentation I hI
  let F := CartierIdeal.presentation (I^n) (isCartier_pow I hI n)
  change F.lineClass = _
  have he := F.lineClass_eq (powerPresentation E n) (fun x ↦ by
    change Ideal.span {F.generator x} = Ideal.span {E.generator x^n}
    rw [← Ideal.span_singleton_pow,← CartierIdeal.stalk_span I hI,← stalkIdeal_pow]
    exact (CartierIdeal.stalk_span (I^n) _ x).symm)
  exact he.trans rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
