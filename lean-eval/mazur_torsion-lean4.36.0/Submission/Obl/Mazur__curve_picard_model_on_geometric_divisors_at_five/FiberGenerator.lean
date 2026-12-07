import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeneratingSection
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FieldConditions
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
open AlgebraicGeometry CategoryTheory Limits FrameSections
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
private theorem exists_nonzero_image {R k M N : Type*} [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower R k N]
    (d : M →ₗ[R] N) (h : IsBaseChange k d) (hr : Module.finrank k N = 1) :
    ∃ s, d s ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := k) (M := N) (hr.symm ▸ Nat.zero_lt_one)
  obtain ⟨n,hn⟩ := exists_ne (0 : N)
  by_contra! H
  apply hn
  exact h.inductionOn n H (fun c y hy => by rw [hy,smul_zero]) (fun x y hx hy => by rw [hx,hy,zero_add])
private theorem generates_congr {Y : Scheme.{u}} {d d' : Frames Y} (he : d = d')
    {s : sections d ⊤} {t : sections d' ⊤} (hv : s.val = t.val) (hs : Generates s) :
    Generates t := by
  subst d'
  exact (Subtype.ext hv : s = t) ▸ hs
variable {R k : Type u} [CommRing R] [Field k] [Algebra R k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of k)} {f : Y ⟶ X}
    (H : IsPullback f q p (baseMap R k)) (P : PencilCover p) (e : Frames X)
include H in
theorem exists_generating_fiber (ns : ∀ x, NonspecialAt P e⁻¹ 1 x) :
    ∃ s : sections e⁻¹ ⊤, Generates (pullDual s f) := by
  let M := overSections p e⁻¹ ⊤
  let N := overSections q (pullFrames f e⁻¹) ⊤
  let := Module.compHom N (algebraMap R k)
  have : IsScalarTower R k N := IsScalarTower.of_compHom ..
  let d : M →ₗ[R] N := globalsMap H e⁻¹
  have hr : Module.finrank k N = 1 :=
    ((FieldConditions.good_at_point H P e⁻¹ 1).mpr (ns _)).2
  obtain ⟨s,hs⟩ := exists_nonzero_image d (baseChange_nonspecial H P e⁻¹ ns) hr
  have gen : Generates (d s) := by
    intro t
    obtain ⟨r,he⟩ := exists_smul_eq_of_finrank_eq_one hr hs (t : N)
    let := openScalars q (⊤ : Y.Opens)
    exact ⟨algebraMap k Γ(Y,⊤) r,he⟩
  have hi : pullFrames f e⁻¹ = (pullFrames f e)⁻¹ :=
    (LocalEquations.pullEquations f f.continuous (Picard.pullFamilies f) (Picard.regular_pull f)).map_inv _
  exact ⟨s,generates_congr hi (s := d s) rfl gen⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
