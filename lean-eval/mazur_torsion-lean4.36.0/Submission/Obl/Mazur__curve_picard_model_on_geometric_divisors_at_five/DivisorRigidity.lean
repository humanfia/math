import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} {e f : Frames X}
def Generates (s : sections e ⊤) : Prop :=
  ∀ t : sections e ⊤, ∃ b : Γ(X,⊤), b • s = t
private theorem stalk_le_of_generates (s : sections e⁻¹ ⊤) (t : sections f⁻¹ ⊤)
    (hs : Generates s) (he : QuotientGroup.mk e = (QuotientGroup.mk f : Picard.Group X))
    (x : X) : stalkIdeal (ideal t) x ≤ stalkIdeal (ideal s) x := by
  have he' : QuotientGroup.mk e⁻¹ = (QuotientGroup.mk f⁻¹ : Picard.Group X) :=
    congrArg Inv.inv he
  obtain ⟨d,hd⟩ := QuotientGroup.eq_iff_div_mem.mp he'
  have hd' : FrameDescent.Identifies ⊤ e⁻¹.val f⁻¹.val d := fun y _ => hd y
  let v : sections e⁻¹ ⊤ := ⟨_,change_mem hd' t.prop⟩
  obtain ⟨b,hb⟩ := hs v
  have h := congrArg (fun z : sections e⁻¹ ⊤ => z.val ⟨x,trivial⟩) hb
  change germs ⊤ b ⟨x,trivial⟩ * s.val ⟨x,trivial⟩ = (d x).val * t.val ⟨x,trivial⟩ at h
  rw [stalk_span,stalk_span,Ideal.span_singleton_le_iff_mem]
  apply (Ideal.unit_mul_mem_iff_mem _ (d x).isUnit).mp
  rw [← h]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
theorem ideal_eq_of_generates (s : sections e⁻¹ ⊤) (t : sections f⁻¹ ⊤)
    (hs : Generates s) (ht : Generates t)
    (he : QuotientGroup.mk e = (QuotientGroup.mk f : Picard.Group X)) : ideal s = ideal t := by
  apply stalk_ext
  exact fun x => le_antisymm (stalk_le_of_generates t s ht he.symm x) (stalk_le_of_generates s t hs he x)
def GeneratesCanonical (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I) : Prop :=
  Generates (canonicalSection (CartierIdeal.presentation I hI))
theorem eq_of_lineClass {I J : X.IdealSheafData} (hI : CartierIdeal.IsCartier I) (hJ : CartierIdeal.IsCartier J)
    (gI : GeneratesCanonical I hI) (gJ : GeneratesCanonical J hJ)
    (he : CartierIdeal.lineClass I hI = CartierIdeal.lineClass J hJ) : I = J := by
  rw [← ideal_canonical I hI, ← ideal_canonical J hJ]
  exact ideal_eq_of_generates _ _ gI gJ he
/-- Restricting the ideal line away from the divisor makes its class trivial. -/
theorem pull_lineClass_off_support (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I)
    (g : Y ⟶ X) (hg : ∀ y, g y ∉ I.support) : Picard.pull g (CartierIdeal.lineClass I hI) = 1 := by
  let E := CartierIdeal.presentation I hI
  have hu (y : Y) : IsUnit (E.generator (g y)) := by
    rw [← Ideal.span_singleton_eq_top, ← CartierIdeal.stalk_span I hI]
    exact stalkIdeal_eq_top (hg y)
  have hu' (y : Y) : IsUnit (g.stalkMap y (E.generator (g y))) := (hu y).map (g.stalkMap y).hom
  let P := E.pull g (fun y => (hu' y).isRegular.left)
  let F : CartierIdeal.Presentation Y :=
    ⟨fun _ => 1, fun _ => isRegular_one.left, fun _ => ⊤, fun _ => trivial,
     fun _ => 1, fun _ => 1, fun _ _ _ => by simp⟩
  change P.lineClass = QuotientGroup.mk F.frames
  apply P.lineClass_eq F
  intro y
  exact (Ideal.span_singleton_eq_top.mpr (hu' y)).trans (Ideal.span_singleton_eq_top.mpr isUnit_one).symm
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
