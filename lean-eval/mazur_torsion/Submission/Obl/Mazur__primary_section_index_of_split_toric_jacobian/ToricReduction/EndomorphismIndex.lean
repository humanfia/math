-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, EndomorphismIndex.
import Submission.Lib.EisensteinWeakDescent.IsogenyIndices
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.EndomorphismIndex
noncomputable section
variable {G C : Type*} [Group G] [Group C]
variable (r : G →* C) (f : G →* G) (g : C →* C) (sq : ∀ x, r (f x) = g (r x))
/-- The endomorphism induced on the kernel of the quotient map. -/
def onKernel : r.ker →* r.ker :=
  (f.comp r.ker.subtype).codRestrict r.ker fun x => by
    change r (f x.val) = 1
    rw [sq,x.prop,map_one]
/-- When an endomorphism surjects on the invariant subgroup, its point
index is already detected on the quotient. -/
theorem index_of_surjection (hr : Function.Surjective r)
    (hs : Function.Surjective (onKernel r f g sq)) : f.range.index = g.range.index := by
  have h : f.range = g.range.comap r := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨r x,(sq x).symm⟩
    · rintro ⟨t,ht⟩
      obtain ⟨x,rfl⟩ := hr t
      have hx : y/(f x) ∈ r.ker := by
        change r _ = 1
        rw [map_div,sq,show g (r x) = r y from ht,div_self']
      obtain ⟨z,hz⟩ := hs ⟨_,hx⟩
      exact ⟨z.val*x,by rw [map_mul,show f z.val = y/f x from congrArg Subtype.val hz,div_mul_cancel]⟩
  rw [h, Subgroup.index_comap_of_surjective _ hr]
private def kerMap : f.ker →* g.ker :=
  (r.comp f.ker.subtype).codRestrict g.ker fun x => by
    change g (r x.val) = 1
    rw [← sq, x.prop, map_one]
private def kerEquiv : (kerMap r f g sq).ker ≃ (onKernel r f g sq).ker where
  toFun x := ⟨⟨x.val.val,congrArg Subtype.val x.prop⟩,Subtype.ext x.val.prop⟩
  invFun x := ⟨⟨x.val.val,congrArg Subtype.val x.prop⟩,Subtype.ext x.val.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Under this surjectivity condition the size of the whole kernel is the
product of its two graded kernel sizes. -/
theorem kernel_of_surjection (hr : Function.Surjective r)
    (hs : Function.Surjective (onKernel r f g sq)) :
    Nat.card f.ker = Nat.card (onKernel r f g sq).ker * Nat.card g.ker := by
  let t := kerMap r f g sq
  have surj : Function.Surjective t := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hr y
    have hx : f x ∈ r.ker := (sq x).trans hy
    obtain ⟨z,hz⟩ := hs ⟨_,hx⟩
    refine ⟨⟨x/z.val, ?_⟩, Subtype.ext ?_⟩
    · change f (x/z.val) = 1
      rw [map_div,show f z.val = f x from congrArg Subtype.val hz,div_self']
    · change r (x/z.val) = r x
      rw [map_div,show r z.val = 1 from z.prop,div_one]
  rw [← Subgroup.card_ker_mul_card_range t, Nat.card_congr (kerEquiv r f g sq),
    MonoidHom.range_eq_top.mpr surj, Subgroup.card_top]
/-- If the quotient is finite, its kernel and cokernel sizes cancel. -/
theorem index_times_identity_kernel [Finite C] (hr : Function.Surjective r)
    (hs : Function.Surjective (onKernel r f g sq)) :
    f.range.index * Nat.card (onKernel r f g sq).ker = Nat.card f.ker := by
  have hidx : g.range.index = Nat.card g.ker :=
    Nat.mul_right_cancel (Nat.card_pos (α := g.range))
      (g.range.index_mul_card.trans (Subgroup.card_ker_mul_card_range g).symm)
  rw [index_of_surjection r f g sq hr hs, kernel_of_surjection r f g sq hr hs,hidx,Nat.mul_comm]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.EndomorphismIndex
