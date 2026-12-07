import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Face

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles Matrix
open scoped Classical
noncomputable section
variable {E : Type} [Finite E] {D : GradedMatrix E}

namespace GradedMatrix
abbrev Block (D : GradedMatrix E) (P : E → Prop) (h : ℤ) := {a // D.InGrade P h a}

local instance (P : E → Prop) (h : ℤ) : Fintype (D.Block P h) := Fintype.ofFinite _

def mat (D : GradedMatrix E) (P : E → Prop) (h k : ℤ) : Matrix (D.Block P k) (D.Block P h) ℚ :=
  fun z a => D.entry a.val z.val

theorem minor_rank {P : E → Prop} {h k : ℤ} {I : Type} [Fintype I] [DecidableEq I]
    (m : D.Minor P h I) (hk : h+1=k) : Fintype.card I ≤ (D.mat P h k).rank := by
  let a (i : I) : D.Block P h := ⟨_,m.src_mem i⟩
  let z (i : I) : D.Block P k := ⟨_,hk ▸ m.dst_mem i⟩
  have hn : ((D.mat P h k).submatrix z a).det ≠ 0 := m.nonsingular
  rw [← Matrix.rank_of_det_ne_zero hn]
  apply Matrix.rank_submatrix_le

theorem exact_of_enough {P : E → Prop} (h : D.Enough P)
    (sq : D.mat P 0 1 * D.mat P (-1) 0 = 0) (x : D.Block P 0 → ℚ)
    (hx : (D.mat P 0 1).mulVec x = 0) : ∃ y, (D.mat P (-1) 0).mulVec y = x := by
  let A := D.mat P (-1) 0
  let B := D.mat P 0 1
  obtain ⟨I,J,fi,fj,di,dj,⟨s⟩,⟨t⟩,count⟩ := h
  have hr : Fintype.card I ≤ A.rank := minor_rank s (by decide)
  have hs : Fintype.card J ≤ B.rank := minor_rank t (by decide)
  have le : A.mulVecLin.range ≤ B.mulVecLin.ker := by
    rintro _ ⟨v,rfl⟩
    change B.mulVec (A.mulVec v) = 0
    simp [Matrix.mulVec_mulVec,show B*A=0 from sq]
  have eq : A.mulVecLin.range = B.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_le le
    have hn := B.mulVecLin.finrank_range_add_finrank_ker
    change B.rank + _ = _ at hn
    rw [Module.finrank_fintype_fun_eq_card] at hn
    rw [← Nat.card_eq_fintype_card] at hn
    change Nat.card (D.Block P 0) ≤ _ at count
    change _ ≤ A.rank
    omega
  exact (eq.symm ▸ (show x ∈ B.mulVecLin.ker from hx) : x ∈ A.mulVecLin.range)

end GradedMatrix

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
variable {b : KnotBraid}

local instance (P : Enhancement b → Prop) (h : ℤ) : Fintype ((cube b).Block P h) := Fintype.ofFinite _

theorem zeroFaceSquare (i j : Crossing b) (P : Enhancement b → Prop)
    (part : ∀ a, P a ↔ a.1 i = false ∧ a.1 j = false) :
    (cube b).mat P 0 1 * (cube b).mat P (-1) 0 = 0 := by
  classical
  ext z a
  let B := (cube b).InGrade P 0
  let : Fintype (Enhancement b) := Fintype.ofFinite _
  have H := sum_coefficient_comp b a.val z.val
  have sumEq (f g : Fintype (Enhancement b)) :
      (∑ x ∈ @Finset.univ _ f, coefficient x z.val * coefficient a.val x) =
      ∑ x ∈ @Finset.univ _ g, coefficient x z.val * coefficient a.val x := by rw [Subsingleton.elim f g]
  have H' : ∑ x : Enhancement b, coefficient x z.val * coefficient a.val x = 0 := (sumEq _ _).trans H
  have hout (x : {x // ¬B x}) : coefficient x.val z.val * coefficient a.val x.val = 0 := by
    by_contra hn
    obtain ⟨h₂,h₁⟩ := mul_ne_zero_iff.mp hn
    have hh := homDegree_of_coefficient_ne_zero h₁
    have hq₁ := quantumDegree_of_coefficient_ne_zero h₁
    have hq₂ := quantumDegree_of_coefficient_ne_zero h₂
    have qa : quantumDegree a.val = 1 := a.property.2.2
    have qz : quantumDegree z.val = 1 := z.property.2.2
    have ha : homDegree a.val = -1 := a.property.2.1
    obtain ⟨zi,zj⟩ := (part _).mp z.property.1
    apply x.property
    refine ⟨(part _).mpr ⟨?_,?_⟩,by change homDegree x.val = 0; omega,by change quantumDegree x.val = 1; omega⟩
    · cases hi : x.val.1 i <;> first | rfl | exact (h₂ (Face.noBack hi zi)).elim
    · cases hj : x.val.1 j <;> first | rfl | exact (h₂ (Face.noBack hj zj)).elim
  have hs := Fintype.sum_subtype_add_sum_subtype B (fun x => coefficient x z.val * coefficient a.val x)
  have hz := hs.trans H'
  simp only [hout, Finset.sum_const_zero, add_zero] at hz
  change (∑ x ∈ @Finset.univ {x // B x} (Fintype.ofFinite _), coefficient x.val z.val * coefficient a.val x.val) = 0
  convert hz using 2
  congr 1
  apply Subsingleton.elim

end
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
