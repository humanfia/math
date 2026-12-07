import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
universe u
noncomputable section
variable {k : Type u} [Field k]
private theorem trunc_reversed (q : k[X]) :
    trunc (invert q.toLaurent) = Polynomial.C (q.coeff 0) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg,coeff_add]
  | monomial i a =>
    rw [Polynomial.toLaurent_C_mul_T,map_mul,invert_C,invert_T,trunc_C_mul_T]
    cases i with
    | zero => simp
    | succ i => simp [coeff_monomial]; omega
theorem simultaneous_polynomial {f g : k[X]} (h : invert f.toLaurent = g.toLaurent) :
    ∃ a : k, f = Polynomial.C a ∧ g = Polynomial.C a := by
  have H : Polynomial.C (f.coeff 0) = g := (trunc_reversed _).symm.trans
    ((congrArg trunc h).trans (Polynomial.trunc_toLaurent _))
  refine ⟨_,Polynomial.toLaurent_injective (invert.injective ?_),H.symm⟩
  rw [h,← H,Polynomial.toLaurent_C,invert_C]
private theorem laurent_decomposition (w : k[T;T⁻¹]) :
    ∃ f g : k[X], invert f.toLaurent - g.toLaurent = w := by
  induction w using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨f,g,rfl⟩ := ha
    obtain ⟨f',g',rfl⟩ := hb
    exact ⟨f+f',g+g',by simp only [map_add]; abel⟩
  | C_mul_T n a =>
    obtain ⟨i,rfl|rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨0,-Polynomial.monomial i a,by simp [Polynomial.toLaurent_C_mul_T]⟩
    · exact ⟨Polynomial.monomial i a,0,by simp [Polynomial.toLaurent_C_mul_T]⟩
abbrev normalDiff (k : Type u) [Field k] : ((k[X] × k[X]) × (k[X] × k[X])) →ₗ[k]
    (k[T;T⁻¹] × k[T;T⁻¹]) :=
  let a := (invert.toLinearEquiv.toLinearMap.comp (Polynomial.toLaurentAlg (R := k)).toLinearMap)
  let b := (Polynomial.toLaurentAlg (R := k)).toLinearMap
  ((a.prodMap a).coprod (-(b.prodMap b))).copy
    (fun z ↦ (invert z.1.1.toLaurent - z.2.1.toLaurent,invert z.1.2.toLaurent - z.2.2.toLaurent)) (by
      funext z
      exact Prod.ext (sub_eq_add_neg ..) (sub_eq_add_neg ..))
theorem normalDiff_apply (a b : k[X] × k[X]) :
    normalDiff k (a,b) = (invert a.1.toLaurent-b.1.toLaurent,invert a.2.toLaurent-b.2.toLaurent) := by
  rfl
theorem normal_complex : Function.Surjective (normalDiff k) ∧
    Nonempty ((k × k) ≃ₗ[k] (normalDiff k).ker) := by
  let d := normalDiff k
  have hs : Function.Surjective d := by
    rintro ⟨u,v⟩
    obtain ⟨a,b,hu⟩ := laurent_decomposition u
    obtain ⟨c,e,hv⟩ := laurent_decomposition v
    exact ⟨((a,c),(b,e)),Prod.ext hu hv⟩
  let c := Algebra.linearMap k k[X]
  let b := c.prodMap c
  let diag := b.prod b
  have hk : ∀ z, diag z ∈ d.ker := fun z ↦ by
    rw [LinearMap.mem_ker]
    apply Prod.ext
    all_goals change invert (Polynomial.C _).toLaurent - (Polynomial.C _).toLaurent = _
    all_goals rw [Polynomial.toLaurent_C,invert_C,sub_self]; rfl
  let l := diag.codRestrict d.ker hk
  have hinj : Function.Injective l := fun x y h ↦ Prod.ext
    (Polynomial.C_injective (congrArg (fun z : d.ker ↦ z.val.1.1) h))
    (Polynomial.C_injective (congrArg (fun z : d.ker ↦ z.val.1.2) h))
  have hsur : Function.Surjective l := by
    rintro ⟨⟨⟨a,b⟩,⟨c,e⟩⟩,h⟩
    obtain ⟨v,rfl,rfl⟩ := simultaneous_polynomial (sub_eq_zero.mp (congrArg Prod.fst (LinearMap.mem_ker.mp h)))
    obtain ⟨w,rfl,rfl⟩ := simultaneous_polynomial (sub_eq_zero.mp (congrArg Prod.snd (LinearMap.mem_ker.mp h)))
    exact ⟨(v,w),rfl⟩
  let e := LinearEquiv.ofBijective l ⟨hinj,hsur⟩
  exact ⟨hs, ⟨e⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
