import Submission.Lib.LatticeTrace
import Submission.Lib.Velu
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.HeckeLattices
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open WeierstrassCurve WeierstrassCurve.Affine Submission.Lib.Velu
open Submission.Lib.LatticeTrace
theorem model_of_coset_abscissas {ι : Type*} [Fintype ι] [DecidableEq ι] (L M : PeriodPair)
    (H : AddSubgroup (latticeModel L).toAffine.Point) [Fintype H]
    (q : ι ≃ H) (i₀ : ι) (hq₀ : (q i₀).val = 0) (a : ι → ℂ) (ha₀ : a i₀ = 0)
    (ha : ∀ i, i ≠ i₀ → a i ∉ L.lattice)
    (hQ : ∀ i, i ≠ i₀ → ∃ y h, (q i).val = Point.some (L.weierstrassP (a i)) y h)
    (e : ι × L.lattice ≃ M.lattice) (he : ∀ i l, (e (i,l) : ℂ) = (l : ℂ) - a i) :
    model (latticeModel L) H = latticeModel M := by
  let c := ∑ P : H, coeffTerm (latticeModel L) P.val
  have hc : c = ∑ i : ι, coeffTerm (latticeModel L) (q i).val :=
    (q.sum_comp (fun P : H => coeffTerm (latticeModel L) P.val)).symm
  have h₂ : M.g₂ = L.g₂ + 10 * c.1 := by
    rw [superlattice_g₂ e he i₀ ha₀ ha, hc, Prod.fst_sum, Finset.mul_sum,
      Fintype.sum_eq_add_sum_subtype_ne _ i₀, hq₀]
    simp only [coeffTerm, Prod.fst_zero, mul_zero, zero_add]
    apply congrArg (L.g₂ + ·)
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨y, h, hi⟩ := hQ i i.2
    rw [hi]
    simp only [latticeModel, b₂, b₄]
    ring
  have h₃ : M.g₃ = L.g₃ + 14 * c.2 := by
    rw [superlattice_g₃ e he i₀ ha₀ ha, hc, Prod.snd_sum, Finset.mul_sum,
      Fintype.sum_eq_add_sum_subtype_ne _ i₀, hq₀]
    simp only [coeffTerm, Prod.snd_zero, mul_zero, zero_add]
    apply congrArg (L.g₃ + ·)
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨y, h, hi⟩ := hQ i i.2
    rw [hi]
    simp only [latticeModel, b₂, b₄, b₆]
    ring
  ext
  · rfl
  · rfl
  · rfl
  · change -L.g₂/4 - 5 * (c.1/2) = -M.g₂/4
    rw [h₂]
    ring
  · change -L.g₃/4 - (latticeModel L).b₂ * (c.1/2) - 7 * (c.2/2) = -M.g₃/4
    rw [h₃]
    simp only [b₂, latticeModel]
    ring
open UpperHalfPlane Submission.Lib Submission.Lib.PrimeModularPolynomial
/-- For the exponential uniformization of a lattice equation, a cyclic subgroup of
prime order gives an actual Hecke neighbour as its Vélu equation. -/
theorem velu_eq_heckePeriods_of_exp (p : ℕ) [Fact p.Prime] (τ : ℍ)
    (exp : ℂ →+ (latticeModel (upperPeriodPair τ)).toAffine.Point)
    (hsurj : Function.Surjective exp)
    (hker : exp.ker = (upperPeriodPair τ).lattice.toAddSubgroup)
    (hcoord : ∀ z ∉ (upperPeriodPair τ).lattice, ∃ y h,
      exp z = .some ((upperPeriodPair τ).weierstrassP z) y h)
    (T : (latticeModel (upperPeriodPair τ)).toAffine.Point)
    (hT : addOrderOf T = p) [Fintype (AddSubgroup.zmultiples T)] :
    ∃ i : Option (ZMod p),
      Velu.model (latticeModel (upperPeriodPair τ)) (AddSubgroup.zmultiples T) =
        latticeModel (heckePeriods p τ i) := by
  let L := upperPeriodPair τ
  obtain ⟨z,hz⟩ := hsurj T
  have hzero (w : ℂ) : exp w = 0 ↔ w ∈ L.lattice := by
    change w ∈ exp.ker ↔ _
    rw [hker]
    rfl
  have hfin : IsOfFinAddOrder T := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p,(Fact.out : p.Prime).pos,hT ▸ addOrderOf_nsmul_eq_zero T⟩
  let b := (finCongr hT.symm).trans (finEquivZMultiples hfin)
  let a (k : Fin p) : ℂ := (k.val : ℂ) * z
  have hb (k : Fin p) : exp (a k) = (b k).val := by
    change exp ((k.val : ℂ)*z) = k.val • T
    rw [← nsmul_eq_mul, map_nsmul, hz]
  have hT0 : T ≠ 0 := by
    rintro rfl
    simp only [addOrderOf_zero] at hT
    exact (Fact.out : p.Prime).ne_one hT.symm
  have hz0 : z ∉ L.lattice := fun h => hT0 (hz.symm.trans ((hzero z).mpr h))
  have hpz : (p : ℂ)*z ∈ L.lattice := by
    apply (hzero _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ←hT, addOrderOf_nsmul_eq_zero]
  obtain ⟨i,e,he⟩ := exists_hecke_decomposition p τ hz0 hpz
  have ha (k : Fin p) (hk : k ≠ 0) : a k ∉ L.lattice := by
    intro h
    have h' : k.val • T = 0 := (hb k).symm.trans ((hzero _).mpr h)
    exact nsmul_ne_zero_of_lt_addOrderOf (fun he => hk (Fin.ext he)) (hT ▸ k.isLt) h'
  refine ⟨i,model_of_coset_abscissas L _ _ b 0 ?_ a (by simp [a]) ha ?_ e he⟩
  · change (0 : Fin p).val • T = 0
    simp
  · intro k hk
    obtain ⟨y,h,h'⟩ := hcoord (a k) (ha k hk)
    exact ⟨y,h,(hb k).symm.trans h'⟩
/-- Form suited to descent: the complex root is expressed without any instance of
ellipticity for the quotient, as c₄³/Δ. -/
theorem velu_modular_equation_of_exp (p : ℕ) [Fact p.Prime] (τ : ℍ)
    (exp : ℂ →+ (latticeModel (upperPeriodPair τ)).toAffine.Point)
    (hsurj : Function.Surjective exp)
    (hker : exp.ker = (upperPeriodPair τ).lattice.toAddSubgroup)
    (hcoord : ∀ z ∉ (upperPeriodPair τ).lattice, ∃ y h,
      exp z = .some ((upperPeriodPair τ).weierstrassP z) y h)
    (T : (latticeModel (upperPeriodPair τ)).toAffine.Point)
    (hT : addOrderOf T = p) [Fintype (AddSubgroup.zmultiples T)] :
    let V := Velu.model (latticeModel (upperPeriodPair τ)) (AddSubgroup.zmultiples T)
    (specializeZ (j τ) (phi p)).eval (V.c₄^3/V.Δ) = 0 := by
  obtain ⟨i,hi⟩ := velu_eq_heckePeriods_of_exp p τ exp hsurj hker hcoord T hT
  dsimp only
  rw [hi]
  let := heckePeriods_elliptic p τ i
  convert heckePeriods_modular_equation p τ i using 2
  simp [WeierstrassCurve.j, Units.val_inv_eq_inv_val, div_eq_inv_mul]
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
