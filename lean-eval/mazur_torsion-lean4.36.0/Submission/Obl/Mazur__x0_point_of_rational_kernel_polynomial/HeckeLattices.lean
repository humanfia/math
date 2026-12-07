/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
The homothety of period pairs and its scaling law are adapted from
LeanPool.Chudnovsky, Lattices.lean.
-/
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.LatticeModel
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open UpperHalfPlane WeierstrassCurve
open Submission.Lib.PrimeModularPolynomial
open scoped MatrixGroups
noncomputable section
private def scalePeriods (a : ℂˣ) (L : PeriodPair) : PeriodPair where
  ω₁ := a * L.ω₁
  ω₂ := a * L.ω₂
  indep := by
    have h := L.indep.map' (LinearMap.mulLeft ℝ (a : ℂ))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ a.ne_zero))
    have hcomp : ⇑(LinearMap.mulLeft ℝ (a : ℂ)) ∘ ![L.ω₁, L.ω₂] =
        ![(a : ℂ) * L.ω₁, (a : ℂ) * L.ω₂] := by
      funext i
      fin_cases i <;> simp
    rwa [hcomp] at h
private theorem scalePeriods_G (a : ℂˣ) (L : PeriodPair) (k : ℕ) :
    (scalePeriods a L).G k = ((a : ℂ)^k)⁻¹ * L.G k := by
  let e := L.latticeEquivProd.toEquiv.trans (scalePeriods a L).latticeEquivProd.symm.toEquiv
  have he (l : L.lattice) : (e l : ℂ) = a * (l : ℂ) := by
    obtain ⟨v, rfl⟩ := L.latticeEquivProd.symm.surjective l
    change ((scalePeriods a L).latticeEquivProd.symm
      (L.latticeEquivProd (L.latticeEquivProd.symm v)) : ℂ) = _
    rw [L.latticeEquivProd.apply_symm_apply, PeriodPair.latticeEquiv_symm_apply,
      PeriodPair.latticeEquiv_symm_apply]
    change _ * ((a : ℂ) * L.ω₁) + _ * ((a : ℂ) * L.ω₂) = _
    ring
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun l => by rw [he, mul_pow, mul_inv]
private theorem latticeModel_scalePeriods (a : ℂˣ) (L : PeriodPair) :
    latticeModel (scalePeriods a L) =
      (⟨a,0,0,0⟩ : VariableChange ℂ) • latticeModel L := by
  ext <;> simp [latticeModel, variableChange_def, PeriodPair.g₂, PeriodPair.g₃,
    scalePeriods_G, inv_pow] <;> ring
private def invLevel (p : ℕ) [NeZero p] : ℂˣ :=
  (Units.mk0 (p : ℂ) (Nat.cast_ne_zero.mpr (NeZero.ne p)))⁻¹
/-- The actual overlattices of ℤ + ℤτ, with their inclusions in the complex plane. -/
def heckePeriods (p : ℕ) [NeZero p] (τ : ℍ) : Option (ZMod p) → PeriodPair
  | none => scalePeriods (invLevel p) (upperPeriodPair (AInf p • τ))
  | some b => upperPeriodPair (Acol p b.val • τ)
/-- One generator of the quotient by the original period lattice. -/
def heckeGenerator (p : ℕ) [NeZero p] (τ : ℍ) : Option (ZMod p) → ℂ
  | none => (p : ℂ)⁻¹
  | some b => ((τ : ℂ) + b.val)/p
theorem heckePeriods_elliptic (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p)) :
    (latticeModel (heckePeriods p τ i)).IsElliptic := by
  cases i with
  | none =>
    let := upperPeriodPair_elliptic (AInf p • τ)
    rw [heckePeriods, latticeModel_scalePeriods]
    infer_instance
  | some b => exact upperPeriodPair_elliptic _
theorem heckePeriods_j (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p))
    [h : (latticeModel (heckePeriods p τ i)).IsElliptic] :
    (latticeModel (heckePeriods p τ i)).j = f p i τ := by
  cases i with
  | none =>
    let := upperPeriodPair_elliptic (AInf p • τ)
    have hE := latticeModel_scalePeriods (invLevel p) (upperPeriodPair (AInf p • τ))
    unfold heckePeriods at h ⊢
    simp only [hE, variableChange_j, upperPeriodPair_j, f_none]
  | some b =>
    let := upperPeriodPair_elliptic (Acol p b.val • τ)
    exact upperPeriodPair_j _
private theorem hecke_basis_none (p : ℕ) [NeZero p] (τ : ℍ) :
    (heckePeriods p τ none).ω₁ = (p : ℂ)⁻¹ ∧ (heckePeriods p τ none).ω₂ = τ := by
  change (p : ℂ)⁻¹ * 1 = _ ∧ (p : ℂ)⁻¹ * (↑(AInf p • τ) : ℂ) = _
  rw [coe_AInf_smul]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne p)]
private theorem hecke_basis_some (p : ℕ) [NeZero p] (τ : ℍ) (b : ZMod p) :
    (heckePeriods p τ (some b)).ω₁ = 1 ∧
      (heckePeriods p τ (some b)).ω₂ = ((τ : ℂ) + b.val)/p := by
  exact ⟨rfl, by simpa only [heckePeriods, upperPeriodPair_ω₂, Int.cast_natCast] using coe_Acol_smul (m := p) (b.val : ℤ) τ⟩
theorem le_hecke_lattice (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p)) :
    (upperPeriodPair τ).lattice ≤ (heckePeriods p τ i).lattice := by
  rintro z hz
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp hz
  rw [upperPeriodPair_ω₁, upperPeriodPair_ω₂, mul_one] at h
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  cases i with
  | none =>
    obtain ⟨h₁,h₂⟩ := hecke_basis_none p τ
    apply PeriodPair.mem_lattice.mpr ⟨m * p,n,?_⟩
    rw [h₁,h₂, ←h]
    push_cast
    field_simp
  | some b =>
    obtain ⟨h₁,h₂⟩ := hecke_basis_some p τ b
    apply PeriodPair.mem_lattice.mpr ⟨m-n*b.val,n*p,?_⟩
    rw [h₁,h₂, ←h]
    push_cast
    field_simp
    ring
theorem heckeGenerator_mem (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p)) :
    heckeGenerator p τ i ∈ (heckePeriods p τ i).lattice := by
  cases i with
  | none => simpa only [heckeGenerator, ← (hecke_basis_none p τ).1] using (heckePeriods p τ none).ω₁_mem_lattice
  | some b => simpa only [heckeGenerator, ← (hecke_basis_some p τ b).2] using (heckePeriods p τ (some b)).ω₂_mem_lattice
theorem level_mul_heckeGenerator_mem (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p)) :
    (p : ℂ) * heckeGenerator p τ i ∈ (upperPeriodPair τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  cases i with
  | none => simpa [heckeGenerator, upperPeriodPair_ω₁, hp] using (upperPeriodPair τ).ω₁_mem_lattice
  | some b =>
    apply PeriodPair.mem_lattice.mpr ⟨b.val,1,?_⟩
    simp [heckeGenerator, upperPeriodPair_ω₁, upperPeriodPair_ω₂, add_comm]
    field_simp
/-- A superlattice is the inverse image of the line spanned by its generator on the torus. -/
theorem mem_heckePeriods_iff (p : ℕ) [NeZero p] (τ : ℍ) (i : Option (ZMod p)) (z : ℂ) :
    z ∈ (heckePeriods p τ i).lattice ↔
      (upperPeriodPair τ).lattice.mkQ z ∈
        AddSubgroup.zmultiples ((upperPeriodPair τ).lattice.mkQ (heckeGenerator p τ i)) := by
  let L := upperPeriodPair τ
  let M := heckePeriods p τ i
  let w := heckeGenerator p τ i
  change z ∈ M.lattice ↔ L.lattice.mkQ z ∈ AddSubgroup.zmultiples (L.lattice.mkQ w)
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hz
    obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp hz
    cases i with
    | none =>
      refine ⟨m, ?_⟩
      rw [← map_zsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      apply PeriodPair.mem_lattice.mpr ⟨0,-n,?_⟩
      change _ * (1 : ℂ) + _ * (τ : ℂ) = m • (p : ℂ)⁻¹ - z
      change _ * (heckePeriods p τ none).ω₁ + _ * (heckePeriods p τ none).ω₂ = z at h
      rw [(hecke_basis_none p τ).1, (hecke_basis_none p τ).2] at h
      rw [← h, zsmul_eq_mul]
      push_cast
      ring
    | some b =>
      refine ⟨n, ?_⟩
      rw [← map_zsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      apply PeriodPair.mem_lattice.mpr ⟨-m,0,?_⟩
      change _ * (1 : ℂ) + _ * (τ : ℂ) = n • (((τ : ℂ) + b.val)/p) - z
      change _ * (heckePeriods p τ (some b)).ω₁ + _ * (heckePeriods p τ (some b)).ω₂ = z at h
      rw [(hecke_basis_some p τ b).1, (hecke_basis_some p τ b).2] at h
      rw [← h, zsmul_eq_mul]
      push_cast
      ring
  · rintro ⟨k,hk⟩
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hk
    have h₁ : k • w ∈ M.lattice := M.lattice.smul_mem k (heckeGenerator_mem p τ i)
    exact sub_sub_cancel (k • w) z ▸ M.lattice.sub_mem h₁ (le_hecke_lattice p τ i hk)
/-- Every nonzero point of prime order in the torus generates the kernel of one of the Hecke neighbours, up to the choice of generator. -/
theorem exists_hecke_line (p : ℕ) [Fact p.Prime] (τ : ℍ) {z : ℂ}
    (hz : z ∉ (upperPeriodPair τ).lattice)
    (hpz : (p : ℂ) * z ∈ (upperPeriodPair τ).lattice) :
    ∃ i : Option (ZMod p),
      AddSubgroup.zmultiples ((upperPeriodPair τ).lattice.mkQ z) =
        AddSubgroup.zmultiples ((upperPeriodPair τ).lattice.mkQ (heckeGenerator p τ i)) := by
  let L := upperPeriodPair τ
  let π := L.lattice.mkQ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  obtain ⟨m,n,hmn⟩ := PeriodPair.mem_lattice.mp hpz
  rw [upperPeriodPair_ω₁, upperPeriodPair_ω₂, mul_one] at hmn
  have hrep : ∃ (i : Option (ZMod p)) (k : ℤ), k • π (heckeGenerator p τ i) = π z := by
    by_cases hn : (n : ZMod p) = 0
    · obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
      refine ⟨none,m,?_⟩
      rw [← map_zsmul]
      apply (Submodule.Quotient.eq L.lattice).mpr
      apply PeriodPair.mem_lattice.mpr ⟨0,-s,?_⟩
      change _ * (1 : ℂ) + _ * (τ : ℂ) = m • (p : ℂ)⁻¹ - z
      rw [hs] at hmn
      rw [zsmul_eq_mul]
      push_cast at hmn ⊢
      field_simp
      linear_combination -hmn
    · let b : ZMod p := m / n
      have hdiv : (p : ℤ) ∣ m - n * (b.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast [ZMod.natCast_val]
        change (m : ZMod p) - n * ((m : ZMod p) / n) = 0
        field_simp
        simp
      obtain ⟨s,hs⟩ := hdiv
      refine ⟨some b,n,?_⟩
      rw [← map_zsmul]
      apply (Submodule.Quotient.eq L.lattice).mpr
      apply PeriodPair.mem_lattice.mpr ⟨-s,0,?_⟩
      change _ * (1 : ℂ) + _ * (τ : ℂ) = n • (((τ : ℂ) + b.val)/p) - z
      have he : (m : ℂ) - n * b.val = p * s := by exact_mod_cast hs
      rw [zsmul_eq_mul]
      push_cast
      field_simp
      linear_combination -hmn + he
  obtain ⟨i,k,hk⟩ := hrep
  let w := heckeGenerator p τ i
  have h0 : π z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero L.lattice).mp h)
  have hord (v : ℂ) (hv : (p : ℂ)*v ∈ L.lattice) (hv0 : π v ≠ 0) :
      addOrderOf (π v) = p := by
    apply addOrderOf_eq_prime _ hv0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero L.lattice).mpr (by simpa only [nsmul_eq_mul] using hv)
  have hw : π w ≠ 0 := by
    intro h
    change k • π w = π z at hk
    rw [h, zsmul_zero] at hk
    exact h0 hk.symm
  have hw' := hord w (level_mul_heckeGenerator_mem p τ i) hw
  let : Finite (AddSubgroup.zmultiples (π w)) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p, (Fact.out : p.Prime).pos, hw' ▸ addOrderOf_nsmul_eq_zero (π w)⟩).finite_zmultiples
  refine ⟨i, AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr ⟨k,hk⟩) ?_⟩
  change Nat.card (AddSubgroup.zmultiples (π w)) ≤ Nat.card (AddSubgroup.zmultiples (π z))
  rw [Nat.card_zmultiples, Nat.card_zmultiples, hw', hord z hpz h0]
/-- A choice of representatives of a subgroup on the torus gives the coset reindexing
of lattice sums, with representatives subtracted. -/
theorem exists_lattice_coset_equiv {ι : Type*} (L M : PeriodPair)
    (H : AddSubgroup (ℂ ⧸ L.lattice))
    (hM : ∀ v, v ∈ M.lattice ↔ L.lattice.mkQ v ∈ H)
    (a : ι → ℂ) (e : ι ≃ H) (ha : ∀ i, L.lattice.mkQ (a i) = (e i).val) :
    ∃ b : ι × L.lattice ≃ M.lattice, ∀ i l, (b (i,l) : ℂ) = (l : ℂ) - a i := by
  let π := L.lattice.mkQ
  have hL (l : L.lattice) : π l = 0 := (Submodule.Quotient.mk_eq_zero L.lattice).mpr l.2
  let b (v : ι × L.lattice) : M.lattice := ⟨(v.2 : ℂ) - a v.1, by
    apply (hM _).mpr
    change π _ ∈ H
    rw [map_sub, hL, zero_sub, ha v.1]
    exact H.neg_mem (e v.1).2⟩
  have hinj : Function.Injective b := by
    rintro ⟨i,l⟩ ⟨j,u⟩ h
    have h₁ : (l : ℂ) - a i = (u : ℂ) - a j := congrArg Subtype.val h
    have h₂ := congrArg π h₁
    simp only [map_sub, hL, zero_sub, neg_inj] at h₂
    have hij := e.injective (Subtype.ext ((ha i).symm.trans (h₂.trans (ha j))))
    subst j
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp h₁))
  have hsurj : Function.Surjective b := by
    intro u
    have hu : -π u ∈ H := H.neg_mem ((hM _).mp u.2)
    obtain ⟨i,hi⟩ := e.surjective ⟨_,hu⟩
    have hi' : π (a i) = -π u := (ha i).trans (congrArg Subtype.val hi)
    have hl : (u : ℂ) + a i ∈ L.lattice := by
      apply (Submodule.Quotient.mk_eq_zero L.lattice).mp
      change π _ = 0
      rw [map_add, hi', add_neg_cancel]
    refine ⟨⟨i,⟨_,hl⟩⟩, Subtype.ext ?_⟩
    exact add_sub_cancel_right _ _
  exact ⟨Equiv.ofBijective b ⟨hinj,hsurj⟩,fun _ _ => rfl⟩
/-- Adjoining a nonzero p-torsion representative to ℤ + ℤτ gives a Hecke lattice.
The displayed equivalence is the reindexing used by the weight-four and weight-six traces. -/
theorem exists_hecke_decomposition (p : ℕ) [Fact p.Prime] (τ : ℍ) {z : ℂ}
    (hz : z ∉ (upperPeriodPair τ).lattice)
    (hpz : (p : ℂ) * z ∈ (upperPeriodPair τ).lattice) :
    ∃ (i : Option (ZMod p)) (e : Fin p × (upperPeriodPair τ).lattice ≃ (heckePeriods p τ i).lattice),
      ∀ k l, (e (k,l) : ℂ) = (l : ℂ) - (k.val : ℂ) * z := by
  let L := upperPeriodPair τ
  let π := L.lattice.mkQ
  have ho : addOrderOf (π z) = p := by
    apply addOrderOf_eq_prime _ (fun h => hz ((Submodule.Quotient.mk_eq_zero L.lattice).mp h))
    change p • π z = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero L.lattice).mpr (by simpa only [nsmul_eq_mul] using hpz)
  have hfin : IsOfFinAddOrder (π z) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p,(Fact.out : p.Prime).pos, ho ▸ addOrderOf_nsmul_eq_zero (π z)⟩
  obtain ⟨i,hi⟩ := exists_hecke_line p τ hz hpz
  let b := (finCongr ho.symm).trans (finEquivZMultiples hfin)
  refine ⟨i,exists_lattice_coset_equiv L (heckePeriods p τ i) (AddSubgroup.zmultiples (π z))
    (fun v => (mem_heckePeriods_iff p τ i v).trans (hi ▸ Iff.rfl))
    (fun k : Fin p => (k.val : ℂ)*z) b ?_⟩
  intro k
  change π _ = k.val • π z
  rw [← map_nsmul, nsmul_eq_mul]
/-- The modular equation of every resulting prime-index enlargement. -/
theorem heckePeriods_modular_equation (p : ℕ) [Fact p.Prime] (τ : ℍ) (i : Option (ZMod p))
    [h : (latticeModel (heckePeriods p τ i)).IsElliptic] :
    (specializeZ (j τ) (phi p)).eval (latticeModel (heckePeriods p τ i)).j = 0 := by
  rw [heckePeriods_j, eval_phi]
end
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
