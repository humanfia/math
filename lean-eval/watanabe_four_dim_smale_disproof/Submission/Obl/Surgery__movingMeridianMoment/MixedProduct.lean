import Submission.Lib.DiskGraphCalculus.Closed

/-! The alternating product of differential forms of different positive degrees.
The permutation argument generalizes the equal-degree case of
Submission.Lib.DiskGraphCalculus.Closed in this tree. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.MixedProduct

open Equiv BigOperators
open Submission.Lib.DiskGraphCalculus (reindexSlots)
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {d : Fin k → ℕ}

abbrev Slots (d : Fin k → ℕ) := (i : Fin k) × Fin (d i + 1)
abbrev Factors (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (d : Fin k → ℕ) :=
  (i : Fin k) → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ

private def productMap (a : Factors P d) :
    ContinuousMultilinearMap ℝ (fun _ : Slots d ↦ P) ℝ := by
  let m := (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compMultilinearMap
    (fun i ↦ (a i).toAlternatingMap.toMultilinearMap)
  refine ⟨m,?_⟩
  change Continuous (fun v : Slots d → P ↦ ∏ i, a i (fun j ↦ v ⟨i,j⟩))
  exact continuous_finsetProd _ fun i _ ↦ (a i).cont.comp
    (continuous_pi fun j ↦ continuous_apply (⟨i,j⟩ : Slots d))

def alternating (a : Factors P d) : P [⋀^Slots d]→L[ℝ] ℝ :=
  (productMap a).alternatization

private theorem alternating_apply (a : Factors P d) (v : Slots d → P) :
    alternating a v = ∑ σ : Perm (Slots d), Perm.sign σ • ∏ i, a i (fun j ↦ v (σ ⟨i,j⟩)) := by
  rw [alternating, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

private def edgeEvaluation (v : Slots d → P) :
    ContinuousMultilinearMap ℝ (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun i ↦ ContinuousAlternatingMap.apply ℝ P ℝ (fun j ↦ v ⟨i,j⟩))

private def wedgeEvaluation (v : Slots d → P) :
    ContinuousMultilinearMap ℝ (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) ℝ :=
  ∑ σ : Perm (Slots d), Perm.sign σ • edgeEvaluation (v ∘ σ)

private theorem wedgeEvaluation_apply (η : Factors P d) (v : Slots d → P) :
    alternating η v = wedgeEvaluation v η := by
  rw [alternating_apply]
  simp only [wedgeEvaluation, _root_.smul_apply,
    _root_.sum_apply]
  rfl

private def wedgeMultilinear : (Factors P d) →ₘₗ[ℝ] (P [⋀^(Slots d)]→L[ℝ] ℝ) :=
  MultilinearMap.mk' alternating
    (fun m i a b ↦ by ext v; simp only [ContinuousAlternatingMap.add_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_add])
    (fun m i c a ↦ by ext v; simp only [ContinuousAlternatingMap.smul_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_smul, RingHom.id_apply])

private theorem norm_signed (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem norm_edgeProduct_le (η : Factors P d)
    (v : Slots d → P) (σ : Perm (Slots d)) :
    ‖Perm.sign σ • ∏ i, η i (fun j ↦ v (σ ⟨i,j⟩))‖ ≤ (∏ i, ‖η i‖) * ∏ s, ‖v s‖ := by
  rw [norm_signed, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ i, ‖η i‖ * ∏ j, ‖v (σ ⟨i,j⟩)‖ := Finset.prod_le_prod₀
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ (η i).le_opNorm _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_sigma (fun s ↦ ‖v (σ s)‖), Equiv.prod_comp σ (fun s ↦ ‖v s‖)]

/-- The graph exterior product as a continuous multilinear operation on its factors. -/
def alternatingMultilinear : ContinuousMultilinearMap ℝ
    (fun i : Fin k ↦ P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (P [⋀^(Slots d)]→L[ℝ] ℝ) := by
  let c : ℝ := 1
  let N := Fintype.card (Perm (Slots d))
  refine wedgeMultilinear.mkContinuous (c * N) fun m ↦ ?_
  change ‖alternating m‖ ≤ (c * N) * ∏ i, ‖m i‖
  have hc : 0 ≤ c := zero_le_one
  apply (alternating m).opNorm_le_bound
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  intro v
  change ‖alternating m v‖ ≤ _
  rw [alternating_apply]
  rw [← one_mul ‖_‖]
  change c * _ ≤ c * N * _ * _
  calc
    c * ‖∑ σ : Perm (Slots d), Perm.sign σ • ∏ i, m i (fun j ↦ v (σ ⟨i,j⟩))‖ ≤
      c * ∑ σ : Perm (Slots d), (∏ i, ‖m i‖) * ∏ s, ‖v s‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ norm_edgeProduct_le m v σ)) hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring

theorem contDiff_alternating {r : WithTop ℕ∞} :
    ContDiff ℝ r (@alternating P _ _ k d) := (alternatingMultilinear (d := d) (P := P)).contDiff

/-- The exterior product of edge forms with slots numbered by a finite
ordinal, as used by the exterior derivative. -/
def form {n : ℕ} (e : Slots d ≃ Fin n) (η : Factors P d) :
    P [⋀^Fin n]→L[ℝ] ℝ := reindexSlots e (alternating η)

theorem form_apply {n : ℕ} (e : Slots d ≃ Fin n)
    (η : Factors P d) (v : Fin n → P) :
    form e η v = ∑ ρ : Perm (Fin n),
      Perm.sign ρ • ∏ i, η i (fun j ↦ v (ρ (e ⟨i,j⟩))) := by
  change alternating η (v ∘ e) = _
  rw [alternating_apply]
  apply Fintype.sum_equiv e.permCongr
  intro σ
  simp [Equiv.permCongr_apply]

private theorem fderiv_form {n : ℕ} (e : Slots d ≃ Fin n)
    (η : (i : Fin k) → P → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) {p : P} (hη : ∀ i, DifferentiableAt ℝ (η i) p)
    (w : P) : fderiv ℝ (fun x ↦ form e (η · x)) p w =
      ∑ i, form e (Function.update (η · p) i (fderiv ℝ (η i) p w)) := by
  let Z (x : P) := fun i ↦ η i x
  let dZ := ContinuousLinearMap.pi (fun i ↦ fderiv ℝ (η i) p)
  have hZ : HasFDerivAt Z dZ p := hasFDerivAt_pi.mpr fun i ↦ (hη i).hasFDerivAt
  let A := alternatingMultilinear (d := d) (P := P)
  let R := reindexSlots (P := P) e
  have h := R.hasFDerivAt.comp p ((A.hasFDerivAt (Z p)).comp p hZ)
  change fderiv ℝ (R ∘ (A ∘ Z)) p w = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, map_sum]
  rfl


open ContinuousAlternatingMap

/-- Full alternation of a derivative tensor is a factorial multiple of
the exterior derivative. -/
private theorem sum_full_derivative {n : ℕ} (D : P →L[ℝ] P [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (w : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))) =
      Fintype.card (Perm (Fin (n+1))) • alternatizeUncurryFin D w := by
  let f (σ : Perm (Fin (n+2))) := Perm.sign σ • (D (w (σ 0))) (fun j ↦ w (σ j.succ))
  change (∑ σ, f σ) = _
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm f, Fintype.sum_prod_type]
  have hs (i : Fin (n+2)) (ρ : Perm (Fin (n+1))) : f (Perm.decomposeFin'.symm (i,ρ)) =
      ((-1 : ℤ) ^ i.val) • (D (w i)) (i.removeNth w) := by
    have ha : (D (w i)) (fun j ↦ w (i.succAbove (ρ j))) =
        Perm.sign ρ • (D (w i)) (i.removeNth w) :=
      (D (w i)).toAlternatingMap.map_perm (i.removeNth w) ρ
    simp only [f, Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm,
      Perm.decomposeFin'Symm_zero, Perm.decomposeFin'Symm_succ, ha]
    rw [← mul_smul, mul_assoc, Int.units_mul_self, mul_one, Units.smul_def, Units.val_pow_eq_pow_val]
    rfl
  simp_rw [hs]
  simp [alternatizeUncurryFin_apply, Finset.smul_sum]

private def derivativeSlots {n : ℕ} (number : Slots d ≃ Fin (n+1)) (i : Fin k) :
    Fin (d i + 2) ↪ Fin (n+2) where
  toFun := Fin.cases 0 (fun j ↦ (number ⟨i,j⟩).succ)
  inj' := by
    intro u v h
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · exact False.elim ((Fin.succ_ne_zero _) h)
    · exact congrArg Fin.succ ((Sigma.mk.inj_iff.mp (number.injective (Fin.succ_injective _ h))).2.eq)

private theorem slot_notMem_range {n : ℕ} (number : Slots d ≃ Fin (n+1)) {i l : Fin k}
    (hl : l ≠ i) (j : Fin (d l + 1)) : (number ⟨l,j⟩).succ ∉ Set.range (derivativeSlots number i) := by
  rintro ⟨a,ha⟩
  cases a using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) ha.symm
  | succ a => exact hl (congrArg Sigma.fst (number.injective (Fin.succ_injective _ ha))).symm

/-- After differentiating one factor, the derivative slot and its three
edge slots can be alternated with all other slots fixed. -/
private theorem signedTerm_sum_zero {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : Factors P d) (i : Fin k)
    (D : P →L[ℝ] P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (hD : alternatizeUncurryFin D = 0) (v : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ •
      ((∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number ⟨l,j⟩).succ))) *
        (D (v (σ 0))) (fun j ↦ v (σ (number ⟨i,j⟩).succ)))) = 0 := by
  let E := derivativeSlots number i
  let lift (τ : Perm (Fin (d i + 2))) := τ.viaFintypeEmbedding E
  let other (σ : Perm (Fin (n+2))) :=
    ∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number ⟨l,j⟩).succ))
  let t (σ : Perm (Fin (n+2))) := Perm.sign σ •
    (other σ * (D (v (σ 0))) (fun j ↦ v (σ (number ⟨i,j⟩).succ)))
  have hother (σ : Perm (Fin (n+2))) (τ : Perm (Fin (d i + 2))) : other (σ * lift τ) = other σ := by
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    funext j
    rw [Perm.mul_apply, show lift τ (number ⟨l,j⟩).succ = (number ⟨l,j⟩).succ from
      τ.viaFintypeEmbedding_apply_notMem_range E
        (slot_notMem_range number (Finset.mem_erase.mp hl).1 j)]
  have hrow (σ : Perm (Fin (n+2))) : ∑ τ : Perm (Fin (d i + 2)), t (σ * lift τ) = 0 := by
    let w (a : Fin (d i + 2)) := v (σ (E a))
    have hσ (τ : Perm (Fin (d i + 2))) : t (σ * lift τ) = Perm.sign σ • (other σ *
        (Perm.sign τ • (D (w (τ 0))) (fun j ↦ w (τ j.succ)))) := by
      have hsign : Perm.sign (lift τ) = Perm.sign τ := Perm.sign_extendDomain τ _
      have h0 : lift τ 0 = E (τ 0) := τ.viaFintypeEmbedding_apply_image E 0
      have hs (j : Fin (d i + 1)) : lift τ (number ⟨i,j⟩).succ = E (τ j.succ) :=
        τ.viaFintypeEmbedding_apply_image E j.succ
      simp only [t, map_mul, hother, Perm.mul_apply, h0, hs, hsign, mul_smul, mul_smul_comm, w]
    simp_rw [hσ]
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_full_derivative D w, hD]
    simp
  have hsum (τ : Perm (Fin (d i + 2))) : ∑ σ, t (σ * lift τ) = ∑ σ, t σ :=
    Equiv.sum_comp (Equiv.mulRight (lift τ)) t
  have hmean : (Fintype.card (Perm (Fin (d i + 2)))) • (∑ σ, t σ) = 0 := calc
    _ = ∑ τ : Perm (Fin (d i + 2)), ∑ σ, t (σ * lift τ) := by simp [hsum]
    _ = ∑ σ, ∑ τ : Perm (Fin (d i + 2)), t (σ * lift τ) := Finset.sum_comm
    _ = 0 := by simp [hrow]
  simpa only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using hmean


private theorem sum_insert_perms {n : ℕ} (F : Fin (n+2) → (Fin (n+1) → Fin (n+2)) → ℝ) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ)) =
      ∑ σ : Perm (Fin (n+2)), Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ) := by
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm
    (fun σ : Perm (Fin (n+2)) ↦ Perm.sign σ • F (σ 0) (fun j ↦ σ j.succ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, Perm.decomposeFin'Symm_zero,
    Perm.decomposeFin'Symm_succ, mul_smul, Units.smul_def, Units.val_pow_eq_pow_val]
  rfl

private theorem prod_update_form (η : Factors P d) (i : Fin k)
    (a : P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (v : (l : Fin k) → Fin (d l + 1) → P) :
    (∏ l, Function.update η i a l (v l)) = (∏ l ∈ Finset.univ.erase i, η l (v l)) * a (v i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

private theorem sum_differentiated_edge {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : Factors P d) (i : Fin k)
    (D : P →L[ℝ] P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) (hD : alternatizeUncurryFin D = 0) (v : Fin (n+2) → P) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      form number (Function.update η i (D (v a))) (a.removeNth v)) = 0 := by
  let F (a : Fin (n+2)) (g : Fin (n+1) → Fin (n+2)) :=
    (∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (g (number ⟨l,j⟩)))) *
      D (v a) (fun j ↦ v (g (number ⟨i,j⟩)))
  have hform (a : Fin (n+2)) : form number (Function.update η i (D (v a))) (a.removeNth v) =
      ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ) := by
    rw [form_apply]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [prod_update_form η i (D (v a)) (fun l j ↦ a.removeNth v (ρ (number ⟨l,j⟩)))]
    rfl
  simp_rw [hform]
  rw [sum_insert_perms F, signedTerm_sum_zero number η i D hD v]

/-- The ordered product of closed differentiable edge three-forms is closed.
The numbering of the slots can be any bijection. -/
theorem extDeriv_form {n : ℕ} (number : Slots d ≃ Fin (n+1))
    (η : (i : Fin k) → P → P [⋀^Fin (d i + 1)]→L[ℝ] ℝ) {p : P}
    (hη : ∀ i, DifferentiableAt ℝ (η i) p) (hc : ∀ i, extDeriv (η i) p = 0) :
    extDeriv (fun x ↦ form number (η · x)) p = 0 := by
  ext v
  change alternatizeUncurryFin _ v = 0
  rw [alternatizeUncurryFin_apply]
  simp only [fderiv_form number η hη, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ sum_differentiated_edge number (η · p) i
    (fderiv ℝ (η i) p) (hc i) v

end

end Submission.Obl.Surgery__movingMeridianMoment.MixedProduct
