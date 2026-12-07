import Submission.Lib.DiskGraphForms

/-!
# Closedness of ordered products of three-forms

The product is a continuous multilinear map of its factors. In its
exterior derivative, alternating the derivative slot together with the
three slots of the differentiated factor gives the exterior derivative
of that factor. The remaining slots stay fixed in this alternation.
-/

namespace Submission.Lib.DiskGraphCalculus

open Equiv BigOperators
open Submission.Lib.DiskGraphForms

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

private def edgeEvaluation (v : Fin k × Fin 3 → P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun i ↦ ContinuousAlternatingMap.apply ℝ P ℝ (fun j ↦ v (i,j)))

private def wedgeEvaluation (v : Fin k × Fin 3 → P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) ℝ :=
  ((6 : ℝ) ^ k)⁻¹ • ∑ σ : Perm (Fin k × Fin 3), Perm.sign σ • edgeEvaluation (v ∘ σ)

private theorem wedgeEvaluation_apply (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) :
    edgeWedge η v = wedgeEvaluation v η := by
  rw [edgeWedge_apply]
  simp only [wedgeEvaluation, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul]
  rfl

private def wedgeMultilinear : ((Fin k) → P [⋀^Fin 3]→L[ℝ] ℝ) →ₘₗ[ℝ] (P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ) :=
  MultilinearMap.mk' edgeWedge
    (fun m i a b ↦ by ext v; simp only [ContinuousAlternatingMap.add_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_add])
    (fun m i c a ↦ by ext v; simp only [ContinuousAlternatingMap.smul_apply, wedgeEvaluation_apply,
      (wedgeEvaluation v).map_update_smul, RingHom.id_apply])

private theorem norm_signed (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem norm_edgeProduct_le (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) (σ : Perm (Fin k × Fin 3)) :
    ‖Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j)))‖ ≤ (∏ i, ‖η i‖) * ∏ s, ‖v s‖ := by
  rw [norm_signed, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ i, ‖η i‖ * ∏ j, ‖v (σ (i,j))‖ := Finset.prod_le_prod₀
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ (η i).le_opNorm _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type (fun s ↦ ‖v (σ s)‖), Equiv.prod_comp σ (fun s ↦ ‖v s‖)]

/-- The graph exterior product as a continuous multilinear operation on its factors. -/
def edgeWedgeMultilinear : ContinuousMultilinearMap ℝ
    (fun _ : Fin k ↦ P [⋀^Fin 3]→L[ℝ] ℝ) (P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ) := by
  let c := ((6 : ℝ) ^ k)⁻¹
  let N := Fintype.card (Perm (Fin k × Fin 3))
  refine wedgeMultilinear.mkContinuous (c * N) fun m ↦ ?_
  change ‖edgeWedge m‖ ≤ (c * N) * ∏ i, ‖m i‖
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg (by norm_num) k)
  apply (edgeWedge m).opNorm_le_bound
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  intro v
  change ‖edgeWedge m v‖ ≤ _
  rw [edgeWedge_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  change c * _ ≤ c * N * _ * _
  calc
    c * ‖∑ σ : Perm (Fin k × Fin 3), Perm.sign σ • ∏ i, m i (fun j ↦ v (σ (i,j)))‖ ≤
      c * ∑ σ : Perm (Fin k × Fin 3), (∏ i, ‖m i‖) * ∏ s, ‖v s‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ norm_edgeProduct_le m v σ)) hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring

theorem contDiff_edgeWedge {r : WithTop ℕ∞} :
    ContDiff ℝ r (@edgeWedge P _ _ k) := (edgeWedgeMultilinear (k := k) (P := P)).contDiff

/-- Reindex the slots of a continuous alternating form by a bijection. -/
def reindexSlots {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    (P [⋀^ι]→L[ℝ] ℝ) →L[ℝ] (P [⋀^κ]→L[ℝ] ℝ) := by
  let R (f : P [⋀^ι]→L[ℝ] ℝ) : P [⋀^κ]→L[ℝ] ℝ :=
    ⟨f.toContinuousMultilinearMap.domDomCongr e,
      (f.toAlternatingMap.domDomCongr e).map_eq_zero_of_eq'⟩
  let L : (P [⋀^ι]→L[ℝ] ℝ) →ₗ[ℝ] (P [⋀^κ]→L[ℝ] ℝ) :=
    ⟨⟨R, fun _ _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul]
  apply (R f).opNorm_le_bound (norm_nonneg f)
  intro v
  change ‖f (v ∘ e)‖ ≤ _
  simpa only [Function.comp_apply, Equiv.prod_comp e (fun z ↦ ‖v z‖)] using f.le_opNorm (v ∘ e)

/-- The exterior product of edge forms with slots numbered by a finite
ordinal, as used by the exterior derivative. -/
def numberedEdgeWedge {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n) (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) :
    P [⋀^Fin n]→L[ℝ] ℝ := reindexSlots e (edgeWedge η)

theorem numberedEdgeWedge_apply {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n)
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin n → P) :
    numberedEdgeWedge e η v = ((6 : ℝ) ^ k)⁻¹ * ∑ ρ : Perm (Fin n),
      Perm.sign ρ • ∏ i, η i (fun j ↦ v (ρ (e (i,j)))) := by
  change edgeWedge η (v ∘ e) = _
  rw [edgeWedge_apply]
  congr 1
  apply Fintype.sum_equiv e.permCongr
  intro σ
  simp [Equiv.permCongr_apply]

private theorem fderiv_numberedEdgeWedge {n : ℕ} (e : Fin k × Fin 3 ≃ Fin n)
    (η : Fin k → P → P [⋀^Fin 3]→L[ℝ] ℝ) {p : P} (hη : ∀ i, DifferentiableAt ℝ (η i) p)
    (w : P) : fderiv ℝ (fun x ↦ numberedEdgeWedge e (η · x)) p w =
      ∑ i, numberedEdgeWedge e (Function.update (η · p) i (fderiv ℝ (η i) p w)) := by
  let Z (x : P) := fun i ↦ η i x
  let dZ := ContinuousLinearMap.pi (fun i ↦ fderiv ℝ (η i) p)
  have hZ : HasFDerivAt Z dZ p := hasFDerivAt_pi.mpr fun i ↦ (hη i).hasFDerivAt
  let A := edgeWedgeMultilinear (k := k) (P := P)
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

private def derivativeSlots {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1)) (i : Fin k) :
    Fin 4 ↪ Fin (n+2) where
  toFun := Fin.cases 0 (fun j ↦ (number (i,j)).succ)
  inj' := by
    intro u v h
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · exact False.elim ((Fin.succ_ne_zero _) h)
    · exact congrArg Fin.succ (congrArg Prod.snd (number.injective (Fin.succ_injective _ h)))

private theorem slot_notMem_range {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1)) {i l : Fin k}
    (hl : l ≠ i) (j : Fin 3) : (number (l,j)).succ ∉ Set.range (derivativeSlots number i) := by
  rintro ⟨a,ha⟩
  cases a using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) ha.symm
  | succ a => exact hl (congrArg Prod.fst (number.injective (Fin.succ_injective _ ha))).symm

/-- After differentiating one factor, the derivative slot and its three
edge slots can be alternated with all other slots fixed. -/
private theorem signedTerm_sum_zero {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (D : P →L[ℝ] P [⋀^Fin 3]→L[ℝ] ℝ)
    (hD : alternatizeUncurryFin D = 0) (i : Fin k) (v : Fin (n+2) → P) :
    (∑ σ : Perm (Fin (n+2)), Perm.sign σ •
      ((∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number (l,j)).succ))) *
        (D (v (σ 0))) (fun j ↦ v (σ (number (i,j)).succ)))) = 0 := by
  let E := derivativeSlots number i
  let lift (τ : Perm (Fin 4)) := τ.viaFintypeEmbedding E
  let other (σ : Perm (Fin (n+2))) :=
    ∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (σ (number (l,j)).succ))
  let t (σ : Perm (Fin (n+2))) := Perm.sign σ •
    (other σ * (D (v (σ 0))) (fun j ↦ v (σ (number (i,j)).succ)))
  have hother (σ : Perm (Fin (n+2))) (τ : Perm (Fin 4)) : other (σ * lift τ) = other σ := by
    apply Finset.prod_congr rfl
    intro l hl
    congr 1
    funext j
    rw [Perm.mul_apply, show lift τ (number (l,j)).succ = (number (l,j)).succ from
      τ.viaFintypeEmbedding_apply_notMem_range E
        (slot_notMem_range number (Finset.mem_erase.mp hl).1 j)]
  have hrow (σ : Perm (Fin (n+2))) : ∑ τ : Perm (Fin 4), t (σ * lift τ) = 0 := by
    let w (a : Fin 4) := v (σ (E a))
    have hσ (τ : Perm (Fin 4)) : t (σ * lift τ) = Perm.sign σ • (other σ *
        (Perm.sign τ • (D (w (τ 0))) (fun j ↦ w (τ j.succ)))) := by
      have hsign : Perm.sign (lift τ) = Perm.sign τ := Perm.sign_extendDomain τ _
      have h0 : lift τ 0 = E (τ 0) := τ.viaFintypeEmbedding_apply_image E 0
      have hs (j : Fin 3) : lift τ (number (i,j)).succ = E (τ j.succ) :=
        τ.viaFintypeEmbedding_apply_image E j.succ
      simp only [t, map_mul, hother, Perm.mul_apply, h0, hs, hsign, mul_smul, mul_smul_comm, w]
    simp_rw [hσ]
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_full_derivative D w, hD]
    simp
  have hsum (τ : Perm (Fin 4)) : ∑ σ, t (σ * lift τ) = ∑ σ, t σ :=
    Equiv.sum_comp (Equiv.mulRight (lift τ)) t
  have hmean : (Fintype.card (Perm (Fin 4))) • (∑ σ, t σ) = 0 := calc
    _ = ∑ τ : Perm (Fin 4), ∑ σ, t (σ * lift τ) := by simp [hsum]
    _ = ∑ σ, ∑ τ : Perm (Fin 4), t (σ * lift τ) := Finset.sum_comm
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

private theorem prod_update_form (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (a : P [⋀^Fin 3]→L[ℝ] ℝ)
    (i : Fin k) (v : Fin k → Fin 3 → P) :
    (∏ l, Function.update η i a l (v l)) = (∏ l ∈ Finset.univ.erase i, η l (v l)) * a (v i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

private theorem sum_differentiated_edge {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (D : P →L[ℝ] P [⋀^Fin 3]→L[ℝ] ℝ)
    (hD : alternatizeUncurryFin D = 0) (i : Fin k) (v : Fin (n+2) → P) :
    (∑ a : Fin (n+2), ((-1 : ℤ) ^ a.val) •
      numberedEdgeWedge number (Function.update η i (D (v a))) (a.removeNth v)) = 0 := by
  let F (a : Fin (n+2)) (g : Fin (n+1) → Fin (n+2)) :=
    (∏ l ∈ Finset.univ.erase i, η l (fun j ↦ v (g (number (l,j))))) *
      D (v a) (fun j ↦ v (g (number (i,j))))
  have hform (a : Fin (n+2)) : numberedEdgeWedge number (Function.update η i (D (v a))) (a.removeNth v) =
      ((6 : ℝ) ^ k)⁻¹ * ∑ ρ : Perm (Fin (n+1)), Perm.sign ρ • F a (a.succAbove ∘ ρ) := by
    rw [numberedEdgeWedge_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ _
    rw [prod_update_form η (D (v a)) i (fun l j ↦ a.removeNth v (ρ (number (l,j))))]
    rfl
  simp_rw [hform, ← mul_smul_comm]
  rw [← Finset.mul_sum, sum_insert_perms F, signedTerm_sum_zero number η D hD i v, mul_zero]

/-- The ordered product of closed differentiable edge three-forms is closed.
The numbering of the slots can be any bijection. -/
theorem extDeriv_numberedEdgeWedge {n k : ℕ} (number : Fin k × Fin 3 ≃ Fin (n+1))
    (η : Fin k → P → P [⋀^Fin 3]→L[ℝ] ℝ) {p : P}
    (hη : ∀ i, DifferentiableAt ℝ (η i) p) (hc : ∀ i, extDeriv (η i) p = 0) :
    extDeriv (fun x ↦ numberedEdgeWedge number (η · x)) p = 0 := by
  ext v
  change alternatizeUncurryFin _ v = 0
  rw [alternatizeUncurryFin_apply]
  simp only [fderiv_numberedEdgeWedge number η hη, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ sum_differentiated_edge number (η · p)
    (fderiv ℝ (η i) p) (hc i) i v

end

end Submission.Lib.DiskGraphCalculus
