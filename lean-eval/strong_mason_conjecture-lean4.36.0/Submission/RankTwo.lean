import Mathlib.Combinatorics.Matroid.Minor.Contract
import Submission.Hyperbolic
import Submission.WeightedIndependence

namespace Submission.RankTwo

open WeightedIndependence

variable {α : Type*} [Fintype α]

/-- Parallel nonloops are identified by equality of their singleton
closures. -/
def parallelSetoid (M : Matroid α) : Setoid α where
  r e f := M.closure {e} = M.closure {f}
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

abbrev ParallelClass (M : Matroid α) := Quotient (parallelSetoid M)

noncomputable instance parallelClassFintype (M : Matroid α) :
    Fintype (ParallelClass M) := by
  classical
  exact Quotient.fintype (parallelSetoid M)

noncomputable instance parallelClassDecidableEq (M : Matroid α) :
    DecidableEq (ParallelClass M) :=
  Classical.decEq _

/-- Sum coordinates inside each parallel class. -/
noncomputable def compress (M : Matroid α) :
    (Option α → ℝ) →ₗ[ℝ] (ℝ × (ParallelClass M → ℝ)) := by
  classical
  exact
    { toFun := fun x ↦
        (x none, fun c ↦
          ∑ e, if Quotient.mk (parallelSetoid M) e = c then x (some e) else 0)
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · funext c
          change
            (∑ e, if Quotient.mk (parallelSetoid M) e = c then
                x (some e) + y (some e) else 0) =
              (∑ e, if Quotient.mk (parallelSetoid M) e = c then x (some e) else 0) +
                ∑ e, if Quotient.mk (parallelSetoid M) e = c then y (some e) else 0
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> ring
      map_smul' := by
        intro c x
        apply Prod.ext
        · rfl
        · funext i
          change
            (∑ e, if Quotient.mk (parallelSetoid M) e = i then c * x (some e) else 0) =
              c * ∑ e, if Quotient.mk (parallelSetoid M) e = i then x (some e) else 0
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> ring }

private theorem compress_snd_apply (M : Matroid α) (x : Option α → ℝ)
    (c : ParallelClass M) :
    (compress M x).2 c =
      ∑ e, if Quotient.mk (parallelSetoid M) e = c then x (some e) else 0 := by
  rfl

private theorem compress_basis_none (M : Matroid α) :
    compress M (Pi.basisFun ℝ (Option α) none) =
      ((1, 0) : ℝ × (ParallelClass M → ℝ)) := by
  classical
  ext c
  · simp [compress, Pi.basisFun_apply]
  · simp [compress, Pi.basisFun_apply]

private theorem compress_basis_some (M : Matroid α) (e : α) :
    compress M (Pi.basisFun ℝ (Option α) (some e)) =
      (0, fun c ↦ if Quotient.mk (parallelSetoid M) e = c then 1 else 0) := by
  classical
  ext c
  · simp [compress, Pi.basisFun_apply]
  · rw [compress_snd_apply]
    simp only [Pi.basisFun_apply]
    rw [Fintype.sum_eq_single e]
    · simp
    · intro f hfe
      by_cases hfc : Quotient.mk (parallelSetoid M) f = c
      · simp only [hfc, if_true]
        rw [Pi.single_eq_of_ne]
        exact fun h ↦ hfe (Option.some.inj h)
      · simp [hfc]

private theorem completeForm_basis_none_none {M : Matroid α} (D : ℝ) :
    Hyperbolic.completeMultipartiteForm (C := ParallelClass M) D
        ((1, 0) : ℝ × (ParallelClass M → ℝ)) (1, 0) = D * (D - 1) := by
  simp [Hyperbolic.completeMultipartiteForm]

private theorem completeForm_basis_none_some {M : Matroid α} (D : ℝ) (e : α) :
    Hyperbolic.completeMultipartiteForm (C := ParallelClass M) D
        ((1, 0) : ℝ × (ParallelClass M → ℝ))
        (0, fun c ↦ if Quotient.mk (parallelSetoid M) e = c then 1 else 0) = D - 1 := by
  classical
  simp [Hyperbolic.completeMultipartiteForm]

private theorem completeForm_basis_some_some {M : Matroid α} (D : ℝ) (e f : α) :
    Hyperbolic.completeMultipartiteForm (C := ParallelClass M) D
        (0, fun c ↦ if Quotient.mk (parallelSetoid M) e = c then 1 else 0)
        (0, fun c ↦ if Quotient.mk (parallelSetoid M) f = c then 1 else 0) =
      if Quotient.mk (parallelSetoid M) e = Quotient.mk (parallelSetoid M) f then 0 else 1 := by
  classical
  by_cases h : Quotient.mk (parallelSetoid M) e = Quotient.mk (parallelSetoid M) f
  · simp [Hyperbolic.completeMultipartiteForm, h]
  · simp [Hyperbolic.completeMultipartiteForm, h]

theorem hessian_two_none_none {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (p : Option α → ℝ) :
    Polynomial.hessian (independencePoly N 2 M) p none none =
      (N : ℝ) * (N - 1 : ℕ) := by
  rw [Polynomial.hessian,
    pderiv_none_independencePoly M (by omega) hN, MvPolynomial.pderiv_C_mul,
    pderiv_none_independencePoly M (by omega) (by omega)]
  simp
  rw [Nat.cast_sub (by omega : 1 ≤ N)]
  ring

theorem hessian_two_none_some {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (hloopless : ∀ e, M.IsNonloop e) (p : Option α → ℝ) (e : α) :
    Polynomial.hessian (independencePoly N 2 M) p none (some e) =
      (N - 1 : ℕ) := by
  rw [Polynomial.hessian,
    pderiv_some_independencePoly M e (hloopless e) (by omega) (by omega),
    pderiv_none_independencePoly (M.contract {e}) (by omega) (by omega)]
  simp

omit [Fintype α] in
private theorem contractElem_isNonloop_iff_quotient_ne (M : Matroid α)
    (hground : M.E = Set.univ) (hloopless : ∀ e, M.IsNonloop e) (e f : α) :
    (M.contract {f}).IsNonloop e ↔
      Quotient.mk (parallelSetoid M) e ≠ Quotient.mk (parallelSetoid M) f := by
  rw [Matroid.contract_isNonloop_iff]
  simp only [hground, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · intro hmem hq
    have hcl : M.closure {e} = M.closure {f} := Quotient.exact hq
    exact hmem (by rw [← hcl]; exact M.mem_closure_self e)
  · intro hq hmem
    apply hq
    apply Quotient.sound
    exact (hloopless e).closure_eq_of_mem_closure hmem

theorem hessian_two_some_some {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (hground : M.E = Set.univ) (hloopless : ∀ e, M.IsNonloop e)
    (p : Option α → ℝ) (e f : α) :
    Polynomial.hessian (independencePoly N 2 M) p (some e) (some f) =
      if Quotient.mk (parallelSetoid M) e = Quotient.mk (parallelSetoid M) f then 0 else 1 := by
  rw [Polynomial.hessian,
    pderiv_some_independencePoly M f (hloopless f) (by omega) (by omega)]
  by_cases hq : Quotient.mk (parallelSetoid M) e = Quotient.mk (parallelSetoid M) f
  · have hn : ¬(M.contract {f}).IsNonloop e :=
      fun h ↦ (contractElem_isNonloop_iff_quotient_ne M hground hloopless e f).mp h hq
    rw [pderiv_some_eq_zero_of_not_isNonloop _ _ _ _ hn, map_zero]
    simp [hq]
  · have hn : (M.contract {f}).IsNonloop e :=
      (contractElem_isNonloop_iff_quotient_ne M hground hloopless e f).mpr hq
    rw [pderiv_some_independencePoly (M.contract {f}) e hn (by omega) (by omega)]
    simp [hq]

/-- The degree-two weighted independence Hessian is the pullback of the
complete-multipartite form on parallel classes. -/
theorem hessianForm_two_eq_complete_comp {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (hground : M.E = Set.univ) (hloopless : ∀ e, M.IsNonloop e)
    (p : Option α → ℝ) :
    Polynomial.hessianForm (independencePoly N 2 M) p =
      (Hyperbolic.completeMultipartiteForm (C := ParallelClass M) (N : ℝ)).comp
        (compress M) (compress M) := by
  classical
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    norm_num [Nat.cast_sub (by omega : 1 ≤ N)]
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Option α))
  intro i j
  cases i with
  | none =>
      cases j with
      | none =>
          simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
            compress_basis_none, completeForm_basis_none_none]
          simpa only [hcast] using hessian_two_none_none hN M p
      | some e =>
          simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
            compress_basis_none, compress_basis_some, completeForm_basis_none_some]
          simpa only [hcast] using hessian_two_none_some hN M hloopless p e
  | some e =>
      cases j with
      | none =>
          rw [Polynomial.hessianForm_basis,
            Polynomial.hessian_comm (independencePoly N 2 M) p (some e) none]
          simp only [LinearMap.BilinForm.comp_apply, compress_basis_some,
            compress_basis_none]
          rw [(Hyperbolic.completeMultipartiteForm_isSymm
            (C := ParallelClass M) (N : ℝ)).eq]
          rw [completeForm_basis_none_some]
          simpa only [hcast] using hessian_two_none_some hN M hloopless p e
      | some f =>
          simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
            compress_basis_some, completeForm_basis_some_some]
          exact hessian_two_some_some hN M hground hloopless p e f

/-- Degree two is the base of the Hessian induction. -/
theorem hessianForm_two_hyperbolic {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (hground : M.E = Set.univ) (hloopless : ∀ e, M.IsNonloop e)
    (hcard : (Fintype.card α : ℝ) ≤ N) (p : Option α → ℝ) :
    Hyperbolic.IsHyperbolicAt
      (Polynomial.hessianForm (independencePoly N 2 M) p)
      (fun i ↦ if i = none then 1 else 0) := by
  classical
  rw [hessianForm_two_eq_complete_comp hN M hground hloopless]
  have hbase := Hyperbolic.completeMultipartiteForm_hyperbolic
    (C := ParallelClass M) (N : ℝ) (by exact_mod_cast hN) ?_
  · apply hbase.comp (compress M)
    ext i <;> simp [compress]
  · calc
      (Fintype.card (ParallelClass M) : ℝ) ≤ Fintype.card α := by
        exact_mod_cast Fintype.card_le_of_injective (f := Quotient.out) (by
          intro a b hab
          calc
            a = Quotient.mk (parallelSetoid M) a.out := (Quotient.out_eq a).symm
            _ = Quotient.mk (parallelSetoid M) b.out := congrArg _ hab
            _ = b := Quotient.out_eq b)
      _ ≤ N := hcard

theorem hessianForm_two_hyperbolic_at_pos {N : ℕ} (hN : 2 ≤ N) (M : Matroid α)
    (hground : M.E = Set.univ) (hloopless : ∀ e, M.IsNonloop e)
    (hcard : (Fintype.card α : ℝ) ≤ N) (p : Option α → ℝ)
    (hp : ∀ i, 0 < p i) :
    Hyperbolic.IsHyperbolicAt
      (Polynomial.hessianForm (independencePoly N 2 M) p) p := by
  have hunit := hessianForm_two_hyperbolic hN M hground hloopless hcard p
  apply hunit.of_pos (Polynomial.hessianForm_isSymm _ _)
  rw [Polynomial.hessianForm_point_point
    (WeightedIndependence.independencePoly_isHomogeneous N 2 M)]
  have heval := WeightedIndependence.eval_independencePoly_pos M hN p hp
  norm_num
  positivity

end Submission.RankTwo
