/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TraceAlgebra
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Calc

/-!
# Basis-independent norms for covariant tensors

The tensor pairing is an iterated metric trace. This definition has a finite
coordinate formula and is invariant under a change of basis, so its local
smooth coordinate realizations agree on overlaps.
-/

open Finset
open scoped ContDiff

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
namespace TensorNorm

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covariant (k : ℕ) := MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ

/-- Evaluation of a zero-tensor. -/
def evalZero : Covariant (E := E) 0 →ₗ[ℝ] ℝ where
  toFun A := A Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insertion of a vector in the first covariant slot. -/
def insertFirst (k : ℕ) (v : E) : Covariant (E := E) (k + 1) →ₗ[ℝ] Covariant (E := E) k :=
  (LinearMap.applyₗ v).comp (multilinearCurryLeftEquiv (RingHom.id ℝ) (fun _ : Fin (k + 1) => E) ℝ).toLinearMap

@[simp] lemma insertFirst_apply (k : ℕ) (v : E) (A : Covariant (E := E) (k + 1)) :
    insertFirst k v A = A.curryLeft v := rfl

/-- Pair two covariant tensors by contracting each pair of indices with the
inverse Gram matrix. -/
noncomputable def pair {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    (k : ℕ) → Covariant (E := E) k →ₗ[ℝ] Covariant (E := E) k →ₗ[ℝ] ℝ
  | 0 => (LinearMap.mul ℝ ℝ).compl₁₂ evalZero evalZero
  | k + 1 => ∑ i, ∑ j, (Matrix.of fun a c => G (b a) (b c))⁻¹ i j •
      (pair b G k).compl₁₂ (insertFirst k (b i)) (insertFirst k (b j))

lemma pair_zero {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A B : Covariant (E := E) 0) :
    pair b G 0 A B = A Fin.elim0 * B Fin.elim0 := rfl

lemma pair_succ {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (k : ℕ) (A B : Covariant (E := E) (k + 1)) :
    pair b G (k + 1) A B =
      traceForm b (fun v w => G v w) (fun v w => pair b G k (A.curryLeft v) (B.curryLeft w)) := by
  simp only [pair, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply, insertFirst_apply, traceForm]

variable [FiniteDimensional ℝ E]

/-- The coordinate contraction does not depend on the chosen basis. -/
theorem pair_eq_basis {n : ℕ} (b e : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : (Matrix.of fun a c => G (b a) (b c)).det ≠ 0) (k : ℕ)
    (A B : Covariant (E := E) k) : pair b G k A B = pair e G k A B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pair_succ, pair_succ]
    have h := traceForm_eq_basis b e G ((pair b G k).compl₁₂ A.curryLeft B.curryLeft) hG
    refine h.trans ?_
    unfold traceForm
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ (ih _ _)

/-- In an orthonormal frame the outermost contraction is a sum of pairings. -/
theorem pair_succ_orthonormal {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (e : Fin n → E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (k : ℕ) (A B : Covariant (E := E) (k + 1)) :
    pair b G (k + 1) A B = ∑ i, pair b G k (A.curryLeft (e i)) (B.curryLeft (e i)) := by
  rw [pair_succ]
  exact traceForm_eq_sum_orthonormal hn b G
    ((pair b G k).compl₁₂ A.curryLeft B.curryLeft) hGs e he

/-- The squared tensor norm is nonnegative. -/
theorem pair_self_nonneg {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (k : ℕ) (A : Covariant (E := E) k) : 0 ≤ pair b G k A A := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn G hGs hGp
  induction k with
  | zero => exact mul_self_nonneg _
  | succ k ih =>
    rw [pair_succ_orthonormal hn b G hGs e he]
    exact sum_nonneg fun i _ => ih _

/-- The induced tensor pairing is symmetric. -/
theorem pair_symm {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (k : ℕ) (A B : Covariant (E := E) k) : pair b G k A B = pair b G k B A := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn G hGs hGp
  induction k with
  | zero => exact mul_comm _ _
  | succ k ih =>
    rw [pair_succ_orthonormal hn b G hGs e he,
      pair_succ_orthonormal hn b G hGs e he]
    exact sum_congr rfl fun i _ => ih _ _

/-- Smooth coefficient families have smooth tensor contractions. -/
theorem pair_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x (b i) (b j)) s)
    (hdet : ∀ x ∈ s, (Matrix.of fun i j => G x (b i) (b j)).det ≠ 0)
    (k : ℕ) (A B : X → Covariant (E := E) k)
    (hA : ∀ v, ContDiffOn ℝ ∞ (fun x => A x v) s)
    (hB : ∀ v, ContDiffOn ℝ ∞ (fun x => B x v) s) :
    ContDiffOn ℝ ∞ (fun x => pair b (G x) k (A x) (B x)) s := by
  induction k with
  | zero => exact (hA Fin.elim0).mul (hB Fin.elim0)
  | succ k ih =>
    simp only [pair_succ, traceForm]
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (invMat_contDiffOn hG hdet i j).mul
      (ih (fun x => (A x).curryLeft (b i)) (fun x => (B x).curryLeft (b j))
        (fun v => hA (Fin.cons (b i) v)) (fun v => hB (Fin.cons (b j) v)))

omit [FiniteDimensional ℝ E] in
lemma curryLeft_compLinearMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : F →ₗ[ℝ] E) {k : ℕ} (A : Covariant (E := E) (k + 1)) (v : F) :
    (A.compLinearMap (fun _ => L)).curryLeft v =
      (A.curryLeft (L v)).compLinearMap (fun _ => L) := by
  ext w
  simp only [MultilinearMap.curryLeft_apply, MultilinearMap.compLinearMap_apply]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Pulling back a tensor and a metric preserves their contraction, with the
basis transported by the same linear equivalence. -/
theorem pair_comp_equiv_map_basis
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ F) (e : F ≃ₗ[ℝ] E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (k : ℕ) (A B : Covariant (E := E) k) :
    pair b (G.compl₁₂ e.toLinearMap e.toLinearMap) k
      (A.compLinearMap (fun _ => e.toLinearMap)) (B.compLinearMap (fun _ => e.toLinearMap)) =
      pair (b.map e) G k A B := by
  induction k with
  | zero =>
    simp only [pair_zero, MultilinearMap.compLinearMap_apply]
    congr 2 <;> funext i <;> exact Fin.elim0 i
  | succ k ih =>
    simp only [pair_succ, traceForm, LinearMap.compl₁₂_apply, Module.Basis.map_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [curryLeft_compLinearMap, curryLeft_compLinearMap]
    exact congrArg _ (ih _ _)

/-- Basis-free invariance of the tensor contraction under a linear equivalence. -/
theorem pair_comp_equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ F) (c : Module.Basis (Fin n) ℝ E)
    (e : F ≃ₗ[ℝ] E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : (Matrix.of fun i j => G (c i) (c j)).det ≠ 0)
    (k : ℕ) (A B : Covariant (E := E) k) :
    pair b (G.compl₁₂ e.toLinearMap e.toLinearMap) k
      (A.compLinearMap (fun _ => e.toLinearMap)) (B.compLinearMap (fun _ => e.toLinearMap)) =
      pair c G k A B := by
  rw [pair_comp_equiv_map_basis]
  exact (pair_eq_basis c (b.map e) G hG k A B).symm

end TensorNorm
end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
