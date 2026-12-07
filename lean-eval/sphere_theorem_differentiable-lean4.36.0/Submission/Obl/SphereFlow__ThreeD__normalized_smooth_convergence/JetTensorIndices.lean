import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedCovariant
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNormCoordinates

/-! Coordinates linking recursive jet arrays to tensors with finitely many slots. -/

open Finset Function

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-- Flatten the recursive derivative indices, leaving the two original tensor slots last. -/
def jetTensorTuple {α : Type*} : (k : ℕ) → JetIndex α (α × α) k → (Fin (k+2) → α)
  | 0 => fun p => ![p.1, p.2]
  | k+1 => fun p => Fin.cons p.1 (jetTensorTuple k p.2)

lemma jetTensorTuple_surjective {α : Type*} (k : ℕ) :
    Surjective (jetTensorTuple (α := α) k) := by
  induction k with
  | zero =>
    intro a
    refine ⟨(a 0,a 1), ?_⟩
    ext i
    fin_cases i <;> rfl
  | succ k ih =>
    intro a
    obtain ⟨p,hp⟩ := ih (fun i => a i.succ)
    refine ⟨(a 0,p), ?_⟩
    simp only [jetTensorTuple, hp]
    ext i
    cases i using Fin.cases <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma tensor_pair_eq_jetMetric {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (k : ℕ) (A B : TensorNorm.Covariant (E := E) (k+2)) :
    TensorNorm.pair b G (k+2) A B =
      bundlePair (jetMetric (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)
        (prolongedMetric (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)
          (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)) k)
        (fun p => A (fun i => b (jetTensorTuple k p i)))
        (fun p => B (fun i => b (jetTensorTuple k p i))) := by
  classical
  induction k with
  | zero =>
    have hmap (p : Fin n × Fin n) : (fun i => b (![p.1,p.2] i)) = ![b p.1,b p.2] := by
      ext i; fin_cases i <;> rfl
    convert TensorNorm.pair_two_eq_bundlePair b G A B using 1
    simp only [jetTensorTuple, jetMetric]
    congr 1
    · funext p; exact congrArg A (hmap p)
    · funext p; exact congrArg B (hmap p)
  | succ k ih =>
    have hmap (p : JetIndex (Fin n) (Fin n × Fin n) (k+1)) :
        (fun i => b (jetTensorTuple (k+1) p i)) =
          Fin.cons (b p.1) (fun i => b (jetTensorTuple k p.2 i)) :=
      Fin.comp_cons b p.1 (jetTensorTuple k p.2)
    let P : Fin n → Fin n → ℝ := fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j
    have hp := (bundlePair_prolonged P (jetMetric P (prolongedMetric P P) k)
      (fun i p => A.curryLeft (b i) (fun l => b (jetTensorTuple k p l)))
      (fun i p => B.curryLeft (b i) (fun l => b (jetTensorTuple k p l)))).symm
    rw [TensorNorm.pair_succ]
    simp only [traceForm, LinearMap.compl₁₂_apply, ih]
    simp only [jetMetric, hmap, ← MultilinearMap.curryLeft_apply]
    convert hp using 1
    rfl


universe u

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℝ R]

lemma prolongedConnection_action {ι κ : Type u} [Fintype ι] [Fintype κ]
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (i : ι) (p : ι × κ) (f : ι × κ → R) :
    (∑ q, prolongedConnection A Γ i p q * f q) =
      (∑ q, A i p.2 q * f (p.1,q)) - ∑ j, Γ j i p.1 * f (j,p.2) := by
  classical
  simp only [prolongedConnection, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]

lemma jetConnection_action_tensor {n : ℕ} (Γ : Fin n → Fin n → Fin n → R) (k : ℕ)
    (i : Fin n) (p : JetIndex (Fin n) (Fin n × Fin n) k) (f : (Fin (k+2) → Fin n) → R) :
    (∑ q, jetConnection (covTwoConnection Γ) Γ k i p q * f (jetTensorTuple k q)) =
      -∑ l : Fin (k+2), ∑ j, Γ j i (jetTensorTuple k p l) *
        f (update (jetTensorTuple k p) l j) := by
  classical
  induction k with
  | zero =>
    rcases p with ⟨p₀,p₁⟩
    change (∑ q, prolongedConnection (cotangentConnection Γ) Γ i (p₀,p₁) q *
      f ![q.1,q.2]) = _
    rw [prolongedConnection_action]
    have hz (j : Fin n) : update ![p₀,p₁] 0 j = ![j,p₁] := by
      ext l; fin_cases l <;> simp
    have ho (j : Fin n) : update ![p₀,p₁] 1 j = ![p₀,j] := by
      ext l; fin_cases l <;> simp
    change _ = -(∑ l : Fin 2, ∑ j, Γ j i (![p₀,p₁] l) * f (update ![p₀,p₁] l j))
    simp only [cotangentConnection, jetTensorTuple, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hz, ho, neg_mul, Finset.sum_neg_distrib]
    ring
  | succ k ih =>
    rcases p with ⟨p₀,p⟩
    change (∑ q, prolongedConnection (jetConnection (covTwoConnection Γ) Γ k) Γ i (p₀,p) q *
      f (Fin.cons q.1 (jetTensorTuple k q.2))) = _
    rw [prolongedConnection_action]
    rw [ih p (fun a => f (Fin.cons p₀ a))]
    simp only [jetTensorTuple, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update]
    ring


lemma covTwoConnection_map {S : Type*} [CommRing S] (φ : R →+* S)
    {ι : Type*} [Fintype ι] (Γ : ι → ι → ι → R) (i : ι) (p q : ι × ι) :
    φ (covTwoConnection Γ i p q) = covTwoConnection (fun a b c => φ (Γ a b c)) i p q := by
  classical
  simp only [covTwoConnection, prolongedConnection, cotangentConnection]
  split_ifs <;> simp only [map_sub, map_neg, map_zero]

lemma jetConnection_map {S : Type*} [CommRing S] (φ : R →+* S)
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (k : ℕ) (i : ι)
    (p q : JetIndex ι κ k) :
    φ (jetConnection A Γ k i p q) =
      jetConnection (fun i a b => φ (A i a b)) (fun a b c => φ (Γ a b c)) k i p q := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨p₀,p⟩
    rcases q with ⟨q₀,q⟩
    simp only [jetConnection, prolongedConnection]
    split_ifs <;> simp only [map_sub, map_zero, ih]

lemma jetConnection_covTwo_map {S : Type*} [CommRing S] (φ : R →+* S)
    {ι : Type u} [Fintype ι] (Γ : ι → ι → ι → R) (k : ℕ) (i : ι)
    (p q : JetIndex ι (ι × ι) k) :
    φ (jetConnection (covTwoConnection Γ) Γ k i p q) =
      jetConnection (covTwoConnection (fun a b c => φ (Γ a b c)))
        (fun a b c => φ (Γ a b c)) k i p q := by
  have he : (fun i p q => φ (covTwoConnection Γ i p q)) =
      covTwoConnection (fun a b c => φ (Γ a b c)) :=
    funext fun i => funext fun p => funext fun q => covTwoConnection_map φ Γ i p q
  simpa only [he] using jetConnection_map φ (covTwoConnection Γ) Γ k i p q

lemma jetMetric_map {S : Type*} [CommRing S] (φ : R →+* S)
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    (P : ι → ι → R) (G : κ → κ → R) (k : ℕ) (p q : JetIndex ι κ k) :
    φ (jetMetric P G k p q) = jetMetric (fun i j => φ (P i j)) (fun a b => φ (G a b)) k p q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨p₀,p⟩
    rcases q with ⟨q₀,q⟩
    simp only [jetMetric, prolongedMetric, map_mul, ih]

end Algebra

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
