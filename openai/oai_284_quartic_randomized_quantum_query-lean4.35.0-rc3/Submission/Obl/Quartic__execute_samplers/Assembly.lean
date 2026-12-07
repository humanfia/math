import ChallengeDeps
import Submission.Obl.Quartic__execute_samplers.Stopping

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open QueryComplexity
open scoped BigOperators

noncomputable def massExpect {n w c : ℕ} (A : QuantumAlgorithm n w c)
    (x : Fin n → Bool) (f : QBasis n w → ℝ) : ℝ :=
  ∑ s, f s * Complex.normSq (A.finalState x s)

/-- Normalization, query padding, and coherent composition are the three
    standard-model interfaces used by the finite-history assembly. -/
def Normalized : Prop := ∀ {n w c : ℕ} (A : QuantumAlgorithm n w c) (x : Fin n → Bool),
  (∑ s, Complex.normSq (A.finalState x s)) = 1

def Padding : Prop := ∀ {n w q : ℕ} (C : ℕ) (A : QuantumAlgorithm n w q),
  q ≤ C → ∃ (W : ℕ) (B : QuantumAlgorithm n W (2 * (C + 1)))
    (decode : QBasis n W → QBasis n w),
    ∀ x f, massExpect B x (fun s => f (decode s)) = massExpect A x f

def Bind : Prop := ∀ {n w q r : ℕ} (A : QuantumAlgorithm n w q)
    (v : QBasis n w → ℕ) (B : ∀ s : QBasis n w, QuantumAlgorithm n (v s) r),
    ∃ (W : ℕ) (D : QuantumAlgorithm n W (q + r))
      (decode : QBasis n W → (Σ s : QBasis n w, QBasis n (v s))),
      ∀ (x : Fin n → Bool) (f : (Σ s : QBasis n w, QBasis n (v s)) → ℝ),
        massExpect D x (fun s => f (decode s)) =
        massExpect A x (fun s => massExpect (B s) x (fun u => f ⟨s, u⟩))

noncomputable def constantAlgorithm (n c : ℕ) (hn : 1 ≤ n) : QuantumAlgorithm n 1 c where
  U _ := 1
  init := (⟨0, hn⟩, false, ⟨0, by omega⟩)
  accept _ := false

lemma massExpect_const (hnorm : Normalized) {n w c : ℕ}
    (A : QuantumAlgorithm n w c) (x : Fin n → Bool) (a : ℝ) :
    massExpect A x (fun _ => a) = a := by
  simp only [massExpect, ← Finset.mul_sum, hnorm A x, mul_one]

lemma sampler_total (hnorm : Normalized) {n m w c : ℕ}
    (A : QuantumAlgorithm n w c) (read : QBasis n w → Option (Fin m))
    (x : Fin n → Bool) :
    (∑ s, if read s = none then Complex.normSq (A.finalState x s) else 0) +
      (∑ p : Fin m, ∑ s, if read s = some p then Complex.normSq (A.finalState x s) else 0) = 1 := by
  have h := sum_optional_readout (fun s => Complex.normSq (A.finalState x s)) read (fun _ => 1)
  simpa only [one_mul, hnorm A x] using h.symm

/-- Finite histories can be assembled once the standard-model primitives are supplied. -/
theorem assemble (hnorm : Normalized) (hpad : Padding) (hbind : Bind)
    (n m T C : ℕ) (hn : 1 ≤ n)
    (w q : List (Fin m) → ℕ) (A : ∀ h, QuantumAlgorithm n (w h) (q h))
    (read : ∀ h, QBasis n (w h) → Option (Fin m))
    (hcap : ∀ h, h.length < T → q h ≤ C) :
    ∀ (t : ℕ) (h : List (Fin m)), h.length + t ≤ T →
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (2 * (C + 1) * t))
      (output : QBasis n W → List (Fin m)),
      (∀ s, (output s).length ≤ h.length + t) ∧
      ∀ (x : Fin n → Bool) (f : List (Fin m) → ℝ),
        massExpect B x (fun s => f (output s)) =
        stoppingExpect
          (fun h => ∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0)
          (fun h p => ∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0)
          f t h := by
  classical
  intro t
  induction t with
  | zero =>
    intro h hh
    refine ⟨1, constantAlgorithm n _ hn, fun _ => h, ?_, ?_⟩
    · simp
    · intro x f
      exact massExpect_const hnorm _ x (f h)
  | succ t ih =>
    intro h hh
    let d := 2 * (C + 1)
    let target := fun (o : Option (Fin m)) (x : Fin n → Bool) (f : List (Fin m) → ℝ) =>
      match o with
      | none => f h
      | some p => stoppingExpect
          (fun h => ∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0)
          (fun h p => ∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0)
          f t (p :: h)
    have children : ∀ o : Option (Fin m),
        ∃ (W : ℕ) (B : QuantumAlgorithm n W (d * t))
          (out : QBasis n W → List (Fin m)),
          (∀ s, (out s).length ≤ h.length + (t + 1)) ∧
          ∀ x f, massExpect B x (fun s => f (out s)) = target o x f := by
      intro o
      cases o with
      | none =>
        refine ⟨1, constantAlgorithm n _ hn, fun _ => h, ?_, ?_⟩
        · intro s; change h.length ≤ h.length + (t + 1); omega
        · intro x f
          exact massExpect_const hnorm _ x (f h)
      | some p =>
        obtain ⟨W, B, out, hb, he⟩ := ih (p :: h) (by simp only [List.length_cons]; omega)
        refine ⟨W, B, out, ?_, he⟩
        intro s
        have := hb s
        simp only [List.length_cons] at this
        omega
    choose v child out hbound heq using children
    obtain ⟨w₀, A₀, decode₀, h₀⟩ := hpad C (A h) (hcap h (by omega))
    let label : QBasis n w₀ → Option (Fin m) := fun s => read h (decode₀ s)
    obtain ⟨W, D, decode, hD⟩ := hbind A₀ (fun s => v (label s)) (fun s => child (label s))
    have result : ∃ (W : ℕ) (B : QuantumAlgorithm n W (d + d * t))
        (output : QBasis n W → List (Fin m)),
        (∀ s, (output s).length ≤ h.length + (t + 1)) ∧
        ∀ x f, massExpect B x (fun s => f (output s)) =
          stoppingExpect
            (fun h => ∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0)
            (fun h p => ∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0)
            f (t + 1) h := by
      refine ⟨W, D, fun s => out (label (decode s).1) (decode s).2, ?_, ?_⟩
      · intro s; exact hbound _ _
      · intro x f
        change massExpect D x (fun s =>
          (fun z : Σ s : QBasis n w₀, QBasis n (v (label s)) => f (out (label z.1) z.2))
            (decode s)) = _
        rw [hD x (fun z => f (out (label z.1) z.2))]
        simp_rw [heq]
        change massExpect A₀ x (fun s => target (read h (decode₀ s)) x f) = _
        rw [h₀ x (fun s => target (read h s) x f)]
        unfold massExpect
        rw [sum_optional_readout (fun s => Complex.normSq ((A h).finalState x s))
          (read h) (fun o => target o x f)]
        simp only [target, stoppingExpect, mul_comm]
    have hc : d + d * t = 2 * (C + 1) * (t + 1) := by dsimp [d]; ring
    rw [hc] at result
    exact result

theorem execute_of_primitives (hnorm : Normalized) (hpad : Padding) (hbind : Bind) : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T C : ℕ), 1 ≤ n → 1 ≤ m → ∀ (w q : List (Fin m) → ℕ) (A : ∀ h : List (Fin m), QueryComplexity.QuantumAlgorithm n (w h) (q h)) (read : ∀ h : List (Fin m), QueryComplexity.QBasis n (w h) → Option (Fin m)), (∀ h : List (Fin m), h.length < T → q h ≤ C) → ∃ (W Q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W Q) (output : QueryComplexity.QBasis n W → List (Fin m)), Q ≤ K * T * (C + 1) ∧ (∀ s, (output s).length ≤ T) ∧ ∀ (x : Fin n → Bool) (i : Fin m) (miss : ℕ → List (Fin m) → ℝ), (∀ h : List (Fin m), miss 0 h = if i ∈ h then 0 else 1) → (∀ (t : ℕ) (h : List (Fin m)), miss (t + 1) h = if i ∈ h then 0 else (∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0) + ∑ p : Fin m, (∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0) * miss t (p :: h)) → (∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) = 1 - miss T [] := by
  classical
  refine ⟨2, by decide, ?_⟩
  intro n m T C hn hm w q A read hcap
  obtain ⟨W, B, output, hlen, hexpect⟩ :=
    assemble hnorm hpad hbind n m T C hn w q A read hcap T [] (by simp)
  refine ⟨W, 2 * (C + 1) * T, B, output, ?_, ?_, ?_⟩
  · exact le_of_eq (by ring)
  · simpa using hlen
  · intro x i miss hzero hstep
    have he := hexpect x (fun h => if i ∈ h then 1 else 0)
    rw [stoppingExpect_hit _ _ (fun h => sampler_total hnorm (A h) (read h) x)
      i miss hzero hstep] at he
    simpa only [massExpect, ite_mul, one_mul, zero_mul] using he

end Submission.Obl.Quartic__execute_samplers
