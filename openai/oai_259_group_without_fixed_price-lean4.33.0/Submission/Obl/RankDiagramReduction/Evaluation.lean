import Submission.Obl.RankDiagramReduction.Interfaces

set_option autoImplicit false

namespace Submission.Obl.RankDiagramReduction.Encoding

@[simp] theorem eval_nil {n : ℕ} {G : Type} [Group G] (x : Fin n → G) :
    wordEval x [] = 1 := rfl

@[simp] theorem eval_append {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (U V : List (Fin n × Bool)) : wordEval x (U ++ V) = wordEval x U * wordEval x V := by
  simp [wordEval, List.map_append, List.prod_append]

@[simp] theorem eval_cons {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (u : Fin n × Bool) (V : List (Fin n × Bool)) :
    wordEval x (u :: V) = (if u.2 then x u.1 else (x u.1)⁻¹) * wordEval x V := rfl

theorem eval_flatMap {n : ℕ} {G I : Type} [Group G] (x : Fin n → G)
    (K : List I) (f : I → List (Fin n × Bool)) :
    wordEval x (K.flatMap f) = (K.map (fun i => wordEval x (f i))).prod := by
  induction K with
  | nil => simp
  | cons a K ih => simp [ih]

theorem eval_inverse {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (U : List (Fin n × Bool)) : wordEval x (inverseSignedWord U) = (wordEval x U)⁻¹ := by
  induction U with
  | nil => simp [inverseSignedWord, wordEval]
  | cons a U ih =>
    simp only [inverseSignedWord, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, eval_append] at *
    rw [ih]
    cases ha : a.2 <;> simp [wordEval, ha]

theorem eval_signed_not {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) :
    wordEval x (signedRow c t (!b)) = (wordEval x (signedRow c t b))⁻¹ := by
  cases b <;> simp [signedRow, eval_inverse]

noncomputable def rotationPrefix {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (U : List (Fin n × Bool)) (k : ℕ) : G :=
  wordEval x (U.take (k % U.length))

theorem eval_rotate {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (U : List (Fin n × Bool)) (k : ℕ) :
    wordEval x (U.rotate k) = (rotationPrefix x U k)⁻¹ * wordEval x U * rotationPrefix x U k := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have h := eval_append x (U.take (k % U.length)) (U.drop (k % U.length))
  rw [List.take_append_drop] at h
  rw [h]
  simp [rotationPrefix]

theorem eval_portWord {n N d : ℕ} {L : Type} [Group L] (y : Fin n → L)
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool)) (v : Option (Fin N)) :
    wordEval y (portWord p l g v) = valueBoundary p
      (fun i => if (l i).2 then y (l i).1 else (y (l i).1)⁻¹)
      (fun i => wordEval y (g i)) v := by
  simp [portWord, eval_flatMap, valueBoundary]

theorem face_lift {n d : ℕ} {G L : Type} [Group G] [Group L]
    (x : Fin n → G) (y : Fin n → L) (A : Finset (Fin n))
    (l : Fin d → Fin n × Bool) (g : Fin d → List (Fin n × Bool))
    (φ : Equiv.Perm (Fin d)) (hg : properGaps A l g)
    (hlift : coefficientLift A x y) (hface : faceEquationsFin x g φ) :
    faceEquationsFin y g φ := by
  intro i
  let K := List.range (Function.minimalPeriod φ i)
  let f := fun j => g ((φ ^ j) i)
  have hA : ∀ u ∈ K.flatMap f, u.1 ∈ A := by
    intro u hu
    obtain ⟨j, hj, hu⟩ := List.mem_flatMap.mp hu
    exact (hg ((φ ^ j) i)).2 u hu
  have hX : wordEval x (K.flatMap f) = 1 := by
    rw [eval_flatMap]
    exact hface i
  have hY := hlift (K.flatMap f) hA hX
  rw [eval_flatMap] at hY
  exact hY

theorem pairing_no_fixed {n d : ℕ} (l : Fin d → Fin n × Bool)
    (α : Equiv.Perm (Fin d)) (hp : pairingFin l α) : ∀ i, α i ≠ i := by
  intro i hi
  have hs := congrArg Prod.snd (hp.2 i)
  rw [hi] at hs
  cases h : (l i).2 <;> simp [h] at hs

theorem pairing_eval {n d : ℕ} {L : Type} [Group L] (y : Fin n → L)
    (l : Fin d → Fin n × Bool) (α : Equiv.Perm (Fin d)) (hp : pairingFin l α) :
    ∀ i, (if (l (α i)).2 then y (l (α i)).1 else (y (l (α i)).1)⁻¹) =
      (if (l i).2 then y (l i).1 else (y (l i).1)⁻¹)⁻¹ := by
  intro i
  rw [hp.2 i]
  cases (l i).2 <;> simp

theorem prod_conjugate {I L : Type} [Group L] (K : List I) (f : I → L) (a : L) :
    (K.map (fun i => a * f i * a⁻¹)).prod = a * (K.map f).prod * a⁻¹ := by
  induction K with
  | nil => simp
  | cons i K ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

end Submission.Obl.RankDiagramReduction.Encoding
