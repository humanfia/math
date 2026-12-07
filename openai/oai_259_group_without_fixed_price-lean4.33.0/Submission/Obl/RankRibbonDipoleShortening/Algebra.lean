import Submission.Obl.RankRibbonDipoleShortening.Encoding

set_option autoImplicit false

namespace Submission.Obl.RankRibbonDipoleShortening

open Submission.Lib.RankWordMatching

variable {D I L : Type} [Group L]

theorem eval_portWord {n : ℕ} (y : Fin n → L) (l : D → Letter n)
    (g : D → Word n) (P : List D) :
    wordEval y (portWord l g P) =
      (P.map (fun i => letterValue y (l i) * wordEval y (g i))).prod := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    change wordEval y (l i :: (g i ++ portWord l g P)) = _
    simp only [wordEval, value_cons, value_append, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem portWord_rotate {n : ℕ} (l : D → Letter n) (g : D → Word n)
    (P : List D) (k : ℕ) :
    ∃ j, portWord l g (P.rotate k) = (portWord l g P).rotate j := by
  refine ⟨(portWord l g (P.take (k % P.length))).length, ?_⟩
  rw [List.rotate_eq_drop_append_take_mod, portWord, List.flatMap_append]
  have hsplit : portWord l g P = portWord l g (P.take (k % P.length)) ++
      portWord l g (P.drop (k % P.length)) := by
    simp only [portWord, ← List.flatMap_append, List.take_append_drop]
  rw [hsplit]
  exact (List.rotate_append_length_eq _ _).symm

noncomputable def rotationPrefix {n : ℕ} (y : Fin n → L) (W : Word n) (k : ℕ) : L :=
  wordEval y (W.take (k % W.length))

theorem eval_rotate {n : ℕ} (y : Fin n → L) (W : Word n) (k : ℕ) :
    wordEval y (W.rotate k) = (rotationPrefix y W k)⁻¹ * wordEval y W * rotationPrefix y W k := by
  rw [List.rotate_eq_drop_append_take_mod]
  change value y (W.drop (k % W.length) ++ W.take (k % W.length)) = _
  rw [value_append]
  have h := value_append y (W.take (k % W.length)) (W.drop (k % W.length))
  rw [List.take_append_drop] at h
  change value y (W.drop (k % W.length)) * value y (W.take (k % W.length)) =
    (rotationPrefix y W k)⁻¹ * value y W * rotationPrefix y W k
  rw [h]
  simp [rotationPrefix, wordEval, mul_assoc]

theorem eval_signed_not {n : ℕ} (y : Fin n → L) (c : Fin n → Fin 100 → Fin n)
    (v : Fin n) (b : Bool) :
    wordEval y (signedRow c v (!b)) = (wordEval y (signedRow c v b))⁻¹ := by
  cases b
  · change value y (rowWord c v) = (value y (inverseWord (rowWord c v)))⁻¹
    rw [value_inverseWord, inv_inv]
  · change value y (inverseWord (rowWord c v)) = (value y (rowWord c v))⁻¹
    exact value_inverseWord y _

theorem prod_conjugate (P : List I) (f : I → L) (a : L) :
    (P.map (fun i => a * f i * a⁻¹)).prod = a * (P.map f).prod * a⁻¹ := by
  induction P with
  | nil => simp
  | cons i P ih => simp only [List.map_cons, List.prod_cons, ih]; group

theorem gauge_labels [Finite D] (ρ α : Equiv.Perm D) (z b : D → L)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hf : ∀ i, Submission.Lib.PermutationPotentials.orbitProduct (α * ρ) b i
      (Function.minimalPeriod (α * ρ) i) = 1) :
    ∃ (t e : D → L), (∀ i, e (α i) = (e i)⁻¹) ∧
      (∀ i, e i = t i * (z i * b i) * (t (ρ i))⁻¹) ∧
      (∀ i, e i = t i * z i * (t (α i))⁻¹) := by
  obtain ⟨u, hu⟩ := Submission.Lib.PermutationPotentials.exists_facePotential (α * ρ) b hf
  let t := fun i => u (α i)
  let e := fun i => u (α i) * z i * (u i)⁻¹
  refine ⟨t, e, ?_, ?_, ?_⟩
  · intro i
    simp only [e, hα, hz, mul_inv_rev, inv_inv, mul_assoc]
  · intro i
    change _ = _ * _ * (u ((α * ρ) i))⁻¹
    rw [hu]
    dsimp only [e, t]
    group
  · intro i
    simp only [e, t, hα]

theorem gauge_cycle_product (ρ : Equiv.Perm D) (x e t : D → L)
    (he : ∀ i, e i = t i * x i * (t (ρ i))⁻¹) (i : D) (U : List D)
    (hp : (i :: U).rotate 1 = (i :: U).map ρ) :
    ((i :: U).map e).prod = t i * ((i :: U).map x).prod * (t i)⁻¹ := by
  calc
    _ = ((i :: U).map (fun j => t j * x j * (t (ρ j))⁻¹)).prod := by
      congr 1
      exact List.map_congr_left (fun j _ => he j)
    _ = _ := Submission.Lib.PermutationPotentials.portProduct_gauge ρ x t i U hp

theorem gauge_port_products {V : Type} (q : D → V) (p : V → List D)
    (ρ : Equiv.Perm D) (hp : Ports q p ρ) (x e t : D → L)
    (he : ∀ i, e i = t i * x i * (t (ρ i))⁻¹) :
    ∃ a : V → L, ∀ v, ((p v).map e).prod = a v * ((p v).map x).prod * (a v)⁻¹ := by
  classical
  have h : ∀ v, ∃ a : L, ((p v).map e).prod = a * ((p v).map x).prod * a⁻¹ := by
    intro v
    cases hv : p v with
    | nil =>
      have hh := (hp v).2.1
      simp [hv] at hh
    | cons i U =>
      exact ⟨t i, gauge_cycle_product ρ x e t he i U (by simpa [hv] using (hp v).2.2.1)⟩
  exact ⟨fun v => (h v).choose, fun v => (h v).choose_spec⟩

theorem prod_filter_neutral (P : List I) (test : I → Bool) (f : I → L)
    (hf : ∀ i, test i = false → f i = 1) :
    ((P.filter test).map f).prod = (P.map f).prod := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    cases hi : test i with
    | false => simp [hi, hf i hi, ih]
    | true => simp [hi, ih]

theorem factor_to_rows {n N : ℕ} (y : Fin n → L)
    (c : Fin n → Fin 100 → Fin n) (W : Word n) (r : Fin N → Fin n)
    (s : Fin N → Bool) (h : Option (Fin N) → ℕ)
    (B : Option (Fin N) → L) (a : Option (Fin N) → L)
    (P : List (L × Fin N))
    (hout : B none = a none * wordEval y (W.rotate (h none)) * (a none)⁻¹)
    (hin : ∀ e ∈ P, B (some e.2) = a (some e.2) *
      wordEval y ((signedRow c (r e.2) (s e.2)).rotate (h (some e.2))) * (a (some e.2))⁻¹)
    (heq : (P.map (fun e => e.1 * (B (some e.2))⁻¹ * e.1⁻¹)).prod = B none) :
    ∃ T : List (L × (Fin n × Bool)), T.length = P.length ∧
      (T.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod = wordEval y W := by
  let A := a none * (rotationPrefix y W (h none))⁻¹
  let K := fun v => a (some v) * (rotationPrefix y (signedRow c (r v) (s v)) (h (some v)))⁻¹
  let T := P.map (fun e => (A⁻¹ * e.1 * K e.2, (r e.2, !(s e.2))))
  have houter : B none = A * wordEval y W * A⁻¹ := by rw [hout, eval_rotate]; dsimp only [A]; group
  have hinner : ∀ e ∈ P, (B (some e.2))⁻¹ =
      K e.2 * wordEval y (signedRow c (r e.2) (!(s e.2))) * (K e.2)⁻¹ := by
    intro e he
    rw [hin e he, eval_rotate, eval_signed_not]
    dsimp only [K]
    group
  have hterm : ∀ e ∈ P,
      (A⁻¹ * e.1 * K e.2) * wordEval y (signedRow c (r e.2) (!(s e.2))) *
        (A⁻¹ * e.1 * K e.2)⁻¹ =
      A⁻¹ * (e.1 * (B (some e.2))⁻¹ * e.1⁻¹) * (A⁻¹)⁻¹ := by
    intro e he
    rw [hinner e he]
    group
  refine ⟨T, by simp [T], ?_⟩
  calc
    _ = (P.map (fun e => A⁻¹ * (e.1 * (B (some e.2))⁻¹ * e.1⁻¹) * (A⁻¹)⁻¹)).prod := by
      simp only [T, List.map_map]
      exact congrArg List.prod (List.map_congr_left hterm)
    _ = A⁻¹ * (P.map (fun e => e.1 * (B (some e.2))⁻¹ * e.1⁻¹)).prod * (A⁻¹)⁻¹ :=
      prod_conjugate P _ _
    _ = wordEval y W := by rw [heq, houter]; group

end Submission.Obl.RankRibbonDipoleShortening
