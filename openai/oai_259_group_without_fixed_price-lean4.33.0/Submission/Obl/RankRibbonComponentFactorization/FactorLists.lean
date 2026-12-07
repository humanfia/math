import Mathlib

/-!
# Products of distinct conjugated boundary values

The algebra used when joining boundary cycles, and when transferring a
factorization back through a change of vertex basepoints.

Developed in this workspace for o030, session x0100.
-/

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

variable {H V : Type*} [Group H]

/-- The ordered product of conjugates of inverse boundary values. -/
def factorProduct (B : V → H) (T : List (H × V)) : H :=
  (T.map (fun e => e.1 * (B e.2)⁻¹ * e.1⁻¹)).prod

@[simp] theorem factorProduct_nil (B : V → H) : factorProduct B [] = 1 := rfl

@[simp] theorem factorProduct_cons (B : V → H) (g : H) (v : V) (T : List (H × V)) :
    factorProduct B ((g, v) :: T) = g * (B v)⁻¹ * g⁻¹ * factorProduct B T := rfl

@[simp] theorem factorProduct_append (B : V → H) (T U : List (H × V)) :
    factorProduct B (T ++ U) = factorProduct B T * factorProduct B U := by
  simp only [factorProduct, List.map_append, List.prod_append]

/-- Conjugate every factor without changing its boundary index. -/
def conjugateFactors (g : H) (T : List (H × V)) : List (H × V) :=
  T.map (fun e => (g * e.1, e.2))

@[simp] theorem conjugateFactors_indices (g : H) (T : List (H × V)) :
    (conjugateFactors g T).map Prod.snd = T.map Prod.snd := by
  simp [conjugateFactors, List.map_map, Function.comp_def]

@[simp] theorem factorProduct_conjugateFactors (B : V → H) (g : H)
    (T : List (H × V)) :
    factorProduct B (conjugateFactors g T) = g * factorProduct B T * g⁻¹ := by
  induction T with
  | nil => simp [conjugateFactors]
  | cons e T ih =>
    rcases e with ⟨h, v⟩
    change (g * h * (B v)⁻¹ * (g * h)⁻¹) *
      factorProduct B (conjugateFactors g T) = _
    rw [ih, factorProduct_cons]
    group

/-- Change each inner boundary basepoint and the outer boundary basepoint. -/
def changeBasepoints (g : H) (t : V → H) (T : List (H × V)) : List (H × V) :=
  T.map (fun e => (g⁻¹ * e.1 * t e.2, e.2))

@[simp] theorem changeBasepoints_indices (g : H) (t : V → H) (T : List (H × V)) :
    (changeBasepoints g t T).map Prod.snd = T.map Prod.snd := by
  simp [changeBasepoints, List.map_map, Function.comp_def]

theorem mem_changeBasepoints (g : H) (t : V → H) (T : List (H × V))
    (e : H × V) (he : e ∈ changeBasepoints g t T) :
    ∃ f ∈ T, e.2 = f.2 := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact ⟨f, hf, rfl⟩

/-- Recover a factorization before all boundary values were conjugated. -/
theorem factorProduct_changeBasepoints (B : V → H) (g : H) (t : V → H)
    (T : List (H × V)) :
    factorProduct B (changeBasepoints g t T) =
      g⁻¹ * factorProduct (fun v => t v * B v * (t v)⁻¹) T * g := by
  induction T with
  | nil => simp [changeBasepoints]
  | cons e T ih =>
    rcases e with ⟨h, v⟩
    change (g⁻¹ * h * t v * (B v)⁻¹ * (g⁻¹ * h * t v)⁻¹) *
      factorProduct B (changeBasepoints g t T) = _
    rw [ih, factorProduct_cons]
    group

/-- Transfer both distinctness and allowed-index information through a gauge change. -/
theorem factorization_changeBasepoints (B : V → H) (A g : H) (t : V → H)
    (S : V → Prop) (T : List (H × V))
    (hn : (T.map Prod.snd).Nodup)
    (hs : ∀ e ∈ T, S e.2)
    (hp : factorProduct (fun v => t v * B v * (t v)⁻¹) T = g * A * g⁻¹) :
    ∃ U : List (H × V), (U.map Prod.snd).Nodup ∧
      (∀ e ∈ U, S e.2) ∧ factorProduct B U = A := by
  refine ⟨changeBasepoints g t T, ?_, ?_, ?_⟩
  · simpa using hn
  · intro e he
    obtain ⟨f, hf, h⟩ := mem_changeBasepoints g t T e he
    exact h ▸ hs f hf
  · rw [factorProduct_changeBasepoints, hp]
    group

/-- Join a new inner boundary to the distinguished boundary.

The new merged boundary is factored first; its factors are conjugated by the
joining edge label, and the removed inner boundary is appended once.
-/
theorem factorization_merge (B : V → H) (A C g : H) (j : V)
    (S : V → Prop) (T : List (H × V))
    (hn : (T.map Prod.snd).Nodup)
    (hs : ∀ e ∈ T, S e.2)
    (hj : j ∉ T.map Prod.snd) (hjs : S j)
    (hp : factorProduct B T = C)
    (hmerge : A = g * C * (B j)⁻¹ * g⁻¹) :
    ∃ U : List (H × V), (U.map Prod.snd).Nodup ∧
      (∀ e ∈ U, S e.2) ∧ factorProduct B U = A := by
  refine ⟨conjugateFactors g T ++ [(g, j)], ?_, ?_, ?_⟩
  · simpa only [List.map_append, conjugateFactors_indices, List.map_singleton, List.concat_eq_append] using
      (List.Nodup.concat hj hn)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact hs f hf
    · have heq : e = (g, j) := List.mem_singleton.mp he
      simpa only [heq] using hjs
  · rw [factorProduct_append, factorProduct_conjugateFactors, hp]
    simpa only [factorProduct_cons, factorProduct_nil, mul_one, hmerge] using
      (show g * C * g⁻¹ * (g * (B j)⁻¹ * g⁻¹) = A by rw [hmerge]; group)

/-- The scalar identity for contracting a pair of opposite darts.

The two original cyclic boundaries are `z * P` and `z⁻¹ * Q`;
the contracted boundary is `P * Q`.
-/
theorem merge_boundary_product (z P Q : H) :
    z * P = z * (P * Q) * (z⁻¹ * Q)⁻¹ * z⁻¹ := by
  group

/-- Cutting a loop into two trivial boundary products gives a trivial old product. -/
theorem split_boundary_product (z P Q : H) (hP : P = 1) (hQ : Q = 1) :
    z * P * z⁻¹ * Q = 1 := by
  rw [hP, hQ]
  group

end Submission.Obl.RankRibbonComponentFactorization
