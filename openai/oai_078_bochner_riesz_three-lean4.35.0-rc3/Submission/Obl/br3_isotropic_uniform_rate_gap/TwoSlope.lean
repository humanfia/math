import Submission.Obl.br3_isotropic_uniform_rate_gap.Star

/-!
# The two-slope entropy inequality and the score comparison of the last block

Let `O` be a fine observation, `B = g O` a coarser one, and `T₁, T₂` two copies of the
particle that are conditionally independent given `O` (the law `star2 P O`).  Then

  `I(T ; O | B) ≥ H(O | T, B) - H(O₁ | T₁, T₂, B₁)`.

Combined with `C' = k C` and `C` determined by `O`, `O` by the column `J`:

  `score - (2 H(C' | T) - I(T ; B)) ≤ H(C | T, C') + H(B | T, C') + H(O₁ | T₁, T₂, B₁)`.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Ω → ℝ}

/-- The two-slope entropy inequality. -/
theorem twoSlope_info (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ κ ζ : Type*} [DecidableEq τ] [DecidableEq κ] [DecidableEq ζ]
    (T : Ω → τ) (O : Ω → κ) (g : κ → ζ) :
    condEnt P O (fun ω => (T ω, g (O ω))) -
        condEnt (star2 P O) (fun x => O x.1) (fun x => (T x.1, T x.2, g (O x.1))) ≤
      condMutInf P T O (fun ω => g (O ω)) := by
  have hQn : ∀ x, 0 ≤ star2 P O x := star2_nonneg hP O
  have hQ1 : ∑ x, star2 P O x = 1 := sum_star2 hP hP1 O
  -- the star side: `H(O₁, T₁, T₂, B₁) = 2 H(T, O) - H(O)`
  have ha1 : ent (star2 P O) (fun x => (O x.1, (T x.1, T x.2, g (O x.1)))) =
      ent (star2 P O) (fun x => (T x.1, T x.2, O x.1)) :=
    ent_congr _ _ _ fun x x' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        exact ⟨h2, h3, h1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h1, h2, by rw [h3]⟩
  have ha2 := ent_star2_indep hP O T T
  -- submodularity on the star: `H(T₁, T₂, B₁) + H(B₁) ≤ H(T₁, B₁) + H(T₂, B₁)`
  have hb := condMutInf_nonneg hQn hQ1 (fun x : Ω × Ω => T x.1) (fun x : Ω × Ω => T x.2)
    (fun x : Ω × Ω => g (O x.1))
  unfold condMutInf at hb
  beta_reduce at hb
  -- the marginals of the two copies
  have hc : ent (star2 P O) (fun x => (T x.1, g (O x.1))) =
      ent P (fun ω => (T ω, g (O ω))) := by
    have h := ent_push (star2 P O) Prod.fst (fun ω => (T ω, g (O ω)))
    rw [push_star2_fst hP O] at h
    exact h.symm
  have hd : ent (star2 P O) (fun x => (T x.2, g (O x.1))) =
      ent P (fun ω => (T ω, g (O ω))) := by
    have h1 : ent (star2 P O) (fun x => (T x.2, g (O x.1))) =
        ent (star2 P O) (fun x => (T x.2, g (O x.2))) :=
      ent_congr_support _ _ fun x hx => by rw [star2_obs_eq O hx]
    have h := ent_push (star2 P O) Prod.snd (fun ω => (T ω, g (O ω)))
    rw [push_star2_snd hP O] at h
    rw [h1]
    exact h.symm
  have he : ent (star2 P O) (fun x => g (O x.1)) = ent P (fun ω => g (O ω)) := by
    have h := ent_push (star2 P O) Prod.fst (fun ω => g (O ω))
    rw [push_star2_fst hP O] at h
    exact h.symm
  -- `B` is a function of `O`
  have hp1 : ent P (fun ω => (O ω, (T ω, g (O ω)))) = ent P (fun ω => (T ω, O ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by rw [h2]⟩
  have hp2 : ent P (fun ω => (O ω, g (O ω))) = ent P O :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, by rw [h1]⟩
  have hp3 : ent P (fun ω => (T ω, O ω, g (O ω))) = ent P (fun ω => (T ω, O ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h2]⟩
  unfold condEnt condMutInf
  beta_reduce
  linarith [ha1, ha2, hb, hc, hd, he, hp1, hp2, hp3]

/-- The score of the last-block comparison. -/
theorem score_sub_last_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ ι κ ζ : Type*} [DecidableEq τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ]
    (T : Ω → τ) (J : Ω → ι) (C : Ω → ℝ) (O : Ω → κ) (g : κ → ζ) (k : ℝ → ℤ)
    (hO : ∀ ω ω', J ω = J ω' → O ω = O ω') (hC : ∀ ω ω', O ω = O ω' → C ω = C ω') :
    score P T J C - (2 * condEnt P (fun ω => k (C ω)) T - mutInf P T (fun ω => g (O ω))) ≤
      condEnt P C (fun ω => (T ω, k (C ω))) +
        condEnt P (fun ω => g (O ω)) (fun ω => (T ω, k (C ω))) +
        condEnt (star2 P O) (fun x => O x.1) (fun x => (T x.1, T x.2, g (O x.1))) := by
  have hinfo := twoSlope_info hP hP1 T O g
  generalize condEnt (star2 P O) (fun x => O x.1) (fun x => (T x.1, T x.2, g (O x.1))) = E
    at hinfo ⊢
  -- `C' = k C` is a function of `C`
  have f1 : ent P (fun ω => (C ω, (T ω, k (C ω)))) = ent P (fun ω => (C ω, T ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h1]⟩
  have f2 : ent P (fun ω => (T ω, k (C ω))) = ent P (fun ω => (k (C ω), T ω)) :=
    ent_pair_comm P _ _
  -- data processing: `H(T | J) ≤ H(T | O)` since `O` is a function of `J`
  have f3 := condEnt_pair_le hP hP1 T J O
  have f3a : ent P (fun ω => (T ω, (J ω, O ω))) = ent P (fun ω => (T ω, J ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, hO ω' ω h2⟩
  have f3b : ent P (fun ω => (J ω, O ω)) = ent P J :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, hO ω' ω h1⟩
  -- `B = g O` is a function of `O`
  have f4 : ent P (fun ω => (O ω, g (O ω))) = ent P O :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, by rw [h1]⟩
  have f5 : ent P (fun ω => (T ω, O ω, g (O ω))) = ent P (fun ω => (T ω, O ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h2]⟩
  -- `C` is a function of `O`: `H(C, T, B) ≤ H(O, T, B)`
  have f6 : ent P (fun ω => (C ω, (T ω, g (O ω)))) ≤
      ent P (fun ω => (O ω, (T ω, g (O ω)))) :=
    ent_le_of_factor hP _ _ fun ω ω' h => by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨hC ω' ω h.1, h.2⟩
  -- conditioning on more: `H(C | C', T, B) ≤ H(C | T, B)`
  have f7 := condEnt_pair_le hP hP1 C (fun ω => k (C ω)) (fun ω => (T ω, g (O ω)))
  have f8 : ent P (fun ω => (C ω, (k (C ω), (T ω, g (O ω))))) =
      ent P (fun ω => (C ω, (T ω, g (O ω)))) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -, h3, h4⟩
        exact ⟨h1, h3, h4⟩
      · rintro ⟨h1, h3, h4⟩
        exact ⟨h1, by rw [h1], h3, h4⟩
  -- `H(C, T) ≤ H(C, T, B)`
  have f9 : ent P (fun ω => (C ω, T ω)) ≤ ent P (fun ω => (C ω, (T ω, g (O ω)))) :=
    ent_le_of_factor hP _ _ fun ω ω' h => by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1⟩
  have f10 : ent P (fun ω => (k (C ω), (T ω, g (O ω)))) =
      ent P (fun ω => (g (O ω), (T ω, k (C ω)))) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h2, h1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h2, h1⟩
  unfold score condEnt mutInf condMutInf at *
  beta_reduce at *
  linarith [hinfo, f1, f2, f3, f3a, f3b, f4, f5, f6, f7, f8, f9, f10]

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
