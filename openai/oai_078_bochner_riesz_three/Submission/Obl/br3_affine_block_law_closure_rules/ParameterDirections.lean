import Submission.Obl.br3_affine_block_law_closure_rules.ParameterPairs
import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open Submission.Lib.BR3FiniteCore Submission.Lib.BR3Homogenization

theorem projectiveDirection_neg (a b : ℝ) :
    projectiveDirection (-a) (-b) = projectiveDirection a b := by
  simp only [projectiveDirection, abs_neg, neg_div_neg_eq]

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def directionCode (b : ℕ) (a k : Fin D.M) : ProjectiveDirection.Code b :=
  ProjectiveDirection.dyadicCode b (projectiveDirection (D.g k - D.g a) (D.e k - D.e a))

theorem directionCode_symm (b : ℕ) (a k : Fin D.M) :
    D.directionCode b a k = D.directionCode b k a := by
  unfold directionCode
  rw [show D.g k - D.g a = -(D.g a - D.g k) by ring,
    show D.e k - D.e a = -(D.e a - D.e k) by ring, projectiveDirection_neg]

noncomputable def directionMass (b : ℕ) (a k : Fin D.M) : ℝ :=
  fiberIn (D.parameterPair a) univ (D.directionCode b a) (D.directionCode b a k)

theorem directionMass_nonneg (b : ℕ) (a k : Fin D.M) : 0 ≤ D.directionMass b a k :=
  fiberIn_nonneg (D.parameterPair_nonneg a) _ _ _

theorem pair_table_first (b : ℕ) (a k : Fin D.M) :
    FiniteObservations.table (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2)
      Prod.fst (fun ω => D.directionCode b ω.1 ω.2) a (D.directionCode b a k) =
      D.directionMass b a k := by
  classical
  simp only [FiniteObservations.table, Submission.Lib.BR3PacketFinite.Information.fiberMass,
    Fintype.sum_prod_type, Prod.mk.injEq, directionMass, fiberIn, sum_filter]
  have hcollapse (c : Fin D.M) :
      (∑ l, if c = a ∧ D.directionCode b c l = D.directionCode b a k then
        D.parameterPair c l else 0) =
      if c = a then ∑ l, if D.directionCode b a l = D.directionCode b a k then
        D.parameterPair a l else 0 else 0 := by
    by_cases hc : c = a <;> simp [hc]
  simp_rw [hcollapse]
  simp

theorem pair_fiber_first (a : Fin D.M) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass
      (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2) Prod.fst a = D.ν a := by
  classical
  simp only [Submission.Lib.BR3PacketFinite.Information.fiberMass, Fintype.sum_prod_type,
    sum_ite_irrel, sum_const_zero]
  simpa using D.parameterPair_first a

theorem pair_table_second (b : ℕ) (a k : Fin D.M) :
    FiniteObservations.table (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2)
      Prod.snd (fun ω => D.directionCode b ω.1 ω.2) k (D.directionCode b a k) =
      D.directionMass b k a := by
  classical
  unfold FiniteObservations.table Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [D.directionCode_symm b, D.parameterPair_symm]
  have h := D.pair_table_first b k a
  unfold FiniteObservations.table Submission.Lib.BR3PacketFinite.Information.fiberMass at h
  rw [Fintype.sum_prod_type] at h
  rw [D.directionCode_symm b a k]
  simpa only [Prod.mk.injEq] using h

theorem pair_fiber_second (k : Fin D.M) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass
      (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2) Prod.snd k = D.ν k := by
  classical
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [Fintype.sum_prod_type, sum_comm]
  simpa only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_pos] using
    D.parameterPair_second k

end GroupedBlockLaw

namespace DirectionProfileSelection

variable {Ω P : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (P n)]
    {ρ : ℕ → ℝ} {p : ∀ n, Ω n → ℝ}
    {D : ∀ n, Ω n → ProjectiveDirection} {X : ∀ n, Fin 2 → Ω n → P n}
    (S : DirectionProfileSelection ρ p D X)

/-- The complete upper and lower original-atom estimates, in mass form. -/
theorem original_atom_bounds (hp : ∀ n ω, 0 ≤ p n ω)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (i : Fin 2) (d η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω, 0 < S.law n ω →
      let m := Submission.Lib.BR3PacketFinite.Information.fiberMass (p (S.index n))
        (X (S.index n) i) (X (S.index n) i ω)
      let z := FiniteObservations.table (p (S.index n)) (X (S.index n) i)
        (fun a => ProjectiveDirection.dyadicCode
          (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a))
        (X (S.index n) i ω)
        (ProjectiveDirection.dyadicCode (directionDepth (directionPrecision (ρ (S.index n))) d)
          (D (S.index n) ω))
      (ρ (S.index n)) ^ (S.profile i d + η) * m ≤ z ∧
        z ≤ (ρ (S.index n)) ^ (S.profile i d - η) * m := by
  filter_upwards [S.original_bins i d η hη] with n hn
  intro ω hω
  have hpω : 0 < p (S.index n) ω :=
    pos_of_mul_pos_right (hω.trans_le (S.domination n ω)) (S.density_pos n).le
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hn ω hω)
  have hb : S.profile i d - η ≤ FiniteObservations.surprise (ρ (S.index n)) (p (S.index n))
      (X (S.index n) i) (fun a => ProjectiveDirection.dyadicCode
        (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)) ω ∧
      FiniteObservations.surprise (ρ (S.index n)) (p (S.index n)) (X (S.index n) i)
        (fun a => ProjectiveDirection.dyadicCode
          (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)) ω ≤
        (S.profile i d - η) + 2 * η := ⟨by linarith, by linarith⟩
  obtain ⟨hl, hu⟩ := FiniteObservations.probability_bounds_of_surprise_bin (hp (S.index n))
    (hρ (S.index n)) (hρ1 (S.index n)) _ _ hpω hb
  let Y := fun a => ProjectiveDirection.dyadicCode
    (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)
  have hr := FiniteConditioning.row_pos
    (FiniteObservations.table_nonneg (hp (S.index n)) (X (S.index n) i) Y)
    ((FiniteObservations.table_pos_iff (hp (S.index n)) (X (S.index n) i) Y _ _).mpr
      ⟨ω, rfl, rfl, hpω⟩)
  have hl' := (le_div_iff₀ hr).mp hl
  have hu' := (div_le_iff₀ hr).mp hu
  rw [FiniteObservations.table_row] at hl' hu'
  have he : S.profile i d - η + 2 * η = S.profile i d + η := by ring
  rw [he] at hl'
  exact ⟨hl', hu'⟩

end DirectionProfileSelection

def otherPin (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)
    (T : DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin)

/-- Orient the selected pair so that the requested full pin is the column. -/
noncomputable def selectedPair (i : Fin 2) (j : ℕ)
    (a k : Fin (S.law (T.index j)).M) : ℝ :=
  if i = 0 then T.law j (k, a) else T.law j (a, k)

theorem selectedPair_nonneg (i : Fin 2) (j : ℕ)
    (a k : Fin (S.law (T.index j)).M) : 0 ≤ S.selectedPair T i j a k := by
  unfold selectedPair
  split_ifs <;> exact T.nonneg _ _

theorem selectedPair_total (i : Fin 2) (j : ℕ) :
    ∑ a, ∑ k, S.selectedPair T i j a k = 1 := by
  unfold selectedPair
  split_ifs
  · rw [sum_comm]
    simpa only [Fintype.sum_prod_type] using T.total j
  · simpa only [Fintype.sum_prod_type] using T.total j

theorem selectedPair_domination (i : Fin 2) (j : ℕ)
    (a k : Fin (S.law (T.index j)).M) :
    S.selectedPair T i j a k ≤ T.density j * (S.law (T.index j)).parameterPair a k := by
  unfold selectedPair
  split_ifs
  · simpa only [pairLaw, (S.law (T.index j)).parameterPair_symm k a] using T.domination j (k, a)
  · exact T.domination j (a, k)

theorem selectedPair_other (i : Fin 2) (j : ℕ)
    (a k : Fin (S.law (T.index j)).M) :
    S.selectedPair T (otherPin i) j k a = S.selectedPair T i j a k := by
  fin_cases i <;> simp [selectedPair, otherPin]

/-- Both profiles now give direct original code-mass bounds, with full
pin tags and the original parameter marginal on the right. -/
theorem selectedPair_bins (i : Fin 2) (d η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ a k, 0 < S.selectedPair T i j a k →
      let D := S.law (T.index j)
      let b := directionDepth (directionPrecision (S.ρ (T.index j))) d
      (S.ρ (T.index j)) ^ (T.profile i d + η) * D.ν k ≤ D.directionMass b k a ∧
        D.directionMass b k a ≤ (S.ρ (T.index j)) ^ (T.profile i d - η) * D.ν k := by
  have hp (j : ℕ) (ω : S.PairSpace j) : 0 ≤ S.pairLaw j ω :=
    (S.law j).parameterPair_nonneg ω.1 ω.2
  have hρ1 (j : ℕ) : S.ρ j < 1 := (S.precision_half j).trans_lt (by norm_num)
  filter_upwards [T.original_atom_bounds hp S.precision_pos hρ1 i d η hη] with j hj
  intro a k hq
  let D := S.law (T.index j)
  let b := directionDepth (directionPrecision (S.ρ (T.index j))) d
  fin_cases i
  · have h := hj (k, a) (by simpa [selectedPair] using hq)
    let m := Submission.Lib.BR3PacketFinite.Information.fiberMass
      (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2) Prod.fst k
    let z := FiniteObservations.table (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2)
      Prod.fst (fun ω => D.directionCode b ω.1 ω.2) k (D.directionCode b k a)
    change (S.ρ (T.index j)) ^ (T.profile 0 d + η) * m ≤ z ∧
      z ≤ (S.ρ (T.index j)) ^ (T.profile 0 d - η) * m at h
    dsimp only [m, z] at h
    rw [D.pair_fiber_first, D.pair_table_first] at h
    exact h
  · have h := hj (a, k) (by simpa [selectedPair] using hq)
    let m := Submission.Lib.BR3PacketFinite.Information.fiberMass
      (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2) Prod.snd k
    let z := FiniteObservations.table (fun ω : Fin D.M × Fin D.M => D.parameterPair ω.1 ω.2)
      Prod.snd (fun ω => D.directionCode b ω.1 ω.2) k (D.directionCode b a k)
    change (S.ρ (T.index j)) ^ (T.profile 1 d + η) * m ≤ z ∧
      z ≤ (S.ρ (T.index j)) ^ (T.profile 1 d - η) * m at h
    dsimp only [m, z] at h
    rw [D.pair_fiber_second, D.pair_table_second] at h
    exact h

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
