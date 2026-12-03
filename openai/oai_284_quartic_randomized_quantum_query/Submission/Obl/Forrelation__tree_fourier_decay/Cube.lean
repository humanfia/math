import Mathlib
import Submission.Lib.QuarticCertificate.Trees

namespace Submission.Obl.Forrelation__tree_fourier_decay

open scoped BigOperators

variable {n : ℕ}

/-- The sign convention of the frozen statement. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

/-- Uniform expectation on the Boolean cube. -/
noncomputable def mean (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ a, f a) / (2 : ℝ) ^ n

theorem mean_const (c : ℝ) : mean (fun _ : Fin n → Bool => c) = c := by
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem mean_add (f g : (Fin n → Bool) → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_sum {α : Type*} [Fintype α] (f : α → (Fin n → Bool) → ℝ) :
    mean (fun a => ∑ j, f j a) = ∑ j, mean (f j) := by
  simp only [mean, Finset.sum_div]
  exact Finset.sum_comm

theorem mean_nonneg {f : (Fin n → Bool) → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ mean f := by
  exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (by positivity)

theorem mean_mono {f g : (Fin n → Bool) → ℝ} (hfg : ∀ a, f a ≤ g a) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hfg a) (by positivity)

def flip (i : Fin n) (a : Fin n → Bool) : Fin n → Bool :=
  Function.update a i (!a i)

theorem flip_flip (i : Fin n) (a : Fin n → Bool) : flip i (flip i a) = a := by
  funext j
  by_cases h : j = i <;> simp [flip, h, Function.update_of_ne]

noncomputable def flipEquiv (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨flip i, flip i, flip_flip i, flip_flip i⟩

theorem mean_flip (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    mean (fun a => f (flip i a)) = mean f := by
  unfold mean
  congr 1
  exact Equiv.sum_comp (flipEquiv i) f

theorem mean_split (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    mean f = (mean (fun a => f (Function.update a i false)) +
      mean (fun a => f (Function.update a i true))) / 2 := by
  have hpoint (a : Fin n → Bool) :
      f (Function.update a i false) + f (Function.update a i true) =
        f a + f (flip i a) := by
    have hup : Function.update a i (a i) = a := Function.update_eq_self i a
    cases h : a i <;> simp only [h] at hup <;> simp [flip, h, hup, add_comm]
  have h := congrArg mean (funext hpoint)
  rw [mean_add, mean_add, mean_flip] at h
  linarith

/-- Boolean characters indexed by finite sets of coordinates. -/
def character (S : Finset (Fin n)) (a : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (a i)

theorem character_empty (a : Fin n → Bool) : character ∅ a = 1 := by
  simp [character]

theorem character_insert (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (a : Fin n → Bool) :
    character (insert i S) a = bitSign (a i) * character S a := by
  exact Finset.prod_insert hi

theorem character_update_of_not_mem (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (a : Fin n → Bool) (b : Bool) :
    character S (Function.update a i b) = character S a := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (by aesop : j ≠ i)]

theorem character_flip (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (a : Fin n → Bool) : character S (flip i a) = -character S a := by
  have he : i ∉ S.erase i := Finset.notMem_erase i S
  rw [← Finset.insert_erase hi, character_insert _ _ he, character_insert _ _ he]
  rw [show (flip i a) i = !a i by simp [flip],
    show character (S.erase i) (flip i a) = character (S.erase i) a from
      character_update_of_not_mem _ _ he a (!a i)]
  cases h : a i <;> simp [bitSign]

theorem mean_character (S : Finset (Fin n)) :
    mean (character S) = if S = ∅ then 1 else 0 := by
  classical
  by_cases h : S = ∅
  · subst S
    change mean (fun _ : Fin n → Bool => (1 : ℝ)) = 1
    exact mean_const 1
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hf := mean_flip i (character S)
    simp_rw [character_flip S i hi] at hf
    have hn : mean (fun a => -character S a) = -mean (character S) := by
      simpa using mean_mul (-1) (character S)
    rw [hn] at hf
    simp only [h, if_false]
    linarith

/-- A multilinear polynomial given by all its cube Fourier coefficients. -/
noncomputable def polynomial (c : Finset (Fin n) → ℝ) (a : Fin n → Bool) : ℝ :=
  ∑ S, c S * character S a

theorem mean_polynomial (c : Finset (Fin n) → ℝ) :
    mean (polynomial c) = c ∅ := by
  classical
  unfold polynomial
  rw [mean_sum]
  simp_rw [mean_mul, mean_character]
  simp

/-- Restrict a decision tree by pruning fixed queries. -/
def restrictTree (rho : Fin n → Option Bool) (T : QueryComplexity.DecisionTree n) :
    QueryComplexity.DecisionTree n :=
  Submission.Lib.QuarticCertificate.treeSubst
    (fun i => match rho i with | none => Sum.inl i | some b => Sum.inr b) T

theorem restrictTree_depth (rho : Fin n → Option Bool) (T : QueryComplexity.DecisionTree n) :
    (restrictTree rho T).depth ≤ T.depth :=
  Submission.Lib.QuarticCertificate.treeSubst_depth _ _

theorem restrictTree_eval (rho : Fin n → Option Bool) (T : QueryComplexity.DecisionTree n)
    (a : Fin n → Bool) :
    (restrictTree rho T).eval a = T.eval (fun i => (rho i).getD (a i)) := by
  rw [restrictTree, Submission.Lib.QuarticCertificate.treeSubst_eval]
  congr 1
  funext i
  cases rho i <;> rfl

end Submission.Obl.Forrelation__tree_fourier_decay
