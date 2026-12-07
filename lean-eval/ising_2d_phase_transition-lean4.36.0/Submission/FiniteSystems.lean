import ChallengeDeps

open LeanEval.Analysis.IsingPhaseTransition
open scoped BigOperators

namespace Submission.FiniteSystems

/-- Partition function of a finite Ising system described by an indexed family of bonds. -/
noncomputable def spinPartition {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (β : ℝ) : ℝ := by
  classical
  exact ∑ σ : V → Bool,
    Real.exp (β * ∑ e : E, spinValue (σ (src e)) * spinValue (σ (dst e)))

theorem spinPartition_pos {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (β : ℝ) : 0 < spinPartition src dst β := by
  classical
  rw [spinPartition]
  apply Finset.sum_pos
  · intro σ _
    exact Real.exp_pos _
  · exact ⟨fun _ => false, Finset.mem_univ _⟩

/-- The interaction sum in the exponent of `spinPartition`. -/
noncomputable def spinInteraction {V E : Type*} [Fintype E]
    (src dst : E → V) (σ : V → Bool) : ℝ :=
  ∑ e : E, spinValue (σ (src e)) * spinValue (σ (dst e))

theorem spinPartition_eq_sum_interaction {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (β : ℝ) :
    spinPartition src dst β =
      ∑ σ : V → Bool, Real.exp (β * spinInteraction src dst σ) := by
  classical
  rw [spinPartition]
  simp only [spinInteraction]
  apply Finset.sum_congr
  · ext σ
    simp
  · intro σ _
    rfl

theorem abs_spinInteraction_le_card {V E : Type*} [Fintype E]
    (src dst : E → V) (σ : V → Bool) :
    |spinInteraction src dst σ| ≤ Fintype.card E := by
  have habs : ∀ b : Bool, |spinValue b| = (1 : ℝ) := by
    intro b
    cases b <;> norm_num [spinValue]
  rw [spinInteraction]
  calc
    |∑ e : E, spinValue (σ (src e)) * spinValue (σ (dst e))| ≤
        ∑ e : E, |spinValue (σ (src e)) * spinValue (σ (dst e))| := by
      simpa [Real.norm_eq_abs] using
        norm_sum_le (Finset.univ : Finset E)
          (fun e => spinValue (σ (src e)) * spinValue (σ (dst e)))
    _ = Fintype.card E := by simp [abs_mul, habs]

@[simp]
theorem spinInteraction_sum {V E D : Type*} [Fintype E] [Fintype D]
    (src dst : E → V) (extraSrc extraDst : D → V) (σ : V → Bool) :
    spinInteraction (Sum.elim src extraSrc) (Sum.elim dst extraDst) σ =
      spinInteraction src dst σ + spinInteraction extraSrc extraDst σ := by
  simp [spinInteraction]

/-- Adding `D` bonds changes a finite partition function by at most the
Boltzmann factor for `Fintype.card D` unit interactions. -/
theorem spinPartition_add_bonds_le {V E D : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (src dst : E → V) (extraSrc extraDst : D → V) (β : ℝ) :
    spinPartition (Sum.elim src extraSrc) (Sum.elim dst extraDst) β ≤
      Real.exp (|β| * Fintype.card D) * spinPartition src dst β := by
  rw [spinPartition_eq_sum_interaction, spinPartition_eq_sum_interaction,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [spinInteraction_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := abs_spinInteraction_le_card extraSrc extraDst σ
  have hβ : β * spinInteraction extraSrc extraDst σ ≤
      |β| * Fintype.card D := by
    calc
      β * spinInteraction extraSrc extraDst σ ≤
          |β * spinInteraction extraSrc extraDst σ| := le_abs_self _
      _ = |β| * |spinInteraction extraSrc extraDst σ| := abs_mul _ _
      _ ≤ |β| * Fintype.card D :=
        mul_le_mul_of_nonneg_left h (abs_nonneg β)
  linarith

theorem spinPartition_add_bonds_lower {V E D : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (src dst : E → V) (extraSrc extraDst : D → V) (β : ℝ) :
    Real.exp (-|β| * Fintype.card D) * spinPartition src dst β ≤
      spinPartition (Sum.elim src extraSrc) (Sum.elim dst extraDst) β := by
  rw [spinPartition_eq_sum_interaction, spinPartition_eq_sum_interaction,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [spinInteraction_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := abs_spinInteraction_le_card extraSrc extraDst σ
  have hβ : |β * spinInteraction extraSrc extraDst σ| ≤
      |β| * Fintype.card D := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg β)
  have hlower : -(|β| * Fintype.card D) ≤
      β * spinInteraction extraSrc extraDst σ := neg_le_of_abs_le hβ
  linarith

theorem abs_log_spinPartition_add_bonds_sub_le {V E D : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (src dst : E → V) (extraSrc extraDst : D → V) (β : ℝ) :
    |Real.log
          (spinPartition (Sum.elim src extraSrc) (Sum.elim dst extraDst) β) -
        Real.log (spinPartition src dst β)| ≤
      |β| * Fintype.card D := by
  have hbase := spinPartition_pos src dst β
  have hcombined := spinPartition_pos
    (Sum.elim src extraSrc) (Sum.elim dst extraDst) β
  have hu := Real.log_le_log hcombined
    (spinPartition_add_bonds_le src dst extraSrc extraDst β)
  have hl := Real.log_le_log
    (mul_pos (Real.exp_pos _) hbase)
    (spinPartition_add_bonds_lower src dst extraSrc extraDst β)
  rw [Real.log_mul (Real.exp_ne_zero _) hbase.ne', Real.log_exp] at hu hl
  rw [abs_le]
  constructor <;> linarith

theorem spinPartition_edgeEquiv {V E D : Type*}
    [Fintype V] [Fintype E] [Fintype D]
    (e : E ≃ D) (src dst : D → V) (β : ℝ) :
    spinPartition (src ∘ e) (dst ∘ e) β = spinPartition src dst β := by
  classical
  rw [spinPartition, spinPartition]
  apply Finset.sum_congr
  · ext σ
    simp
  · intro σ _
    congr 2
    exact e.sum_comp fun d => spinValue (σ (src d)) * spinValue (σ (dst d))

/-- Relabeling the vertices of a finite Ising system leaves its partition function unchanged. -/
def configEquiv {V W : Type*} (v : V ≃ W) : (W → Bool) ≃ (V → Bool) where
  toFun σ x := σ (v x)
  invFun σ y := σ (v.symm y)
  left_inv σ := by
    funext y
    simp
  right_inv σ := by
    funext x
    simp

theorem spinPartition_vertexEquiv {V W E : Type*}
    [Fintype V] [Fintype W] [Fintype E]
    (v : V ≃ W) (src dst : E → V) (β : ℝ) :
    spinPartition (v ∘ src) (v ∘ dst) β = spinPartition src dst β := by
  classical
  rw [spinPartition, spinPartition]
  apply Fintype.sum_equiv (configEquiv v)
  intro σ
  rfl

/-- A spin configuration on a sigma type is the same thing as one configuration per fiber. -/
def sigmaConfigEquiv {I : Type*} (V : I → Type*) :
    ((Σ i, V i) → Bool) ≃ ((i : I) → V i → Bool) where
  toFun σ i v := σ ⟨i, v⟩
  invFun σ v := σ v.1 v.2
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 20000 in
theorem spinPartition_sigma {I : Type*} [Fintype I]
    (V E : I → Type*) [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    (src : ∀ i, E i → V i) (dst : ∀ i, E i → V i) (β : ℝ) :
    spinPartition (fun e : (Σ i, E i) => (⟨e.1, src e.1 e.2⟩ : Σ i, V i))
        (fun e : (Σ i, E i) => (⟨e.1, dst e.1 e.2⟩ : Σ i, V i)) β =
      ∏ i, spinPartition (src i) (dst i) β := by
  classical
  letI : DecidableEq (Σ i, V i) := Classical.decEq _
  rw [spinPartition]
  let C := sigmaConfigEquiv V
  let g : ((i : I) → V i → Bool) → ℝ := fun σ =>
    Real.exp (β * ∑ i, ∑ e : E i,
      spinValue (σ i (src i e)) * spinValue (σ i (dst i e)))
  trans ∑ σ : (i : I) → V i → Bool, g σ
  · apply Fintype.sum_equiv C
    intro σ
    simp only [g, C, sigmaConfigEquiv, Equiv.coe_fn_mk]
    exact congrArg (fun x : ℝ => Real.exp (β * x))
      (Fintype.sum_sigma (M := ℝ) (fun e : Σ i, E i =>
        spinValue (σ ⟨e.1, src e.1 e.2⟩) * spinValue (σ ⟨e.1, dst e.1 e.2⟩)))
  calc
    (∑ σ : (i : I) → V i → Bool, g σ) =
      ∑ σ : (i : I) → V i → Bool,
        ∏ i, Real.exp (β * ∑ e : E i,
          spinValue (σ i (src i e)) * spinValue (σ i (dst i e))) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [g]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
    _ = ∏ i, ∑ σ : V i → Bool,
        Real.exp (β * ∑ e : E i,
          spinValue (σ (src i e)) * spinValue (σ (dst i e))) :=
      (Fintype.prod_sum (fun i (σ : V i → Bool) =>
        Real.exp (β * ∑ e : E i,
          spinValue (σ (src i e)) * spinValue (σ (dst i e))))).symm
    _ = ∏ i, spinPartition (src i) (dst i) β := by
      simp only [spinPartition]

end Submission.FiniteSystems
