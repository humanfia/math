import Submission.Helpers

open LeanEval.Analysis.IsingPhaseTransition
open scoped BigOperators Topology

namespace Submission.ThermodynamicLimit

open Submission.FiniteSystems

theorem spinPartition_compare_le {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (src₁ dst₁ src₂ dst₂ : E → V) (β C : ℝ)
    (hC : ∀ σ : V → Bool,
      |spinInteraction src₁ dst₁ σ - spinInteraction src₂ dst₂ σ| ≤ C) :
    spinPartition src₁ dst₁ β ≤ Real.exp (|β| * C) * spinPartition src₂ dst₂ β := by
  rw [spinPartition_eq_sum_interaction, spinPartition_eq_sum_interaction,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmul :
      β * (spinInteraction src₁ dst₁ σ - spinInteraction src₂ dst₂ σ) ≤
        |β| * C := by
    calc
      _ ≤ |β * (spinInteraction src₁ dst₁ σ -
          spinInteraction src₂ dst₂ σ)| := le_abs_self _
      _ = |β| * |spinInteraction src₁ dst₁ σ -
          spinInteraction src₂ dst₂ σ| := abs_mul _ _
      _ ≤ |β| * C := mul_le_mul_of_nonneg_left (hC σ) (abs_nonneg β)
  linarith

theorem abs_log_spinPartition_sub_le_of_interaction {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (src₁ dst₁ src₂ dst₂ : E → V) (β C : ℝ)
    (hC : ∀ σ : V → Bool,
      |spinInteraction src₁ dst₁ σ - spinInteraction src₂ dst₂ σ| ≤ C) :
    |Real.log (spinPartition src₁ dst₁ β) -
        Real.log (spinPartition src₂ dst₂ β)| ≤ |β| * C := by
  have h₁ := spinPartition_pos src₁ dst₁ β
  have h₂ := spinPartition_pos src₂ dst₂ β
  have hforward := Real.log_le_log h₁
    (spinPartition_compare_le src₁ dst₁ src₂ dst₂ β C hC)
  have hreverseC : ∀ σ : V → Bool,
      |spinInteraction src₂ dst₂ σ - spinInteraction src₁ dst₁ σ| ≤ C := by
    intro σ
    simpa [abs_sub_comm] using hC σ
  have hreverse := Real.log_le_log h₂
    (spinPartition_compare_le src₂ dst₂ src₁ dst₁ β C hreverseC)
  rw [Real.log_mul (Real.exp_ne_zero _) h₂.ne', Real.log_exp] at hforward
  rw [Real.log_mul (Real.exp_ne_zero _) h₁.ne', Real.log_exp] at hreverse
  rw [abs_le]
  constructor <;> linarith

abbrev FinSite (L : ℕ) := Fin L × Fin L

abbrev FinBond (L : ℕ) := FinSite L ⊕ FinSite L

def cyclicSucc (L : ℕ) [NeZero L] (x : Fin L) : Fin L :=
  ⟨(x.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

def finBondStart {L : ℕ} : FinBond L → FinSite L
  | Sum.inl p => p
  | Sum.inr p => p

def finBondEnd {L : ℕ} [NeZero L] : FinBond L → FinSite L
  | Sum.inl p => (cyclicSucc L p.1, p.2)
  | Sum.inr p => (p.1, cyclicSucc L p.2)

def finSiteEquiv (L : ℕ) [NeZero L] : FinSite L ≃ IsingSite L :=
  (ZMod.finEquiv L).toEquiv.prodCongr (ZMod.finEquiv L).toEquiv

def finBondEquiv (L : ℕ) [NeZero L] : FinBond L ≃ Submission.Helpers.IsingBond L :=
  (finSiteEquiv L).sumCongr (finSiteEquiv L)

theorem finEquiv_cyclicSucc (L : ℕ) [NeZero L] (x : Fin L) :
    ZMod.finEquiv L (cyclicSucc L x) = ZMod.finEquiv L x + 1 := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L =>
      change cyclicSucc (L + 1) x = x + 1
      apply Fin.ext
      simp [cyclicSucc, Fin.val_add, Nat.add_mod]

theorem finSiteEquiv_finBondStart (L : ℕ) [NeZero L] (e : FinBond L) :
    finSiteEquiv L (finBondStart e) = Submission.Helpers.bondStart (finBondEquiv L e) := by
  cases e <;> rfl

theorem finSiteEquiv_finBondEnd (L : ℕ) [NeZero L] (e : FinBond L) :
    finSiteEquiv L (finBondEnd e) = Submission.Helpers.bondEnd (finBondEquiv L e) := by
  cases e with
  | inl p =>
      ext <;> simp [finSiteEquiv, finBondEnd, finBondEquiv,
        Submission.Helpers.bondEnd, rightNeighbour, finEquiv_cyclicSucc]
  | inr p =>
      ext <;> simp [finSiteEquiv, finBondEnd, finBondEquiv,
        Submission.Helpers.bondEnd, upNeighbour, finEquiv_cyclicSucc]

theorem finPartition_eq_isingPartitionFunction (L : ℕ) [NeZero L] (β : ℝ) :
    spinPartition (finBondStart (L := L)) finBondEnd β = isingPartitionFunction L β := by
  calc
    spinPartition (finBondStart (L := L)) finBondEnd β =
        spinPartition (finSiteEquiv L ∘ finBondStart)
          (finSiteEquiv L ∘ finBondEnd) β :=
      (spinPartition_vertexEquiv (finSiteEquiv L) finBondStart finBondEnd β).symm
    _ = spinPartition
        (Submission.Helpers.bondStart ∘ finBondEquiv L)
        (Submission.Helpers.bondEnd ∘ finBondEquiv L) β := by
      congr 1 <;> funext e
      · exact finSiteEquiv_finBondStart L e
      · exact finSiteEquiv_finBondEnd L e
    _ = spinPartition Submission.Helpers.bondStart Submission.Helpers.bondEnd β :=
      spinPartition_edgeEquiv (finBondEquiv L)
        Submission.Helpers.bondStart Submission.Helpers.bondEnd β
    _ = isingPartitionFunction L β :=
      (Submission.Helpers.isingPartitionFunction_eq_spinPartition L β).symm

abbrev BlockIndex (m : ℕ) := Fin m × Fin m

abbrev TiledSite (m L : ℕ) := Σ _ : BlockIndex m, FinSite L

abbrev TiledBond (m L : ℕ) := Σ _ : BlockIndex m, FinBond L

def smallBondStart {m L : ℕ} : TiledBond m L → TiledSite m L :=
  fun e => ⟨e.1, finBondStart e.2⟩

def smallBondEnd {m L : ℕ} [NeZero L] : TiledBond m L → TiledSite m L :=
  fun e => ⟨e.1, finBondEnd e.2⟩

def tileSiteEquiv (m L : ℕ) : TiledSite m L ≃ FinSite (m * L) where
  toFun p :=
    (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
  invFun p := by
    let x := finProdFinEquiv.symm p.1
    let y := finProdFinEquiv.symm p.2
    exact ⟨(x.1, y.1), (x.2, y.2)⟩
  left_inv p := by
    rcases p with ⟨⟨bx, bY⟩, ⟨x, y⟩⟩
    simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    change
      (finProdFinEquiv (finProdFinEquiv.symm x),
        finProdFinEquiv (finProdFinEquiv.symm y)) = (x, y)
    rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

def tileBondEquiv (m L : ℕ) : TiledBond m L ≃ FinBond (m * L) where
  toFun e := match e.2 with
    | Sum.inl p => Sum.inl (tileSiteEquiv m L ⟨e.1, p⟩)
    | Sum.inr p => Sum.inr (tileSiteEquiv m L ⟨e.1, p⟩)
  invFun e := match e with
    | Sum.inl p =>
        let q := (tileSiteEquiv m L).symm p
        ⟨q.1, Sum.inl q.2⟩
    | Sum.inr p =>
        let q := (tileSiteEquiv m L).symm p
        ⟨q.1, Sum.inr q.2⟩
  left_inv e := by
    rcases e with ⟨i, e⟩
    cases e <;> simp
  right_inv e := by
    cases e <;> simp

def largeBondStart {m L : ℕ} : TiledBond m L → TiledSite m L :=
  fun e => (tileSiteEquiv m L).symm (finBondStart (tileBondEquiv m L e))

def largeBondEnd {m L : ℕ} [NeZero (m * L)] : TiledBond m L → TiledSite m L :=
  fun e => (tileSiteEquiv m L).symm (finBondEnd (tileBondEquiv m L e))

theorem largeBondStart_eq_smallBondStart (m L : ℕ) (e : TiledBond m L) :
    largeBondStart e = smallBondStart e := by
  rcases e with ⟨i, e⟩
  cases e <;> simp [largeBondStart, smallBondStart, tileBondEquiv, finBondStart]

theorem finProd_cyclicSucc_of_lt (m L : ℕ) [NeZero m] [NeZero L]
    (b : Fin m) (x : Fin L) (hx : x.val + 1 < L) :
    cyclicSucc (m * L) (finProdFinEquiv (b, x)) =
      finProdFinEquiv (b, ⟨x.val + 1, hx⟩) := by
  apply Fin.ext
  simp only [cyclicSucc, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  have hglobal : x.val + L * b.val + 1 < m * L := by
    calc
      x.val + L * b.val + 1 = L * b.val + (x.val + 1) := by omega
      _ < L * b.val + L := Nat.add_lt_add_left hx _
      _ = L * (b.val + 1) := (Nat.mul_succ L b.val).symm
      _ ≤ L * m := Nat.mul_le_mul_left L (Nat.succ_le_iff.mpr b.isLt)
      _ = m * L := Nat.mul_comm _ _
  rw [Nat.mod_eq_of_lt hglobal]
  omega

def tileBoundary {m L : ℕ} (e : TiledBond m L) : Prop :=
  match e.2 with
  | Sum.inl p => p.1.val + 1 = L
  | Sum.inr p => p.2.val + 1 = L

noncomputable instance instDecidableTileBoundary {m L : ℕ} (e : TiledBond m L) :
    Decidable (tileBoundary e) := Classical.propDecidable _

theorem largeBondEnd_eq_smallBondEnd_of_not_boundary (m L : ℕ)
    [NeZero m] [NeZero L] (e : TiledBond m L) (he : ¬ tileBoundary e) :
    largeBondEnd e = smallBondEnd e := by
  apply (tileSiteEquiv m L).injective
  rcases e with ⟨⟨bx, bY⟩, e⟩
  cases e with
  | inl p =>
      have hx : p.1.val + 1 < L := by
        have hle : p.1.val + 1 ≤ L := Nat.succ_le_iff.mpr p.1.isLt
        simp only [tileBoundary] at he
        omega
      have hlocal : cyclicSucc L p.1 = ⟨p.1.val + 1, hx⟩ := by
        apply Fin.ext
        simp [cyclicSucc, Nat.mod_eq_of_lt hx]
      simp only [largeBondEnd, tileBondEquiv, finBondEnd, Equiv.apply_symm_apply,
        smallBondEnd, tileSiteEquiv, Equiv.coe_fn_mk]
      rw [finProd_cyclicSucc_of_lt m L bx p.1 hx, hlocal]
  | inr p =>
      have hy : p.2.val + 1 < L := by
        have hle : p.2.val + 1 ≤ L := Nat.succ_le_iff.mpr p.2.isLt
        simp only [tileBoundary] at he
        omega
      have hlocal : cyclicSucc L p.2 = ⟨p.2.val + 1, hy⟩ := by
        apply Fin.ext
        simp [cyclicSucc, Nat.mod_eq_of_lt hy]
      simp only [largeBondEnd, tileBondEquiv, finBondEnd, Equiv.apply_symm_apply,
        smallBondEnd, tileSiteEquiv, Equiv.coe_fn_mk]
      rw [finProd_cyclicSucc_of_lt m L bY p.2 hy, hlocal]

theorem abs_spin_product_sub_le (a b c d : Bool) :
    |spinValue a * spinValue b - spinValue c * spinValue d| ≤ (2 : ℝ) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [spinValue]

def lastFin (L : ℕ) [NeZero L] : Fin L :=
  ⟨L - 1, Nat.sub_lt (NeZero.pos L) zero_lt_one⟩

abbrev BoundaryCode (m L : ℕ) := BlockIndex m × (Fin L ⊕ Fin L)

def boundaryEquiv (m L : ℕ) [NeZero L] :
    {e : TiledBond m L // tileBoundary e} ≃ BoundaryCode m L where
  toFun e := match e.1 with
    | ⟨i, Sum.inl p⟩ => (i, Sum.inl p.2)
    | ⟨i, Sum.inr p⟩ => (i, Sum.inr p.1)
  invFun c := match c with
    | (i, Sum.inl y) =>
        ⟨⟨i, Sum.inl (lastFin L, y)⟩, by
          change L - 1 + 1 = L
          exact Nat.sub_add_cancel (NeZero.pos L)⟩
    | (i, Sum.inr x) =>
        ⟨⟨i, Sum.inr (x, lastFin L)⟩, by
          change L - 1 + 1 = L
          exact Nat.sub_add_cancel (NeZero.pos L)⟩
  left_inv e := by
    rcases e with ⟨⟨i, e⟩, he⟩
    cases e with
    | inl p =>
        simp only [tileBoundary] at he
        dsimp
        apply Subtype.ext
        congr 3
        have hp : lastFin L = p.1 := by
          apply Fin.ext
          simp only [lastFin, Fin.val_mk]
          omega
        rw [hp]
    | inr p =>
        simp only [tileBoundary] at he
        dsimp
        apply Subtype.ext
        congr 3
        have hp : lastFin L = p.2 := by
          apply Fin.ext
          simp only [lastFin, Fin.val_mk]
          omega
        rw [hp]
  right_inv c := by
    rcases c with ⟨i, e⟩
    cases e <;> rfl

theorem card_boundary (m L : ℕ) [NeZero L] :
    Fintype.card {e : TiledBond m L // tileBoundary e} = 2 * m ^ 2 * L := by
  rw [Fintype.card_congr (boundaryEquiv m L)]
  simp [BoundaryCode, BlockIndex, pow_two]
  ring

theorem abs_edge_interaction_sub_le (m L : ℕ) [NeZero m] [NeZero L]
    (σ : TiledSite m L → Bool) (e : TiledBond m L) :
    |spinValue (σ (smallBondStart e)) * spinValue (σ (smallBondEnd e)) -
        spinValue (σ (largeBondStart e)) * spinValue (σ (largeBondEnd e))| ≤
      if tileBoundary e then 2 else 0 := by
  by_cases he : tileBoundary e
  · rw [if_pos he]
    exact abs_spin_product_sub_le _ _ _ _
  · rw [if_neg he, largeBondStart_eq_smallBondStart,
      largeBondEnd_eq_smallBondEnd_of_not_boundary m L e he]
    simp

theorem abs_tiled_interaction_sub_le (m L : ℕ) [NeZero m] [NeZero L]
    (σ : TiledSite m L → Bool) :
    |spinInteraction (smallBondStart (m := m) (L := L)) smallBondEnd σ -
        spinInteraction (largeBondStart (m := m) (L := L)) largeBondEnd σ| ≤
      (4 : ℝ) * m ^ 2 * L := by
  classical
  rw [spinInteraction, spinInteraction, ← Finset.sum_sub_distrib]
  calc
    |∑ e : TiledBond m L,
        (spinValue (σ (smallBondStart e)) * spinValue (σ (smallBondEnd e)) -
          spinValue (σ (largeBondStart e)) * spinValue (σ (largeBondEnd e)))| ≤
        ∑ e : TiledBond m L,
          |spinValue (σ (smallBondStart e)) * spinValue (σ (smallBondEnd e)) -
            spinValue (σ (largeBondStart e)) * spinValue (σ (largeBondEnd e))| := by
      simpa [Real.norm_eq_abs] using
        norm_sum_le (Finset.univ : Finset (TiledBond m L))
          (fun e =>
            spinValue (σ (smallBondStart e)) * spinValue (σ (smallBondEnd e)) -
              spinValue (σ (largeBondStart e)) * spinValue (σ (largeBondEnd e)))
    _ ≤ ∑ e : TiledBond m L, if tileBoundary e then (2 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro e _
      exact abs_edge_interaction_sub_le m L σ e
    _ = 2 * Fintype.card {e : TiledBond m L // tileBoundary e} := by
      rw [Fintype.card_subtype]
      calc
        (∑ e : TiledBond m L, if tileBoundary e then (2 : ℝ) else 0) =
            2 * (∑ e ∈ (Finset.univ : Finset (TiledBond m L)),
              if tileBoundary e then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : tileBoundary e <;> simp [he]
        _ = 2 * ((Finset.univ.filter tileBoundary).card : ℝ) := by
          rw [Finset.sum_boole]
    _ = (4 : ℝ) * m ^ 2 * L := by
      rw [card_boundary m L]
      norm_num
      ring

set_option maxHeartbeats 2000000 in
theorem smallPartition_eq_pow (m L : ℕ) [NeZero L] (β : ℝ) :
    spinPartition (smallBondStart (m := m) (L := L)) smallBondEnd β =
      isingPartitionFunction L β ^ (m ^ 2) := by
  rw [← finPartition_eq_isingPartitionFunction]
  have h := spinPartition_sigma
    (fun _ : BlockIndex m => FinSite L)
    (fun _ : BlockIndex m => FinBond L)
    (fun _ : BlockIndex m => finBondStart)
    (fun _ : BlockIndex m => finBondEnd) β
  change
    spinPartition
      (fun e : TiledBond m L => (⟨e.1, finBondStart e.2⟩ : TiledSite m L))
      (fun e : TiledBond m L => (⟨e.1, finBondEnd e.2⟩ : TiledSite m L)) β =
        spinPartition finBondStart finBondEnd β ^ (m ^ 2)
  simpa [BlockIndex, pow_two] using h

theorem largePartition_eq (m L : ℕ) [NeZero m] [NeZero L] (β : ℝ) :
    spinPartition (largeBondStart (m := m) (L := L)) largeBondEnd β =
      isingPartitionFunction (m * L) β := by
  calc
    spinPartition (largeBondStart (m := m) (L := L)) largeBondEnd β =
        spinPartition (tileSiteEquiv m L ∘ largeBondStart)
          (tileSiteEquiv m L ∘ largeBondEnd) β :=
      (spinPartition_vertexEquiv (tileSiteEquiv m L)
        largeBondStart largeBondEnd β).symm
    _ = spinPartition
        (finBondStart ∘ tileBondEquiv m L)
        (finBondEnd ∘ tileBondEquiv m L) β := by
      congr 1 <;> funext e <;>
        simp [largeBondStart, largeBondEnd]
    _ = spinPartition (finBondStart (L := m * L)) finBondEnd β :=
      spinPartition_edgeEquiv (tileBondEquiv m L) finBondStart finBondEnd β
    _ = isingPartitionFunction (m * L) β :=
      finPartition_eq_isingPartitionFunction (m * L) β

theorem abs_log_partition_mul_sub_le (m L : ℕ) [NeZero m] [NeZero L] (β : ℝ) :
    |Real.log (isingPartitionFunction (m * L) β) -
        (m : ℝ) ^ 2 * Real.log (isingPartitionFunction L β)| ≤
      |β| * ((4 : ℝ) * m ^ 2 * L) := by
  have h := abs_log_spinPartition_sub_le_of_interaction
    (smallBondStart (m := m) (L := L)) smallBondEnd
    largeBondStart largeBondEnd β ((4 : ℝ) * m ^ 2 * L)
    (abs_tiled_interaction_sub_le m L)
  rw [smallPartition_eq_pow m L β, largePartition_eq m L β,
    Real.log_pow] at h
  norm_num [Nat.cast_pow] at h ⊢
  simpa [abs_sub_comm, mul_assoc] using h

theorem abs_finiteIsingFreeEnergy_mul_sub_le (m L : ℕ)
    [NeZero m] [NeZero L] (β : ℝ) :
    |finiteIsingFreeEnergy (m * L) β - finiteIsingFreeEnergy L β| ≤
      4 * |β| / L := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have h := abs_log_partition_mul_sub_le m L β
  rw [finiteIsingFreeEnergy, finiteIsingFreeEnergy]
  have heq :
      Real.log (isingPartitionFunction (m * L) β) / ((m * L : ℕ) : ℝ) ^ 2 -
          Real.log (isingPartitionFunction L β) / (L : ℝ) ^ 2 =
        (Real.log (isingPartitionFunction (m * L) β) -
            (m : ℝ) ^ 2 * Real.log (isingPartitionFunction L β)) /
          ((m : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
    norm_num [Nat.cast_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hL))]
  apply le_trans (div_le_div_of_nonneg_right h (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  field_simp
  exact le_rfl

theorem abs_finiteIsingFreeEnergy_sub_le (L K : ℕ)
    [NeZero L] [NeZero K] (β : ℝ) :
    |finiteIsingFreeEnergy L β - finiteIsingFreeEnergy K β| ≤
      4 * |β| / L + 4 * |β| / K := by
  have hL := abs_finiteIsingFreeEnergy_mul_sub_le K L β
  have hK := abs_finiteIsingFreeEnergy_mul_sub_le L K β
  have hK' :
      |finiteIsingFreeEnergy (K * L) β - finiteIsingFreeEnergy K β| ≤
        4 * |β| / K := by
    simpa only [Nat.mul_comm L K] using hK
  calc
    |finiteIsingFreeEnergy L β - finiteIsingFreeEnergy K β| =
        |(finiteIsingFreeEnergy L β - finiteIsingFreeEnergy (K * L) β) +
          (finiteIsingFreeEnergy (K * L) β - finiteIsingFreeEnergy K β)| := by
      congr 1
      ring
    _ ≤
        |finiteIsingFreeEnergy L β - finiteIsingFreeEnergy (K * L) β| +
          |finiteIsingFreeEnergy (K * L) β - finiteIsingFreeEnergy K β| :=
      by simpa [Real.norm_eq_abs] using
        norm_add_le
          (finiteIsingFreeEnergy L β - finiteIsingFreeEnergy (K * L) β)
          (finiteIsingFreeEnergy (K * L) β - finiteIsingFreeEnergy K β)
    _ ≤ 4 * |β| / L + 4 * |β| / K := by
      exact add_le_add (by simpa [abs_sub_comm] using hL) hK'

theorem abs_finiteIsingFreeEnergySeq_sub_le (n k : ℕ) (β : ℝ) :
    |finiteIsingFreeEnergySeq n β - finiteIsingFreeEnergySeq k β| ≤
      4 * |β| / (n + 1) + 4 * |β| / (k + 1) := by
  simpa [finiteIsingFreeEnergySeq] using
    abs_finiteIsingFreeEnergy_sub_le (n + 1) (k + 1) β

theorem cauchySeq_finiteIsingFreeEnergySeq (β : ℝ) :
    CauchySeq (fun n : ℕ => finiteIsingFreeEnergySeq n β) := by
  let b : ℕ → ℝ := fun N => 8 * |β| / (N + 1)
  apply cauchySeq_of_le_tendsto_0 b
  · intro n k N hn hk
    rw [Real.dist_eq]
    calc
      |finiteIsingFreeEnergySeq n β - finiteIsingFreeEnergySeq k β| ≤
          4 * |β| / (n + 1) + 4 * |β| / (k + 1) :=
        abs_finiteIsingFreeEnergySeq_sub_le n k β
      _ ≤ 4 * |β| / (N + 1) + 4 * |β| / (N + 1) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left
            (mul_nonneg (by norm_num) (abs_nonneg β)) (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hn)
        · exact div_le_div_of_nonneg_left
            (mul_nonneg (by norm_num) (abs_nonneg β)) (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hk)
      _ = b N := by
        dsimp [b]
        ring
  · have hinv : Filter.Tendsto
        (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (tendsto_const_nhds (x := 8 * |β|)).mul hinv
    simpa [b, div_eq_mul_inv, mul_assoc] using h

theorem exists_tendsto_finiteIsingFreeEnergySeq (β : ℝ) :
    ∃ a : ℝ, Filter.Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β)
      Filter.atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete (cauchySeq_finiteIsingFreeEnergySeq β)

noncomputable def thermodynamicFreeEnergy (β : ℝ) : ℝ :=
  Classical.choose (exists_tendsto_finiteIsingFreeEnergySeq β)

theorem tendsto_thermodynamicFreeEnergy (β : ℝ) :
    Filter.Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β)
      Filter.atTop (𝓝 (thermodynamicFreeEnergy β)) :=
  Classical.choose_spec (exists_tendsto_finiteIsingFreeEnergySeq β)

@[simp]
theorem thermodynamicFreeEnergy_zero :
    thermodynamicFreeEnergy 0 = Real.log 2 := by
  apply tendsto_nhds_unique (tendsto_thermodynamicFreeEnergy 0)
  have hfun : (fun n : ℕ => finiteIsingFreeEnergySeq n 0) =
      fun _ : ℕ => Real.log 2 := by
    funext n
    exact Submission.Helpers.finiteIsingFreeEnergySeq_zero n
  rw [hfun]
  exact tendsto_const_nhds

theorem abs_thermodynamicFreeEnergy_sub_le (β γ : ℝ) :
    |thermodynamicFreeEnergy β - thermodynamicFreeEnergy γ| ≤ 2 * |β - γ| := by
  have hlim := (tendsto_thermodynamicFreeEnergy β).sub
    (tendsto_thermodynamicFreeEnergy γ)
  have habs : Filter.Tendsto
      (fun n : ℕ => |finiteIsingFreeEnergySeq n β - finiteIsingFreeEnergySeq n γ|)
      Filter.atTop (𝓝 |thermodynamicFreeEnergy β - thermodynamicFreeEnergy γ|) := by
    simpa only using hlim.abs
  exact le_of_tendsto habs (Filter.Eventually.of_forall fun n =>
    Submission.Helpers.abs_finiteIsingFreeEnergySeq_sub_le n β γ)

theorem lipschitzWith_thermodynamicFreeEnergy :
    LipschitzWith 2 thermodynamicFreeEnergy := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro β γ
  simpa [Real.dist_eq] using abs_thermodynamicFreeEnergy_sub_le β γ

theorem continuous_thermodynamicFreeEnergy :
    Continuous thermodynamicFreeEnergy :=
  lipschitzWith_thermodynamicFreeEnergy.continuous

end Submission.ThermodynamicLimit
