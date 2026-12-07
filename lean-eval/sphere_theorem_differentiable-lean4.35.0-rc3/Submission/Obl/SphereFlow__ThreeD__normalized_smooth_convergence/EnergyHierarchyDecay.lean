import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BernsteinSourcePointwise
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EnergySourcePowers

/-! Positive-power decay for every level of a quadratic parabolic energy hierarchy. -/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

def HigherEnergyData (E : ℕ → ℝ → M → ℝ) (C : ℕ → ℝ) (a T : ℝ) : Prop :=
  ∀ n, 0 < n → ∀ t ∈ Ioo a T, ∀ x, ∃ du dv Lu Lv : ℝ,
    HasDerivAt (fun s => E n s x) du t ∧ HasDerivAt (fun s => E (n+1) s x) dv t ∧
    du ≤ Lu-E (n+1) t x+C n/(T-t)*E n t x+
      C n*(T-t)*(∑ p ∈ positiveAntidiagonal n, E p.1 t x*E p.2 t x) ∧
    dv ≤ Lv+C (n+1)/(T-t)*E (n+1) t x+
      C (n+1)*(T-t)*(∑ p ∈ positiveAntidiagonal (n+1), E p.1 t x*E p.2 t x) ∧
    ∀ α γ : ℝ,
      (∀ y, α*E n t y+γ*E (n+1) t y ≤ α*E n t x+γ*E (n+1) t x) → α*Lu+γ*Lv ≤ 0

def nextEnergyBound (C B : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1+(C n+C (n+1)))^2*B n +
    (1+(C n+C (n+1)))*(C n*∑ p ∈ positiveAntidiagonal n, B p.1*B p.2) +
    C (n+1)*∑ p ∈ positiveAntidiagonal (n+1), B p.1*B p.2

theorem nextEnergyBound_nonneg (C B : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (hB : ∀ n, 0 ≤ B n)
    (n : ℕ) : 0 ≤ nextEnergyBound C B n := by
  unfold nextEnergyBound
  have h1 := positiveAntidiagonal_sum_nonneg B hB n
  have h2 := positiveAntidiagonal_sum_nonneg B hB (n+1)
  have hc1 := hC n
  have hc2 := hC (n+1)
  have hb := hB n
  positivity

set_option maxHeartbeats 800000 in
theorem energy_hierarchy_step
    (E : ℕ → ℝ → M → ℝ) (C B : ℕ → ℝ) {a₀ a T β : ℝ} {n : ℕ}
    (hn : 0 < n) (ha₀ : a₀ ≤ a) (ha1 : T-1 ≤ a) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hC : ∀ j, 0 ≤ C j) (hB : ∀ j, 0 ≤ B j)
    (hcont : ∀ j, ContinuousOn (fun p : ℝ × M => E j p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hnonneg : ∀ j t, t ∈ Ico a₀ T → ∀ x, 0 ≤ E j t x)
    (hdata : HigherEnergyData E C a₀ T)
    (hbound : ∀ j, 0 < j → j ≤ n → ∀ t ∈ Ico a T, ∀ x, E j t x ≤ B j*(T-t)^(β-2-j)) :
    ∀ t ∈ Ico ((a+T)/2) T, ∀ x,
      E (n+1) t x ≤ nextEnergyBound C B n*(T-t)^(β-2-(n+1:ℕ)) := by
  have hsub : Ico a T ×ˢ (univ : Set M) ⊆ Ico a₀ T ×ˢ univ :=
    fun p hp => ⟨⟨ha₀.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hmem (t : ℝ) (ht : t ∈ Ico a T) : t ∈ Ico a₀ T := ⟨ha₀.trans ht.1,ht.2⟩
  have hF : 0 ≤ C n*∑ p ∈ positiveAntidiagonal n, B p.1*B p.2 :=
    mul_nonneg (hC n) (positiveAntidiagonal_sum_nonneg B hB n)
  have hG : 0 ≤ C (n+1)*∑ p ∈ positiveAntidiagonal (n+1), B p.1*B p.2 :=
    mul_nonneg (hC (n+1)) (positiveAntidiagonal_sum_nonneg B hB (n+1))
  have h := bernstein_source_power_of_pointwise_data (E n) (E (n+1))
    (a := a) (T := T) (B := B n) (C := C n+C (n+1))
    (F := C n*∑ p ∈ positiveAntidiagonal n, B p.1*B p.2)
    (G := C (n+1)*∑ p ∈ positiveAntidiagonal (n+1), B p.1*B p.2)
    (e := β-2-n) (hB n) (add_nonneg (hC n) (hC (n+1))) hF hG (by have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    ((hcont n).mono hsub) ((hcont (n+1)).mono hsub)
    (fun t ht x => ⟨hnonneg n t (hmem t ht) x,hbound n hn le_rfl t ht x⟩)
    (fun t ht x => hnonneg (n+1) t (hmem t ht) x)
    (by
      intro t ht x
      have ht₀ : t ∈ Ioo a₀ T := ⟨ha₀.trans_lt ht.1,ht.2⟩
      have htco : t ∈ Ico a T := ⟨ht.1.le,ht.2⟩
      have hr : 0 < T-t := sub_pos.mpr ht.2
      have hr1 : T-t ≤ 1 := by linarith [ht.1]
      obtain ⟨du,dv,Lu,Lv,hdu,hdv,hue,hve,hmax⟩ := hdata n hn t ht₀ x
      have hlow (k : ℕ) (hk : k ≤ n+1) := lower_energy_source_power_bound
        (fun j => E j t x) B (fun j => hnonneg j t (hmem t htco) x) hB hr hr1 hβ0 hk
        (fun j hj hjn => hbound j hj hjn t htco x)
      have huf := mul_le_mul_of_nonneg_left (hlow n (by omega)) (hC n)
      have hvf := mul_le_mul_of_nonneg_left (hlow (n+1) le_rfl) (hC (n+1))
      have huc : C n/(T-t)*E n t x ≤ (C n+C (n+1))/(T-t)*E n t x :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hC (n+1))) hr.le)
          (hnonneg n t (hmem t htco) x)
      have hvc : C (n+1)/(T-t)*E (n+1) t x ≤
          (C n+C (n+1))/(T-t)*E (n+1) t x :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left (hC n)) hr.le)
          (hnonneg (n+1) t (hmem t htco) x)
      have hep : β-3-(n:ℝ) = (β-2-n)-1 := by ring
      have heq : β-3-(n+1:ℕ) = (β-2-n)-2 := by push_cast; ring
      rw [hep] at huf
      rw [heq] at hvf
      exact ⟨du,dv,Lu,Lv,hdu,hdv,by nlinarith only [hue,huf,huc],
        by nlinarith only [hve,hvf,hvc],hmax⟩)
  have hexp : β-2-(n:ℝ)-1 = β-2-(n+1:ℕ) := by push_cast; ring
  rw [hexp] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem all_order_decay_from_energy_hierarchy
    (E : ℕ → ℝ → M → ℝ) (C : ℕ → ℝ) {a₀ T β B₁ : ℝ}
    (haT : a₀ < T) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hB₁ : 0 ≤ B₁)
    (hC : ∀ j, 0 ≤ C j)
    (hcont : ∀ j, ContinuousOn (fun p : ℝ × M => E j p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hnonneg : ∀ j t, t ∈ Ico a₀ T → ∀ x, 0 ≤ E j t x)
    (hdata : HigherEnergyData E C a₀ T)
    (hbase : ∀ t ∈ Ico a₀ T, ∀ x, E 1 t x ≤ B₁*(T-t)^(β-3)) :
    ∀ j, 0 < j → ∃ a ∈ Ico a₀ T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico a T, ∀ x, E j t x ≤ B*(T-t)^(β-2-j) := by
  have hall : ∀ k : ℕ, ∃ a : ℝ, a₀ ≤ a ∧ a < T ∧ ∃ B : ℕ → ℝ,
      (∀ j, 0 ≤ B j) ∧ ∀ j, 0 < j → j ≤ k+1 → ∀ t ∈ Ico a T, ∀ x,
        E j t x ≤ B j*(T-t)^(β-2-j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨a₀,le_rfl,haT,(fun _ => B₁),(fun _ => hB₁),?_⟩
      intro j hj hj1 t ht x
      have hj : j = 1 := by omega
      subst j
      convert hbase t ht x using 1 <;> congr 1 <;> norm_num <;> ring_nf
    | succ k ih =>
      obtain ⟨a,haa,haT,B,hB,hbound⟩ := ih
      let b := max a (T-1)
      have hab : a ≤ b := le_max_left _ _
      have hb1 : T-1 ≤ b := le_max_right _ _
      have hbT : b < T := max_lt haT (by linarith)
      have ha₀b : a₀ ≤ b := haa.trans hab
      have hbnew : b ≤ (b+T)/2 := by linarith
      have hnewT : (b+T)/2 < T := by linarith
      have hnext := energy_hierarchy_step E C B (n := k+1) (by omega) ha₀b hb1 hβ0 hβ2 hC hB
        hcont hnonneg hdata (fun j hj hjk t ht x => hbound j hj hjk t ⟨hab.trans ht.1,ht.2⟩ x)
      let B' : ℕ → ℝ := fun j => if j = k+2 then nextEnergyBound C B (k+1) else B j
      refine ⟨(b+T)/2,ha₀b.trans hbnew,hnewT,B',?_,?_⟩
      · intro j
        dsimp only [B']
        split_ifs
        · exact nextEnergyBound_nonneg C B hC hB (k+1)
        · exact hB j
      · intro j hj hjk t ht x
        by_cases hje : j = k+2
        · subst j
          simpa only [B', ite_true, Nat.add_assoc, Nat.reduceAdd] using hnext t ht x
        · have hjold : j ≤ k+1 := by omega
          simpa only [B', if_neg hje] using hbound j hj hjold t
            ⟨hab.trans (hbnew.trans ht.1),ht.2⟩ x
  intro j hj
  obtain ⟨a,haa,haT,B,hB,hbound⟩ := hall j
  exact ⟨a,⟨haa,haT⟩,B j,hB j,hbound j hj (by omega)⟩

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
