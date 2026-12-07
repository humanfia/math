import Submission.Obl.br3_asymmetric_energy_small_sum.Extraction
import Submission.Lib.BR3IntegerEnergy.Energy

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise

private abbrev sums (A C : Finset ℤ) : Finset ℤ :=
  (A.product C).image (fun p => p.1 + p.2)

private theorem energy_card_le (X B : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    {K : ℝ} (hK : 0 ≤ K)
    (hE : (X.card : ℝ) * (B.card : ℝ) ^ 2 ≤ K * (X.addEnergy B : ℝ)) :
    (B.card : ℝ) ≤ K * X.card := by
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hu : (X.addEnergy B : ℝ) ≤ (X.card : ℝ) ^ 2 * B.card := by
    exact_mod_cast Submission.Lib.BR3IntegerEnergy.addEnergy_le_sq_mul_card X B
  have hh := hE.trans (mul_le_mul_of_nonneg_left hu hK)
  apply (mul_le_mul_iff_right₀ (mul_pos hx hb)).mp
  nlinarith [hh]

private theorem sums_card_le_of_translate {U V : Finset ℤ} (t : ℤ)
    (ht : U.image (fun u => u + t) ⊆ V) (A : Finset ℤ) :
    ((sums A U).card : ℝ) ≤ (sums A V).card := by
  have hs : (sums A U).image (fun z => z + t) ⊆ sums A V := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨a,u⟩, hau, rfl⟩ := mem_image.mp hw
    obtain ⟨ha, hu⟩ := mem_product.mp hau
    apply mem_image.mpr
    refine ⟨(a, u+t), mem_product.mpr ⟨ha, ht (mem_image_of_mem _ hu)⟩, ?_⟩
    dsimp
    omega
  have hc := card_le_card hs
  rw [card_image_of_injective _ (fun x y h => by omega)] at hc
  exact_mod_cast hc

private theorem stage_step {q : ℝ} (hq : 2 ≤ q) {l : ℕ} (hl : (l : ℝ) ≤ q)
    (j : ℕ) :
    4096 * (l : ℝ) ^ 2 * (q ^ (20 ^ j)) ^ 6 ≤ q ^ (20 ^ (j+1)) := by
  have hq0 : 0 ≤ q := by linarith
  have hc : (4096 : ℝ) ≤ q ^ 12 := by
    calc
      _ = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq _
  calc
    _ ≤ q ^ 12 * q ^ 2 * (q ^ (20 ^ j)) ^ 6 := by gcongr
    _ = q ^ (12 + 2 + (20 ^ j) * 6) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by linarith : 1 ≤ q)
      have hp : 1 ≤ (20 : ℕ) ^ j := by exact one_le_pow₀ (by norm_num)
      rw [pow_succ]
      omega

private theorem uniform_costs {q : ℝ} (hq : 2 ≤ q) {l : ℕ}
    (hl : (l : ℝ) ≤ q) {n j : ℕ} (hj : j ≤ n) :
    let p := 20 ^ n
    let K := q ^ (20 ^ j)
    let R := q ^ (16 * p)
    8 * K ≤ R ∧ 1024 * (l : ℝ) * K ^ 4 ≤ R ∧
      1 ≤ K ∧ 1 ≤ R := by
  dsimp
  have hq1 : 1 ≤ q := by linarith
  have hp : 1 ≤ (20 : ℕ) ^ n := by exact one_le_pow₀ (by norm_num)
  have hK : q ^ (20 ^ j) ≤ q ^ (20 ^ n) := by gcongr
  have hcp (m : ℕ) : (2 : ℝ) ^ m ≤ q ^ m :=
    pow_le_pow_left₀ (by norm_num) hq m
  refine ⟨?_, ?_, one_le_pow₀ hq1, one_le_pow₀ hq1⟩
  · calc
      _ ≤ q ^ 3 * q ^ (20 ^ n) := by
        have hc : (8 : ℝ) ≤ q ^ 3 := by convert hcp 3 using 1 <;> norm_num
        gcongr
      _ = q ^ (3 + 20 ^ n) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)
  · calc
      _ ≤ q ^ 10 * q * (q ^ (20 ^ n)) ^ 4 := by
        have hc : (1024 : ℝ) ≤ q ^ 10 := by convert hcp 10 using 1 <;> norm_num
        gcongr
      _ = q ^ (11 + 4 * 20 ^ n) := by
        rw [← pow_mul, ← pow_succ, ← pow_add]
        congr 1
        omega
      _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)

private theorem uniform_sum_cost {q G : ℝ} (hq : 2 ≤ q) (hG : 0 ≤ G)
    {l : ℕ} (hl0 : 0 < l) (hl : (l : ℝ) ≤ q) {n j : ℕ} (hj : j ≤ n) :
    let K := q ^ (20 ^ j)
    let α := (64 * (l : ℝ) * K ^ 3)⁻¹
    (2 : ℝ) ^ (44 : ℕ) * (4*K) ^ 3 * G ^ 9 / α ^ 18 ≤
      q ^ (256 * 20 ^ n) * G ^ 9 := by
  dsimp
  have hq1 : 1 ≤ q := by linarith
  have hp : 1 ≤ (20 : ℕ) ^ n := by exact one_le_pow₀ (by norm_num)
  have hK : q ^ (20 ^ j) ≤ q ^ (20 ^ n) := by gcongr
  have hcp (m : ℕ) : (2 : ℝ) ^ m ≤ q ^ m :=
    pow_le_pow_left₀ (by norm_num) hq m
  have hc4 : (4 : ℝ) * q ^ (20 ^ j) ≤ q ^ (2 + 20 ^ n) := by
    rw [pow_add]
    have hc : (4 : ℝ) ≤ q ^ 2 := by convert hcp 2 using 1 <;> norm_num
    gcongr
  have hc64 : 64 * (l : ℝ) * (q ^ (20 ^ j)) ^ 3 ≤ q ^ (7 + 3 * 20 ^ n) := by
    calc
      _ ≤ q ^ 6 * q * (q ^ (20 ^ n)) ^ 3 := by
        have hc : (64 : ℝ) ≤ q ^ 6 := by convert hcp 6 using 1 <;> norm_num
        gcongr
      _ = _ := by
        rw [← pow_mul, ← pow_succ, ← pow_add]
        congr 1
        omega
  rw [inv_pow, div_inv_eq_mul]
  calc
    _ ≤ q ^ 44 * (q ^ (2 + 20 ^ n)) ^ 3 * G ^ 9 *
        (q ^ (7 + 3 * 20 ^ n)) ^ 18 := by gcongr
    _ = q ^ (176 + 57 * 20 ^ n) * G ^ 9 := by
      simp only [← pow_mul]
      rw [mul_assoc, mul_comm (G ^ 9), ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    _ ≤ _ := by gcongr; omega


/-- The finite dyadic lift interface. This is a proposition parameter, not an assumption
added to the environment. The growth modules supply its proof. -/
def DyadicLift : Prop :=
  ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty → ∀ K : ℝ, 1 ≤ K → ∀ l : ℕ, 0 < l → B.card < 2 ^ l → (X.card : ℝ) * (B.card : ℝ) ^ 2 ≤ K * (X.addEnergy B : ℝ) → ∃ C P S : Finset ℤ, C ⊆ B ∧ C.Nonempty ∧ S.Nonempty ∧ (B.card : ℝ) ≤ 4 * K * C.card ∧ (P.card : ℝ) ≤ 2 * K * X.card ∧ (∀ c ∈ C, (X.card : ℝ) ≤ 4 * K * ((X.filter (fun x => x + c ∈ P)).card : ℝ)) ∧ S ⊆ ((C.product C).image (fun p => p.1 + p.2)) ∧ (C.card : ℝ) ^ 2 ≤ 64 * (l : ℝ) * K ^ 3 * (((C.product C).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ) ∧ (X.card : ℝ) * (S.card : ℝ) ^ 2 ≤ (4096 * (l : ℝ) ^ 2 * K ^ 6) * (X.addEnergy S : ℝ) ∧ ∀ V : Finset ℤ, V ⊆ S → V.Nonempty → ∃ U : Finset ℤ, U ⊆ C ∧ U.Nonempty ∧ ∃ t : ℤ, U.image (fun u => u + t) ⊆ V ∧ (C.card : ℝ) * V.card ≤ (64 * (l : ℝ) * K ^ 3) * S.card * U.card

/-- A bounded number of dyadic growth steps must reach the no-growth extraction.
The two inputs are the finite combinatorial children; all recursive losses are
kept explicit here. -/
theorem finite_iteration (hLift : DyadicLift) (X B : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    {q G : ℝ} (hq : 2 ≤ q) (hG : 0 < G)
    (l : ℕ) (hl0 : 0 < l) (hl : (l : ℝ) ≤ q) (n : ℕ)
    (hdyad : q ^ (20 ^ n) * (X.card : ℝ) < (2 : ℝ) ^ l)
    (hgrowth : q ^ (20 ^ n) * (X.card : ℝ) <
      (G / (4 * q ^ (20 ^ n))) ^ n)
    (hE : (X.card : ℝ) * (B.card : ℝ) ^ 2 ≤ q * (X.addEnergy B : ℝ)) :
    ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
      (X.card : ℝ) ≤ (q ^ (16 * 20 ^ n)) ^ (n+1) * A.card ∧
      (B.card : ℝ) ≤ (q ^ (16 * 20 ^ n)) ^ (n+1) * C.card ∧
      (((A.product C).image (fun p => p.1+p.2)).card : ℝ) ≤
        q ^ (256 * 20 ^ n) * G ^ 9 * A.card := by
  classical
  let H := q ^ (20 ^ n)
  let R := q ^ (16 * 20 ^ n)
  let F := q ^ (256 * 20 ^ n) * G ^ 9
  let g := G / (4 * H)
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hR : 1 ≤ R := one_le_pow₀ hq1
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hRp (a b : ℕ) (hab : a ≤ b) : R ^ a ≤ R ^ b :=
    pow_le_pow_right₀ hR hab
  have go : ∀ k j : ℕ, j + k = n → ∀ T : Finset ℤ, T.Nonempty →
      (X.card : ℝ) * (T.card : ℝ) ^ 2 ≤ q ^ (20 ^ j) * (X.addEnergy T : ℝ) →
      g ^ j ≤ (T.card : ℝ) →
      ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ T ∧ A.Nonempty ∧ C.Nonempty ∧
        (X.card : ℝ) ≤ R ^ (k+1) * A.card ∧
        (T.card : ℝ) ≤ R ^ (k+1) * C.card ∧
        ((sums A C).card : ℝ) ≤ F * A.card := by
    intro k
    induction k with
    | zero =>
      intro j hj T hT hEt hlow
      have hjn : j = n := by omega
      subst j
      have ht := energy_card_le X T hX hT (by positivity) hEt
      exact False.elim (by linarith)
    | succ k ih =>
      intro j hj T hT hEt hlow
      have hjn : j ≤ n := by omega
      let K := q ^ (20 ^ j)
      let a := 64 * (l : ℝ) * K ^ 3
      let α := a⁻¹
      obtain ⟨h8, h1024, hK1, _⟩ := uniform_costs hq hl hjn
      change 8*K ≤ R at h8
      change 1024*(l : ℝ)*K^4 ≤ R at h1024
      change 1 ≤ K at hK1
      have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK1
      have ha : 0 < a := by dsimp [a]; positivity
      have hα : 0 < α := inv_pos.mpr ha
      have hKH : K ≤ H := by dsimp [K, H]; gcongr
      have htcard : (T.card : ℝ) ≤ H * X.card :=
        (energy_card_le X T hX hT hK.le hEt).trans (by gcongr)
      have hTdyad : T.card < 2 ^ l := by
        have hh : (T.card : ℝ) < (2 : ℝ) ^ l := htcard.trans_lt hdyad
        exact_mod_cast hh
      obtain ⟨C, P, S, hCT, hC, hS, hTC, hP, hrel, _, hgraph, hES, hpull⟩ :=
        hLift X T hX hT K hK1 l hl0 hTdyad hEt
      by_cases hsmall : (S.card : ℝ) ≤ G * C.card
      · have hgraph' : α * (C.card : ℝ)^2 ≤
            (((C.product C).filter (fun p => p.1+p.2 ∈ S)).card : ℝ) := by
          dsimp [α]
          rw [inv_mul_eq_div]
          apply (div_le_iff₀ ha).mpr
          simpa only [a, mul_comm, Finset.product_eq_sprod] using hgraph
        have hP' : (P.card : ℝ) ≤ (4*K)*X.card := hP.trans (by gcongr; norm_num)
        obtain ⟨A, hAX, V, hVC, hA, hV, hXA, hCV, hsum⟩ :=
          extraction X C S P hX hC (by positivity : 0 < 4*K) hα hG hP' hrel hgraph' hsmall
        rw [Finset.add_def] at hsum
        have hCbound : (C.card : ℝ) ≤ a*(4*V.card) := by
          calc
            _ = a * (α * C.card) := by dsimp [α]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hCV ha.le
        have hTV : (T.card : ℝ) ≤ R * V.card := by
          calc
            _ ≤ 4*K*C.card := hTC
            _ ≤ 4*K*(a*(4*V.card)) := by gcongr
            _ = (1024*(l : ℝ)*K^4)*V.card := by dsimp [a]; ring
            _ ≤ _ := by gcongr
        have hXA' : (X.card : ℝ) ≤ R * A.card := by
          calc
            _ ≤ 2*(4*K)*A.card := hXA
            _ = (8*K)*A.card := by ring
            _ ≤ _ := by gcongr
        have hsumcost := uniform_sum_cost hq hG.le hl0 hl hjn
        change (2 : ℝ)^44*(4*K)^3*G^9/α^18 ≤ F at hsumcost
        refine ⟨A, V, hAX, hVC.trans hCT, hA, hV, ?_, ?_, ?_⟩
        · exact hXA'.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hRp 1 (k+1+1) (by omega)) (by positivity))
        · exact hTV.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hRp 1 (k+1+1) (by omega)) (by positivity))
        · exact hsum.trans (mul_le_mul_of_nonneg_right hsumcost (by positivity))
      · have hES' : (X.card : ℝ)*(S.card : ℝ)^2 ≤
            q^(20^(j+1))*(X.addEnergy S : ℝ) :=
          hES.trans (mul_le_mul_of_nonneg_right (stage_step hq hl j) (by positivity))
        have hgrow : g*(T.card : ℝ) ≤ S.card := by
          calc
            _ ≤ g * (4*H*C.card) := by
              apply mul_le_mul_of_nonneg_left _ hg.le
              exact hTC.trans (by gcongr)
            _ = G*C.card := by dsimp [g]; field_simp
            _ ≤ _ := le_of_lt (lt_of_not_ge hsmall)
        have hslow : g^(j+1) ≤ (S.card : ℝ) := by
          rw [pow_succ, mul_comm]
          exact (mul_le_mul_of_nonneg_left hlow hg.le).trans hgrow
        obtain ⟨A, V, hAX, hVS, hA, hV, hXA, hSV, hsum⟩ :=
          ih (j+1) (by omega) S hS hES' hslow
        obtain ⟨U, hUC, hU, t, ht, hUV⟩ := hpull V hVS hV
        have hTV : (T.card : ℝ)*V.card ≤ R*S.card*U.card := by
          calc
            _ ≤ (4*K*C.card)*V.card := by gcongr
            _ = (4*K)*(C.card*V.card) := by ring
            _ ≤ (4*K)*(a*S.card*U.card) := by gcongr
            _ = (256*(l : ℝ)*K^4)*S.card*U.card := by dsimp [a]; ring
            _ ≤ (1024*(l : ℝ)*K^4)*S.card*U.card := by gcongr; norm_num
            _ ≤ _ := by gcongr
        have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
        have hTU : (T.card : ℝ) ≤ R^(k+1+1)*U.card := by
          apply (mul_le_mul_iff_left₀ hSpos).mp
          calc
            _ = (T.card : ℝ)*S.card := by ring
            _ ≤ (T.card : ℝ)*(R^(k+1)*V.card) := by gcongr
            _ = R^(k+1)*((T.card : ℝ)*V.card) := by ring
            _ ≤ R^(k+1)*(R*S.card*U.card) := by gcongr
            _ = _ := by rw [pow_succ]; ring
        refine ⟨A, U, hAX, hUC.trans hCT, hA, hU, ?_, hTU, ?_⟩
        · exact hXA.trans (mul_le_mul_of_nonneg_right (hRp (k+1) (k+1+1) (by omega)) (by positivity))
        · exact (sums_card_le_of_translate t ht A).trans hsum
  apply go n 0 (by omega) B hB
  · simpa using hE
  · simpa using (show (1 : ℝ) ≤ B.card by exact_mod_cast hB.card_pos)

end Submission.Obl.br3_asymmetric_energy_small_sum
