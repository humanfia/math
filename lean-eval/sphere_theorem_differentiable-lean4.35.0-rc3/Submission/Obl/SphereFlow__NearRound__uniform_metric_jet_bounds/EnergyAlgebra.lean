import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedEnergy

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi

universe u

/-- A universal heat-estimate constant, independent of the chart algebra and
the point at which the normalizing factor is centered. -/
theorem universal_normalized_heat_bound (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type u) [CommRing R] [Algebra ℝ R]
      (A : NormalizedRFData R n) (q r : R) (hqr : r*q = 1)
      (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)
      (ev : R →ₐ[ℝ] ℝ) (Nb : ℕ → ℝ), ev q = 1 →
      (∀ i j, |ev (A.P i j)| ≤ 1) → (∀ j, 0 ≤ Nb j) →
      (∀ j ≤ m, ∀ a, |ev (A.N j a)| ≤ Nb j) →
      ∀ a, |ev (A.heat (A.N m) a - 2*A.ρ*A.N m a)| ≤
        C * ∑ i ∈ Finset.range (m+1), Nb i*Nb (m-i) := by
  obtain ⟨C,hC⟩ := heat_N_bound.{u} n m
  refine ⟨|C 1|, abs_nonneg _, ?_⟩
  intro R _ _ A q r hqr hq hqt ev Nb heq hP hNb hN a
  let F := A.rescale q r hqr hq hqt
  have her : ev r = 1 := NormalizedRFData.eval_inverse q r hqr ev heq
  have hP' (i j : Fin n) : |ev (F.P i j)| ≤ 1 := by
    change |ev (r*A.P i j)| ≤ 1
    simpa only [map_mul, her, one_mul] using hP i j
  have hN' (j : ℕ) (hj : j ≤ m) (a : Fin (j+4) → Fin n) : |ev (F.N j a)| ≤ Nb j := by
    rw [A.rescale_N]
    simpa only [map_mul, heq, one_mul] using hN j hj a
  have hh := hC R F ev 1 Nb zero_le_one hP' hNb hN' a
  rw [A.rescale_heat_N] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (hNb i) (hNb (m-i)))))

/-- In a convolution of positive derivative order, at least one factor is a
strictly lower derivative. -/
lemma derivative_convolution_bound {m : ℕ} (hm : 0 < m) {K S : ℝ}
    (hK : 0 ≤ K) (hS : 0 ≤ S) :
    (∑ i ∈ Finset.range (m+1),
      (if i = m then S else K)*(if m-i = m then S else K)) ≤
      (m+1 : ℕ)*(K*S+K*K) := by
  classical
  have h (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      (if i = m then S else K)*(if m-i = m then S else K) ≤ K*S+K*K := by
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases he : i = m
    · subst i
      simp only [ite_true, Nat.sub_self, (Nat.ne_of_gt hm).symm, ite_false]
      nlinarith [mul_nonneg hK hK]
    · by_cases hz : m-i = m
      · simp only [he, hz, ite_false, ite_true]
        exact le_add_of_nonneg_right (mul_nonneg hK hK)
      · simp only [he, hz, ite_false]
        exact le_add_of_nonneg_left (mul_nonneg hK hS)
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), (K*S+K*K) := Finset.sum_le_sum h
    _ = _ := by simp; ring

/-- Once lower curvature derivatives are bounded, the reaction in the next
squared-norm equation is at most linear in that squared norm. -/
theorem normalized_higher_energy_bound (n m : ℕ) (hm : 0 < m)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type u) [CommRing R] [Algebra ℝ R]
      (A : NormalizedRFData R n) (q r : R) (hqr : r*q = 1)
      (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)
      (ev : R →ₐ[ℝ] ℝ) (E : ℝ), ev q = 1 →
      (∀ i j, |ev (A.P i j)| ≤ 1) → |ev A.ρ| ≤ K →
      E = ev (Shi.inner A.P (A.N m) (A.N m)) → 0 ≤ E →
      (∀ j < m, ∀ a, |ev (A.N j a)| ≤ K) →
      (∀ a, |ev (A.N m a)| ≤ Real.sqrt E) →
      ev (A.dt (Shi.inner A.P (A.N m) (A.N m))) ≤
        ev (A.lap0 (Shi.inner A.P (A.N m) (A.N m))) -
        2*ev (Shi.inner A.P (A.cv (A.N m)) (A.cv (A.N m))) + C*(E+1) := by
  obtain ⟨H,hH,hheat⟩ := universal_normalized_heat_bound.{u} n m
  let a : ℝ := (n : ℝ)^(m+4)*(n : ℝ)^(m+4)
  let d : ℝ := 2*(n : ℝ)^4*K
  let h : ℝ := H*(m+1 : ℕ)
  let c₁ : ℝ := 2*a*h*(K+K*K)
  let c₂ : ℝ := a*((m+4 : ℕ)*d)
  let c₃ : ℝ := (2*(m+4 : ℕ)-4)*K
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hc : 0 ≤ (2*(m+4 : ℕ)-4 : ℝ) := by push_cast; nlinarith
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := mul_nonneg hc hK
  refine ⟨c₁+c₂+c₃, by positivity, ?_⟩
  intro R _ _ A q r hqr hq hqt ev E heq hP hρ hEe hE hlow htop
  let Nb : ℕ → ℝ := fun j => if j=m then Real.sqrt E else K
  have hNb (j : ℕ) : 0 ≤ Nb j := by dsimp [Nb]; split_ifs <;> positivity
  have hN (j : ℕ) (hj : j ≤ m) (v : Fin (j+4) → Fin n) : |ev (A.N j v)| ≤ Nb j := by
    by_cases he : j=m
    · subst j; simpa [Nb] using htop v
    · simpa [Nb, he] using hlow j (lt_of_le_of_ne hj he) v
  have hBH (v : Fin (m+4) → Fin n) :
      |ev (A.heat (A.N m) v - 2*A.ρ*A.N m v)| ≤ h*(K*Real.sqrt E+K*K) := by
    have hb := hheat R A q r hqr hq hqt ev Nb heq hP hNb hN v
    have hs := derivative_convolution_bound hm hK (Real.sqrt_nonneg E)
    exact hb.trans (by dsimp [Nb, h] at *; nlinarith)
  let F := A.rescale q r hqr hq hqt
  have her : ev r = 1 := NormalizedRFData.eval_inverse q r hqr ev heq
  have hP' (i j : Fin n) : |ev (F.P i j)| ≤ 1 := by
    change |ev (r*A.P i j)| ≤ 1
    simpa only [map_mul, her, one_mul] using hP i j
  have hN0 (v : Fin 4 → Fin n) : |ev (F.N 0 v)| ≤ K := by
    rw [A.rescale_N]
    simpa only [map_mul, heq, one_mul] using hlow 0 hm v
  have hdP (i j : Fin n) : |ev (F.dt (F.P i j))| ≤ d := by
    have hb := F.sb_abs_dtP ev 1 K zero_le_one hP' hN0 i j
    convert hb using 1 <;> dsimp [d] <;> ring
  have he := A.curvature_energy_dissipation q r hqr hq hqt ev heq m 1 (Real.sqrt E)
    (h*(K*Real.sqrt E+K*K)) d le_rfl (Real.sqrt_nonneg E) hd hP htop hBH hdP
  rw [← hEe] at he
  simp only [one_pow, one_mul] at he
  have hs2 : Real.sqrt E*Real.sqrt E = E := Real.mul_self_sqrt hE
  have hs : Real.sqrt E ≤ E+1 := by nlinarith [sq_nonneg (Real.sqrt E-1)]
  have hb₁ : 2*((n : ℝ)^(m+4)*(n : ℝ)^(m+4)*
      (Real.sqrt E*(h*(K*Real.sqrt E+K*K)))) ≤ c₁*(E+1) := by
    calc
      _ = 2*a*h*(K*E+K*K*Real.sqrt E) := by dsimp [a]; nlinarith [hs2]
      _ ≤ 2*a*h*(K*(E+1)+K*K*(E+1)) := by gcongr; linarith
      _ = c₁*(E+1) := by dsimp [c₁]; ring
  have hb₂ : (n : ℝ)^(m+4)*(n : ℝ)^(m+4)*
      (((m+4 : ℕ)*d)*Real.sqrt E*Real.sqrt E) ≤ c₂*(E+1) := by
    calc
      _ = c₂*E := by dsimp [c₂,a]; nlinarith [hs2]
      _ ≤ c₂*(E+1) := mul_le_mul_of_nonneg_left (by linarith) hc₂
  have hb₃ : -(2*((m+4 : ℕ) : ℝ)-4)*ev A.ρ*E ≤ c₃*(E+1) := by
    have hρ' : -ev A.ρ ≤ K := by linarith [(abs_le.mp hρ).1]
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hρ' hc) hE
    change (2*((m+4 : ℕ) : ℝ)-4)*(-ev A.ρ)*E ≤ c₃*E at hl
    nlinarith
  nlinarith

/-- The zeroth curvature energy retains the negative first-derivative energy
when curvature itself is bounded. -/
theorem normalized_base_energy_bound (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type u) [CommRing R] [Algebra ℝ R]
      (A : NormalizedRFData R n) (q r : R) (hqr : r*q = 1)
      (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)
      (ev : R →ₐ[ℝ] ℝ) (E : ℝ), ev q = 1 →
      (∀ i j, |ev (A.P i j)| ≤ 1) → |ev A.ρ| ≤ K →
      E = ev (Shi.inner A.P (A.N 0) (A.N 0)) → 0 ≤ E →
      (∀ a, |ev (A.N 0 a)| ≤ K) →
      ev (A.dt (Shi.inner A.P (A.N 0) (A.N 0))) ≤
        ev (A.lap0 (Shi.inner A.P (A.N 0) (A.N 0))) -
        2*ev (Shi.inner A.P (A.cv (A.N 0)) (A.cv (A.N 0))) + C*(E+1) := by
  obtain ⟨H,hH,hheat⟩ := universal_normalized_heat_bound.{u} n 0
  let d : ℝ := 2*(n : ℝ)^4*K
  let c : ℝ := 2*((n : ℝ)^4*(n : ℝ)^4*(K*(H*(K*K)))) +
    (n : ℝ)^4*(n : ℝ)^4*((4*d)*K*K)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c+4*K, by positivity, ?_⟩
  intro R _ _ A q r hqr hq hqt ev E heq hP hρ hEe hE hN
  have hBH (v : Fin 4 → Fin n) : |ev (A.heat (A.N 0) v - 2*A.ρ*A.N 0 v)| ≤ H*(K*K) := by
    have hh := hheat R A q r hqr hq hqt ev (fun _ => K) heq hP (fun _ => hK)
      (fun j hj => by
        have he : j=0 := Nat.eq_zero_of_le_zero hj
        subst j
        exact hN) v
    simpa using hh
  let F := A.rescale q r hqr hq hqt
  have her : ev r = 1 := NormalizedRFData.eval_inverse q r hqr ev heq
  have hP' (i j : Fin n) : |ev (F.P i j)| ≤ 1 := by
    change |ev (r*A.P i j)| ≤ 1
    simpa only [map_mul, her, one_mul] using hP i j
  have hN' (v : Fin 4 → Fin n) : |ev (F.N 0 v)| ≤ K := by
    rw [A.rescale_N]
    simpa only [map_mul, heq, one_mul] using hN v
  have hdP (i j : Fin n) : |ev (F.dt (F.P i j))| ≤ d := by
    have hb := F.sb_abs_dtP ev 1 K zero_le_one hP' hN' i j
    convert hb using 1 <;> dsimp [d] <;> ring
  have he := A.curvature_energy_dissipation q r hqr hq hqt ev heq 0 1 K (H*(K*K)) d
    le_rfl hK hd hP hN hBH hdP
  rw [← hEe] at he
  norm_num only [Nat.zero_add, one_pow, one_mul, Nat.cast_ofNat] at he
  have hρ' : -ev A.ρ ≤ K := by linarith [(abs_le.mp hρ).1]
  have hρE := mul_le_mul_of_nonneg_right hρ' hE
  dsimp only [c] at hc ⊢
  nlinarith [mul_nonneg hc hE, mul_nonneg hK hE]

theorem normalized_energy_bound (n m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type u) [CommRing R] [Algebra ℝ R]
      (A : NormalizedRFData R n) (q r : R) (hqr : r*q = 1)
      (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)
      (ev : R →ₐ[ℝ] ℝ) (E : ℝ), ev q = 1 →
      (∀ i j, |ev (A.P i j)| ≤ 1) → |ev A.ρ| ≤ K →
      E = ev (Shi.inner A.P (A.N m) (A.N m)) → 0 ≤ E →
      (∀ j, j < m ∨ j = 0 → ∀ a, |ev (A.N j a)| ≤ K) →
      (∀ a, |ev (A.N m a)| ≤ Real.sqrt E) →
      ev (A.dt (Shi.inner A.P (A.N m) (A.N m))) ≤
        ev (A.lap0 (Shi.inner A.P (A.N m) (A.N m))) -
        2*ev (Shi.inner A.P (A.cv (A.N m)) (A.cv (A.N m))) + C*(E+1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨C,hC,h⟩ := normalized_base_energy_bound.{u} n K hK
    refine ⟨C,hC,?_⟩
    intro R _ _ A q r hqr hq hqt ev E heq hP hρ he hE hN htop
    exact h R A q r hqr hq hqt ev E heq hP hρ he hE (hN 0 (Or.inr rfl))
  · obtain ⟨C,hC,h⟩ := normalized_higher_energy_bound.{u} n m hm K hK
    refine ⟨C,hC,?_⟩
    intro R _ _ A q r hqr hq hqt ev E heq hP hρ he hE hN htop
    exact h R A q r hqr hq hqt ev E heq hP hρ he hE
      (fun j hj => hN j (Or.inl hj)) htop

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
