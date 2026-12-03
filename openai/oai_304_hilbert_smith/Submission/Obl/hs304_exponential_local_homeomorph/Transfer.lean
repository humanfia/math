import Submission.Obl.hs304_exponential_local_homeomorph.Parameter

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise cluster limits of length-normalized power paths. -/
def NormalizedPowerLimits (l : GroupNorm G) : Prop :=
  ∀ x : ℕ → G, (∀ n : ℕ, 0 < l (x n)) →
    Tendsto (fun n : ℕ => l (x n)) atTop (nhds 0) →
    ∃ (F : Filter ℕ) (p : ℝ → G), F.NeBot ∧ F ≤ atTop ∧ Continuous p ∧
      (∀ s t : ℝ, p (s + t) = p s * p t) ∧
      (∀ t : ℝ, 0 ≤ t → l (p t) ≤ t) ∧
      ∀ t : ℝ, 0 ≤ t → Tendsto
        (fun n : ℕ => x n ^ ⌊t / l (x n)⌋₊) F (nhds (p t))

/-- Inverse powers transfer a normalized power limit back to a relative approximation. -/
theorem relative_approximation_of_normalized_limits {l : GroupNorm G}
    (hl : Continuous l) {γ : E → ℝ → G} (hγ : CurveData γ)
    (hlimits : NormalizedPowerLimits l) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrad : ∀ v : E, ‖v‖ < r → c * ‖v‖ ≤ l (γ v 1))
    (hpower : ∃ s A : ℝ, 0 < s ∧ 0 < A ∧ ∀ (a b : G) (n : ℕ),
      (n : ℝ) * l a < s → (n : ℝ) * l b < s →
        (n : ℝ) * l (a⁻¹ * b) ≤ A * l ((a ^ n)⁻¹ * b ^ n)) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ x : G, l x < ε →
      ∃ v : E, ‖v‖ ≤ K * l x ∧ l ((γ v 1)⁻¹ * x) ≤ l x / 4 := by
  classical
  let K := 1 / c
  have hK : 0 < K := one_div_pos.mpr hc
  suffices h : ∃ ε > 0, ∀ x : G, l x < ε →
      ∃ v : E, ‖v‖ ≤ K * l x ∧ l ((γ v 1)⁻¹ * x) ≤ l x / 4 by
    obtain ⟨ε, hε, happ⟩ := h
    exact ⟨K, ε, hK, hε, happ⟩
  by_contra hnot
  have hfail : ∀ n : ℕ, ∃ x : G, l x < 1 / ((n : ℝ) + 1) ∧
      ¬ ∃ v : E, ‖v‖ ≤ K * l x ∧ l ((γ v 1)⁻¹ * x) ≤ l x / 4 := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hnone
    apply hnot
    refine ⟨1 / ((n : ℝ) + 1), hε, fun x hx => ?_⟩
    by_contra hbad
    exact hnone ⟨x, hx, hbad⟩
  choose x hx hbad using hfail
  have hxpos : ∀ n : ℕ, 0 < l (x n) := by
    intro n
    by_contra hnonpos
    have hz : l (x n) = 0 := le_antisymm (not_lt.mp hnonpos) (apply_nonneg l _)
    exact hbad n ⟨0, by simp [hz], by simp [hγ.zero_curve, hz]⟩
  have hxzero : Tendsto (fun n => l (x n)) atTop (nhds 0) :=
    squeeze_zero (fun _ => apply_nonneg l _) (fun n => (hx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨F, p, hFbot, hFtop, hpcont, hpadd, hpspeed, hplim⟩ := hlimits x hxpos hxzero
  have : F.NeBot := hFbot
  have hazero : Tendsto (fun n => l (x n)) F (nhds 0) := hxzero.mono_left hFtop
  obtain ⟨v₀, hv₀, _⟩ := hγ.exhaustive p hpcont hpadd
  have hv₀bound : ‖v₀‖ ≤ K := by
    have hspeed : ∀ t : ℝ, 0 < t → l (γ v₀ t) ≤ 1 * t := by
      intro t ht
      simpa only [← hv₀ t, one_mul] using hpspeed t ht.le
    have hb := parameter_bound_of_speed hγ hr hrad v₀ hspeed
    apply (le_div_iff₀ hc).mpr
    nlinarith
  have hbadscale : ∀ n : ℕ, l (x n) / 4 ≤ l ((x n)⁻¹ * p (l (x n))) := by
    intro n
    have hnorm : ‖l (x n) • v₀‖ ≤ K * l (x n) := by
      rw [norm_smul, Real.norm_of_nonneg (hxpos n).le]
      calc
        l (x n) * ‖v₀‖ ≤ l (x n) * K := mul_le_mul_of_nonneg_left hv₀bound (hxpos n).le
        _ = K * l (x n) := by ring
    have heval : γ (l (x n) • v₀) 1 = p (l (x n)) := by
      rw [hγ.smul_time, mul_one, hv₀]
    have hres : l (x n) / 4 ≤ l ((p (l (x n)))⁻¹ * x n) := by
      by_contra hsmall
      apply hbad n
      exact ⟨l (x n) • v₀, hnorm, by rw [heval]; exact (lt_of_not_ge hsmall).le⟩
    have heq : l ((p (l (x n)))⁻¹ * x n) = l ((x n)⁻¹ * p (l (x n))) := by
      simpa only [mul_inv_rev, inv_inv] using
        (map_inv_eq_map l ((p (l (x n)))⁻¹ * x n)).symm
    rwa [heq] at hres
  obtain ⟨s, A, hs, _hA, hpower⟩ := hpower
  let t := s / 2
  have ht : 0 < t := half_pos hs
  have hts : t < s := by dsimp [t]; linarith
  let N : ℕ → ℕ := fun n => ⌊t / l (x n)⌋₊
  let b : ℕ → ℝ := fun n => (N n : ℝ) * l (x n)
  have hbupper : ∀ n, b n ≤ t := by
    intro n
    exact (le_div_iff₀ (hxpos n)).mp (Nat.floor_le (div_nonneg ht.le (hxpos n).le))
  have hblower : ∀ n, t - l (x n) ≤ b n := by
    intro n
    have hfloor := (div_lt_iff₀ (hxpos n)).mp (Nat.lt_floor_add_one (t / l (x n)))
    change t - l (x n) ≤ (N n : ℝ) * l (x n)
    dsimp [N]
    nlinarith
  have hbzero : Tendsto (fun n => t - b n) F (nhds 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hbupper n))
      (fun n => by linarith [hblower n]) hazero
  have hblim : Tendsto b F (nhds t) := by
    have htlim : Tendsto (fun _ : ℕ => t) F (nhds t) := tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using htlim.sub hbzero
  have hpowp : ∀ n, p (l (x n)) ^ N n = p (b n) := by
    intro n
    rw [hv₀, hv₀]
    exact (hγ.time_nat_mul v₀ (N n) (l (x n))).symm
  have hleft := hplim t ht.le
  have hright : Tendsto (fun n => p (l (x n)) ^ N n) F (nhds (p t)) := by
    simp_rw [hpowp]
    exact (hpcont.tendsto t).comp hblim
  have hdlim : Tendsto (fun n => l (((x n) ^ N n)⁻¹ * p (l (x n)) ^ N n)) F (nhds 0) := by
    simpa only [N, Function.comp_def, inv_mul_cancel, map_one_eq_zero] using
      (hl.tendsto _).comp (hleft.inv.mul hright)
  have hcomparison : ∀ n, b n / 4 ≤
      A * l (((x n) ^ N n)⁻¹ * p (l (x n)) ^ N n) := by
    intro n
    have hny : (N n : ℝ) * l (p (l (x n))) < s :=
      (mul_le_mul_of_nonneg_left (hpspeed (l (x n)) (hxpos n).le) (Nat.cast_nonneg _)).trans_lt
        ((hbupper n).trans_lt hts)
    calc
      b n / 4 = (N n : ℝ) * (l (x n) / 4) := by dsimp [b]; ring
      _ ≤ (N n : ℝ) * l ((x n)⁻¹ * p (l (x n))) :=
        mul_le_mul_of_nonneg_left (hbadscale n) (Nat.cast_nonneg _)
      _ ≤ _ := hpower (x n) (p (l (x n))) (N n) ((hbupper n).trans_lt hts) hny
  have hcontr : t / 4 ≤ 0 := le_of_tendsto_of_tendsto (hblim.div_const 4)
    (by simpa using hdlim.const_mul A) (Eventually.of_forall hcomparison)
  linarith

end Submission.Obl.hs304_exponential_local_homeomorph
