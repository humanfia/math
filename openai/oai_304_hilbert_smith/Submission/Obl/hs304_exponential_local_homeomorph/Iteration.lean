import Submission.Obl.hs304_exponential_local_homeomorph.Basic

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A relative approximate inverse can be corrected to an exact inverse in a small ball. -/
theorem exists_exact_of_approx (l : GroupNorm G) (hl : Continuous l)
    (f : E → G) (hf : Continuous f) (hfzero : f 0 = 1)
    {D δ K ε : ℝ} (hD : 0 ≤ D) (hK : 0 < K) (_hε : 0 < ε)
    (hdef : ∀ u w : E, ‖u‖ < δ → ‖w‖ < δ →
      l ((f (u + w))⁻¹ * (f u * f w)) ≤ D * ‖u‖ * ‖w‖)
    (happrox : ∀ y : G, l y < ε → ∃ w : E,
      ‖w‖ ≤ K * l y ∧ l ((f w)⁻¹ * y) ≤ l y / 4)
    {x : G} (hx : l x < ε) (hxδ : 2 * K * l x < δ)
    (hxerr : D * (2 * K * l x) * K ≤ 1 / 4) :
    ∃ v : E, ‖v‖ ≤ 2 * K * l x ∧ f v = x := by
  classical
  let M := 2 * K * l x
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlx : 0 ≤ l x := apply_nonneg l x
  let P : ℕ → E → Prop := fun n v =>
    ‖v‖ ≤ M * (1 - (1 / 2 : ℝ) ^ n) ∧
      l ((f v)⁻¹ * x) ≤ (1 / 2 : ℝ) ^ n * l x
  have hbase : P 0 0 := by simp [P, hfzero]
  have hnormbound : ∀ n v, P n v → ‖v‖ ≤ M := by
    intro n v hv
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have h := hv.1
    nlinarith [mul_nonneg hM hpow]
  have hresbound : ∀ n v, P n v → l ((f v)⁻¹ * x) ≤ l x := by
    intro n v hv
    exact hv.2.trans (by simpa using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)) hlx)
  have hstep : ∀ n v, P n v → ∃ v' : E, P (n + 1) v' ∧
      dist v v' ≤ (K * l x) * (1 / 2 : ℝ) ^ n := by
    intro n v hv
    have hvM := hnormbound n v hv
    have hres := hresbound n v hv
    have hresnonneg : 0 ≤ l ((f v)⁻¹ * x) := apply_nonneg l _
    obtain ⟨w, hw, hwa⟩ := happrox ((f v)⁻¹ * x) (hres.trans_lt hx)
    have hwM : ‖w‖ ≤ M := by
      have hw' := hw.trans (mul_le_mul_of_nonneg_left hres hK.le)
      dsimp [M]
      nlinarith [mul_nonneg hK.le hlx]
    have hprod := hdef v w (hvM.trans_lt hxδ) (hwM.trans_lt hxδ)
    have herror : D * ‖v‖ * ‖w‖ ≤ l ((f v)⁻¹ * x) / 4 := by
      calc
        D * ‖v‖ * ‖w‖ ≤ (D * M) * (K * l ((f v)⁻¹ * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvM hD) hw (norm_nonneg w)
            (mul_nonneg hD hM)
        _ = (D * M * K) * l ((f v)⁻¹ * x) := by ring
        _ ≤ (1 / 4 : ℝ) * l ((f v)⁻¹ * x) :=
          mul_le_mul_of_nonneg_right hxerr hresnonneg
        _ = l ((f v)⁻¹ * x) / 4 := by ring
    have htriangle : l ((f (v + w))⁻¹ * x) ≤
        l ((f (v + w))⁻¹ * (f v * f w)) + l ((f w)⁻¹ * ((f v)⁻¹ * x)) := by
      calc
        l ((f (v + w))⁻¹ * x) =
            l (((f (v + w))⁻¹ * (f v * f w)) * ((f w)⁻¹ * ((f v)⁻¹ * x))) := by
          congr 1
          group
        _ ≤ _ := map_mul_le_add l _ _
    have hnewres : l ((f (v + w))⁻¹ * x) ≤ l ((f v)⁻¹ * x) / 2 := by
      linarith [htriangle.trans (add_le_add hprod hwa)]
    have hwpow := hw.trans (mul_le_mul_of_nonneg_left hv.2 hK.le)
    refine ⟨v + w, ⟨?_, ?_⟩, ?_⟩
    · have hsum := (norm_add_le v w).trans (add_le_add hv.1 hwpow)
      change ‖v + w‖ ≤ M * (1 - (1 / 2 : ℝ) ^ (n + 1))
      rw [pow_succ]
      dsimp [M] at hsum ⊢
      nlinarith
    · rw [pow_succ]
      nlinarith [hv.2]
    · rw [dist_eq_norm, show v - (v + w) = -w by abel, norm_neg]
      calc
        ‖w‖ ≤ K * ((1 / 2 : ℝ) ^ n * l x) := hwpow
        _ = (K * l x) * (1 / 2 : ℝ) ^ n := by ring
  choose next hnext using hstep
  let z : (n : ℕ) → {v : E // P n v} :=
    Nat.rec ⟨0, hbase⟩ (fun n v =>
      ⟨next n v.val v.property, (hnext n v.val v.property).1⟩)
  let u : ℕ → E := fun n => (z n).val
  have hu : ∀ n, P n (u n) := fun n => (z n).property
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ (K * l x) * (1 / 2 : ℝ) ^ n := by
    intro n
    exact (hnext n (z n).val (z n).property).2
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (K * l x) (by norm_num) hdist)
  have hvnorm : ‖v‖ ≤ M := le_of_tendsto ((continuous_norm.tendsto v).comp hv)
    (Eventually.of_forall fun n => hnormbound n (u n) (hu n))
  have hpowlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * l x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (l x)
  have hzero : Tendsto (fun n => l ((f (u n))⁻¹ * x)) atTop (nhds 0) :=
    squeeze_zero (fun _ => apply_nonneg l _) (fun n => (hu n).2) hpowlim
  have heval : Tendsto (fun n => l ((f (u n))⁻¹ * x)) atTop
      (nhds (l ((f v)⁻¹ * x))) :=
    (hl.tendsto _).comp (((hf.tendsto v).comp hv).inv.mul_const x)
  have hidentity : (f v)⁻¹ * x = 1 :=
    eq_one_of_map_eq_zero l (tendsto_nhds_unique heval hzero)
  exact ⟨v, hvnorm, inv_mul_eq_one.mp hidentity⟩

/-- A fixed relative approximation, with bilinear product error, makes every ball image a neighborhood. -/
theorem image_mem_nhds_of_approx (l : GroupNorm G) (hl : Continuous l)
    (f : E → G) (hf : Continuous f) (hfzero : f 0 = 1)
    {D δ K ε : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (hK : 0 < K) (hε : 0 < ε)
    (hdef : ∀ u w : E, ‖u‖ < δ → ‖w‖ < δ →
      l ((f (u + w))⁻¹ * (f u * f w)) ≤ D * ‖u‖ * ‖w‖)
    (happrox : ∀ y : G, l y < ε → ∃ w : E,
      ‖w‖ ≤ K * l y ∧ l ((f w)⁻¹ * y) ≤ l y / 4)
    (r : ℝ) (hr : 0 < r) : f '' ball 0 r ∈ nhds (1 : G) := by
  let T : Set ℝ := {t | t < ε ∧ 2 * K * t < δ ∧ 2 * K * t < r ∧
    D * (2 * K * t) * K < 1 / 4}
  have hopen : IsOpen T :=
    (isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt (show Continuous (fun t : ℝ => 2 * K * t) by fun_prop) continuous_const).inter
        ((isOpen_lt (show Continuous (fun t : ℝ => 2 * K * t) by fun_prop) continuous_const).inter
          (isOpen_lt (show Continuous (fun t : ℝ => D * (2 * K * t) * K) by fun_prop)
            continuous_const)))
  have hTzero : (0 : ℝ) ∈ T := by
    simpa only [T, mem_ofPred_eq, mul_zero, zero_mul] using
      (show 0 < ε ∧ 0 < δ ∧ 0 < r ∧ (0 : ℝ) < 1 / 4 from ⟨hε, hδ, hr, by norm_num⟩)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hTzero)
  have hsmall : {x : G | l x < ε₀} ∈ nhds (1 : G) :=
    (isOpen_lt hl continuous_const).mem_nhds (by simpa using hε₀)
  apply mem_of_superset hsmall
  intro x hx
  change l x < ε₀ at hx
  have hxt : l x ∈ T := hball (by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg l x)] using hx)
  obtain ⟨v, hv, heq⟩ := exists_exact_of_approx l hl f hf hfzero hD hK hε hdef happrox
    hxt.1 hxt.2.1 hxt.2.2.2.le
  exact ⟨v, by simpa using hv.trans_lt hxt.2.2.1, heq⟩

end Submission.Obl.hs304_exponential_local_homeomorph
