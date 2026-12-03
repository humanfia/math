/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/ThinningMoments.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3CoherentSampling.PrefixPaths
import Submission.Lib.BR3CoherentSampling.TreeSelection
import Submission.Lib.BR3CoherentSampling.PotentialCore

namespace Submission.Lib.BR3CoherentSampling.ThinningMoments

open Finset
open Submission.Lib.BR3AffineGain.SamplingCore

variable {Y I : Type*} [DecidableEq I]

def retained (S : Finset Y) (q : ℕ → Y → I) (n : ℕ) (W : Finset (ℕ × I)) : Finset Y :=
  S.filter (fun y => PrefixPaths.path q n y ⊆ W)

noncomputable def kernel (q : ℕ → Y → I) (n : ℕ) (r : ℝ) (y z : Y) : ℝ :=
  1 / r ^ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card

theorem mass_eq_card (S : Finset Y) (q : ℕ → Y → I) (n : ℕ) (W : Finset (ℕ × I)) :
    TreeSampling.mass S (fun _ => 1) (PrefixPaths.path q n) W =
      ((retained S q n W).card : ℝ) := by
  simp only [TreeSampling.mass, retained, one_mul, sum_boole]

theorem retained_energy (S : Finset Y) (q : ℕ → Y → I) (n : ℕ) (r : ℝ)
    (W : Finset (ℕ × I)) :
    PotentialCore.energy (retained S q n W) (fun _ => 1) (kernel q n r) =
      ∑ y ∈ S, ∑ z ∈ S,
        (1 / r ^ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card) *
          (if PrefixPaths.path q n y ∪ PrefixPaths.path q n z ⊆ W then 1 else 0) := by
  simp only [PotentialCore.energy, PotentialCore.potential, retained, kernel, one_mul, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases hy : PrefixPaths.path q n y ⊆ W <;>
    simp [hy, union_subset_iff, mul_ite]

theorem prefix_population (S : Finset Y) (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) {A a : ℝ} (hA : 1 ≤ A)
    (hsource : ∀ y ∈ S, ∀ k, 0 < k → k ≤ n →
      ((S.filter (fun z => q k z = q k y)).card : ℝ) ≤ A * a ^ k * S.card) :
    ∀ y ∈ S, ∀ k, k ≤ n →
      (∑ z ∈ S.filter (fun z =>
        k ≤ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card), (1 : ℝ)) ≤
          A * a ^ k * S.card := by
  intro y hy k hkn
  by_cases hk : k = 0
  · subst k
    simp only [zero_le, filter_true, sum_const, nsmul_eq_mul, mul_one, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have heq : S.filter (fun z =>
        k ≤ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card) =
        S.filter (fun z => q k z = q k y) := by
      apply filter_congr
      intro z _
      rw [PrefixPaths.le_inter_path_card_iff q hnest hkpos hkn, eq_comm]
    rw [heq]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hsource y hy k hkpos hkn

theorem geometric_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), r ^ k) ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr (n + 1)]

theorem expected_retained_card (G : Finset (ℕ × I)) (S : Finset Y)
    (q : ℕ → Y → I) (n : ℕ)
    (hG : ∀ y ∈ S, PrefixPaths.path q n y ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * ((retained S q n W).card : ℝ)) =
      p ^ n * S.card := by
  have hh := TreeSampling.expected_mass_of_length G S (fun _ => 1)
    (PrefixPaths.path q n) hG n (fun y _ => PrefixPaths.path_card q n y) p
  simpa only [mass_eq_card, sum_const, nsmul_eq_mul, mul_one] using hh

/-- Both useful row moments of actual retained subsets are controlled by
the original nested cell populations. -/
theorem expected_retained_moments (G : Finset (ℕ × I)) (S : Finset Y)
    (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) (hG : ∀ y ∈ S, PrefixPaths.path q n y ⊆ G)
    {A a p : ℝ} (hA : 1 ≤ A) (ha : 0 < a) (hp : 0 < p) (hap : a < p)
    (hsource : ∀ y ∈ S, ∀ k, 0 < k → k ≤ n →
      ((S.filter (fun z => q k z = q k y)).card : ℝ) ≤ A * a ^ k * S.card) :
    (∑ W ∈ G.powerset, weight G p W * ((retained S q n W).card : ℝ) ^ 2) ≤
        (A / (1 - a / p)) * (p ^ n * S.card) ^ 2 ∧
    (∑ W ∈ G.powerset, weight G p W *
      PotentialCore.energy (retained S q n W) (fun _ => 1) (kernel q n (a / p))) ≤
        (A * (n + 1)) * (p ^ n * S.card) ^ 2 := by
  have hpop := prefix_population S q hnest n hA hsource
  have hlen := fun y (_ : y ∈ S) => PrefixPaths.path_card q n y
  have hmass : (∑ _y ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  have hnonneg : ∀ y ∈ S, (0 : ℝ) ≤ 1 := by intros; norm_num
  have hr : 0 < a / p := div_pos ha hp
  have hr1 : a / p < 1 := (div_lt_one hp).mpr hap
  constructor
  · have hh := TreeSampling.expected_mass_sq_le_prefix G S (fun _ => 1)
      (PrefixPaths.path q n) hG n hlen hp hnonneg hmass hpop
    simp_rw [mass_eq_card] at hh
    have hgeom := geometric_sum_le hr.le hr1 n
    have hmul := mul_le_mul_of_nonneg_left hgeom
      (show 0 ≤ A * (S.card : ℝ) ^ 2 by positivity)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hmul (pow_nonneg hp.le _))
    convert hh' using 1 <;> ring
  · simp_rw [retained_energy]
    have hh := TreeSampling.expected_critical_energy_le G S (fun _ => 1)
      (PrefixPaths.path q n) hG n hlen hp ha hnonneg hmass hpop
    simp only [one_mul] at hh
    convert hh using 1 <;> ring

theorem kernel_dominates_cell (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {k : ℕ} (hkn : k ≤ n) {y z : Y} (heq : q k y = q k z) :
    1 ≤ r ^ k * kernel q n r y z := by
  have hdepth : k ≤ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card := by
    by_cases hk : k = 0
    · simp [hk]
    · exact (PrefixPaths.le_inter_path_card_iff q hnest (Nat.pos_of_ne_zero hk) hkn y z).mpr heq
  have hpow := pow_le_pow_of_le_one hr.le hr1 hdepth
  calc
    (1 : ℝ) ≤ r ^ k / r ^ (PrefixPaths.path q n y ∩ PrefixPaths.path q n z).card := by
      apply (le_div_iff₀ (pow_pos hr _)).mpr
      simpa only [one_mul] using hpow
    _ = _ := by simp only [kernel, mul_one_div]

/-- Removing high-potential lines gives an actual substantial subset and
upper populations at every level of the same slope tree. -/
theorem exists_row_core (S : Finset Y) (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) {r μ J : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hμ : 0 < μ) (hJ : 0 < J)
    (hmass : μ / 4 ≤ (S.card : ℝ))
    (henergy : PotentialCore.energy S (fun _ => 1) (kernel q n r) ≤ J * μ ^ 2) :
    ∃ V ⊆ S, μ / 8 ≤ (V.card : ℝ) ∧ ∀ k, k ≤ n → ∀ i : I,
      ((V.filter (fun y => q k y = i)).card : ℝ) ≤ (8 * J * μ) * r ^ k := by
  classical
  let H := 8 * J * μ
  have hH : 0 < H := by dsimp [H]; positivity
  have hf : ∀ y ∈ S, (0 : ℝ) ≤ 1 := by intros; norm_num
  have hK : ∀ y ∈ S, ∀ z ∈ S, 0 ≤ kernel q n r y z := by
    intros
    exact div_nonneg (by norm_num) (pow_nonneg hr.le _)
  let V := S.filter (fun y => PotentialCore.potential S (fun _ => 1) (kernel q n r) y ≤ H)
  have hloss := PotentialCore.mass_loss S (fun _ => 1) (kernel q n r) hf hK hH
  have hdiv : PotentialCore.energy S (fun _ => 1) (kernel q n r) / H ≤ μ / 8 := by
    apply (div_le_iff₀ hH).mpr
    dsimp [H]
    nlinarith [henergy]
  have hV : μ / 8 ≤ (V.card : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one] at hloss
    change (S.card : ℝ) ≤ (V.card : ℝ) + _ at hloss
    linarith
  refine ⟨V, filter_subset _ _, hV, ?_⟩
  intro k hkn i
  have hh := PotentialCore.cell_mass_le S (fun _ => 1) (kernel q n r) (q k)
    hf hK hH.le (pow_nonneg hr.le k)
    (fun y _ z _ heq => kernel_dominates_cell q hnest n hr hr1 hkn heq) i
  simpa only [V, sum_const, nsmul_eq_mul, mul_one, one_mul, H, mul_comm] using hh

/-- A single node sample works for a substantial set of rows, with the
same union/cover penalty available to every row. No independence of rows
and no replacement of their original populations is assumed. -/
theorem exists_sample_rows {X : Type*} (P : Finset X) (T : X → Finset Y)
    (hP : P.Nonempty) (m : ℕ) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) (G : Finset (ℕ × I))
    (hG : ∀ x ∈ P, ∀ y ∈ T x, PrefixPaths.path q n y ⊆ G)
    {A a p C D : ℝ} (hA : 1 ≤ A) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1)
    (hap : a < p) (hC : 0 < C) (hD : 0 < D)
    (hCbound : A / (1 - a / p) ≤ C) (hDbound : A * (n + 1) ≤ D)
    (hsource : ∀ x ∈ P, ∀ y ∈ T x, ∀ k, 0 < k → k ≤ n →
      (((T x).filter (fun z => q k z = q k y)).card : ℝ) ≤ A * a ^ k * m)
    (B : Finset (ℕ × I) → ℝ) (hB : ∀ W ∈ G.powerset, 0 ≤ B W)
    (hbudget : 32 * C * (∑ W ∈ G.powerset, weight G p W * B W) ≤ 1) :
    ∃ W ⊆ G, ∃ Q ⊆ P, (P.card : ℝ) ≤ 32 * C * Q.card ∧
      (∀ x ∈ Q,
        (p ^ n * m) / 4 ≤ ((retained (T x) q n W).card : ℝ) ∧
        ((retained (T x) q n W).card : ℝ) ≤ 8 * C * (p ^ n * m) ∧
        PotentialCore.energy (retained (T x) q n W) (fun _ => 1) (kernel q n (a / p)) ≤
          64 * C * D * (p ^ n * m) ^ 2) ∧ B W < 1 := by
  classical
  let μ : ℝ := p ^ n * m
  have hμ : 0 < μ := mul_pos (pow_pos hp n) (Nat.cast_pos.mpr hm)
  let f : Finset (ℕ × I) → X → ℝ :=
    fun W x => ((retained (T x) q n W).card : ℝ) / μ
  let E : Finset (ℕ × I) → X → ℝ := fun W x =>
    PotentialCore.energy (retained (T x) q n W) (fun _ => 1) (kernel q n (a / p)) / μ ^ 2
  have hr : 0 < a / p := div_pos ha hp
  have hf : ∀ W ∈ G.powerset, ∀ x ∈ P, 0 ≤ f W x := by
    intros
    exact div_nonneg (Nat.cast_nonneg _) hμ.le
  have hE : ∀ W ∈ G.powerset, ∀ x ∈ P, 0 ≤ E W x := by
    intros
    apply div_nonneg _ (sq_nonneg μ)
    apply sum_nonneg
    intro y _
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    apply sum_nonneg
    intro z _
    exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) (pow_nonneg hr.le _))
  have hmean : ∀ x ∈ P, (∑ W ∈ G.powerset, weight G p W * f W x) = 1 := by
    intro x hx
    simp only [f, ← mul_div_assoc, ← sum_div]
    rw [expected_retained_card G (T x) q n (hG x hx) p, hcard x hx]
    exact div_self hμ.ne'
  have hraw (x : X) (hx : x ∈ P) :=
    expected_retained_moments G (T x) q hnest n (hG x hx) hA ha hp hap
      (by simpa only [hcard x hx] using hsource x hx)
  have hsecond : ∀ x ∈ P,
      (∑ W ∈ G.powerset, weight G p W * (f W x) ^ 2) ≤ C := by
    intro x hx
    simp only [f, div_pow, ← mul_div_assoc, ← sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    have hh := (hraw x hx).1
    rw [hcard x hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hCbound (sq_nonneg μ))
  have henergy : ∀ x ∈ P,
      (∑ W ∈ G.powerset, weight G p W * E W x) ≤ D := by
    intro x hx
    simp only [E, ← mul_div_assoc, ← sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    have hh := (hraw x hx).2
    rw [hcard x hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hDbound (sq_nonneg μ))
  obtain ⟨W, hW, Q, hQP, hQcard, hQ, hBW⟩ :=
    TreeSelection.exists_good_rows G.powerset P (weight G p) f E B hP
      (fun W _ => weight_nonneg G hp.le hp1 W) (sum_weight G p)
      hf hE hB hC hD hmean hsecond henergy hbudget
  refine ⟨W, mem_powerset.mp hW, Q, hQP, hQcard, ?_, hBW⟩
  intro x hx
  obtain ⟨hlo, hhi, he⟩ := hQ x hx
  refine ⟨?_, ?_, ?_⟩
  · have hh := (le_div_iff₀ hμ).mp hlo
    change μ / 4 ≤ _
    linarith
  · exact (div_le_iff₀ hμ).mp hhi
  · exact (div_le_iff₀ (sq_pos_of_pos hμ)).mp he

end Submission.Lib.BR3CoherentSampling.ThinningMoments
