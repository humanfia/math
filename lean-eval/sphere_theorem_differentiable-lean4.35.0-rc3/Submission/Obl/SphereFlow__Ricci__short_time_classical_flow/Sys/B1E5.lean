import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1E4

/-!
# Energy inequality, part 5: absorption of the commutators (layer B1E)

Vector and `d`-dimensional port of o071's `An/CoreB1E5.lean`:

* `comm_sum` (scalar): moving `J` across the pairing of localized derivatives up to the
  commutator terms `α/2 C₁ energy n f + 1/(2α) C₂ energy (n-1) h`;
* `regularized_energy_bound`: for `n ≥ n₀ d` and a bound `R` on `venergy (max (n-1) (n₀ d)) u`,
  `vdenergy n u (Gr P ε u) ≤ C (1 + venergy n u)` uniformly in `ε ∈ (0,1]`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1E

open B1

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

lemma comm_sum (n : ℕ) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f h : M → ℝ, A.Smooth f → A.Smooth h → ∀ α > 0,
    (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
      A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x)) ≤
    (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x)) +
      α / 2 * C₁ * A.energy n f + 1 / (2 * α) * C₂ * A.energy (n - 1) h := by
  obtain ⟨Ca, Cb, hCa, hCb, hII⟩ := comm_II A n
  obtain ⟨Cc, hCc, hIII⟩ := comm_III A n
  let S : ℝ := (Fintype.card A.ι : ℝ) * ∑ j ∈ Finset.range (n + 1), (d : ℝ) ^ j
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨S * (Ca + 1), S * (Cb + Cc), by positivity, by positivity, ?_⟩
  intro ε hε hε1 f h hf hh α hα
  let Q := α / 2 * ((Ca + 1) * A.energy n f) +
    1 / (2 * α) * ((Cb + Cc) * A.energy (n - 1) h)
  have hpt : ∀ i, ∀ j ∈ Finset.range (n + 1), ∀ wd : Fin j → Fin d,
      A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) ≤
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) + Q := by
    intro i j hj wd
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [jcomm_identity A hε hf hh i wd]
    have h1 := hII hε hε1 f h hf hh α hα i j hjn wd
    have h2 := hIII hε hε1 f h hf hh α hα i j hjn wd
    have hEf := energy_nonneg A n f
    have hα2 : 0 ≤ α / 2 * A.energy n f := by positivity
    dsimp [Q]
    nlinarith
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.range (n + 1)) fun j hj =>
      Finset.sum_le_sum (s := Finset.univ) fun wd _ => hpt i j hj wd
  simp only [Finset.sum_add_distrib] at hb
  have hcount : (∑ i : A.ι, ∑ j ∈ Finset.range (n + 1), ∑ _wd : Fin j → Fin d, Q) = S * Q := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_words]
    rw [← Finset.sum_mul]
    dsimp [S]
    ring
  rw [hcount] at hb
  dsimp [Q] at hb
  nlinarith

/-- **The regularized energy bound** for a fixed bound `R` of the low-order energy. -/
lemma regularized_energy_bound (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (n : ℕ)
    (hn : n₀ d ≤ n) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : Fin N → M → ℝ,
      (∀ α, A.Smooth (u α)) → A.venergy (max (n - 1) (n₀ d)) u ≤ R →
      A.vdenergy n u (A.Gr P ε u) ≤ C * (1 + A.venergy n u) := by
  have hn0 : n₀ d = 2 * d + 6 := rfl
  set m₀ := max (n - 1) (n₀ d) with hm₀
  obtain ⟨CJm, hCJm⟩ := J_energy_le A m₀
  obtain ⟨CJn, hCJn⟩ := J_energy_le A n
  have hs : n - 1 - d + d ≤ m₀ := by
    have : n - 1 ≤ m₀ := le_max_left _ _
    omega
  have hn' : n + 1 ≤ 2 * (n - 1 - d) := by omega
  obtain ⟨m, hm, B, hB, hmain⟩ := main_global A hd P hP n (n - 1 - d) m₀ hs hn' (|CJm| * R)
  obtain ⟨D, hD, hF⟩ := F_energy_tame A hd P hP n (n - 1 - d) m₀ hs (by omega) (by omega)
    (|CJm| * R)
  obtain ⟨C₁, C₂, hC₁, hC₂, hcomm⟩ := comm_sum A n
  set a : ℝ := (1 + 2 * C₂ * ((N : ℝ) * D)) / m with ha_def
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha : 0 < a := by positivity
  have ham : a * m = 1 + 2 * C₂ * ((N : ℝ) * D) := div_mul_cancel₀ _ hm.ne'
  have habsorb : 1 / (2 * a) * C₂ * ((N : ℝ) * D) ≤ m / 4 := by
    calc 1 / (2 * a) * C₂ * ((N : ℝ) * D) = C₂ * ((N : ℝ) * D) / (2 * a) := by ring
      _ ≤ m / 4 := (div_le_iff₀ (by positivity)).2 (by nlinarith [ham])
  refine ⟨2 * (B * (1 + |CJn|) + a / 2 * C₁ + 1 / (2 * a) * C₂ * ((N : ℝ) * D)),
    by positivity, ?_⟩
  intro ε hε hε1 u hu hR
  -- the mollified tuple
  set V : Fin N → M → ℝ := fun β => A.J ε (u β) with hVdef
  have hV : ∀ β, A.Smooth (V β) := fun β => J_smooth A hε (u β) (smooth_cont A (hu β))
  have hVm : ∑ β, A.energy m₀ (V β) ≤ |CJm| * R := by
    calc ∑ β, A.energy m₀ (V β) ≤ ∑ β, |CJm| * A.energy m₀ (u β) :=
          Finset.sum_le_sum fun β _ => (hCJm hε hε1 (u β) (hu β)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A _ _))
      _ = |CJm| * A.venergy m₀ u := by rw [← Finset.mul_sum]; rfl
      _ ≤ |CJm| * R := mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have hVn : A.venergy n V ≤ |CJn| * A.venergy n u := by
    calc A.venergy n V = ∑ β, A.energy n (V β) := rfl
      _ ≤ ∑ β, |CJn| * A.energy n (u β) :=
          Finset.sum_le_sum fun β _ => (hCJn hε hε1 (u β) (hu β)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A _ _))
      _ = |CJn| * A.venergy n u := by rw [← Finset.mul_sum]; rfl
  have hh : ∀ α, A.Smooth (P.op V α) := fun α => op_smooth A P hP hV α
  have hJh : ∀ α, A.Smooth (A.J ε (P.op V α)) := fun α =>
    J_smooth A hε _ (smooth_cont A (hh α))
  -- the derivative of the energy as a sum of integrals
  have hsplit : A.vdenergy n u (A.Gr P ε u) = ∑ α, ∑ i, ∑ j ∈ Finset.range (n + 1),
      ∑ wd : Fin j → Fin d,
        2 * A.integral (fun x => A.dpart i wd (u α) x * A.dpart i wd (A.J ε (P.op V α)) x) := by
    unfold Atlas.vdenergy
    refine Finset.sum_congr rfl fun α _ => ?_
    exact denergy_eq A n (hu α) (hJh α)
  rw [hsplit]
  -- the commutators, per component
  have h2 : ∀ α, (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
      2 * A.integral (fun x => A.dpart i wd (u α) x * A.dpart i wd (A.J ε (P.op V α)) x)) ≤
      2 * (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
        ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z)) +
        a * C₁ * A.energy n (u α) + 2 * (1 / (2 * a) * C₂) * A.energy (n - 1) (P.op V α) := by
    intro α
    have hc := hcomm hε hε1 (u α) (P.op V α) (hu α) (hh α) a ha
    have hrw : (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
        A.integral (fun x => A.dpart i wd (A.J ε (u α)) x * A.dpart i wd (P.op V α) x)) =
        ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
          ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun wd _ => integral_dpart_mul A (hV α) (hh α) i wd
    rw [hrw] at hc
    have e : (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
        2 * A.integral (fun x => A.dpart i wd (u α) x * A.dpart i wd (A.J ε (P.op V α)) x)) =
        2 * ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
          A.integral (fun x => A.dpart i wd (u α) x * A.dpart i wd (A.J ε (P.op V α)) x) := by
      simp only [Finset.mul_sum]
    rw [e]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun α _ => h2 α
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hmain' := hmain V hV hVm
  have hFs : ∑ α, A.energy (n - 1) (P.op V α) ≤ (N : ℝ) * (D * (1 + A.venergy (n + 1) V)) := by
    calc ∑ α, A.energy (n - 1) (P.op V α) ≤ ∑ _α : Fin N, D * (1 + A.venergy (n + 1) V) :=
          Finset.sum_le_sum fun α _ => hF V hV hVm α
      _ = (N : ℝ) * (D * (1 + A.venergy (n + 1) V)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvu : ∑ α, A.energy n (u α) = A.venergy n u := rfl
  rw [hvu] at hsum
  have hV1 := venergy_nonneg A (n + 1) V
  have hVn0 := venergy_nonneg A n V
  have hun := venergy_nonneg A n u
  have k1 : 2 * (1 / (2 * a) * C₂) * ∑ α, A.energy (n - 1) (P.op V α) ≤
      2 * (1 / (2 * a) * C₂) * ((N : ℝ) * (D * (1 + A.venergy (n + 1) V))) :=
    mul_le_mul_of_nonneg_left hFs (by positivity)
  have k2 : 1 / (2 * a) * C₂ * ((N : ℝ) * D) * A.venergy (n + 1) V ≤
      m / 4 * A.venergy (n + 1) V := mul_le_mul_of_nonneg_right habsorb hV1
  have k3 : B * A.venergy n V ≤ B * (|CJn| * A.venergy n u) := mul_le_mul_of_nonneg_left hVn hB
  have k4 : 0 ≤ B * A.venergy n u := by positivity
  have k5 : 0 ≤ a / 2 * C₁ * A.venergy n u := by positivity
  have k6 : 0 ≤ 1 / (2 * a) * C₂ * ((N : ℝ) * D) * A.venergy n u := by positivity
  have k7 : 0 ≤ B * |CJn| := by positivity
  nlinarith

end B1E
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
