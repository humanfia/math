import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1E4

/-! Absorption of the commutators in the uniform energy estimate. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

lemma comm_sum (n : ℕ) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f h : M → ℝ, A.Smooth f → A.Smooth h → ∀ α > 0,
    (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
      A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x)) ≤
    (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x)) +
      α / 2 * C₁ * A.energy n f + 1 / (2 * α) * C₂ * A.energy (n - 1) h := by
  obtain ⟨Ca, Cb, hCa, hCb, hII⟩ := comm_II A n
  obtain ⟨Cc, hCc, hIII⟩ := comm_III A n
  let S : ℝ := (Fintype.card A.ι : ℝ) * ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨S * (Ca + 1), S * (Cb + Cc), by positivity, by positivity, ?_⟩
  intro ε hε hε1 f h hf hh α hα
  let Q := α / 2 * ((Ca + 1) * A.energy n f) +
    1 / (2 * α) * ((Cb + Cc) * A.energy (n - 1) h)
  have hpt : ∀ i, ∀ j ∈ Finset.range (n + 1), ∀ wd : Fin j → Fin 2,
      A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) ≤
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) + Q := by
    intro i j hj wd
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [jcomm_identity A hε hf hh i wd]
    have h1 := hII hε hε1 f h hf hh α hα i j hjn wd
    have h2 := hIII hε hε1 f h hf hh α hα i j hjn wd
    dsimp [Q]
    linarith
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.range (n + 1)) fun j hj =>
      Finset.sum_le_sum (s := Finset.univ) fun wd _ => hpt i j hj wd
  simp only [Finset.sum_add_distrib] at hb
  have hcount : (∑ i : A.ι, ∑ j ∈ Finset.range (n + 1), ∑ _wd : Fin j → Fin 2, Q) = S * Q := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_words]
    rw [← Finset.sum_mul]
    dsimp [S]
    ring
  rw [hcount] at hb
  dsimp [Q] at hb
  nlinarith

lemma regularized_energy_bound (P : EllOp A) (hP : P.Compatible) {K : M → ℝ}
    (hK : A.Smooth K) (k : ℝ) (n : ℕ) (hn : 10 ≤ n) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f : M → ℝ,
      A.Smooth f → A.energy (max (n - 1) 10) f ≤ R →
      (∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1),
        2 * ∑ wd : Fin j → Fin 2, dw wd (A.hat i f) z *
          dw wd (A.hat i (A.J ε (Fx A P K k (A.J ε f)))) z) ≤ C * (1 + A.energy n f) := by
  obtain ⟨CJm, hCJm⟩ := J_energy_le A (max (n - 1) 10)
  obtain ⟨CJn, hCJn⟩ := J_energy_le A n
  have hs : n - 3 + 2 ≤ max (n - 1) 10 := by omega
  have hn' : n + 1 ≤ 2 * (n - 3) := by omega
  obtain ⟨m, hm, B, hB, hmain⟩ := main_global A P hP hK k n (n - 3)
    (max (n - 1) 10) hs hn' (by omega) (|CJm| * R)
  obtain ⟨D, hD, hF⟩ := F_energy_tame A P hP hK k n (n - 3)
    (max (n - 1) 10) hs hn' (by omega) (|CJm| * R)
  obtain ⟨C₁, C₂, hC₁, hC₂, hcomm⟩ := comm_sum A n
  let α : ℝ := (1 + 2 * C₂ * D) / m
  have hα : 0 < α := by dsimp [α]; positivity
  have hαm : α * m = 1 + 2 * C₂ * D := by
    dsimp [α]
    exact div_mul_cancel₀ _ hm.ne'
  let β : ℝ := 1 / (2 * α)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have habsorb : β * C₂ * D ≤ m / 4 := by
    calc β * C₂ * D = C₂ * D / (2 * α) := by dsimp [β]; ring
      _ ≤ m / 4 := (div_le_iff₀ (by positivity)).2 (by nlinarith [hαm])
  let C : ℝ := 2 * (B * (1 + |CJn|) + α / 2 * C₁ + β * C₂ * D)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε1 f hf hR
  let u : M → ℝ := A.J ε f
  have hu : A.Smooth u := J_smooth A hε f (smooth_cont A hf)
  have hum : A.energy (max (n - 1) 10) u ≤ |CJm| * R := by
    refine (hCJm hε hε1 f hf).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A _ f)).trans
      (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  have hun : A.energy n u ≤ |CJn| * A.energy n f :=
    (hCJn hε hε1 f hf).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A _ f))
  let h : M → ℝ := Fx A P K k u
  have hh : A.Smooth h := Fop_smooth A P hP hK k hu
  have hJh : A.Smooth (A.J ε h) := J_smooth A hε h (smooth_cont A hh)
  have hc := hcomm hε hε1 f h hf hh α hα
  have hg := hmain u hu hum
  have hfBound := hF u hu hum
  have hrewrite : (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
      A.integral (fun x => A.dpart i wd u x * A.dpart i wd h x)) =
      ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
        ∫ z, A.wt i z * (dw wd (A.hat i u) z * dw wd (A.hat i h) z) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun wd _ => ?_
    exact integral_dpart_mul A hu hh i wd
  change _ ≤ _ + α / 2 * C₁ * A.energy n f + β * C₂ * A.energy (n - 1) h at hc
  change _ ≤ -(m / 4) * A.energy (n + 1) u + B * (1 + A.energy n u) at hg
  change A.energy (n - 1) h ≤ D * (1 + A.energy (n + 1) u) at hfBound
  change _ ≤ (∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
    A.integral (fun x => A.dpart i wd u x * A.dpart i wd h x)) + _ + _ at hc
  rw [hrewrite] at hc
  have bF := mul_le_mul_of_nonneg_left hfBound (show 0 ≤ β * C₂ by positivity)
  have bU := mul_le_mul_of_nonneg_left hun hB
  have bAbs := mul_le_mul_of_nonneg_right habsorb (energy_nonneg A (n + 1) u)
  have hEF := energy_nonneg A n f
  have hExtra : 0 ≤ B * |CJn| + α / 2 * C₁ +
      (B + β * C₂ * D) * A.energy n f := by positivity
  have hsp := denergy_split A n hf hJh
  change (∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1),
    2 * ∑ wd : Fin j → Fin 2, dw wd (A.hat i f) z * dw wd (A.hat i (A.J ε h)) z) ≤ _
  rw [hsp]
  simp only [← Finset.mul_sum]
  dsimp only [C]
  nlinarith only [hc, hg, bF, bU, bAbs, hExtra]

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
