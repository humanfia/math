import Submission.Obl.SphereFlow__PIC2__curvature_compact.Algebra

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling

open Submission.Obl.SphereFlow__PIC2__curvature_compact

abbrev T4 (n : ℕ) := Tensor (Fin n)

noncomputable def roundTensor (n : ℕ) : T4 n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

def RoundLimit {n : ℕ} (F : Set (T4 n)) : Prop :=
  ∀ (R : ℕ → T4 n) (a : ℕ → ℝ) (S : T4 n),
    (∀ m, R m ∈ F) → (∀ m, 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun m => a m • R m) atTop (𝓝 S) → Algebraic S →
    ∃ κ : ℝ, 0 ≤ κ ∧ S = κ • roundTensor n

lemma algebraic_limit {n : ℕ} {R : ℕ → T4 n} {S : T4 n}
    (hR : ∀ m, Algebraic (R m)) (hS : Tendsto R atTop (𝓝 S)) : Algebraic S := by
  have ev (i j k l : Fin n) :
      Tendsto (fun m => R m i j k l) atTop (𝓝 (S i j k l)) :=
    ((by fun_prop : Continuous (fun T : T4 n => T i j k l)).tendsto S).comp hS
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    apply tendsto_nhds_unique (ev i j k l)
    have heq : (fun m => R m i j k l) = (fun m => -R m j i k l) :=
      funext fun m => (hR m).1 i j k l
    rw [heq]
    exact (ev j i k l).neg
  · intro i j k l
    apply tendsto_nhds_unique (ev i j k l)
    have heq : (fun m => R m i j k l) = (fun m => R m k l i j) :=
      funext fun m => (hR m).2.1 i j k l
    rw [heq]
    exact ev k l i j
  · intro i j k l
    apply tendsto_nhds_unique (((ev i j k l).add (ev j k i l)).add (ev k i j l))
    have heq : (fun m => R m i j k l + R m j k i l + R m k i j l) =
        (fun _ : ℕ => (0 : ℝ)) := funext fun m => (hR m).2.2 i j k l
    rw [heq]
    exact tendsto_const_nhds

/-- A bounded rescaling is uniformly close to the nonnegative round ray once its
original scale is sufficiently large. -/
lemma uniform_round {n : ℕ} {F : Set (T4 n)} (hF : RoundLimit F)
    (C ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : T4 n) (b : ℝ),
      R ∈ F → 0 < b → B ≤ b → Algebraic (b⁻¹ • R) → ‖b⁻¹ • R‖ ≤ C →
      ∃ κ : ℝ, 0 ≤ κ ∧ ‖b⁻¹ • R - κ • roundTensor n‖ ≤ ε := by
  classical
  by_contra h
  push Not at h
  have hex (m : ℕ) := h ((m : ℝ) + 1) (by positivity)
  choose R b hRF hb hmb halg hnorm hbad using hex
  let a : ℕ → ℝ := fun m => (b m)⁻¹
  have ha : ∀ m, 0 ≤ a m := fun m => inv_nonneg.mpr (hb m).le
  have ha0 : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero ha _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro m
    simpa only [a, one_div] using
      (inv_le_inv₀ (hb m) (by positivity : 0 < (m : ℝ) + 1)).2 (hmb m)
  let T : ℕ → T4 n := fun m => a m • R m
  have hT (m : ℕ) : T m ∈ Metric.closedBall (0 : T4 n) C := by
    simpa only [Metric.mem_closedBall, dist_zero_right, T, a] using hnorm m
  obtain ⟨S, hSC, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : T4 n) C).tendsto_subseq hT
  have hSA : Algebraic S := algebraic_limit (fun m => halg (φ m)) hlim
  obtain ⟨κ, hκ, heq⟩ := hF (R ∘ φ) (a ∘ φ) S
    (fun m => hRF (φ m)) (fun m => ha (φ m)) (ha0.comp hφ.tendsto_atTop) hlim hSA
  have hz : Tendsto (fun m => ‖T (φ m) - κ • roundTensor n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heq, sub_self, norm_zero] using
      (hlim.sub_const (κ • roundTensor n)).norm
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hz).2 ε hε).exists
  exact (not_lt_of_ge (hbad (φ m) κ hκ).le) hm

end Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling
