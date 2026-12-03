/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AffineCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Lib.BR3CharacteristicTools.Geometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set Filter Topology
open Submission.Lib.BR3CharacteristicTools

/-- The sequential inward affine condition, with the label coefficient
included among the coordinates. -/
def SequentialAffine {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (f : (Fin (n + 1) → ℝ) → ℝ) (p A : Fin (n + 1) → ℝ)
    (h : ℕ → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop,
    ∀ ξ ∈ depthCone v E, ‖ξ‖ ≤ R →
      |(f (p + h l • ξ) - f p) / h l - ∑ j, A j * ξ j| ≤ ε

theorem SequentialAffine.tendsto {n : ℕ} {v : Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {f : (Fin (n + 1) → ℝ) → ℝ}
    {p A : Fin (n + 1) → ℝ} {h : ℕ → ℝ}
    (H : SequentialAffine v E f p A h)
    {ξ : Fin (n + 1) → ℝ} (hξ : ξ ∈ depthCone v E) :
    Tendsto (fun l => (f (p + h l • ξ) - f p) / h l)
      atTop (𝓝 (∑ j, A j * ξ j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H (‖ξ‖ + 1) (ε / 2) (by positivity) (by positivity)] with l hl
  have hh := hl ξ hξ (by linarith : ‖ξ‖ ≤ ‖ξ‖ + 1)
  exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hh) (by linarith)

/-- Capacity bounds pass to every sequential inward affine tuple, including
tuples at the flat faces of the cone. -/
theorem sequentialAffine_capacity {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hinc : ∀ z j t, z ∈ depthDomain v E → 0 ≤ t →
      z + t • Pi.single j 1 ∈ depthDomain v E →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧
      f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (hh : ∀ l, 0 < h l) (hlim : Tendsto h atTop (𝓝 0))
    (A : Fin (n + 1) → ℝ)
    (H : SequentialAffine v E f (planeMap v q) A h) :
    ∀ j, 0 ≤ A j ∧ A j ≤ d j := by
  intro j
  obtain ⟨ξ, hξ⟩ := strictDepthCone_nonempty v hv E hE
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp (isOpen_strictDepthCone v E)) ξ hξ
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let θ : Fin (n + 1) → ℝ := ξ + t • Pi.single j 1
  have hθ : θ ∈ strictDepthCone v E := by
    apply hball
    dsimp [θ]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos ht, Pi.norm_single, norm_one, mul_one]
    dsimp [t]
    linarith
  have hξC := strictDepthCone_subset v E hξ
  have hθC := strictDepthCone_subset v E hθ
  have hmem (w : Fin (n + 1) → ℝ) (hw : w ∈ depthCone v E) :
      ∀ᶠ l in atTop, planeMap v q + h l • w ∈ depthDomain v E := by
    have htend : Tendsto (fun l => q.2 + h l * w (Fin.last n)) atTop (𝓝 q.2) := by
      simpa using tendsto_const_nhds.add (hlim.mul_const (w (Fin.last n)))
    filter_upwards [htend.eventually (isOpen_Ioo.mem_nhds hq)] with l hl
    exact (planeMap_add_smul_mem_depthDomain_iff v E q hw (hh l).le).mpr hl
  have hbound : ∀ᶠ l in atTop,
      0 ≤ ((f (planeMap v q + h l • θ) - f (planeMap v q)) / h l -
        (f (planeMap v q + h l • ξ) - f (planeMap v q)) / h l) ∧
      ((f (planeMap v q + h l • θ) - f (planeMap v q)) / h l -
        (f (planeMap v q + h l • ξ) - f (planeMap v q)) / h l) ≤ d j * t := by
    filter_upwards [hmem ξ hξC, hmem θ hθC] with l hlξ hlθ
    have hshift : planeMap v q + h l • θ =
        planeMap v q + h l • ξ + (h l * t) • Pi.single j 1 := by
      dsimp [θ]
      rw [smul_add, smul_smul, add_assoc]
    rw [hshift] at hlθ ⊢
    obtain ⟨hlo, hup⟩ := hinc _ j (h l * t) hlξ (mul_nonneg (hh l).le ht.le) hlθ
    constructor
    · rw [← sub_div]
      exact div_nonneg (by linarith) (hh l).le
    · rw [← sub_div, div_le_iff₀ (hh l)]
      nlinarith
  have htend := (H.tendsto hθC).sub (H.tendsto hξC)
  have heq : (∑ k, A k * θ k) - (∑ k, A k * ξ k) = A j * t := by
    classical
    simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, add_sub_cancel_left]
    simp [Pi.single_apply]
  rw [heq] at htend
  have hlo : 0 ≤ A j * t := ge_of_tendsto htend (hbound.mono fun _ => And.left)
  have hup : A j * t ≤ d j * t := le_of_tendsto htend (hbound.mono fun _ => And.right)
  constructor <;> nlinarith

/-- The split data/label coefficients in the frozen affine condition have
the same capacities. No choice of a distinguished gradient is involved. -/
theorem frozen_affine_capacity {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hinc : ∀ z j t, z ∈ depthDomain v E → 0 ≤ t →
      z + t • Pi.single j 1 ∈ depthDomain v E →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧
      f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (hh : ∀ l, 0 < h l) (hlim : Tendsto h atTop (𝓝 0))
    (A : Fin n → ℝ) (D : ℝ)
    (H : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop,
      ∀ ξ ∈ depthCone v E, ‖ξ‖ ≤ R →
        |(f (planeMap v q + h l • ξ) - f (planeMap v q)) / h l -
          ((∑ j, A j * ξ j.castSucc) + D * ξ (Fin.last n))| ≤ ε) :
    (∀ j, 0 ≤ A j ∧ A j ≤ d j.castSucc) ∧
      (0 ≤ D ∧ D ≤ d (Fin.last n)) := by
  have HS : SequentialAffine v E f (planeMap v q) (Fin.snoc A D) h := by
    intro R ε hR hε
    filter_upwards [H R ε hR hε] with l hl ξ hξ hξR
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using
      hl ξ hξ hξR
  have hc := sequentialAffine_capacity v hv E hE d f hinc q hq h hh hlim _ HS
  exact ⟨fun j => by simpa using hc j.castSucc, by simpa using hc (Fin.last n)⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
