-- Adapted from this LOT tree, o008/x0017 at ea8ec44, QuadraticIteration.lean.
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Bounds and convergence for iterations of a quadratic equation -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.QuadraticIteration

open Filter
open scoped Topology

variable {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Negative quadratic feedback, initialized at the zero source. -/
def source (Q : (D × ℝ) →L[ℝ] (D × ℝ) →L[ℝ] D) (s : ℝ) : ℕ → D
  | 0 => 0
  | n+1 => -Q (source Q s n,s) (source Q s n,s)

/-- A single small radius in the strong source norm contains all the smooth iterates. -/
theorem source_bounded (Q : (D × ℝ) →L[ℝ] (D × ℝ) →L[ℝ] D) {s R : ℝ}
    (hR : 0 ≤ R) (hQR : ‖Q‖*R ≤ 1) (hs : |s| ≤ R) (n : ℕ) : ‖(source Q s n,s)‖ ≤ R := by
  induction n with
  | zero => exact max_le (by simp [source,hR]) hs
  | succ n ih =>
    apply max_le _ hs
    change ‖-Q (source Q s n,s) (source Q s n,s)‖ ≤ R
    rw [norm_neg]
    calc
      _ ≤ ‖Q‖ * ‖(source Q s n,s)‖ * ‖(source Q s n,s)‖ := Q.le_opNorm₂ _ _
      _ ≤ ‖Q‖*R*R := by gcongr
      _ ≤ R := mul_le_of_le_one_left hR hQR

/-- One radius controls the source, all its iterates, and a bounded linear image. -/
theorem source_radius (Q : (D × ℝ) →L[ℝ] (D × ℝ) →L[ℝ] D) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > (0:ℝ), R ≤ 1 ∧ C*R ≤ δ ∧ ∀ s : ℝ, |s| ≤ R → ∀ n, ‖(source Q s n,s)‖ ≤ R := by
  let K := max 1 (max ‖Q‖ C)
  have hK : 1 ≤ K := le_max_left ..
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let R := min (1/K) (δ/K)
  have hR : 0 < R := lt_min (div_pos zero_lt_one hKpos) (div_pos hδ hKpos)
  have hQR : ‖Q‖*R ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hR.le).trans
      ((le_div_iff₀' hKpos).mp (min_le_left ..))
  refine ⟨R,hR,(min_le_left ..).trans ((div_le_iff₀ hKpos).mpr (by simpa only [one_mul] using hK)),?_,
    fun _ hs => source_bounded Q hR.le hQR hs⟩
  exact (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hR.le).trans
    ((le_div_iff₀' hKpos).mp (min_le_right ..))

/-- The local Lipschitz bound for a diagonal bilinear map, with both state norms visible. -/
theorem diagonal_sub (B : X →L[ℝ] X →L[ℝ] Y) (x z : X) :
    ‖B x x - B z z‖ ≤ ‖B‖ * (‖x‖+‖z‖) * ‖x-z‖ := by
  have hd : B x x - B z z = B (x-z) x + B z (x-z) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  rw [hd]
  exact (norm_add_le ..).trans <| (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans_eq (by ring)

omit [NormedSpace ℝ X] in
/-- Convergence to a prescribed weak fixed point follows from geometric decay in its norm. -/
theorem tendsto_of_contract {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ < 1) (u : ℕ → X) (z : X)
    (h : ∀ n, ‖u (n+1)-z‖ ≤ κ*‖u n-z‖) : Tendsto u atTop (𝓝 z) := by
  have hb (n : ℕ) : ‖u n-z‖ ≤ κ^n*‖u 0-z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact (h n).trans <| (mul_le_mul_of_nonneg_left ih hκ).trans_eq (by rw [pow_succ]; ring)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) hb (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ').mul_const ‖u 0-z‖)

/-- Every small fixed point is the limit of any small sequence formed by the
bordered quadratic iteration with its scalar coordinate. -/
theorem bordered_tendsto (B : X →L[ℝ] X →L[ℝ] Y) (e : (X × ℝ) ≃L[ℝ] Y × ℝ) :
    ∃ δ > (0:ℝ), ∀ (p : ℕ → X × ℝ) (z : X × ℝ) (s : ℝ), (∀ n, ‖p n‖ ≤ δ) → ‖z‖ ≤ δ →
      (∀ n, e (p (n+1)) = (-B (p n).1 (p n).1,s)) → e z = (-B z.1 z.1,s) →
      Tendsto p atTop (𝓝 z) := by
  let J := e.symm.toContinuousLinearMap
  let K := max 1 (‖J‖*‖B‖)
  let δ := (4*K)⁻¹
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hδ : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) hK)
  refine ⟨δ,hδ,?_⟩
  intro p z s hp hz ep ez
  apply tendsto_of_contract (κ := 1/2) (by norm_num) (by norm_num)
  intro n
  have he : p (n+1)-z = J (-(B (p n).1 (p n).1-B z.1 z.1),0) := by
    apply e.injective
    rw [map_sub,ep,ez]
    change _ = e (e.symm _)
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change -_ - -_ = -(_-_)
      abel
    · exact sub_self _
  have hsum : ‖(p n).1‖+‖z.1‖ ≤ δ+δ := add_le_add ((norm_fst_le _).trans (hp n)) ((norm_fst_le _).trans hz)
  have hscope : ‖J‖*‖B‖*(‖(p n).1‖+‖z.1‖) ≤ 1/2 := by
    calc
      _ ≤ K*(δ+δ) := mul_le_mul (le_max_right ..) hsum (by positivity) hK.le
      _ = _ := by dsimp only [δ]; field_simp; ring
  rw [he]
  calc
    _ ≤ ‖J‖*‖(-(B (p n).1 (p n).1 - B z.1 z.1), (0:ℝ))‖ := J.le_opNorm _
    _ = ‖J‖*‖B (p n).1 (p n).1 - B z.1 z.1‖ := by simp only [Prod.norm_def,norm_neg,norm_zero,max_eq_left (norm_nonneg _)]
    _ ≤ ‖J‖*(‖B‖*(‖(p n).1‖+‖z.1‖)*‖(p n).1-z.1‖) :=
      mul_le_mul_of_nonneg_left (diagonal_sub B _ _) (norm_nonneg _)
    _ = ‖J‖*‖B‖*(‖(p n).1‖+‖z.1‖)*‖(p n).1-z.1‖ := by ring
    _ ≤ (1/2)*‖p n-z‖ := mul_le_mul hscope (norm_fst_le (p n-z)) (norm_nonneg _) (by norm_num)

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.QuadraticIteration
