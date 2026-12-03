import Submission.Obl.k4_profile_adapted_quadratic_completion.Model
import Submission.Obl.k4_quadratic_atlas_normalization.AssignmentMass
import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalWorldChoice
import Submission.Obl.k4_finite_affine_candidate_return.Path

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MeasureTheory MvPolynomial Set
open Submission.Lib.K4XInterface
open Submission.Obl.k4_finite_affine_candidate_return

noncomputable section

/-- The existing accepted original-path API has exactly the frozen
critical path certificate at optimized narrowness zero. -/
theorem valid_iff_criticalPath {W : ℕ} (p : PathData W) (Nk L : ℝ)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Line) (E : Fin W → Set Event)
    (B : Fin W → ℝ) (f : ℝ → ℝ) (κ₁ : ℝ) (m : ℕ) (s : ℕ → ℝ)
    (δ₀ : ℝ) (Mp Dp : ℕ) (σ : ℝ) :
    p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ ↔
    Model.CriticalPath Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ
      p.r p.T p.nw p.κ p.C p.lev p.par p.world p.bin p.center p.velocity
      p.frame p.test p.assigned p.counted p.lists := Iff.rfl

/-- Selecting a layer uses the entire original assignment of each entry.
The number of time bins cancels their common length before selection. -/
theorem exists_dense_layer_entry {ι : Type*} [Fintype ι] {W T : ℕ}
    (ν : Fin W → Measure Line) (hν : ∀ w, IsProbabilityMeasure (ν w))
    (ω : Fin W → ℝ) (hω0 : ∀ w, 0 ≤ ω w) (hω : ∑ w, ω w = 1)
    (γ : ι → Fin W) (j : ι → Fin (2 ^ T)) (A : ι → Set Line)
    (F : ι → Set Event) (H : Fin W → Set Event)
    (hA : ∀ b, MeasurableSet (A b))
    (hdisj : ∀ b b', b ≠ b' → γ b = γ b' → j b = j b' → Disjoint (A b) (A b'))
    (hF : ∀ b, ∀ p ∈ F b, p.1 ∈ A b) {mass : ℝ} (hmass : 0 < mass)
    (hfloor : ENNReal.ofReal mass ≤ ∑ b, ENNReal.ofReal (ω (γ b)) *
      ((ν (γ b)).prod volume) (H (γ b) ∩ F b)) :
    ∃ b, ENNReal.ofReal (mass / 2 / (2 : ℝ) ^ T) * ν (γ b) (A b) ≤
      ((ν (γ b)).prod volume) (H (γ b) ∩ F b) := by
  classical
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  let scale : ENNReal := ((2 : ENNReal) ^ T)⁻¹
  have hscale0 : scale ≠ 0 := by simp [scale]
  have hscaleTop : (2 : ENNReal) ^ T ≠ ⊤ := by finiteness
  have hscalePow : (2 : ENNReal) ^ T ≠ 0 := by positivity
  have hbudget := Submission.Obl.k4_quadratic_atlas_normalization.weighted_assignment_budget_ofReal
    ν ω γ j A hν hω0 hω hA hdisj
  have hprior : (∑' b, ENNReal.ofReal (ω (γ b)) *
      (scale * ν (γ b) (A b))) ≤ 1 := by
    rw [tsum_fintype]
    calc
      _ = scale * ∑ b, ENNReal.ofReal (ω (γ b)) * ν (γ b) (A b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ scale * (2 : ENNReal) ^ T := by
        simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
          mul_le_mul' (le_refl scale) hbudget
      _ = 1 := ENNReal.inv_mul_cancel hscalePow hscaleTop
  have hzero (b : ι) (hb : scale * ν (γ b) (A b) = 0) :
      ((ν (γ b)).prod volume) (H (γ b) ∩ F b) = 0 := by
    have hn : ν (γ b) (A b) = 0 := (mul_eq_zero.mp hb).resolve_left hscale0
    apply le_antisymm _ bot_le
    calc
      _ ≤ ((ν (γ b)).prod volume) (A b ×ˢ (Set.univ : Set ℝ)) := by
        apply measure_mono
        intro p hp
        exact ⟨hF b p hp.2, trivial⟩
      _ = 0 := by rw [Measure.prod_prod, hn, zero_mul]
  obtain ⟨b, _, _, hb⟩ :=
    Submission.Obl.k4_scalar_graph_residual_discovery.exists_original_weighted_dense_component
      (fun b => ENNReal.ofReal (ω (γ b))) (fun b => scale * ν (γ b) (A b))
      (fun b => ((ν (γ b)).prod volume) (H (γ b) ∩ F b))
      hmass hprior (by simpa only [tsum_fintype] using hfloor) hzero
  refine ⟨b, ?_⟩
  have hs : ENNReal.ofReal (mass / 2 / (2 : ℝ) ^ T) = ENNReal.ofReal (mass / 2) * scale := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
    simp [ENNReal.ofReal_pow, scale]
  rw [hs, mul_assoc]
  exact hb

section PathLayer

variable {W m Mp Dp : ℕ} {p : PathData W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Line}
    {E : Fin W → Set Event} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp

/-- The terminal residual is covered at EVERY earlier original layer by
its actual ancestors. The law, world, assignments and tests stay fixed. -/
theorem terminal_residual_layer_cover (H : Fin W → Set Event)
    (hH : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m - 1 ∧
      p.world b = w ∧ z ∈ p.counted b}) (i : ℕ) (hi : i < m) (w : Fin W) :
    H w ⊆ ⋃ a : {b : Fin p.C // p.lev b = i},
      if p.world a.1 = w then H w ∩ p.counted a.1 else ∅ := by
  classical
  intro z hz
  obtain ⟨b, hb, hbw, hzb⟩ := hH w hz
  have hib : i ≤ p.lev b := by omega
  obtain ⟨ha, haw, hsub⟩ := hp.ancestor b i hib
  let a : {b : Fin p.C // p.lev b = i} :=
    ⟨Submission.Obl.k4_finite_forest_width_selection.forestAncestor p.lev p.par b i, ha⟩
  apply mem_iUnion.mpr ⟨a, ?_⟩
  have hw : p.world a.1 = w := haw.trans hbw
  rw [if_pos hw]
  exact ⟨hz, hsub hzb⟩

/-- The original weighted residual mass is charged to its actual entries
at one earlier layer, with no loss depending on the number of entries. -/
theorem terminal_residual_layer_mass (H : Fin W → Set Event)
    (hH : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m - 1 ∧
      p.world b = w ∧ z ∈ p.counted b}) (i : ℕ) (hi : i < m) :
    (∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (H w)) ≤
      ∑ a : {b : Fin p.C // p.lev b = i},
        ENNReal.ofReal (ω (p.world a.1)) *
          ((ν (p.world a.1)).prod volume) (H (p.world a.1) ∩ p.counted a.1) := by
  classical
  have hw (w : Fin W) : ((ν w).prod volume) (H w) ≤
      ∑ a : {b : Fin p.C // p.lev b = i},
        if p.world a.1 = w then ((ν w).prod volume) (H w ∩ p.counted a.1) else 0 := by
    calc
      _ ≤ ((ν w).prod volume) (⋃ a : {b : Fin p.C // p.lev b = i},
          if p.world a.1 = w then H w ∩ p.counted a.1 else ∅) :=
        measure_mono (terminal_residual_layer_cover hp H hH i hi w)
      _ ≤ ∑ a : {b : Fin p.C // p.lev b = i},
          ((ν w).prod volume) (if p.world a.1 = w then H w ∩ p.counted a.1 else ∅) :=
        measure_iUnion_fintype_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
  calc
    _ ≤ ∑ w, ENNReal.ofReal (ω w) *
        (∑ a : {b : Fin p.C // p.lev b = i},
          if p.world a.1 = w then ((ν w).prod volume) (H w ∩ p.counted a.1) else 0) :=
      Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (hw w))
    _ = ∑ a : {b : Fin p.C // p.lev b = i}, ∑ w,
        ENNReal.ofReal (ω w) *
          (if p.world a.1 = w then ((ν w).prod volume) (H w ∩ p.counted a.1) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp

/-- Some actual entry at every earlier layer carries the same full-prior
relative density as the terminal residual, up to the fixed factor two. -/
theorem exists_dense_path_entry_at_level
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω0 : ∀ w, 0 ≤ ω w)
    (hω : ∑ w, ω w = 1) (H : Fin W → Set Event)
    (hH : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m - 1 ∧
      p.world b = w ∧ z ∈ p.counted b})
    {mass : ℝ} (hmass : 0 < mass)
    (hfloor : ENNReal.ofReal mass ≤ ∑ w, ENNReal.ofReal (ω w) *
      ((ν w).prod volume) (H w)) (i : ℕ) (hi : i < m) :
    ∃ b : Fin p.C, p.lev b = i ∧
      ENNReal.ofReal (mass / 2 / (2 : ℝ) ^ p.T i) * ν (p.world b) (p.assigned b) ≤
        ((ν (p.world b)).prod volume) (H (p.world b) ∩ p.counted b) := by
  classical
  let bin : {b : Fin p.C // p.lev b = i} → Fin (2 ^ p.T i) :=
    fun b => ⟨p.bin b.1, by simpa only [b.2] using hp.label_bin b.1⟩
  obtain ⟨b, hb⟩ := exists_dense_layer_entry ν hν ω hω0 hω
    (fun b : {b : Fin p.C // p.lev b = i} => p.world b.1) bin
    (fun b => p.assigned b.1) (fun b => p.counted b.1) H
    (fun b => (hp.chart b.1).2.2.2.2.2.2.1)
    (fun b b' hne hw hj => hp.assignment_disjoint b.1 b'.1
      (fun he => hne (Subtype.ext he)) (b.2.trans b'.2.symm) hw
      (congrArg Fin.val hj))
    (fun b z hz => (hp.counted_support b.1 z hz).2.1) hmass
    (hfloor.trans (terminal_residual_layer_mass hp H hH i hi))
  exact ⟨b.1, b.2, hb⟩

end PathLayer

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
