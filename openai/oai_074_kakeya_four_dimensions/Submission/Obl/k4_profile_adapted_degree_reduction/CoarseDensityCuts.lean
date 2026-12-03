import Submission.Obl.k4_profile_adapted_degree_reduction.ProblemGridCuts

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

/-- Both pure-density tails on a fixed coarse-query menu. -/
def coarseDensityBad {I : Type*} {W : ℕ} (Nk ζ : ℝ) (B : Fin W → ℝ)
    (f : ℝ → ℝ) (depth : I → ℝ) (g : Fin W → ℝ → Ob → ENNReal) (w : Fin W) : Set Ev :=
  ⋃ i, {p | g w (depth i) (obs (B w) (δ Nk (depth i)) p) < ENNReal.ofReal (Nk^(-f (depth i)-ζ)) ∨
    ENNReal.ofReal (Nk^(-f (depth i)+ζ)) < g w (depth i) (obs (B w) (δ Nk (depth i)) p)}

variable {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}

/-- The original problem supplies simultaneous LOWER and upper density
cuts at all fixed coarse queries, with one positive power-small exception. -/
theorem problem_eventually_coarse_density_cuts {I : Type*} [Fintype I]
    (hp : pb N K L d S η W ω ν E P B f g G) {ζ : ℝ} (hζ : 0 < ζ)
    (depth : I → ℝ) (hdepth : ∀ i, depth i ∈ Icc (0 : ℝ) L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∀ w, MeasurableSet (coarseDensityBad (N k) ζ (B k) f depth (g k) w)) ∧
      (∑ w, ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w
        (coarseDensityBad (N k) ζ (B k) f depth (g k) w)) ≤ ENNReal.ofReal (N k^(-c)) := by
  classical
  let err (i : I) (k : ℕ) := ∑ w, ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w
    {p | g k w (depth i) (obs (B k w) (δ (N k) (depth i)) p) < ENNReal.ofReal (N k^(-f (depth i)-ζ)) ∨
      ENNReal.ofReal (N k^(-f (depth i)+ζ)) < g k w (depth i) (obs (B k w) (δ (N k) (depth i)) p)}
  have ht i : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, err i k ≤ ENNReal.ofReal (N k^(-c)) :=
    hp.2.2.2.2.2.2.2.2.2.2.2.2.1 (depth i) ζ (hdepth i).1 (hdepth i).2 hζ
  obtain ⟨c₀,hc₀,htails⟩ := Submission.Obl.k4_fixed_menu_density_pruning.finite_common_power_tail
    N (fun k => by linarith [hp.1 k]) err ht
  have hcard : ∀ᶠ k in atTop, (Fintype.card I : ℝ) ≤ N k^(c₀/2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < c₀/2)).comp hp.2.1).eventually_ge_atTop _
  refine ⟨c₀/2,by positivity,?_⟩
  filter_upwards [htails,hcard] with k hk hkc
  constructor
  · intro w
    apply MeasurableSet.iUnion
    intro i
    have hg := (hp.2.2.2.2.2.2.2.2.2.1 k w (depth i) (hdepth i).1 (hdepth i).2).1
    exact (measurableSet_lt (hg.comp (Submission.Lib.K4AngularCharge.measurable_gobs _ _)) measurable_const).union
      (measurableSet_lt measurable_const (hg.comp (Submission.Lib.K4AngularCharge.measurable_gobs _ _)))
  · calc
      _ ≤ ∑ w, ENNReal.ofReal (ω k w)*∑ i : I, originalLaw (ν k) (E k) w
          {p | g k w (depth i) (obs (B k w) (δ (N k) (depth i)) p) < ENNReal.ofReal (N k^(-f (depth i)-ζ)) ∨
            ENNReal.ofReal (N k^(-f (depth i)+ζ)) < g k w (depth i) (obs (B k w) (δ (N k) (depth i)) p)} := by
        exact Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (measure_iUnion_fintype_le _ _))
      _ = ∑ i, err i k := by simp only [Finset.mul_sum,err]; rw [Finset.sum_comm]
      _ ≤ ∑ _i : I, ENNReal.ofReal (N k^(-c₀)) := Finset.sum_le_sum (fun i _ => hk i)
      _ = ENNReal.ofReal ((Fintype.card I : ℝ)*N k^(-c₀)) := by simp [ENNReal.ofReal_mul,ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (N k^(c₀/2)*N k^(-c₀)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkc (Real.rpow_nonneg (by linarith [hp.1 k]) _))
      _ = _ := by rw [← Real.rpow_add (by linarith [hp.1 k])]; congr 2; ring

theorem coarseDensityBad_good {I : Type*} {W : ℕ} (Nk ζ : ℝ) (B : Fin W → ℝ)
    (f : ℝ → ℝ) (depth : I → ℝ) (g : Fin W → ℝ → Ob → ENNReal)
    (w : Fin W) (p : Ev) (hnot : p ∉ coarseDensityBad Nk ζ B f depth g w) (i : I) :
    ENNReal.ofReal (Nk^(-f (depth i)-ζ)) ≤ g w (depth i) (obs (B w) (δ Nk (depth i)) p) ∧
    g w (depth i) (obs (B w) (δ Nk (depth i)) p) ≤ ENNReal.ofReal (Nk^(-f (depth i)+ζ)) := by
  constructor
  · exact le_of_not_gt (fun h => hnot (mem_iUnion.mpr ⟨i,Or.inl h⟩))
  · exact le_of_not_gt (fun h => hnot (mem_iUnion.mpr ⟨i,Or.inr h⟩))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
