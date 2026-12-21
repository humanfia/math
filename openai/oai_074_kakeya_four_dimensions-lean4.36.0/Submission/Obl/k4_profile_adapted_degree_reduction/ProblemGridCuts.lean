import Submission.Obl.k4_profile_adapted_degree_reduction.ProblemSources
import Submission.Obl.k4_fixed_menu_density_pruning.Outer

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

/-- Original terminal/angular exceptions together with pure-density exceptions
on a fixed finite depth grid. -/
def originalPreparationBad {I : Type*} {W : ℕ} (Nk L S u ζ : ℝ)
    (B : Fin W → ℝ) (f : ℝ → ℝ) (depth : I → ℝ)
    (g : Fin W → ℝ → Ob → ENNReal)
    (G : Fin W → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal) (w : Fin W) : Set Ev :=
  {p | ENNReal.ofReal (Nk^(-f L - S*u + ζ)) <
      G w u (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a / δ Nk u⌋) ∨
    g w L (obs (B w) (δ Nk L) p) < ENNReal.ofReal (Nk^(-f L - ζ))} ∪
  ⋃ i, {p | ENNReal.ofReal (Nk^(-f (depth i) + ζ)) <
    g w (depth i) (obs (B w) (δ Nk (depth i)) p)}

variable {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}

/-- All the original cuts needed for broad source normalization have one
positive decay power, chosen before the atlas and its sample-dependent depth. -/
theorem problem_eventually_grid_cuts {I : Type*} [Fintype I]
    (hp : pb N K L d S η W ω ν E P B f g G)
    {u ζ : ℝ} (hu : 0 < u) (hu' : u ≤ η*L) (hζ : 0 < ζ)
    (depth : I → ℝ) (hdepth : ∀ i, depth i ∈ Icc (0 : ℝ) L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∀ w, MeasurableSet (originalPreparationBad (N k) L S u ζ (B k) f depth (g k) (G k) w)) ∧
      (∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w
        (originalPreparationBad (N k) L S u ζ (B k) f depth (g k) (G k) w)) ≤
          2 * ENNReal.ofReal (N k^(-c)) := by
  classical
  obtain ⟨ca, hca, ha⟩ := problem_eventually_density_angle_cut hp hu hu' hζ
  obtain ⟨cg, hcg, hg⟩ :=
    Submission.Obl.k4_fixed_menu_density_pruning.prob_fixed_depth_upper_tails hp depth hdepth hζ
  let c := min ca cg / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlarge : ∀ᶠ k in atTop, (2 + (Fintype.card I : ℝ)) / 2 ≤ N k^c :=
    ((tendsto_rpow_atTop hc).comp hp.2.1).eventually (eventually_ge_atTop _)
  refine ⟨c, hc, ?_⟩
  filter_upwards [ha, hg, hlarge] with k hka hkg hkl
  let angle (w : Fin (W k)) : Set Ev :=
    {p | ENNReal.ofReal (N k^(-f L - S*u + ζ)) <
        G k w u (obs (B k w) (δ (N k) L) p, fun a => ⌊v p.1 a / δ (N k) u⌋) ∨
      g k w L (obs (B k w) (δ (N k) L) p) < ENNReal.ofReal (N k^(-f L - ζ))}
  let extra (i : I) (w : Fin (W k)) : Set Ev :=
    {p | ENNReal.ofReal (N k^(-f (depth i) + ζ)) <
      g k w (depth i) (obs (B k w) (δ (N k) (depth i)) p)}
  have hm (i : I) (w : Fin (W k)) : MeasurableSet (extra i w) :=
    measurableSet_lt measurable_const
      (((hp.2.2.2.2.2.2.2.2.2.1 k w (depth i) (hdepth i).1 (hdepth i).2).1).comp
        (Submission.Lib.K4AngularCharge.measurable_gobs _ _))
  constructor
  · intro w
    apply MeasurableSet.union
    · rw [Set.ofPred_or]; apply MeasurableSet.union
      · exact measurableSet_lt measurable_const
          (((hp.2.2.2.2.2.2.2.2.2.2.1 k w u hu hu').1).comp
            ((Submission.Lib.K4AngularCharge.measurable_gobs _ _).prodMk
              (Submission.Lib.K4AngularCharge.measurable_gcell _)))
      · exact measurableSet_lt
          (((hp.2.2.2.2.2.2.2.2.2.1 k w L hp.2.2.2.1.le le_rfl).1).comp
            (Submission.Lib.K4AngularCharge.measurable_gobs _ _)) measurable_const
    · exact MeasurableSet.iUnion (fun i => hm i w)
  · have hN : 1 ≤ N k := by linarith [hp.1 k]
    have hN0 : 0 < N k := zero_lt_one.trans_le hN
    have hmono (a : ℝ) (h : min ca cg ≤ a) : N k^(-a) ≤ N k^(-min ca cg) :=
      Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg h)
    calc
      _ ≤ ∑ w, ENNReal.ofReal (ω k w) *
          (originalLaw (ν k) (E k) w (angle w) + ∑ i, originalLaw (ν k) (E k) w (extra i w)) := by
        apply Finset.sum_le_sum
        intro w _
        apply mul_le_mul' le_rfl
        exact (measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
      _ = (∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w (angle w)) +
          ∑ i, ∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w (extra i w) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ 2 * ENNReal.ofReal (N k^(-ca)) + ∑ _i : I, ENNReal.ofReal (N k^(-cg)) := by
        apply add_le_add hka
        exact Finset.sum_le_sum (fun i _ => hkg i)
      _ ≤ 2 * ENNReal.ofReal (N k^(-min ca cg)) +
          ∑ _i : I, ENNReal.ofReal (N k^(-min ca cg)) := by
        apply add_le_add
        · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hmono ca (min_le_left _ _)))
        · exact Finset.sum_le_sum (fun _ _ => ENNReal.ofReal_le_ofReal (hmono cg (min_le_right _ _)))
      _ = ENNReal.ofReal ((2 + (Fintype.card I : ℝ)) * N k^(-min ca cg)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← add_mul]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add,
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2 * N k^(-c)) := by
        apply ENNReal.ofReal_le_ofReal
        have hprod : N k^c * N k^(-min ca cg) = N k^(-c) := by
          rw [← Real.rpow_add hN0]
          congr 1
          dsimp [c]
          ring
        have ht := mul_le_mul_of_nonneg_right hkl (Real.rpow_nonneg hN0.le (-min ca cg))
        rw [hprod] at ht
        nlinarith
      _ = _ := by simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
