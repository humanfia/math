import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalExceptionCharge

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set Filter

noncomputable section

variable {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}

/-- The literal source predicate supplies all original probability and support
facts used by the degree-reduction preparation. -/
theorem problem_original_world_facts (hp : pb N K L d S η W ω ν E P B f g G) (k : ℕ) :
    (∀ w, IsProbabilityMeasure (ν k w)) ∧
    (∀ w, 0 ≤ ω k w) ∧ (∑ w, ω k w) = 1 ∧
    (∀ w, 0 < B k w) ∧ (∀ w, MeasurableSet (E k w)) ∧
    (∀ w, E k w ⊆ univ ×ˢ Icc (0 : ℝ) 1) := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, ⟨M, D, hfmt⟩, _⟩
  have hk := hfmt k
  refine ⟨fun w => (hk.2.2.2.1 w).1, hk.2.1, hk.2.2.1,
    fun w => (hk.2.2.2.1 w).2.1, fun w => ?_, fun w => ?_⟩
  · exact (hk.2.2.2.1 w).2.2.2.2.2.2.2.1
  · exact (hk.2.2.2.1 w).2.2.2.2.2.2.2.2.1

/-- The unchanged original weighted incidence law has total mass at most one. -/
theorem problem_original_mass_le_one (hp : pb N K L d S η W ω ν E P B f g G) (k : ℕ) :
    (∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w univ) ≤ 1 := by
  obtain ⟨hprob, hω, hsum, _, _, hE⟩ := problem_original_world_facts hp k
  have hmass (w : Fin (W k)) : originalLaw (ν k) (E k) w univ ≤ 1 := by
    have := hprob w
    rw [originalLaw, Measure.restrict_apply_univ]
    calc
      ((ν k w).prod volume) (E k w) ≤
        ((ν k w).prod volume) (univ ×ˢ Icc (0 : ℝ) 1) := measure_mono (hE w)
      _ = 1 := by simp [Measure.prod_prod]
  calc
    _ ≤ ∑ w, ENNReal.ofReal (ω k w) := Finset.sum_le_sum fun w _ => by
      simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal (ω k w))) (hmass w)
    _ = ENNReal.ofReal (∑ w, ω k w) := (ENNReal.ofReal_sum_of_nonneg (fun w _ => hω w)).symm
    _ = 1 := by rw [hsum]; norm_num

/-- The instances needed for original disintegration are consequences of pb. -/
theorem problem_original_law_finite (hp : pb N K L d S η W ω ν E P B f g G)
    (k : ℕ) (w : Fin (W k)) : IsFiniteMeasure (originalLaw (ν k) (E k) w) := by
  obtain ⟨hprob, _, _, _, _, hE⟩ := problem_original_world_facts hp k
  have := hprob w
  exact Submission.Lib.K4AngularCharge.finite_restrict_prod (hE w)

/-- The actual terminal density and angular exceptional sets have a uniform
power-small original weighted mass at every sufficiently late sample. -/
theorem problem_eventually_density_angle_cut
    (hp : pb N K L d S η W ω ν E P B f g G)
    {u ζ : ℝ} (hu : 0 < u) (hu' : u ≤ η * L) (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w
        {p : Ev |
          ENNReal.ofReal (N k ^ (-f L - S * u + ζ)) <
            G k w u (obs (B k w) (δ (N k) L) p, fun a => ⌊v p.1 a / δ (N k) u⌋) ∨
          g k w L (obs (B k w) (δ (N k) L) p) <
            ENNReal.ofReal (N k ^ (-f L - ζ))}) ≤ 2 * ENNReal.ofReal (N k ^ (-c)) := by
  rcases hp with ⟨hN, _, _, hL, _, _, _, _, _, _, _, _, htyp, _, hangle⟩
  obtain ⟨cg, hcg, hg⟩ := htyp L ζ hL.le le_rfl hζ
  obtain ⟨ca, hca, ha⟩ := hangle u ζ hu hu' hζ
  refine ⟨min cg ca, lt_min hcg hca, ?_⟩
  filter_upwards [hg, ha] with k hkg hka
  have hbad (w : Fin (W k)) : originalLaw (ν k) (E k) w
      {p : Ev |
        ENNReal.ofReal (N k ^ (-f L - S * u + ζ)) <
          G k w u (obs (B k w) (δ (N k) L) p, fun a => ⌊v p.1 a / δ (N k) u⌋) ∨
        g k w L (obs (B k w) (δ (N k) L) p) < ENNReal.ofReal (N k ^ (-f L - ζ))} ≤
      originalLaw (ν k) (E k) w
        {p : Ev | ENNReal.ofReal (N k ^ (-f L - S * u + ζ)) <
          G k w u (obs (B k w) (δ (N k) L) p, fun a => ⌊v p.1 a / δ (N k) u⌋)} +
      originalLaw (ν k) (E k) w
        {p : Ev | g k w L (obs (B k w) (δ (N k) L) p) < ENNReal.ofReal (N k ^ (-f L - ζ)) ∨
          ENNReal.ofReal (N k ^ (-f L + ζ)) < g k w L (obs (B k w) (δ (N k) L) p)} := by
    apply (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp
    exact hp.elim Or.inl (fun h => Or.inr (Or.inl h))
  calc
    _ ≤ ∑ w, ENNReal.ofReal (ω k w) *
        (originalLaw (ν k) (E k) w
          {p : Ev | ENNReal.ofReal (N k ^ (-f L - S * u + ζ)) <
            G k w u (obs (B k w) (δ (N k) L) p, fun a => ⌊v p.1 a / δ (N k) u⌋)} +
        originalLaw (ν k) (E k) w
          {p : Ev | g k w L (obs (B k w) (δ (N k) L) p) < ENNReal.ofReal (N k ^ (-f L - ζ)) ∨
            ENNReal.ofReal (N k ^ (-f L + ζ)) < g k w L (obs (B k w) (δ (N k) L) p)}) :=
      Finset.sum_le_sum fun w _ => mul_le_mul' le_rfl (hbad w)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, originalLaw]
    _ ≤ ENNReal.ofReal (N k ^ (-ca)) + ENNReal.ofReal (N k ^ (-cg)) := add_le_add hka hkg
    _ ≤ ENNReal.ofReal (N k ^ (-min cg ca)) + ENNReal.ofReal (N k ^ (-min cg ca)) := by
      apply add_le_add <;> apply ENNReal.ofReal_le_ofReal
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith [hN k]) (neg_le_neg (min_le_right cg ca))
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith [hN k]) (neg_le_neg (min_le_left cg ca))
    _ = _ := by ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
