import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseDensityCuts

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

/-- Actual terminal angular/lower-density cuts and both pure-density cuts
at every fixed coarse query, on the unchanged original incidence law. -/
def coarseOriginalBad {I : Type*} {W : ℕ} (Nk L S u ζ : ℝ)
    (B : Fin W → ℝ) (f : ℝ → ℝ) (depth : I → ℝ)
    (g : Fin W → ℝ → Ob → ENNReal)
    (G : Fin W → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal) (w : Fin W) : Set Ev :=
  originalPreparationBad Nk L S u ζ B f (fun _ : Fin 0 => 0) g G w ∪
    coarseDensityBad Nk ζ B f depth g w

variable {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}

/-- The frozen problem supplies all coarse/terminal cuts at a common
positive power before any future original path or atlas is chosen. -/
theorem problem_eventually_coarse_original_cuts {I : Type*} [Fintype I]
    (hp : pb N K L d S η W ω ν E P B f g G)
    {u ζ : ℝ} (hu : 0 < u) (huη : u ≤ η*L) (hζ : 0 < ζ)
    (depth : I → ℝ) (hdepth : ∀ i, depth i ∈ Icc (0 : ℝ) L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∀ w, MeasurableSet (coarseOriginalBad (N k) L S u ζ (B k) f depth (g k) (G k) w)) ∧
      (∑ w, ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w
        (coarseOriginalBad (N k) L S u ζ (B k) f depth (g k) (G k) w)) ≤ ENNReal.ofReal (N k^(-c)) := by
  obtain ⟨ct,hct,hterm⟩ := problem_eventually_grid_cuts hp hu huη hζ (fun _ : Fin 0 => 0)
    (fun i => Fin.elim0 i)
  obtain ⟨cq,hcq,hquery⟩ := problem_eventually_coarse_density_cuts hp hζ depth hdepth
  let c := min ct cq/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [hterm,hquery,((tendsto_rpow_atTop hc).comp hp.2.1).eventually_ge_atTop (3 : ℝ)]
    with k hkt hkq hlarge
  refine ⟨fun w => (hkt.1 w).union (hkq.1 w),?_⟩
  have hN : 1 ≤ N k := by linarith [hp.1 k]
  have hN0 : 0 < N k := zero_lt_one.trans_le hN
  have hm (a : ℝ) (ha : min ct cq ≤ a) : N k^(-a) ≤ N k^(-min ct cq) :=
    Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)
  calc
    _ ≤ ∑ w, ENNReal.ofReal (ω k w)*
        (originalLaw (ν k) (E k) w (originalPreparationBad (N k) L S u ζ (B k) f (fun _ : Fin 0 => 0) (g k) (G k) w)+
          originalLaw (ν k) (E k) w (coarseDensityBad (N k) ζ (B k) f depth (g k) w)) :=
      Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (measure_union_le _ _))
    _ = _+_ := by simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ 2*ENNReal.ofReal (N k^(-ct))+ENNReal.ofReal (N k^(-cq)) := add_le_add hkt.2 hkq.2
    _ ≤ 2*ENNReal.ofReal (N k^(-min ct cq))+ENNReal.ofReal (N k^(-min ct cq)) :=
      add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hm ct (min_le_left _ _))))
        (ENNReal.ofReal_le_ofReal (hm cq (min_le_right _ _)))
    _ = ENNReal.ofReal (3*N k^(-min ct cq)) := by simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),ENNReal.ofReal_ofNat]; ring
    _ ≤ ENNReal.ofReal (N k^c*N k^(-min ct cq)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlarge (by positivity))
    _ = _ := by rw [← Real.rpow_add hN0]; congr 2; dsimp [c]; ring

theorem coarseOriginalBad_terminal_good {I : Type*} {W : ℕ}
    (Nk L S u ζ : ℝ) (B : Fin W → ℝ) (f : ℝ → ℝ) (depth : I → ℝ)
    (g : Fin W → ℝ → Ob → ENNReal) (G : Fin W → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal)
    (w : Fin W) (p : Ev) (hn : p ∉ coarseOriginalBad Nk L S u ζ B f depth g G w) :
    G w u (obs (B w) (δ Nk L) p,fun a => ⌊v p.1 a/δ Nk u⌋) ≤ ENNReal.ofReal (Nk^(-f L-S*u+ζ)) ∧
      ENNReal.ofReal (Nk^(-f L-ζ)) ≤ g w L (obs (B w) (δ Nk L) p) := by
  exact ⟨le_of_not_gt (fun h => hn (Or.inl (Or.inl (Or.inl h)))),
    le_of_not_gt (fun h => hn (Or.inl (Or.inl (Or.inr h))))⟩

theorem coarseOriginalBad_query_good {I : Type*} {W : ℕ}
    (Nk L S u ζ : ℝ) (B : Fin W → ℝ) (f : ℝ → ℝ) (depth : I → ℝ)
    (g : Fin W → ℝ → Ob → ENNReal) (G : Fin W → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal)
    (w : Fin W) (p : Ev) (hn : p ∉ coarseOriginalBad Nk L S u ζ B f depth g G w) (i : I) :
    ENNReal.ofReal (Nk^(-f (depth i)-ζ)) ≤ g w (depth i) (obs (B w) (δ Nk (depth i)) p) ∧
      g w (depth i) (obs (B w) (δ Nk (depth i)) p) ≤ ENNReal.ofReal (Nk^(-f (depth i)+ζ)) :=
  coarseDensityBad_good Nk ζ B f depth g w p (fun h => hn (Or.inr h)) i

end
end Submission.Obl.k4_profile_adapted_degree_reduction
