import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.EnergyEvolution
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Bernstein

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

include hF hρ

/-- Bounded curvature and bounded normalization on an immortal compact flow
give time-uniform bounds for every covariant curvature derivative. -/
theorem uniform_curvature_energy_bounds {Kρ B₀ : ℝ} (hKρ : 0 ≤ Kρ) (hB₀ : 0 ≤ B₀)
    (hρb : ∀ t > 0, |ρ t| ≤ Kρ)
    (hbase : ∀ t ≥ 0, ∀ x, curvatureEnergy b (g := g) (D := D) (R := R) 0 t x ≤ B₀) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B := by
  classical
  let U := curvatureEnergy b (g := g) (D := D) (R := R)
  let L := curvatureEnergyLaplacian b (g := g) (D := D) (R := R)
  have hU (m : ℕ) (t : ℝ) (x : M) : 0 ≤ U m t x := curvatureEnergy_nonneg b m t x
  have hc (m : ℕ) : ContinuousOn (fun p : ℝ × M => U m p.1 p.2) (Ici 0 ×ˢ univ) :=
    curvatureEnergy_continuousOn b hF m
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨B₀,hB₀,hbase⟩
    | succ m =>
      have hh : ∀ j : Fin (m+1), ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x, U j t x ≤ B :=
        fun j => ih j j.isLt
      choose B hBn hBb using hh
      let K : ℝ := 1+Kρ+∑ j, B j
      have hK1 : 1 ≤ K := by
        have hs : 0 ≤ ∑ j, B j := Finset.sum_nonneg (fun j _ => hBn j)
        dsimp [K]
        linarith
      have hK : 0 ≤ K := le_trans zero_le_one hK1
      have hBK (j : Fin (m+1)) : B j ≤ K := by
        have hs := Finset.single_le_sum (fun j _ => hBn j) (Finset.mem_univ j)
        dsimp [K]
        linarith
      have hKρ' : Kρ ≤ K := by
        have hs : 0 ≤ ∑ j, B j := Finset.sum_nonneg (fun j _ => hBn j)
        dsimp [K]
        linarith
      have hbound (j : ℕ) (hj : j ≤ m) (t : ℝ) (ht : 0 ≤ t) (x : M) : U j t x ≤ K^2 := by
        have hb := (hBb ⟨j,Nat.lt_succ_of_le hj⟩ t ht x).trans (hBK ⟨j,Nat.lt_succ_of_le hj⟩)
        nlinarith
      have hr (t : ℝ) (ht : 0 < t) : |ρ t| ≤ K := (hρb t ht).trans hKρ'
      obtain ⟨C₀,hC₀,he₀⟩ := curvatureEnergy_evolution b hF hρ m K hK hr
        (fun j hj t ht x => hbound j (by rcases hj with hj | rfl <;> omega) t ht.le x)
      obtain ⟨C₁,hC₁,he₁⟩ := curvatureEnergy_evolution b hF hρ (m+1) K hK hr
        (fun j hj t ht x => hbound j (by rcases hj with hj | rfl <;> omega) t ht.le x)
      let C := max C₀ C₁
      have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
      have htail (t : ℝ) (ht : 1 ≤ t) (x : M) :
          U (m+1) t x ≤ (1+2*C)*K^2*(1+C)+(1+2*C)*C+2*C := by
        let a := t-1
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hsub : Ico a (a+2) ×ˢ (univ : Set M) ⊆ Ici 0 ×ˢ univ :=
          fun p hp => ⟨ha.trans hp.1.1,hp.2⟩
        have hpos (s : ℝ) (hs : s ∈ Ioo a (a+2)) : 0 < s := ha.trans_lt hs.1
        have hb := bernstein_window (U m) (U (m+1))
          (fun s x => deriv (fun r => U m r x) s)
          (fun s x => deriv (fun r => U (m+1) r x) s) (L m) (L (m+1))
          (a := a) (B := K^2) (C := C) (F := C) (G := C) hC hC
          ((hc m).mono hsub) ((hc (m+1)).mono hsub)
          (fun s hs x => ⟨hU m s x,hbound m le_rfl s (ha.trans hs.1) x⟩)
          (fun s _ x => hU (m+1) s x)
          (fun s hs x => curvatureEnergy_hasDerivAt b hF hρ m (hpos s hs) x)
          (fun s hs x => curvatureEnergy_hasDerivAt b hF hρ (m+1) (hpos s hs) x)
          (fun s hs x => by
            have he := he₀ s (hpos s hs) x
            have hmul := mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (hU m s x)
            change _ ≤ L m s x-U (m+1) s x+C*U m s x+C
            nlinarith [hU (m+1) s x, le_max_left C₀ C₁])
          (fun s hs x => by
            have he := he₁ s (hpos s hs) x
            have hmul := mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (hU (m+1) s x)
            change _ ≤ L (m+1) s x+C*U (m+1) s x+C
            nlinarith [hU (m+2) s x, le_max_right C₀ C₁])
          (fun s hs x hmax => energy_laplacian_at_max b hF hρ (m+1) m (s-a) (1+2*C)
            (hpos s hs) x hmax) x
        simpa only [a, sub_add_cancel] using hb
      obtain ⟨B,hB,hall⟩ := global_decay_of_tail (U (m+1)) (a := 1) (δ := 0)
        zero_le_one (hc (m+1)) (by simpa using htail)
      exact ⟨B,hB,by simpa using hall⟩

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
