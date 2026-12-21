import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ObservationDensityMenus
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PlankObservationSupport

/-!
# Original-law lists for a quadratic plank atlas

A genuine original incidence floor for each geometric plank pays for the density-threshold
menu.  The quadratic class is tested at its own observation depth; the resulting measurable
menu is then read from the final observation by the exact original dyadic coarsening.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface
open scoped ENNReal

noncomputable section

private theorem measurable_menu_coarsen (n : ℕ) : Measurable (coarsenObs n) := by
  unfold coarsenObs
  exact measurable_fst.prodMk ((measurable_of_countable
    (f := fun z : ℤ => z / (2 : ℤ) ^ n)).comp measurable_snd)

/-- Measurable terminal lists for actual quadratic plank incidences.  The only density
premises are the ORIGINAL observation identity and ceiling on the actual source; geometric
support volumes and restricted chart densities are supplied by the preceding two modules. -/
theorem terminal_lists_of_quadratic_planks {ι : Type*} [Fintype ι]
    (μ : Measure ((ℕ × (Fin 6 → ℝ)) × ℝ)) [IsFiniteMeasure μ]
    {N L z B U left right K : ℝ} (hN : 1 ≤ N) (hz : 0 ≤ z) (hzL : z ≤ L)
    (hB : 0 < B) (hU : 0 < U) (hK : 0 ≤ K)
    (g : (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal) (hg : Measurable g)
    (hmap : μ.map (gobs B (gδ N z)) = (volume.prod Measure.count).withDensity g)
    (E : ι → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (P : ι → MvPolynomial (Fin 4) ℝ) (hP : ∀ i, (P i).totalDegree ≤ 2)
    (c u : ι → EuclideanSpace ℝ (Fin 2))
    (Q : ι → Matrix (Fin 2) (Fin 2) ℝ) (hQ : ∀ i, (Q i).det ≠ 0)
    (hsource : ∀ i p, p ∈ E i →
      p.2 ∈ Icc left right ∧
      ‖Matrix.toEuclideanLin (Q i)⁻¹ (gy p.1 p.2 - c i - p.2 • u i)‖ ≤ K ∧
      |MvPolynomial.eval (gx p.1 p.2) (P i)| ≤ U * gδ N z ∧
      B / U ≤ |MvPolynomial.eval (gx p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (P i))|)
    (floor ceiling ρ ε : ENNReal)
    (hfloor : floor ≠ 0) (hfloorTop : floor ≠ ∞)
    (hmass : ∀ i, ρ * ENNReal.ofReal (|(Q i).det| * (right - left)) ≤ μ (E i))
    (hscale : floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * K ^ 2))
      ≤ ε * ρ)
    (hcap : ∀ i p, p ∈ E i → g (gobs B (gδ N z) p) ≤ ceiling) :
    ∃ lst : (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset ι,
      (∀ i, MeasurableSet {o | i ∈ lst o}) ∧
      (∀ o, ((lst o).card : ENNReal) ≤ ceiling / floor) ∧
      (∑ i, μ (E i)) ≤
        (∑ i, μ {p | p ∈ E i ∧ i ∈ lst (gobs B (gδ N L) p)}) + ε * ∑ i, μ (E i) := by
  classical
  have hδ : 0 < gδ N z := by unfold gδ; positivity
  let obs := gobs B (gδ N z)
  have hobs : Measurable obs := by
    dsimp [obs]
    unfold gobs gx
    fun_prop
  let S (i : ι) := plankObservationSupport (P i) (gδ N z) B U left right K (c i) (u i) (Q i)
  have hS (i : ι) : MeasurableSet (S i) := measurableSet_plankObservationSupport _ _ _ _ _ _ _ _ _ _
  have hsupp (i : ι) (p) (hp : p ∈ E i) : obs p ∈ S i := by
    obtain ⟨ht, hfit, hv, hs⟩ := hsource i p hp
    exact obs_mem_plankObservationSupport (P i) hδ hB (c i) (u i) (Q i) p ht hfit hv hs
  let C : ENNReal := ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * K ^ 2)
  let V (i : ι) : ENNReal := ENNReal.ofReal (|(Q i).det| * (right - left))
  have hvol (i : ι) : (volume.prod (Measure.count : Measure ℤ)) (S i) ≤ C * V i := by
    apply (volume_plankObservationSupport (P i) (hP i) hδ hB hU hK (c i) (u i) (Q i) (hQ i)).trans_eq
    dsimp [C, V]
    rw [show Real.pi * K ^ 2 * |(Q i).det| * (right - left) =
      (Real.pi * K ^ 2) * (|(Q i).det| * (right - left)) by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi * K ^ 2)]
    exact (mul_assoc _ _ _).symm
  let menu := originalDensityMenu μ obs g E floor ceiling
  let n := depthIdx N L - depthIdx N z
  let lst (o : EuclideanSpace ℝ (Fin 3) × ℤ) := menu (coarsenObs n o)
  refine ⟨lst, ?_, ?_, ?_⟩
  · intro i
    exact (measurable_originalDensityMenu μ obs g E hg hE floor ceiling i).preimage
      (measurable_menu_coarsen n)
  · intro o
    exact originalDensityMenu_card μ obs g E hE hdisj hfloor hfloorTop (coarsenObs n o)
  · have h := originalDensityMenu_mass_of_support_floors μ (volume.prod Measure.count)
      obs hobs g hg hmap E hE S hS hsupp floor ceiling C ρ ε V hvol hmass hscale hcap
    convert h using 1
    apply congrArg (fun t : ENNReal => t + ε * ∑ i, μ (E i))
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext p
    dsimp [lst, menu, obs, n]
    rw [← gobs_coarsen hN hz hzL B p]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
