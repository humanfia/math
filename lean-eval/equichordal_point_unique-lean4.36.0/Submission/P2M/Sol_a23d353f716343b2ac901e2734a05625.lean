import Submission.P2M.Context_58b7c333d1404a3d9cf5573f1e44d65c
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_reciprocal_limit_strict_descent
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_constant_spectrum_inclusion
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_reduced_fan_stage_cover
                                                                                                    
                                                                                          
                                                                                      

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ {X : Type*} [TopologicalSpace X]
        (P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition ×
          DirectLimit (BoundaryAnchoredHistory D) T.transition), IsProperMap P →
      ∀ (N : ℕ) (S : Set ℂ) (c : ℂ), ¬ S.Countable → c ≠ 0 →
      ∀ (J : CP2 → CP2),
        (∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v)) →
      ∀ x : ℂ → ℕ → X,
        (∀ z ∈ S, ∀ n, ‖T.parameter (P (x z n)).1‖ ≤ r ∧
          ‖T.parameter (P (x z n)).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto
          (fun n => (T.parameter (P (x z n)).1, T.parameter (P (x z n)).2))
          atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z))) →
        (∀ z ∈ S, ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, x z n ∉ K) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = J (T.phase (P (x z n)).1) ∧
          H.val (Fin.last N) = T.phase (P (x z n)).2) →
        ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ ν ∧
          (a : ℂ) * c ∈ boundaryHorizontalConstantProductSpectrum D ∧
          (a : ℂ) * c ∈
            (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
              DirectLimit (BoundaryAnchoredHistory D) T.transition =>
                T.parameter y.1 * T.parameter y.2) ''
            derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
              y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  classical
  obtain ⟨R, hR, _, hdescent⟩ := boundaryFanData_uncountable_reciprocal_limit_strict_descent cfg D
  obtain ⟨r₀, hr₀, hrR, hrD, hstage⟩ := rawBoundaryTrajectory_reduced_fan_stage_cover cfg D T R hR
  have hhalf : r₀ / 2 < r₀ := half_lt_self hr₀
  refine ⟨r₀ / 2, half_pos hr₀, hhalf.trans hrD, ?_⟩
  intro X tX P hP N S c hS hc J hJ x hsmall hlim hescape hhistory
  let j (n : ℕ) (H : BoundaryAnchoredHistory D n) :
      DirectLimit (BoundaryAnchoredHistory D) T.transition := ⟦⟨n, H⟩⟧
  have hex (z : ℂ) (n : ℕ) : ∃ u v : List Bool, z ∈ S →
      fanWordCore u = u ∧ fanWordCore v = v ∧
      T.phase (P (x z n)).1 = affineToCP2 (boundaryFanPhase D u (T.parameter (P (x z n)).1)) ∧
      T.phase (P (x z n)).2 = affineToCP2 (boundaryFanPhase D v (T.parameter (P (x z n)).2)) ∧
      (P (x z n)).1 ∈ range (j u.length) ∧
      (P (x z n)).2 ∈ range (j v.length) := by
    by_cases hz : z ∈ S
    · obtain ⟨u, huc, hup, hus⟩ := hstage (P (x z n)).1 ((hsmall z hz n).1.trans_lt hhalf)
      obtain ⟨v, hvc, hvp, hvs⟩ := hstage (P (x z n)).2 ((hsmall z hz n).2.trans_lt hhalf)
      exact ⟨u, v, fun _ => ⟨huc, hvc, hup, hvp, hus, hvs⟩⟩
    · exact ⟨[], [], fun h => (hz h).elim⟩
  choose u v hw using hex
  have hselect (z : ℂ) (hz : z ∈ S) :
      ∃ σ : ℕ → ℕ, Function.Injective σ ∧
        Function.Injective (fun n => (u z (σ n), v z (σ n))) := by
    let f : ℕ → List Bool × List Bool := fun n => (u z n, v z n)
    have hinfinite : (range f).Infinite := by
      intro hfinite
      let B : (List Bool × List Bool) →
          Set (DirectLimit (BoundaryAnchoredHistory D) T.transition ×
            DirectLimit (BoundaryAnchoredHistory D) T.transition) := fun w =>
        closure (range (j w.1.length)) ×ˢ closure (range (j w.2.length))
      let K := ⋃ w ∈ range f, B w
      have hK : IsCompact K := hfinite.isCompact_biUnion
        (fun w _ => (T.stage_precompact w.1.length).prod (T.stage_precompact w.2.length))
      have hmem (n : ℕ) : x z n ∈ P ⁻¹' K := by
        apply mem_iUnion.mpr
        refine ⟨f n, mem_iUnion.mpr ⟨mem_range_self n, ?_⟩⟩
        exact ⟨subset_closure (hw z n hz).2.2.2.2.1,
          subset_closure (hw z n hz).2.2.2.2.2⟩
      obtain ⟨n, hn⟩ := (hescape z hz (P ⁻¹' K) (hP.isCompact_preimage hK)).exists
      exact hn (hmem n)
    let e : ℕ ↪ range f := hinfinite.natEmbedding (range f)
    choose σ hσ using (fun n => (e n).property)
    have hi : Function.Injective (fun n => f (σ n)) := by
      intro n m h
      apply e.injective
      exact Subtype.ext ((hσ n).symm.trans (h.trans (hσ m)))
    exact ⟨σ, fun n m h => hi (congrArg f h), hi⟩
  have hchoice (z : ℂ) : ∃ σ : ℕ → ℕ, z ∈ S →
      Function.Injective σ ∧ Function.Injective (fun n => (u z (σ n), v z (σ n))) := by
    by_cases hz : z ∈ S
    · obtain ⟨σ, hσ, hi⟩ := hselect z hz
      exact ⟨σ, fun _ => ⟨hσ, hi⟩⟩
    · exact ⟨id, fun h => (hz h).elim⟩
  choose σ hσ using hchoice
  have hres : ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧
      a ≤ ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
        ((3 - 2 * cfg.b) / (3 + 2 * cfg.b)) ∧
      (a : ℂ) * c ∈ boundaryHorizontalConstantProductSpectrum D := by
    apply hdescent N S c hS hc (fun z n => u z (σ z n)) (fun z n => v z (σ z n))
      (fun z n => (T.parameter (P (x z (σ z n))).1, T.parameter (P (x z (σ z n))).2))
    · intro z hz n
      exact ⟨((hsmall z hz (σ z n)).1.trans_lt (hhalf.trans hrR)).le,
        ((hsmall z hz (σ z n)).2.trans_lt (hhalf.trans hrR)).le⟩
    · intro z hz
      exact (hlim z hz).comp (hσ z hz).1.nat_tendsto_atTop
    · intro z hz n m he
      apply (hσ z hz).2
      simpa only [(hw z (σ z n) hz).1, (hw z (σ z n) hz).2.1,
        (hw z (σ z m) hz).1, (hw z (σ z m) hz).2.1] using he
    · intro z hz n
      obtain ⟨H, h0, hN⟩ := hhistory z hz (σ z n)
      refine ⟨H, ?_, ?_⟩
      · rw [h0, (hw z (σ z n) hz).2.2.1, hJ]
      · rw [hN, (hw z (σ z n) hz).2.2.2.1]
  obtain ⟨a, ha, ha0, haν, hac⟩ := hres
  exact ⟨a, ha, ha0, haν, hac, rawBoundaryTrajectory_constant_spectrum_inclusion cfg D T J hJ hac⟩

