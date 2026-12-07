import Submission.P2M.Context_75afd8efb21a4d829c601940935ae731
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_exact_reciprocal_fiber_escape
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_escaping_reciprocal_family_strict_descent
                                                                     
                                                                             
                                                              
                                                                      
                                                
                                                      
                                             
                                  
                                         
                                            
                                        
                                                                                            
                                                                                                        

open Geometry.Equichordal Set Topology Filter Function Metric
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (S : X ≃ₜ X) (hshift : ∀ x, P (S x) 0 = T.shift (P x 0))
    (hinv : ∀ x, T.parameter (P (S x) 0) * T.parameter (P (S x) 1) =
      T.parameter (P x 0) * T.parameter (P x 1))
    (J : CP2 → CP2) (hJi : Involutive J)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (P x 0) = J (T.phase (P x 1)))
    (A : ℂ) (hA : A ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (P x 0) * T.parameter (P x 1))) :
    ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧
      a ≤ ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
        ((3 - 2 * cfg.b) / (3 + 2 * cfg.b)) ∧
      (a : ℂ) * A ∈ boundaryHorizontalConstantProductSpectrum D ∧
      (a : ℂ) * A ∈
        (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
          DirectLimit (BoundaryAnchoredHistory D) T.transition =>
            T.parameter y.1 * T.parameter y.2) ''
        derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
          y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  classical
  obtain ⟨r, hr, -, hdescent⟩ :=
    rawBoundaryTrajectory_escaping_reciprocal_family_strict_descent cfg D T
  have hpow : Tendsto (fun n : ℕ => D.B.μ ^ n * ‖A‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.B.μ_mem.1.le D.B.μ_mem.2).mul_const ‖A‖
  obtain ⟨N, hN⟩ : ∃ N : ℕ, D.B.μ ^ N * ‖A‖ < r * (r / 2) :=
    (hpow.eventually (gt_mem_nhds (mul_pos hr (half_pos hr)))).exists
  let E : Set ℂ := Complex.ofReal '' Ioo (r / 2) r
  have hEc : ¬ E.Countable := by
    intro h
    have hh := countable_of_injective_of_countable_image Complex.ofReal_injective.injOn h
    have := Cardinal.Real.Ioo_countable_iff.mp hh
    linarith
  have hEbounds (z : ℂ) (hz : z ∈ E) : r / 2 < ‖z‖ ∧ ‖z‖ < r := by
    obtain ⟨t, ht, rfl⟩ := hz
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((half_pos hr).trans ht.1), mem_Ioo]
      using ht
  have hEzero (z : ℂ) (hz : z ∈ E) : z ≠ 0 :=
    norm_pos_iff.mp ((half_pos hr).trans (hEbounds z hz).1)
  have hsequence (z : ℂ) (hz : z ∈ E) :
      ∃ x : ℕ → X,
        (∀ n, T.parameter (P (x n) 0) = z ∧ T.parameter (P (x n) 1) = A / z) ∧
        Tendsto x atTop (cocompact X) := by
    obtain ⟨-, x, -, hx, hxe, -⟩ :=
      rawBoundaryTrajectory_exact_reciprocal_fiber_escape cfg D T P hP hphase hs hn
        hprod S hshift hinv J hJ hmatch A z hA (hEzero z hz) hmem
    exact ⟨x, hx, hxe⟩
  choose seq hseq hseqe using hsequence
  obtain ⟨x₀, -⟩ := hmem
  let x : ℂ → ℕ → X := fun z n => if hz : z ∈ E then seq z hz n else x₀
  have hxeq (z : ℂ) (hz : z ∈ E) (n : ℕ) :
      T.parameter (P (x z n) 0) = z ∧ T.parameter (P (x z n) 1) = A / z := by
    simpa only [x, dif_pos hz] using hseq z hz n
  have hxescape (z : ℂ) (hz : z ∈ E) : Tendsto (x z) atTop (cocompact X) := by
    simpa only [x, dif_pos hz] using hseqe z hz
  have hiterproper (n : ℕ) : IsProperMap (T.shift^[n]) := by
    induction n with
    | zero => exact isProperMap_id
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp T.shift_proper
  have hiterparam (n : ℕ) (w : DirectLimit (BoundaryAnchoredHistory D) T.transition) :
      T.parameter ((T.shift^[n]) w) = (D.B.μ : ℂ)^n * T.parameter w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', T.parameter_shift, ih, pow_succ']
      exact (mul_assoc _ _ _).symm
  let ep : (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition) ≃ₜ
      (DirectLimit (BoundaryAnchoredHistory D) T.transition ×
        DirectLimit (BoundaryAnchoredHistory D) T.transition) := Homeomorph.finTwoArrow
  let Q : X → DirectLimit (BoundaryAnchoredHistory D) T.transition ×
      DirectLimit (BoundaryAnchoredHistory D) T.transition :=
    fun y => (P y 0, (T.shift^[N]) (P y 1))
  have hQ : IsProperMap Q :=
    (isProperMap_id.prodMap (hiterproper N)).comp (ep.isProperMap.comp hP)
  have hQeq (z : ℂ) (hz : z ∈ E) (n : ℕ) :
      (T.parameter (Q (x z n)).1, T.parameter (Q (x z n)).2) =
        (z, (D.B.μ : ℂ)^N * A / z) := by
    change (T.parameter (P (x z n) 0), T.parameter ((T.shift^[N]) (P (x z n) 1))) = _
    rw [hiterparam, (hxeq z hz n).1, (hxeq z hz n).2, mul_div_assoc]
  apply hdescent Q hQ N E A hEc hA J hJ x
  · intro z hz n
    have hh := hQeq z hz n
    have hfirst := congrArg Prod.fst hh
    have hsecond := congrArg Prod.snd hh
    simp only at hfirst hsecond
    rw [hfirst, hsecond]
    refine ⟨(hEbounds z hz).2.le, ?_⟩
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
    apply (div_le_iff₀ ((half_pos hr).trans (hEbounds z hz).1)).mpr
    exact hN.le.trans (mul_le_mul_of_nonneg_left (hEbounds z hz).1.le hr.le)
  · intro z hz
    have heq : (fun n => (T.parameter (Q (x z n)).1, T.parameter (Q (x z n)).2)) =
        (fun _ : ℕ => (z, (D.B.μ : ℂ)^N * A / z)) := funext (hQeq z hz)
    rw [heq]
    exact tendsto_const_nhds
  · intro z hz K hK
    exact (hxescape z hz).eventually hK.compl_mem_cocompact
  · intro z hz n
    let H : CartesianProjectiveHistory (cfg.b : ℂ) N :=
      ⟨fun i => T.phase ((T.shift^[i.val]) (P (x z n) 1)), by
        intro i
        change CartesianProjectiveRelation (cfg.b : ℂ)
          (T.phase ((T.shift^[i.val]) (P (x z n) 1)))
          (T.phase ((T.shift^[i.val + 1]) (P (x z n) 1)))
        rw [Function.iterate_succ_apply']
        exact T.phase_relation _⟩
    refine ⟨H, ?_, rfl⟩
    change T.phase ((T.shift^[0]) (P (x z n) 1)) = J (T.phase (P (x z n) 0))
    rw [Function.iterate_zero_apply, hmatch, hJi]

