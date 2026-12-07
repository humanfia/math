import Submission.P2M.Context_7794dcfe656f4aeeb2dec98940d79154
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_localHomeomorph_maximal_half_open_path_lift
                                         
                                     
                                        
                     
                                                                                    

open Topology Filter Set Complex
set_option autoImplicit false

theorem _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (p : E → ℂ) (hp : IsLocalHomeomorph p)
    (hbound : ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C)
    (x₀ : E) (A : Set ℂ) (hA : A.Countable) :
    ∃ (c : ℂ) (T : ℝ) (u : ℝ → E), c ∉ A ∧ 0 < T ∧
      ContinuousOn u (Ico 0 T) ∧ u 0 = x₀ ∧
      Tendsto (fun t => p (u t)) (𝓝[Iio T] T) (𝓝 c) ∧
      (∀ t ∈ Ioo 0 T, p (u t) ∉ A) ∧
      (∀ x : E, ¬ Tendsto u (𝓝[Iio T] T) (𝓝 x)) := by
  classical
  let a := p x₀
  let slopes : Set ℝ := (fun c : ℂ => (c - a).im / (c - a).re) '' A
  have hslopes : slopes.Countable := hA.image _
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v ∉ slopes := by
    apply (ne_univ_iff_exists_notMem _).mp
    intro heq
    exact not_countable_univ (heq ▸ hslopes)
  let γ : ℝ → ℂ := fun t => a + (t : ℂ) * (1 + (v : ℂ) * I)
  have hγ : Continuous γ := by fun_prop
  have hγ0 : p x₀ = γ 0 := by simp [γ, a]
  have havoid (t : ℝ) (ht : 0 < t) : γ t ∉ A := by
    intro hmem
    apply hv
    refine ⟨γ t, hmem, ?_⟩
    simp [γ, ht.ne']
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := (norm_nonneg (p x₀)).trans (hC x₀)
  let b := C + |a.re| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hmissing : γ b ∉ range p := by
    rintro ⟨x, hx⟩
    have hre : (γ b).re ≤ C := by rw [← hx]; exact (re_le_norm _).trans (hC x)
    have hreal : (γ b).re = a.re + b := by simp [γ]
    rw [hreal] at hre
    dsimp only [b] at hre
    linarith [le_abs_self (-a.re), abs_neg a.re]
  obtain ⟨T, hT, u, hu, hu0, hpu, hescape⟩ :=
    Geometry.Equichordal.localHomeomorph_maximal_half_open_path_lift p hp γ hγ x₀ hγ0 b hb hmissing
  refine ⟨γ T, T, u, havoid T hT.1, hT.1, hu, hu0, ?_, ?_, hescape⟩
  · have heq : (fun t => p (u t)) =ᶠ[𝓝[Iio T] T] γ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hT.1))] with t ht ht0
      exact hpu t ⟨ht0.le, ht⟩
    exact (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · intro t ht
    rw [hpu t ⟨ht.1.le, ht.2⟩]
    exact havoid t ht.1

