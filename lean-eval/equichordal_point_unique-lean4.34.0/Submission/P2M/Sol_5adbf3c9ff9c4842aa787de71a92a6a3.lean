import Submission.P2M.Context_3afe5af69bca41d09e9ac438e8e138a5
import Submission.Theorems.Thm_Topology_JordanBrouwer_unitCube_fixed_point
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
  
                                                                          
                                                                                
                                                                     
  
                                                               
                                         
                                     

open Set
noncomputable section

/-- Clamp a real number to `[0, 1]`. -/
private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_left 1 x)

private theorem clamp01_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp only [clamp01]
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := (clamp01_mem_Icc x).2

private theorem zero_le_clamp01 (x : ℝ) : 0 ≤ clamp01 x := (clamp01_mem_Icc x).1

private theorem clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  simp only [clamp01]
  rw [max_eq_left (le_trans (min_le_right 1 x) hx)]

private theorem clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  simp only [clamp01]
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

private theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  exact continuous_const.max (continuous_const.min continuous_id)

theorem _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution
    {f g : Icc (0 : ℝ) 1 → Fin 2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_range : ∀ s, ∀ i, f s i ∈ Icc (0 : ℝ) 1)
    (hg_range : ∀ t, ∀ i, g t i ∈ Icc (0 : ℝ) 1)
    (hf0 : (f ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0)
    (hf1 : (f ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1)
    (hg0 : (g ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0)
    (hg1 : (g ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1) :
    ∃ s t : Icc (0 : ℝ) 1, f s = g t := by
  let toIcc : EuclideanSpace ℝ (Fin 2) → Fin 2 → Icc (0 : ℝ) 1 :=
    fun p i => ⟨clamp01 (p i), clamp01_mem_Icc _⟩
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    WithLp.toLp 2 fun i =>
      if i = 0 then clamp01 (p 0 + g (toIcc p 1) 0 - f (toIcc p 0) 0)
      else clamp01 (p 1 + f (toIcc p 0) 1 - g (toIcc p 1) 1)
  have htoIcc (i : Fin 2) : Continuous (fun p => toIcc p i) := by
    exact (continuous_clamp01.comp (by fun_prop)).subtype_mk _
  have hF : Continuous F := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    dsimp only
    split
    · exact continuous_clamp01.comp
        (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0)).add
          (((continuous_apply 0).comp hg_cont).comp (htoIcc 1))).sub
          (((continuous_apply 0).comp hf_cont).comp (htoIcc 0)))
    · exact continuous_clamp01.comp
        (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1)).add
          (((continuous_apply 1).comp hf_cont).comp (htoIcc 0))).sub
          (((continuous_apply 1).comp hg_cont).comp (htoIcc 1)))
  have hF_range : MapsTo F (Topology.JordanBrouwer.unitCube 2)
      (Topology.JordanBrouwer.unitCube 2) := by
    intro p hp i
    change (if i = 0 then _ else _) ∈ Icc (0 : ℝ) 1
    split <;> exact clamp01_mem_Icc _
  obtain ⟨v₀, hv₀, hfixed⟩ := Topology.JordanBrouwer.unitCube_fixed_point
    F hF.continuousOn hF_range
  let s₀ : Icc (0 : ℝ) 1 := ⟨v₀ 0, hv₀ 0⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨v₀ 1, hv₀ 1⟩
  have hs : toIcc v₀ 0 = s₀ := Subtype.ext (clamp01_of_mem_Icc (hv₀ 0))
  have ht : toIcc v₀ 1 = t₀ := Subtype.ext (clamp01_of_mem_Icc (hv₀ 1))
  have hfix0 : v₀ 0 = clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) := by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hfixed
    simpa [F, hs, ht] using h.symm
  have hfix1 : v₀ 1 = clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) := by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hfixed
    simpa [F, hs, ht] using h.symm
  -- Helper: range bounds
  have hv0_ge : 0 ≤ v₀ 0 := (hv₀ 0).1
  have hv0_le : v₀ 0 ≤ 1 := (hv₀ 0).2
  have hv1_ge : 0 ≤ v₀ 1 := (hv₀ 1).1
  have hv1_le : v₀ 1 ≤ 1 := (hv₀ 1).2
  -- Rewrite hfix0/hfix1 to use the form (v + a - b) so we work with it directly
  -- hfix0 : v₀ 0 = clamp01 (v₀ 0 + g t₀ 0 - f s₀ 0)
  -- hfix1 : v₀ 1 = clamp01 (v₀ 1 + f s₀ 1 - g t₀ 1)
  -- Show f s₀ 0 = g t₀ 0
  have heq0 : (f s₀) 0 = (g t₀) 0 := by
    by_contra h
    rcases ne_iff_lt_or_gt.mp h with hlt | hgt
    · -- f s₀ 0 < g t₀ 0, so v₀ 0 + g t₀ 0 - f s₀ 0 > v₀ 0
      by_cases h1 : v₀ 0 + (g t₀) 0 - (f s₀) 0 ≤ 1
      · -- In range, clamp01 = identity
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = v₀ 0 + (g t₀) 0 - (f s₀) 0 :=
          clamp01_of_mem_Icc ⟨by linarith, h1⟩
        linarith
      · -- > 1, clamp01 = 1, so v₀ 0 = 1
        simp only [not_le] at h1
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = 1 :=
          clamp01_eq_one (le_of_lt h1)
        rw [hcl] at hfix0
        -- v₀ 0 = 1, so s₀ = ⟨1, _⟩, so f(1) 0 = 1
        have hs1 : s₀ = ⟨1, right_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix0
        have hfs : (f s₀) 0 = 1 := by rw [hs1]; exact hf1
        -- g t₀ 0 > f s₀ 0 = 1, contradicts range
        linarith [(hg_range t₀ 0).2]
    · -- f s₀ 0 > g t₀ 0, so v₀ 0 + g t₀ 0 - f s₀ 0 < v₀ 0
      by_cases h0 : 0 ≤ v₀ 0 + (g t₀) 0 - (f s₀) 0
      · -- In range, clamp01 = identity
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = v₀ 0 + (g t₀) 0 - (f s₀) 0 :=
          clamp01_of_mem_Icc ⟨h0, by linarith⟩
        linarith
      · -- < 0, clamp01 = 0, so v₀ 0 = 0
        simp only [not_le] at h0
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = 0 :=
          clamp01_eq_zero (le_of_lt h0)
        rw [hcl] at hfix0
        have hs0 : s₀ = ⟨0, left_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix0
        have hfs : (f s₀) 0 = 0 := by rw [hs0]; exact hf0
        -- f s₀ 0 = 0 > g t₀ 0 ≥ 0, contradiction
        linarith [(hg_range t₀ 0).1]
  -- Show f s₀ 1 = g t₀ 1 (symmetric argument)
  have heq1 : (f s₀) 1 = (g t₀) 1 := by
    by_contra h
    rcases ne_iff_lt_or_gt.mp h with hlt | hgt
    · -- f s₀ 1 < g t₀ 1, so v₀ 1 + f s₀ 1 - g t₀ 1 < v₀ 1
      by_cases h0 : 0 ≤ v₀ 1 + (f s₀) 1 - (g t₀) 1
      · have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = v₀ 1 + (f s₀) 1 - (g t₀) 1 :=
          clamp01_of_mem_Icc ⟨h0, by linarith⟩
        linarith
      · simp only [not_le] at h0
        have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = 0 :=
          clamp01_eq_zero (le_of_lt h0)
        rw [hcl] at hfix1
        have ht0 : t₀ = ⟨0, left_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix1
        have hgs : (g t₀) 1 = 0 := by rw [ht0]; exact hg0
        linarith [(hf_range s₀ 1).1]
    · -- f s₀ 1 > g t₀ 1, so v₀ 1 + f s₀ 1 - g t₀ 1 > v₀ 1
      by_cases h1 : v₀ 1 + (f s₀) 1 - (g t₀) 1 ≤ 1
      · have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = v₀ 1 + (f s₀) 1 - (g t₀) 1 :=
          clamp01_of_mem_Icc ⟨by linarith, h1⟩
        linarith
      · simp only [not_le] at h1
        have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = 1 :=
          clamp01_eq_one (le_of_lt h1)
        rw [hcl] at hfix1
        have ht1 : t₀ = ⟨1, right_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix1
        have hgs : (g t₀) 1 = 1 := by rw [ht1]; exact hg1
        linarith [(hf_range s₀ 1).2]
  -- Now f s₀ = g t₀ coordinate-wise
  exact ⟨s₀, t₀, funext (fun i => by fin_cases i <;> assumption)⟩


