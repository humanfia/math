import Submission.P2M.Context_92bf641d922f4de0b1464c98e6f6ddc4
import Submission.Theorems.Thm_Geometry_Equichordal_fashoda_meet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
                                                     
                                     
                     

open Set

private theorem normalized_mem_unit {l r x : ℝ} (hlr : l < r)
    (hx : l ≤ x ∧ x ≤ r) : (x - l) / (r - l) ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < r - l := sub_pos.mpr hlr
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le
  · exact (div_le_one hden).2 (by linarith)

theorem _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution {L R B H : ℝ} (hLR : L < R) (hBH : B < H)
    {f g : Icc (0 : ℝ) 1 → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_rect : ∀ s, L ≤ (f s).re ∧ (f s).re ≤ R ∧
      B ≤ (f s).im ∧ (f s).im ≤ H)
    (hg_rect : ∀ t, L ≤ (g t).re ∧ (g t).re ≤ R ∧
      B ≤ (g t).im ∧ (g t).im ≤ H)
    (hf0 : (f ⟨0, by norm_num⟩).re = L)
    (hf1 : (f ⟨1, by norm_num⟩).re = R)
    (hg0 : (g ⟨0, by norm_num⟩).im = B)
    (hg1 : (g ⟨1, by norm_num⟩).im = H) :
    ∃ s t : Icc (0 : ℝ) 1, f s = g t := by
  let N : ℂ → Fin 2 → ℝ := fun z => ![(z.re - L) / (R - L), (z.im - B) / (H - B)]
  have hN : Continuous N := by
    unfold N
    fun_prop
  have hNinj : Function.Injective N := by
    intro z w hzw
    apply Complex.ext
    · have hx := congrFun hzw 0
      change (z.re - L) / (R - L) = (w.re - L) / (R - L) at hx
      have hx' := (div_left_inj' (sub_ne_zero.mpr hLR.ne')).mp hx
      linarith
    · have hy := congrFun hzw 1
      change (z.im - B) / (H - B) = (w.im - B) / (H - B) at hy
      have hy' := (div_left_inj' (sub_ne_zero.mpr hBH.ne')).mp hy
      linarith
  have hfrange : ∀ s i, N (f s) i ∈ Icc (0 : ℝ) 1 := by
    intro s i
    obtain ⟨hsL, hsR, hsB, hsH⟩ := hf_rect s
    fin_cases i
    · exact normalized_mem_unit hLR ⟨hsL, hsR⟩
    · exact normalized_mem_unit hBH ⟨hsB, hsH⟩
  have hgrange : ∀ t i, N (g t) i ∈ Icc (0 : ℝ) 1 := by
    intro t i
    obtain ⟨htL, htR, htB, htH⟩ := hg_rect t
    fin_cases i
    · exact normalized_mem_unit hLR ⟨htL, htR⟩
    · exact normalized_mem_unit hBH ⟨htB, htH⟩
  obtain ⟨s, t, hst⟩ := Geometry.Equichordal.fashoda_meet
    (hN.comp hf) (hN.comp hg) hfrange hgrange
    (by change ((f ⟨0, by norm_num⟩).re - L) / (R - L) = 0
        rw [hf0, sub_self, zero_div])
    (by change ((f ⟨1, by norm_num⟩).re - L) / (R - L) = 1
        rw [hf1, div_self (sub_ne_zero.mpr hLR.ne')])
    (by change ((g ⟨0, by norm_num⟩).im - B) / (H - B) = 0
        rw [hg0, sub_self, zero_div])
    (by change ((g ⟨1, by norm_num⟩).im - B) / (H - B) = 1
        rw [hg1, div_self (sub_ne_zero.mpr hBH.ne')])
  exact ⟨s, t, hNinj hst⟩

