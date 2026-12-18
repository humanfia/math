import Submission.Lib.CliffordJetWindow.Block0
import Submission.Lib.CliffordJetWindow.Block1
import Submission.Lib.CliffordJetWindow.Block2
import Submission.Lib.CliffordJetWindow.Block3

open Submission.Lib.CliffordPacked
open Set
set_option autoImplicit false
namespace Submission.Lib.CliffordJetWindow

def Certified (s : ℝ) : Prop := ∃ t : M, ∃ u : Point, t.Has u s ∧ check t

theorem on_segment {n i : ℕ} (hn : 0 < n) (hc : check (segment n i)) {s : ℝ}
    (hl : i ≤ (n:ℝ)*s) (hr : (n:ℝ)*s ≤ i+1) : Certified s := by
  let u : Point := ⟨2*n*s-(2*i+1), 0, abs_le.mpr ⟨by linarith, by linarith⟩,by norm_num⟩
  have hp : 0 < 2*n := Nat.mul_pos (by decide) hn
  refine ⟨_,u,?_,hc⟩
  have h := (Model.frac_has grid u (2*i+1) 0 hp).add
    ((Model.X_has (g := grid) u (by decide)).mul (Model.frac_has grid u 1 0 hp))
  dsimp only [u] at h
  push_cast at h
  convert h using 1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  · rfl
  field_simp
  ring

theorem cover {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Certified s := by
  obtain ⟨hl,hr⟩ := hs
  rcases le_total (64*s) 1 with h|h
  · exact on_segment (by decide) pass64_0 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (64*s) 2 with h|h
  · exact on_segment (by decide) pass64_1 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (32*s) 2 with h|h
  · exact on_segment (by decide) pass32_1 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (32*s) 3 with h|h
  · exact on_segment (by decide) pass32_2 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (32*s) 4 with h|h
  · exact on_segment (by decide) pass32_3 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (32*s) 5 with h|h
  · exact on_segment (by decide) pass32_4 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (32*s) 6 with h|h
  · exact on_segment (by decide) pass32_5 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (16*s) 4 with h|h
  · exact on_segment (by decide) pass16_3 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (16*s) 5 with h|h
  · exact on_segment (by decide) pass16_4 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (16*s) 6 with h|h
  · exact on_segment (by decide) pass16_5 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (16*s) 7 with h|h
  · exact on_segment (by decide) pass16_6 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (16*s) 8 with h|h
  · exact on_segment (by decide) pass16_7 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 5 with h|h
  · exact on_segment (by decide) pass8_4 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 6 with h|h
  · exact on_segment (by decide) pass8_5 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (8*s) 7 with h|h
  · exact on_segment (by decide) pass8_6 (by norm_num; linarith) (by norm_num; linarith)
  exact on_segment (by decide) pass8_7 (by norm_num; linarith) (by norm_num; linarith)

end Submission.Lib.CliffordJetWindow
