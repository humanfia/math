import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalBuffer
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3PacketCut

/-- Sharing a translated scalar cell bounds physical displacement by one
cell width, independently of the translation. -/
theorem abs_sub_le_of_shifted_floor_eq {h a b shift : ℝ} (hh : 0 < h)
    (heq : ⌊a / h - shift⌋ = ⌊b / h - shift⌋) : |a - b| ≤ h := by
  have ha₀ := Int.floor_le (a / h - shift)
  have ha₁ := Int.lt_floor_add_one (a / h - shift)
  have hb₀ := Int.floor_le (b / h - shift)
  have hb₁ := Int.lt_floor_add_one (b / h - shift)
  rw [← heq] at hb₀ hb₁
  have hscaled : |a / h - b / h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh] at hscaled
  simpa using hscaled

/-- Literal complex column-grid equality controls both physical columns. -/
theorem columnGrid_distances {e C r u : ℝ} (he : 0 < e) (hC : 0 < C)
    (j : Fin 16) {V V' X X' : ℂ}
    (hgrid : complexColumnGrid (transportBufferWidth e C r u) j V X =
      complexColumnGrid (transportBufferWidth e C r u) j V' X') :
    ‖V - V'‖ ≤ 128 * C * e ^ u ∧
      ‖X - X'‖ ≤ 256 * C * e ^ (r + u) := by
  have hcoord (i : Fin 4) : |complexColumns V X i - complexColumns V' X' i| ≤
      transportBufferWidth e C r u i := by
    apply abs_sub_le_of_shifted_floor_eq
      (by fin_cases i <;> simp [transportBufferWidth] <;> positivity)
    exact congrFun hgrid i
  constructor
  · have h0 := hcoord 0
    have h1 := hcoord 1
    simp only [complexColumns, transportBufferWidth, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im (V - V')
    simp only [Complex.sub_re, Complex.sub_im] at hn
    linarith
  · have h2 := hcoord 2
    have h3 := hcoord 3
    norm_num only [complexColumns, transportBufferWidth, Matrix.cons_val] at h2 h3
    have hn := Complex.norm_le_abs_re_add_abs_im (X - X')
    simp only [Complex.sub_re, Complex.sub_im] at hn
    linarith

namespace PacketSystem

/-- Two sites with the same actual buffered key share their earlier box,
and have the promised physical velocity and earlier-position proximity. -/
theorem bufferedKey_distances {S : PacketSystem} {C r u c c' : ℝ}
    (he : 0 < S.ε) (hC : 0 < C) (j : Fin 16) {W W' Y Y' : E2}
    (hkey : bufferedKey S C r u j c W Y = bufferedKey S C r u j c' W' Y') :
    earlierBox S r c = earlierBox S r c' ∧
      ‖W - W'‖ ≤ 128 * C * S.ε ^ u ∧
      ‖earlierPosition S r c W Y - earlierPosition S r c' W' Y'‖ ≤
        256 * C * S.ε ^ (r + u) := by
  have htime := congrArg Prod.fst hkey
  have hbox : earlierBox S r c = earlierBox S r c' :=
    Submission.Lib.BR3PacketAssembly.TimeBoxes.center_injective _ htime
  have hdist := columnGrid_distances he hC j (congrArg Prod.snd hkey)
  simpa only [← map_sub, planeComplex_norm] using And.intro hbox hdist

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
