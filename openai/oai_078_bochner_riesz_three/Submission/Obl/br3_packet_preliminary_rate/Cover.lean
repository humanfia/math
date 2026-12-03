import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry
import Submission.Obl.br3_packet_preliminary_rate.Tags

/-!
# Covering the pulled-back apertures by root apertures of the same widths

For an endpoint aperture `D`, a potential contributor of a compatible site lies in the root
rectangles of `D` enlarged by `2 r + 7` (`contrib_mem_enlarged_rect`).  Rounding its four
frame coordinates gives a tag in `Tag4 M`, `M = ⌈2 r + 7⌉₊`, and the root rectangles of the
original widths with the shifted centers encoded by the tag contain the contributor.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open Tags

/-- Tags: four shift indices in `[-M, M]`. -/
abbrev Tag4 (M : ℕ) := Fin (2 * M + 1) × Fin (2 * M + 1) × Fin (2 * M + 1) × Fin (2 * M + 1)

namespace PacketSystem

variable (S : PacketSystem)

/-- The root position center of an endpoint aperture. -/
noncomputable def rootCenter (D : Aperture) : E2 :=
  D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z

/-- The cover tag of an atom for an aperture. -/
noncomputable def tag4 (M : ℕ) (D : Aperture) (i : Fin S.n) : Tag4 M :=
  (encIdx M (roundIdx (S.ε ^ D.b) ((D.U (S.V i - D.z)) 0)),
    encIdx M (roundIdx (S.ε ^ D.a) ((D.U (S.V i - D.z)) 1)),
    encIdx M (roundIdx (S.ε ^ D.b) ((D.U (S.X i - S.rootCenter D)) 0)),
    encIdx M (roundIdx (S.ε ^ D.a) ((D.U (S.X i - S.rootCenter D)) 1)))

/-- The shifted velocity center encoded by a tag. -/
noncomputable def zr4 (M : ℕ) (D : Aperture) (τ : Tag4 M) : E2 :=
  shiftCenter D.U D.z (2 * S.ε ^ D.b * (decIdx M τ.1 : ℝ)) (2 * S.ε ^ D.a * (decIdx M τ.2.1 : ℝ))

/-- The shifted position center encoded by a tag. -/
noncomputable def wr4 (M : ℕ) (D : Aperture) (τ : Tag4 M) : E2 :=
  shiftCenter D.U (S.rootCenter D) (2 * S.ε ^ D.b * (decIdx M τ.2.2.1 : ℝ))
    (2 * S.ε ^ D.a * (decIdx M τ.2.2.2 : ℝ))

variable {S} {B : ClassBounds}

theorem decIdx_encIdx_roundIdx {M : ℕ} {w x c : ℝ} (hw : 0 < w) (hx : |x| ≤ c * w)
    (hc : c ≤ M) : decIdx M (encIdx M (roundIdx w x)) = roundIdx w x := by
  apply decIdx_encIdx
  have h := abs_roundIdx_le hw hx
  have h' : |(roundIdx w x : ℝ)| ≤ (M : ℝ) := h.trans hc
  have : ((|roundIdx w x| : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by
    push_cast
    exact h'
  exact_mod_cast this

/-- **Cover.** A rectangle enlarged by `c ≤ M` is covered by the shifted rectangles of the
original widths encoded by the tags. -/
theorem inRect_shift_of_enlarged {M : ℕ} (U : E2 →ₗᵢ[ℝ] E2) (z v : E2) {w₀ w₁ c : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hc : c ≤ M)
    (h₀ : |(U (v - z)) 0| ≤ c * w₀) (h₁ : |(U (v - z)) 1| ≤ c * w₁) :
    InRect U (shiftCenter U z
      (2 * w₀ * (decIdx M (encIdx M (roundIdx w₀ ((U (v - z)) 0))) : ℝ))
      (2 * w₁ * (decIdx M (encIdx M (roundIdx w₁ ((U (v - z)) 1))) : ℝ))) w₀ w₁ v := by
  rw [decIdx_encIdx_roundIdx hw₀ h₀ hc, decIdx_encIdx_roundIdx hw₁ h₁ hc]
  exact (mem_shifted_rect U z v hw₀ hw₁ h₀ h₁).1

/-- **Root apertures of a contributor.** -/
theorem contrib_mem_tag_rect (hS : S.InClass B) (ht : 0 ≤ S.t)
    {O : Fin S.m} {D : Aperture} (hadm : S.Admissible D) (hcomp : S.Compat O D)
    {r : ℝ} (hr : 0 ≤ r) {M : ℕ} (hM : 2 * r + 7 ≤ M) {i : Fin S.n}
    (hi : i ∈ S.contrib r (S.coarse O)) :
    InRect D.U (S.zr4 M D (S.tag4 M D i)) (S.ε ^ D.b) (S.ε ^ D.a) (S.V i) ∧
    InRect D.U (S.wr4 M D (S.tag4 M D i)) (S.ε ^ D.b) (S.ε ^ D.a) (S.X i) := by
  obtain ⟨⟨hV0, hV1⟩, ⟨hX0, hX1⟩⟩ := contrib_mem_enlarged_rect hS ht hadm hcomp hr hi
  have hb : 0 < S.ε ^ D.b := Real.rpow_pos_of_pos hS.1 _
  have ha : 0 < S.ε ^ D.a := Real.rpow_pos_of_pos hS.1 _
  constructor
  · exact inRect_shift_of_enlarged D.U D.z (S.V i) hb ha hM hV0 hV1
  · exact inRect_shift_of_enlarged D.U (S.rootCenter D) (S.X i) hb ha hM hX0 hX1

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
