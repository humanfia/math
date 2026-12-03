/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/TransportBuffer.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Submission.Lib.BR3PacketPreparation.BufferedGrid

/-!
The buffered coarse label constructed from the actual transported position
and velocity columns in Section 11. Its grid shift is chosen for the whole
current law and simultaneously for every compatible contributor.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators

/-- Referring the endpoint position back to the earlier anchor preserves
the coarse precision after the velocity error is transported as well. -/
theorem back_referred_position_bound
    {e C r u h theta cr ct : ℝ} {V W A X : ℂ}
    (he : 0 < e) (he1 : e < 1) (hC : 0 ≤ C) (htheta : theta ≤ h)
    (hv : ‖V - W‖ ≤ C * e ^ u) (hc : |cr - ct| ≤ e ^ r)
    (hx : ‖A + ct • V - X‖ ≤ C * e ^ (r + u + h - theta)) :
    ‖A + cr • V - (X + (cr - ct) • W)‖ ≤ 2 * C * e ^ (r + u) := by
  have heq : A + cr • V - (X + (cr - ct) • W) =
      (A + ct • V - X) + (cr - ct) • (V - W) := by module
  have hexp : e ^ (r + u + h - theta) ≤ e ^ (r + u) :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (by linarith)
  calc
    _ = ‖(A + ct • V - X) + (cr - ct) • (V - W)‖ := congrArg norm heq
    _ ≤ ‖A + ct • V - X‖ + ‖(cr - ct) • (V - W)‖ := norm_add_le _ _
    _ = ‖A + ct • V - X‖ + |cr - ct| * ‖V - W‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * e ^ (r + u) + e ^ r * (C * e ^ u) :=
      add_le_add (hx.trans (mul_le_mul_of_nonneg_left hexp hC))
        (mul_le_mul hc hv (norm_nonneg _) (Real.rpow_pos_of_pos he _).le)
    _ = 2 * C * e ^ (r + u) := by rw [Real.rpow_add he]; ring

/-- The two velocity and two position columns. -/
def complexColumns (V X : ℂ) : Fin 4 → ℝ := ![V.re, V.im, X.re, X.im]

/-- Coarse widths with a fixed margin for all possible contributors. -/
noncomputable def transportBufferWidth (e C r u : ℝ) : Fin 4 → ℝ :=
  ![64 * (C * e ^ u), 64 * (C * e ^ u),
    64 * (2 * C * e ^ (r + u)), 64 * (2 * C * e ^ (r + u))]

/-- The complete translated four-coordinate grid label. -/
noncomputable def complexColumnGrid (width : Fin 4 → ℝ) (j : Fin 16)
    (V X : ℂ) : Fin 4 → ℤ :=
  fun i => ⌊complexColumns V X i / width i - (j : ℕ) / (16 : ℝ)⌋

/-- An actual buffered event for transported columns. It retains at least
three quarters of the current law and gives the SAME time/velocity/position
label to every compatible earlier atom, with no atom chosen in advance. -/
theorem exists_transport_buffered_event
    {Ω T : Type*} [Fintype Ω]
    (pi : Ω → ℝ) (hpi : ∀ o, 0 ≤ pi o)
    (earlier later : Ω → ℝ) (Vout Xout : Ω → ℂ)
    (anchor : T → ℝ) (V A : T → ℂ) (compatible : Ω → T → Prop)
    {e C r u h theta : ℝ}
    (he : 0 < e) (he1 : e < 1) (hC : 0 < C) (htheta : theta ≤ h)
    (hsupport : ∀ o t, compatible o t → anchor t = earlier o ∧
      ‖V t - Vout o‖ ≤ C * e ^ u ∧ |earlier o - later o| ≤ e ^ r ∧
      ‖A t + later o • V t - Xout o‖ ≤ C * e ^ (r + u + h - theta)) :
    ∃ (j : Fin 16) (retained : Finset Ω),
      (3 / 4 : ℝ) * (∑ o, pi o) ≤ ∑ o ∈ retained, pi o ∧
      ∀ o ∈ retained, ∀ t, compatible o t →
        (anchor t, complexColumnGrid (transportBufferWidth e C r u) j
          (V t) (A t + anchor t • V t)) =
        (earlier o, complexColumnGrid (transportBufferWidth e C r u) j
          (Vout o) (Xout o + (earlier o - later o) • Vout o)) := by
  classical
  have hwidth (i : Fin 4) : 0 < transportBufferWidth e C r u i := by
    fin_cases i <;> simp [transportBufferWidth] <;> positivity
  let endpoint (o : Ω) := complexColumns (Vout o)
    (Xout o + (earlier o - later o) • Vout o)
  obtain ⟨j, retained, hmass, hgrid⟩ :=
    Submission.Lib.BR3PacketPreparation.exists_buffered_grid
      pi hpi (transportBufferWidth e C r u) hwidth endpoint
  refine ⟨j, retained, hmass, ?_⟩
  intro o ho t ht
  obtain ⟨ha, hv, hc, hx⟩ := hsupport o t ht
  have hback := back_referred_position_bound he he1 hC.le htheta hv hc hx
  have hvr := (Complex.abs_re_le_norm (V t - Vout o)).trans hv
  have hvi := (Complex.abs_im_le_norm (V t - Vout o)).trans hv
  have hxr := (Complex.abs_re_le_norm
    (A t + earlier o • V t - (Xout o + (earlier o - later o) • Vout o))).trans hback
  have hxi := (Complex.abs_im_le_norm
    (A t + earlier o • V t - (Xout o + (earlier o - later o) • Vout o))).trans hback
  have hnear : ∀ i,
      |complexColumns (V t) (A t + earlier o • V t) i - endpoint o i| ≤
        transportBufferWidth e C r u i / 64 := by
    intro i
    fin_cases i
    · simpa [complexColumns, transportBufferWidth, endpoint, Complex.sub_re] using hvr
    · simpa [complexColumns, transportBufferWidth, endpoint, Complex.sub_im] using hvi
    · simpa [complexColumns, transportBufferWidth, endpoint, Complex.sub_re] using hxr
    · simpa [complexColumns, transportBufferWidth, endpoint, Complex.sub_im] using hxi
  apply Prod.ext ha
  rw [ha]
  apply funext
  intro i
  exact (hgrid o ho (complexColumns (V t) (A t + earlier o • V t)) hnear i).symm

end Submission.Lib.BR3PacketCut
