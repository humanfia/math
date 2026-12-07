import Submission.Obl.Root.AlgebraTest
import Submission.Obl.Root.Circ

/-! Algebraic core of the proof: after the geometric reduction produces the
parameters `tr,ti,zr,zi,r,ρ` with `K = 1 - r z̄`, `L = τ(1-ρz)`, `Q₂(ρ)=Q₃(r)=0`,
the distance equality follows. -/

namespace Submission.Obl.Root

set_option maxHeartbeats 2000000

theorem algebraic_core (tr ti zr zi r ρ o1 o2 : ℝ)
    (hz : zr ^ 2 + zi ^ 2 = 1)
    (hA1 : tr * zi + ti * zr ≠ 0)
    (hQ3 : -2 * (tr * zi + ti * zr) * r ^ 2
        + (2 * tr * zr * zi + ti * (zr ^ 2 - zi ^ 2) + 2 * ti) * r
        + ((tr ^ 2 + ti ^ 2) * zi - (tr * zi + ti * zr)) = 0)
    (hQ2 : 2 * (tr * zi + ti * zr) * ρ ^ 2
        - (2 * tr * zr * zi + ti * (zr ^ 2 - zi ^ 2) + 2 * ti) * ρ
        + ((tr * zi + ti * zr) - zi) = 0)
    (hO1 : o1 ^ 2 + o2 ^ 2 = (o1 - (1 - r * zr)) ^ 2 + (o2 - r * zi) ^ 2)
    (hO2 : o1 ^ 2 + o2 ^ 2 = (o1 - (tr * (1 - ρ * zr) + ti * ρ * zi)) ^ 2
        + (o2 - (ti * (1 - ρ * zr) - tr * ρ * zi)) ^ 2)
    (hδ : (1 - r * zr) * (ti * (1 - ρ * zr) - tr * ρ * zi)
        - (r * zi) * (tr * (1 - ρ * zr) + ti * ρ * zi) ≠ 0) :
    (o1 - 1/2) ^ 2 + o2 ^ 2 = (o1 - tr/2) ^ 2 + (o2 - ti/2) ^ 2 := by
  let A1 : ℝ := tr * zi + ti * zr
  let B1 : ℝ := 2 * tr * zr * zi + ti * (zr ^ 2 - zi ^ 2)
  let S : ℝ := tr ^ 2 + ti ^ 2
  let k1 : ℝ := 1 - r * zr
  let k2 : ℝ := r * zi
  let l1 : ℝ := tr * (1 - ρ * zr) + ti * ρ * zi
  let l2 : ℝ := ti * (1 - ρ * zr) - tr * ρ * zi
  let D : ℝ := (S - 1) / 2 * (k1 * l2 - k2 * l1)
      - (l1 ^ 2 + l2 ^ 2) * (k1 * ti - k2 * (tr - 1))
      + (k1 ^ 2 + k2 ^ 2) * (l1 * ti - l2 * (tr - 1))
  have hid := D_identity tr ti zr zi r ρ hz
  dsimp only at hid
  have hQ2' : 2 * A1 * ρ ^ 2 - (B1 + 2 * ti) * ρ + (A1 - zi) = 0 := hQ2
  have hQ3' : -2 * A1 * r ^ 2 + (B1 + 2 * ti) * r + (S * zi - A1) = 0 := hQ3
  have hD : D = 0 := by
    have hzero : A1 * D = 0 := by
      rw [show A1 * D = (-S * ti / 2 + S * (A1 - zi) / 2 * r) *
            (2 * A1 * ρ ^ 2 - (B1 + 2 * ti) * ρ + (A1 - zi))
          + (-ti / 2 + (A1 - S * zi) / 2 * ρ) *
            (-2 * A1 * r ^ 2 + (B1 + 2 * ti) * r + (S * zi - A1)) from hid,
          hQ2', hQ3']
      ring
    exact (mul_eq_zero.mp hzero).resolve_left hA1
  exact circ_real k1 k2 l1 l2 o1 o2 tr ti hδ hO1 hO2 hD

end Submission.Obl.Root
