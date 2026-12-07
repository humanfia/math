import Mathlib
import ChallengeDeps

namespace Submission.Obl.Root

set_option maxHeartbeats 4000000

/-- The key algebraic identity behind the proof, in real coordinates.
`tr, ti` = re/im of τ; `zr, zi` = re/im of z with `zr^2+zi^2=1`;
`r, ρ` real parameters; `k = 1 - r * conj z`, `l = τ * (1 - ρ * z)`. -/
lemma D_identity (tr ti zr zi r ρ : ℝ)
    (hunit : zr ^ 2 + zi ^ 2 = 1) :
    let k1 : ℝ := 1 - r * zr
    let k2 : ℝ := r * zi
    let l1 : ℝ := tr * (1 - ρ * zr) + ti * ρ * zi
    let l2 : ℝ := ti * (1 - ρ * zr) - tr * ρ * zi
    let d1 : ℝ := tr - 1
    let d2 : ℝ := ti
    let S : ℝ := tr ^ 2 + ti ^ 2
    let A1 : ℝ := tr * zi + ti * zr
    let B1 : ℝ := 2 * tr * zr * zi + ti * (zr ^ 2 - zi ^ 2)
    let Q3 : ℝ := -2 * A1 * r ^ 2 + (B1 + 2 * ti) * r + (S * zi - A1)
    let Q2 : ℝ := 2 * A1 * ρ ^ 2 - (B1 + 2 * ti) * ρ + (A1 - zi)
    let D : ℝ := (S - 1) / 2 * (k1 * l2 - k2 * l1)
      - (l1 ^ 2 + l2 ^ 2) * (k1 * d2 - k2 * d1)
      + (k1 ^ 2 + k2 ^ 2) * (l1 * d2 - l2 * d1)
    A1 * D = (-S * ti / 2 + S * (A1 - zi) / 2 * r) * Q2
      + (-ti / 2 + (A1 - S * zi) / 2 * ρ) * Q3 := by
  dsimp only
  linear_combination (1*tr^2*ti^2*zr^2*r*ρ^2 + 1*ti^4*zr^2*r*ρ^2 - ti^2*zr^2*r^2*ρ + 2*tr^3*ti*zr*zi*r*ρ^2 + 2*tr*ti^3*zr*zi*r*ρ^2 - tr^2*ti*zr*zi*r*ρ^2 - ti^3*zr*zi*r*ρ^2 + 1*ti^3*zr*zi*r^2*ρ + 1*tr^2*ti*zr*zi*r^2*ρ - 2*tr*ti*zr*zi*r^2*ρ - tr^2*ti^2*zr*r*ρ - ti^4*zr*r*ρ - tr^2*ti^2*zr*ρ^2 - ti^4*zr*ρ^2 + 1*ti^2*zr*r*ρ + 1*ti^2*zr*r^2 + 1*tr^4*zi^2*r*ρ^2 + 1*tr^2*ti^2*zi^2*r*ρ^2 - tr^3*zi^2*r*ρ^2 - tr*ti^2*zi^2*r*ρ^2 + 1*tr*ti^2*zi^2*r^2*ρ + 1*tr^3*zi^2*r^2*ρ - tr^3*ti*zi*r*ρ - tr*ti^3*zi*r*ρ - tr^3*ti*zi*ρ^2 - tr*ti^3*zi*ρ^2 - tr^2*zi^2*r^2*ρ + 1*tr*ti*zi*r*ρ + 1*tr*ti*zi*r^2 + 1*tr^2*ti^2*ρ + 1*ti^4*ρ - ti^2*r) * hunit

end Submission.Obl.Root
