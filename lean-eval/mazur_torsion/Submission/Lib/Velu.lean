import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
namespace Submission.Lib.Velu
open WeierstrassCurve
variable {K : Type*} [Field K]
/-- Affine coordinates, with both coordinates set to zero at infinity. -/
def coords {E : WeierstrassCurve K} : E.toAffine.Point → K × K
  | .zero => 0
  | .some x y _ => (x, y)
/-- The two contributions at a kernel point. Opposite nonzero points
contribute the same pair, and infinity contributes zero. -/
def coeffTerm (E : WeierstrassCurve K) : E.toAffine.Point → K × K
  | .zero => 0
  | .some x _ _ =>
    let v := 6 * x ^ 2 + E.b₂ * x + E.b₄
    let u := 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
    (v, u + x * v)
variable [DecidableEq K]
/-- The normalized quotient equation for an odd-order kernel in characteristic zero. -/
def model (E : WeierstrassCurve K) (H : AddSubgroup E.toAffine.Point) [Fintype H] :
    WeierstrassCurve K :=
  let c := ∑ Q : H, coeffTerm E Q.val
  let t := c.1 / 2
  let w := c.2 / 2
  ⟨E.a₁, E.a₂, E.a₃, E.a₄ - 5 * t, E.a₆ - E.b₂ * t - 7 * w⟩
/-- Away from the kernel these are the affine coordinates in Vélu's map. -/
noncomputable def traceCoords {E : WeierstrassCurve K} (H : AddSubgroup E.toAffine.Point)
    [Fintype H] (P : E.toAffine.Point) : K × K :=
  ∑ Q : H, (coords (P + Q.val) - coords Q.val)
end Submission.Lib.Velu
