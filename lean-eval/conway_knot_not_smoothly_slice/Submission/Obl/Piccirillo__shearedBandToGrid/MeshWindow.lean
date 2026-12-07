import Submission.Obl.Piccirillo__shearedBandToGrid.MeshBoundary

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

open Set MeshKnots Submission.Lib.KirbyBands

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem srcProperties : Positive faces (planar ∘ src) ∧
    FixedBorder window faces (planar ∘ src) (planar ∘ dst) :=
  properties (by decide +kernel)

theorem dstProperties : Positive faces (planar ∘ dst) ∧
    FixedBorder window faces (planar ∘ dst) (planar ∘ src) :=
  properties (by decide +kernel)

theorem srcCorners : SquareCorners (planar ∘ src) window 411 412 413 414 := by
  constructor <;> decide +kernel

theorem dstCorners : SquareCorners (planar ∘ dst) window 411 412 413 414 := by
  constructor <;> decide +kernel

theorem covered (x : Plane) (hx : x ∈ window.inside) : ∃ f ∈ faces, x ∈ f.region (planar ∘ src) :=
  covered_rectangle boundary srcCorners.bl srcCorners.br srcCorners.tr srcCorners.tl
    ⟨hx.1.1.le,hx.1.2⟩ ⟨hx.2.1.le,hx.2.2⟩

theorem srcCoherent : Coherent faces (planar ∘ src) (planar ∘ dst) :=
  squareCoherent boundary srcProperties.1 srcCorners dstCorners (by decide +kernel)

theorem dstCoherent : Coherent faces (planar ∘ dst) (planar ∘ src) :=
  squareCoherent boundary dstProperties.1 dstCorners srcCorners (by decide +kernel)

end Submission.Obl.Piccirillo__shearedBandToGrid.Mesh
