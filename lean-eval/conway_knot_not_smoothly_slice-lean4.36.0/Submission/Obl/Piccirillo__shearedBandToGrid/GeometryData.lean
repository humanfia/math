import Submission.Obl.Piccirillo__shearedBandToGrid.FaceChecks

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

open MeshKnots

/-- A stationary collar extends the original square with corners 199 through 202. -/
def extended (coords : ℕ → VertexRow) (i : ℕ) : VertexRow :=
  if i < 411 then coords i else
  if i = 411 then (-262144,-262144,1) else
  if i = 412 then (262144,-262144,1) else
  if i = 413 then (262144,262144,1) else (-262144,262144,1)

def src := extended PickupMesh.source
def dst := extended PickupMesh.target

def toFace (t : ℕ × ℕ × ℕ) : Face := ⟨t.1,t.2.1,t.2.2⟩

def faces : List Face := (List.range 816).map (toFace ∘ PickupMesh.triangles) ++
  [⟨411,412,199⟩, ⟨412,200,199⟩, ⟨412,413,200⟩, ⟨413,201,200⟩,
   ⟨413,414,201⟩, ⟨414,202,201⟩, ⟨414,411,202⟩, ⟨411,199,202⟩]

end Submission.Obl.Piccirillo__shearedBandToGrid.Mesh
