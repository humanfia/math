-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupMesh.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh.Source
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh.Target
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh.Triangles
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh.Traversal
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh.Heights

/-! Compatible planar triangulations of the two 55-crossing endpoint drawings.
A homogeneous row (x,y,d) represents (x/d,y/d) in the original screen frame.
All index tables start at zero. Both triangulations fix the exterior square. -/
