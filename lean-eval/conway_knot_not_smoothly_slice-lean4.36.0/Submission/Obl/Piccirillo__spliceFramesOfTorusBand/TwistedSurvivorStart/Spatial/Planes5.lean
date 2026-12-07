-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes5.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half69x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000040000000000000000000000000000
  ⟨⟨-209,2400,519⟩,v74,maskBits,(region geometry ⟨-209,2400,519⟩ v74 maskBits [114,216] (by decide +kernel)).lower⟩

def half70x0 : Region geometry :=
  let maskBits : ℕ := 0xa00000000100000000000000000000000000000000000000000000
  ⟨⟨404,-2400,-311⟩,v112,maskBits,(region geometry ⟨404,-2400,-311⟩ v112 maskBits [176,213,215] (by decide +kernel)).lower⟩

def half72x0 : Region geometry :=
  let maskBits : ℕ := 0x200000000000000000000000000000000000000000000
  ⟨⟨2019,-12000,-1561⟩,v113,maskBits,(region geometry ⟨2019,-12000,-1561⟩ v113 maskBits [177] (by decide +kernel)).lower⟩

def half74x0 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000000000000000000000000000000
  ⟨⟨2063,-12000,-1156⟩,v110,maskBits,(region geometry ⟨2063,-12000,-1156⟩ v110 maskBits [175] (by decide +kernel)).lower⟩

def half76x0 : Region geometry :=
  let maskBits : ℕ := 0x100000000000000000000000000000000000000000
  ⟨⟨11474,10847,-12000⟩,v103,maskBits,(region geometry ⟨11474,10847,-12000⟩ v103 maskBits [164] (by decide +kernel)).lower⟩

def half77x0 : Region geometry :=
  let maskBits : ℕ := 0x8000000000000000000000000000000000000000000
  ⟨⟨-11474,-10847,12000⟩,v109,maskBits,(region geometry ⟨-11474,-10847,12000⟩ v109 maskBits [171] (by decide +kernel)).lower⟩

def half79x0 : Region geometry :=
  let maskBits : ℕ := 0x10000000000000000000004000000000000000000000000000000
  ⟨⟨-522,-12000,-4357⟩,v81,maskBits,(region geometry ⟨-522,-12000,-4357⟩ v81 maskBits [122,208] (by decide +kernel)).lower⟩

def half82x0 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000000000000000000000000000000000
  ⟨⟨2199,6000,2540⟩,v108,maskBits,(region geometry ⟨2199,6000,2540⟩ v108 maskBits [170] (by decide +kernel)).lower⟩

def half83x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100000001000000000000000000020000000080000080000002000000020
  ⟨⟨-2199,-6000,-2540⟩,v187,maskBits,(region geometry ⟨-2199,-6000,-2540⟩ v187 maskBits [5,37,67,91,125,204,236,262,288] (by decide +kernel)).lower⟩

def half87x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000004000000000000000000000000000000000000
  ⟨⟨-3964,12000,4701⟩,v120,maskBits,(region geometry ⟨-3964,12000,4701⟩ v120 maskBits [146,192] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
