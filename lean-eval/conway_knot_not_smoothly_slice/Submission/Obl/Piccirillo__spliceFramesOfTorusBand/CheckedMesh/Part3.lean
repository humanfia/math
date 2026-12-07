-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at f58a1ba,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/CheckedMesh/Part3.lean.
-- The 838-face retriangulation was contributed by o148/x0353 at 1652c8d.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BoundaryCheck
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.BandLayout
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.SurvivorLayout

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh

open MeshCertificate Static

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def patch24 : Patch SurvivorLayout.points BandLayout.points :=
  leaf [
  ⟨225, 226, 305⟩, ⟨304, 226, 225⟩, ⟨227, 226, 304⟩, ⟨226, 227, 305⟩, ⟨227, 306, 305⟩, ⟨227, 228, 306⟩, ⟨307, 228, 227⟩, ⟨228, 307, 229⟩,
  ⟨228, 229, 306⟩, ⟨305, 306, 229⟩, ⟨305, 229, 230⟩, ⟨230, 229, 307⟩, ⟨238, 346, 345⟩, ⟨345, 346, 264⟩, ⟨403, 345, 264⟩, ⟨405, 403, 264⟩,
  ⟨344, 345, 403⟩, ⟨344, 403, 402⟩, ⟨402, 403, 405⟩, ⟨343, 344, 402⟩, ⟨343, 402, 400⟩, ⟨344, 383, 345⟩, ⟨384, 383, 344⟩, ⟨383, 384, 235⟩,
  ⟨402, 404, 400⟩, ⟨402, 405, 404⟩, ⟨352, 404, 405⟩, ⟨352, 353, 404⟩, ⟨352, 421, 353⟩, ⟨352, 420, 421⟩, ⟨351, 420, 352⟩, ⟨419, 420, 351⟩]
    [
  (225, 304), (227, 307), (230, 305), (235, 383), (238, 346), (264, 405), (304, 227), (305, 225),
  (307, 230), (343, 344), (344, 384), (345, 238), (346, 264), (351, 419), (352, 351), (353, 404),
  (383, 345), (384, 235), (400, 343), (404, 400), (405, 352), (419, 420), (420, 421), (421, 353)]
    (cancelsInternal_of_buckets 3 (by decide +kernel)) (by decide +kernel)

def patch25 : Patch SurvivorLayout.points BandLayout.points :=
  leaf [
  ⟨242, 243, 200⟩, ⟨243, 242, 195⟩, ⟨267, 268, 416⟩, ⟨267, 416, 415⟩, ⟨268, 417, 416⟩, ⟨268, 269, 417⟩, ⟨414, 417, 269⟩, ⟨415, 416, 412⟩,
  ⟨412, 416, 413⟩, ⟨416, 417, 413⟩, ⟨413, 417, 414⟩, ⟨412, 413, 410⟩, ⟨410, 413, 411⟩, ⟨411, 413, 414⟩, ⟨272, 271, 388⟩, ⟨275, 276, 337⟩,
  ⟨275, 337, 338⟩, ⟨276, 277, 337⟩, ⟨277, 278, 337⟩, ⟨278, 329, 337⟩, ⟨337, 329, 328⟩, ⟨353, 354, 401⟩, ⟨353, 418, 354⟩, ⟨353, 421, 418⟩,
  ⟨353, 401, 404⟩, ⟨354, 418, 419⟩, ⟨419, 355, 354⟩, ⟨355, 419, 351⟩, ⟨398, 355, 351⟩, ⟨354, 355, 398⟩, ⟨354, 398, 401⟩, ⟨398, 399, 401⟩]
    [
  (195, 243), (200, 242), (242, 195), (243, 200), (267, 268), (268, 269), (269, 414), (271, 388),
  (272, 271), (275, 276), (276, 277), (277, 278), (278, 329), (328, 337), (329, 328), (337, 338),
  (338, 275), (351, 398), (353, 421), (388, 272), (398, 399), (399, 401), (401, 404), (404, 353),
  (410, 412), (411, 410), (412, 415), (414, 411), (415, 267), (418, 419), (419, 351), (421, 418)]
    (cancelsInternal_of_buckets 3 (by decide +kernel)) (by decide +kernel)

def patch26 : Patch SurvivorLayout.points BandLayout.points :=
  leaf [
  ⟨389, 390, 391⟩, ⟨389, 391, 388⟩, ⟨390, 392, 391⟩, ⟨391, 392, 393⟩, ⟨399, 400, 401⟩, ⟨400, 404, 401⟩]
    [
  (388, 389), (389, 390), (390, 392), (391, 388), (392, 393), (393, 391), (399, 400), (400, 404),
  (401, 399), (404, 401)]
    (cancelsInternal_of_buckets 3 (by decide +kernel)) (by decide +kernel)


end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh
