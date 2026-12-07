import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeGenericTrace
import Submission.Lib.HeckeCuspDisk
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.HeckeCuspDisk
open scoped PowerSeries
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
local instance : CharZero ℂ⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero CuspLaurentField := IsFractionRing.charZero _
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
