import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckePrimeDisk
import Submission.Lib.HeckePrimeIndex
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeChartNormalization
open scoped PowerSeries
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
