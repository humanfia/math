import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox5677 (h : ∀ c : ℂ, ‖c - (⟨(9 / 8), (1 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (5 / 4), 0, (1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 8), (1 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5678 (h : ∀ c : ℂ, ‖c - (⟨(9 / 8), (3 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (5 / 4), (1 / 4), (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 8), (3 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5679 (h : ∀ c : ℂ, ‖c - (⟨(11 / 8), (1 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((337905039051619930832105 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (3 / 2), 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 8), (1 / 4), (337905039051619930832105 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5680 (h : ∀ c : ℂ, ‖c - (⟨(9 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨1, (5 / 4), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(9 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5681 (h : IntegerParameterRepelling ⟨1125000000000, 875000000000, 180312229206⟩) : (⟨1, (5 / 4), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5682 (h : ∀ c : ℂ, ‖c - (⟨(11 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (3 / 2), (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 8), (5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5683 (h : ∀ c : ℂ, ‖c - (⟨(11 / 8), (7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(5 / 4), (3 / 2), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(11 / 8), (7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5684 (h : ∀ c : ℂ, ‖c - (⟨(7 / 4), (1 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 2), 2, 0, (1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 4), (1 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5685 (h : ∀ c : ℂ, ‖c - (⟨(7 / 4), (3 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(3 / 2), 2, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7 / 4), (3 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
