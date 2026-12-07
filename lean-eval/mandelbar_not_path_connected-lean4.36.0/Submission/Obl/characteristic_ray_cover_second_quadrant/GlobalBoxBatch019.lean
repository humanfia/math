import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch018

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2432 (h : IntegerParameterRepelling ⟨-187500000000, 562500000000, 90156114605⟩) : (⟨(-1 / 4), (-1 / 8), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2433 (h : ∀ c : ℂ, ‖c - (⟨(-7 / 32), (11 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), (-3 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7 / 32), (11 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2434 (h : ∀ c : ℂ, ‖c - (⟨(-5 / 32), (11 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 16), (-1 / 8), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-5 / 32), (11 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2435 (h : IntegerParameterRepelling ⟨-93750000000, 531250000000, 45078057304⟩) : (⟨(-1 / 8), (-1 / 16), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2436 (h : IntegerParameterRepelling ⟨-93750000000, 593750000000, 45078057304⟩) : (⟨(-1 / 8), (-1 / 16), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2437 (h : IntegerParameterRepelling ⟨-31250000000, 531250000000, 45078057304⟩) : (⟨(-1 / 16), 0, (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2438 (h : IntegerParameterRepelling ⟨-31250000000, 593750000000, 45078057304⟩) : (⟨(-1 / 16), 0, (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2439 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 32), (21 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 8), (-1 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 32), (21 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2440 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 32), (23 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 8), (-1 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 32), (23 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2441 (h : IntegerParameterRepelling ⟨-31250000000, 656250000000, 45078057304⟩) : (⟨(-1 / 16), 0, (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2442 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 32), (23 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 16), 0, (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 32), (23 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2443 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 16), (13 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), (-1 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 16), (13 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2444 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 16), (15 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), (-1 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 16), (15 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2445 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 32), (13 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 8), (-1 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 32), (13 / 16), (84476259762904982708027 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2446 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 32), (25 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 16), 0, (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 32), (25 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2447 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 32), (27 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 16), 0, (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 32), (27 / 32), (53427477812563075941785 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2448 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 16), (15 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 8), 0, (7 / 8), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 16), (15 / 16), (106854955625126151883569 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2449 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 4), (5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨-1, (-1 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 4), (5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2450 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 4), (7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨-1, (-1 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 4), (7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2451 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), (-1 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2452 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), (-1 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2453 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), 0, 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 8), (9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2454 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), 0, (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 8), (11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2455 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 4), (7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), 0, (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 4), (7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
