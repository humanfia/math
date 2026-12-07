import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData019

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2432 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((6115 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2432
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1804829440171742530109440, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2433 : ∀ c : ℂ, ‖c - (⟨((3669 / 4096) : ℚ), ((6117 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2433
  apply criticalBallCertificate_not_mem (P := ⟨1082897664103045518065664, 1805419735982101235761152, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2434 : ∀ c : ℂ, ‖c - (⟨((3669 / 4096) : ℚ), ((6119 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2434
  apply criticalBallCertificate_not_mem (P := ⟨1082897664103045518065664, 1806010031792459941412864, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2435 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((6117 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2435
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1805419735982101235761152, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2436 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((6119 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2436
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1806010031792459941412864, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2437 : ∀ c : ℂ, ‖c - (⟨((3669 / 4096) : ℚ), ((6121 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2437
  apply criticalBallCertificate_not_mem (P := ⟨1082897664103045518065664, 1806600327602818647064576, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2438 : ∀ c : ℂ, ‖c - (⟨((3671 / 4096) : ℚ), ((6121 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2438
  apply criticalBallCertificate_not_mem (P := ⟨1083487959913404223717376, 1806600327602818647064576, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2439 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((6123 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2439
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1807190623413177352716288, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2440 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((6123 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2440
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1807190623413177352716288, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2441 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((6125 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2441
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1807780919223536058368000, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2442 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((6125 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2442
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1807780919223536058368000, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2443 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((12253 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2443
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1808223641081305087606784, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2444 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((12255 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2444
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1808518788986484440432640, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2445 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((6127 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2445
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1808371215033894764019712, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2446 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((6113 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2446
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1804239144361383824457728, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2447 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((6115 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2447
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1804829440171742530109440, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2448 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((6113 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2448
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1804239144361383824457728, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2449 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((6115 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2449
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1804829440171742530109440, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2450 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((6117 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2450
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1805419735982101235761152, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2451 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((6119 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2451
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1806010031792459941412864, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2452 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((6117 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2452
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1805419735982101235761152, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2453 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((6119 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2453
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1806010031792459941412864, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2454 : ∀ c : ℂ, ‖c - (⟨((3673 / 4096) : ℚ), ((6121 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2454
  apply criticalBallCertificate_not_mem (P := ⟨1084078255723762929369088, 1806600327602818647064576, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2455 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((6123 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2455
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1807190623413177352716288, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2456 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((6123 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2456
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1807190623413177352716288, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2457 : ∀ c : ℂ, ‖c - (⟨((3675 / 4096) : ℚ), ((6121 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2457
  apply criticalBallCertificate_not_mem (P := ⟨1084668551534121635020800, 1806600327602818647064576, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2458 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((6125 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2458
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1807780919223536058368000, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2459 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((6125 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2459
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1807780919223536058368000, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2460 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((6127 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2460
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1808371215033894764019712, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2461 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((6127 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2461
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1808371215033894764019712, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2462 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2462
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2463 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2463
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2464 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2464
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2465 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2465
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2466 : ∀ c : ℂ, ‖c - (⟨((7341 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2466
  apply criticalBallCertificate_not_mem (P := ⟨1083340385960814547304448, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2467 : ∀ c : ℂ, ‖c - (⟨((7343 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2467
  apply criticalBallCertificate_not_mem (P := ⟨1083635533865993900130304, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2468 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2468
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2469 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2469
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2470 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2470
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2471 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2471
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2472 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2472
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2473 : ∀ c : ℂ, ‖c - (⟨((7345 / 8192) : ℚ), ((12263 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2473
  apply criticalBallCertificate_not_mem (P := ⟨1083930681771173252956160, 1809699380607201851736064, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2474 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2474
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2475 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((12263 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2475
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1809699380607201851736064, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2476 : ∀ c : ℂ, ‖c - (⟨((7349 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2476
  apply criticalBallCertificate_not_mem (P := ⟨1084520977581531958607872, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2477 : ∀ c : ℂ, ‖c - (⟨((7349 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2477
  apply criticalBallCertificate_not_mem (P := ⟨1084520977581531958607872, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2478 : ∀ c : ℂ, ‖c - (⟨((7351 / 8192) : ℚ), ((12257 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2478
  apply criticalBallCertificate_not_mem (P := ⟨1084816125486711311433728, 1808813936891663793258496, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2479 : ∀ c : ℂ, ‖c - (⟨((7351 / 8192) : ℚ), ((12259 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2479
  apply criticalBallCertificate_not_mem (P := ⟨1084816125486711311433728, 1809109084796843146084352, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2480 : ∀ c : ℂ, ‖c - (⟨((7349 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2480
  apply criticalBallCertificate_not_mem (P := ⟨1084520977581531958607872, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2481 : ∀ c : ℂ, ‖c - (⟨((7349 / 8192) : ℚ), ((12263 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2481
  apply criticalBallCertificate_not_mem (P := ⟨1084520977581531958607872, 1809699380607201851736064, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2482 : ∀ c : ℂ, ‖c - (⟨((7351 / 8192) : ℚ), ((12261 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2482
  apply criticalBallCertificate_not_mem (P := ⟨1084816125486711311433728, 1809404232702022498910208, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2483 : ∀ c : ℂ, ‖c - (⟨((7351 / 8192) : ℚ), ((12263 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2483
  apply criticalBallCertificate_not_mem (P := ⟨1084816125486711311433728, 1809699380607201851736064, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2484 : ∀ c : ℂ, ‖c - (⟨((14689 / 16384) : ℚ), ((12265 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2484
  apply criticalBallCertificate_not_mem (P := ⟨1083856894794878414749696, 1809994528512381204561920, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2485 : ∀ c : ℂ, ‖c - (⟨((14691 / 16384) : ℚ), ((12265 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2485
  apply criticalBallCertificate_not_mem (P := ⟨1084004468747468091162624, 1809994528512381204561920, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2486 : ∀ c : ℂ, ‖c - (⟨((14689 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2486
  apply criticalBallCertificate_not_mem (P := ⟨1083856894794878414749696, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2487 : ∀ c : ℂ, ‖c - (⟨((14691 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2487
  apply criticalBallCertificate_not_mem (P := ⟨1084004468747468091162624, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2488 : ∀ c : ℂ, ‖c - (⟨((7347 / 8192) : ℚ), ((12265 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2488
  apply criticalBallCertificate_not_mem (P := ⟨1084225829676352605782016, 1809994528512381204561920, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2489 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2489
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2490 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2490
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2491 : ∀ c : ℂ, ‖c - (⟨((14689 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2491
  apply criticalBallCertificate_not_mem (P := ⟨1083856894794878414749696, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2492 : ∀ c : ℂ, ‖c - (⟨((14689 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2492
  apply criticalBallCertificate_not_mem (P := ⟨1083856894794878414749696, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2493 : ∀ c : ℂ, ‖c - (⟨((14691 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2493
  apply criticalBallCertificate_not_mem (P := ⟨1084004468747468091162624, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2494 : ∀ c : ℂ, ‖c - (⟨((14691 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2494
  apply criticalBallCertificate_not_mem (P := ⟨1084004468747468091162624, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2495 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2495
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2496 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2496
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2497 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2497
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2498 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2498
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2499 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24541 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2499
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1810806185251624424833024, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2500 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24543 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2500
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1810953759204214101245952, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2501 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((24541 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2501
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1810806185251624424833024, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2502 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((24543 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2502
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1810953759204214101245952, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2503 : ∀ c : ℂ, ‖c - (⟨((7349 / 8192) : ℚ), ((12265 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2503
  apply criticalBallCertificate_not_mem (P := ⟨1084520977581531958607872, 1809994528512381204561920, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2504 : ∀ c : ℂ, ‖c - (⟨((14697 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2504
  apply criticalBallCertificate_not_mem (P := ⟨1084447190605237120401408, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2505 : ∀ c : ℂ, ‖c - (⟨((14699 / 16384) : ℚ), ((12267 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2505
  apply criticalBallCertificate_not_mem (P := ⟨1084594764557826796814336, 1810289676417560557387776, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2506 : ∀ c : ℂ, ‖c - (⟨((7351 / 8192) : ℚ), ((12265 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2506
  apply criticalBallCertificate_not_mem (P := ⟨1084816125486711311433728, 1809994528512381204561920, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2507 : ∀ c : ℂ, ‖c - (⟨((14697 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2507
  apply criticalBallCertificate_not_mem (P := ⟨1084447190605237120401408, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2508 : ∀ c : ℂ, ‖c - (⟨((14697 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2508
  apply criticalBallCertificate_not_mem (P := ⟨1084447190605237120401408, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2509 : ∀ c : ℂ, ‖c - (⟨((14699 / 16384) : ℚ), ((24537 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2509
  apply criticalBallCertificate_not_mem (P := ⟨1084594764557826796814336, 1810511037346445072007168, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2510 : ∀ c : ℂ, ‖c - (⟨((14699 / 16384) : ℚ), ((24539 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2510
  apply criticalBallCertificate_not_mem (P := ⟨1084594764557826796814336, 1810658611299034748420096, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2511 : ∀ c : ℂ, ‖c - (⟨((14697 / 16384) : ℚ), ((24541 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2511
  apply criticalBallCertificate_not_mem (P := ⟨1084447190605237120401408, 1810806185251624424833024, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2512 : ∀ c : ℂ, ‖c - (⟨((14697 / 16384) : ℚ), ((24543 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2512
  apply criticalBallCertificate_not_mem (P := ⟨1084447190605237120401408, 1810953759204214101245952, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2513 : ∀ c : ℂ, ‖c - (⟨((14699 / 16384) : ℚ), ((24541 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2513
  apply criticalBallCertificate_not_mem (P := ⟨1084594764557826796814336, 1810806185251624424833024, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2514 : ∀ c : ℂ, ‖c - (⟨((14699 / 16384) : ℚ), ((24543 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2514
  apply criticalBallCertificate_not_mem (P := ⟨1084594764557826796814336, 1810953759204214101245952, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2515 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24545 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2515
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1811101333156803777658880, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2516 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24547 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2516
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1811248907109393454071808, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2517 : ∀ c : ℂ, ‖c - (⟨((14695 / 16384) : ℚ), ((24545 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2517
  apply criticalBallCertificate_not_mem (P := ⟨1084299616652647443988480, 1811101333156803777658880, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2518 : ∀ c : ℂ, ‖c - (⟨((29389 / 32768) : ℚ), ((24547 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2518
  apply criticalBallCertificate_not_mem (P := ⟨1084262723164500024885248, 1811248907109393454071808, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2519 : ∀ c : ℂ, ‖c - (⟨((29391 / 32768) : ℚ), ((24547 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2519
  apply criticalBallCertificate_not_mem (P := ⟨1084336510140794863091712, 1811248907109393454071808, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2520 : ∀ c : ℂ, ‖c - (⟨((14693 / 16384) : ℚ), ((24549 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2520
  apply criticalBallCertificate_not_mem (P := ⟨1084152042700057767575552, 1811396481061983130484736, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2521 : ∀ c : ℂ, ‖c - (⟨((29389 / 32768) : ℚ), ((24549 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2521
  apply criticalBallCertificate_not_mem (P := ⟨1084262723164500024885248, 1811396481061983130484736, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2522 : ∀ c : ℂ, ‖c - (⟨((29391 / 32768) : ℚ), ((24549 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2522
  apply criticalBallCertificate_not_mem (P := ⟨1084336510140794863091712, 1811396481061983130484736, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2523 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((24545 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2523
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811101333156803777658880, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2524 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((24545 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2524
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811101333156803777658880, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2525 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((24547 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2525
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811248907109393454071808, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2526 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((24547 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2526
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811248907109393454071808, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2527 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((24549 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2527
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811396481061983130484736, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2528 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49097 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2528
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811359587573835711381504, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2529 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49099 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2529
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811433374550130549587968, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2530 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49101 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2530
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811507161526425387794432, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2531 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49103 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2531
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811580948502720226000896, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2532 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49101 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2532
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811507161526425387794432, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2533 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49103 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2533
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811580948502720226000896, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2534 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49097 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2534
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811359587573835711381504, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2535 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49099 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2535
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811433374550130549587968, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2536 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49097 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2536
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811359587573835711381504, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2537 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49099 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2537
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811433374550130549587968, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2538 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49101 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2538
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811507161526425387794432, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2539 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49103 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2539
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811580948502720226000896, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2540 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49101 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2540
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811507161526425387794432, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2541 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49103 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2541
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811580948502720226000896, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2542 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49105 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2542
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811654735479015064207360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2543 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49107 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2543
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811728522455309902413824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2544 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49105 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2544
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811654735479015064207360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2545 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49107 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2545
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811728522455309902413824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2546 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49109 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2546
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811802309431604740620288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2547 : ∀ c : ℂ, ‖c - (⟨((29393 / 32768) : ℚ), ((49111 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2547
  apply criticalBallCertificate_not_mem (P := ⟨1084410297117089701298176, 1811876096407899578826752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2548 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49109 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2548
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811802309431604740620288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2549 : ∀ c : ℂ, ‖c - (⟨((29395 / 32768) : ℚ), ((49111 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2549
  apply criticalBallCertificate_not_mem (P := ⟨1084484084093384539504640, 1811876096407899578826752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2550 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49105 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2550
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811654735479015064207360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2551 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49107 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2551
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811728522455309902413824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2552 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49105 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2552
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811654735479015064207360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2553 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49107 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2553
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811728522455309902413824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2554 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49109 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2554
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811802309431604740620288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2555 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49111 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2555
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811876096407899578826752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2556 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49109 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2556
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811802309431604740620288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2557 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49111 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2557
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811876096407899578826752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2558 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49113 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2558
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1811949883384194417033216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2559 : ∀ c : ℂ, ‖c - (⟨((29397 / 32768) : ℚ), ((49115 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2559
  apply criticalBallCertificate_not_mem (P := ⟨1084557871069679377711104, 1812023670360489255239680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
