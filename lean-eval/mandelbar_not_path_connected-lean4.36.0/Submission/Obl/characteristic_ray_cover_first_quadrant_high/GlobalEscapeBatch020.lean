import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData020

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2560 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49113 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2560
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1811949883384194417033216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2561 : ∀ c : ℂ, ‖c - (⟨((29399 / 32768) : ℚ), ((49115 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2561
  apply criticalBallCertificate_not_mem (P := ⟨1084631658045974215917568, 1812023670360489255239680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2562 : ∀ c : ℂ, ‖c - (⟨((58797 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2562
  apply criticalBallCertificate_not_mem (P := ⟨1084613211301900506365952, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2563 : ∀ c : ℂ, ‖c - (⟨((58799 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2563
  apply criticalBallCertificate_not_mem (P := ⟨1084650104790047925469184, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2564 : ∀ c : ℂ, ‖c - (⟨((29401 / 32768) : ℚ), ((49109 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2564
  apply criticalBallCertificate_not_mem (P := ⟨1084705445022269054124032, 1811802309431604740620288, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2565 : ∀ c : ℂ, ‖c - (⟨((29401 / 32768) : ℚ), ((49111 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2565
  apply criticalBallCertificate_not_mem (P := ⟨1084705445022269054124032, 1811876096407899578826752, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2566 : ∀ c : ℂ, ‖c - (⟨((29401 / 32768) : ℚ), ((49113 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2566
  apply criticalBallCertificate_not_mem (P := ⟨1084705445022269054124032, 1811949883384194417033216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2567 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((49115 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2567
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812023670360489255239680, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2568 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((49115 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2568
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812023670360489255239680, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2569 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2569
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2570 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2570
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2571 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((98237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2571
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812152797569005222100992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2572 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((98239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2572
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812189691057152641204224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2573 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((98237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2573
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812152797569005222100992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2574 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((98239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2574
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812189691057152641204224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2575 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2575
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2576 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((49117 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2576
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812097457336784093446144, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2577 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2577
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812152797569005222100992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2578 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2578
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812189691057152641204224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2579 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98237 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2579
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812152797569005222100992, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2580 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98239 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2580
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812189691057152641204224, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2581 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2581
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2582 : ∀ c : ℂ, ‖c - (⟨((58801 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2582
  apply criticalBallCertificate_not_mem (P := ⟨1084686998278195344572416, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2583 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2583
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2584 : ∀ c : ℂ, ‖c - (⟨((58803 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2584
  apply criticalBallCertificate_not_mem (P := ⟨1084723891766342763675648, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2585 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2585
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2586 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2586
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2587 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2587
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2588 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2588
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2589 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98245 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2589
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812300371521594898513920, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2590 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2590
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812337265009742317617152, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2591 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98245 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2591
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812300371521594898513920, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2592 : ∀ c : ℂ, ‖c - (⟨((58807 / 65536) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2592
  apply criticalBallCertificate_not_mem (P := ⟨1084797678742637601882112, 1812337265009742317617152, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2593 : ∀ c : ℂ, ‖c - (⟨((58805 / 65536) : ℚ), ((98249 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2593
  apply criticalBallCertificate_not_mem (P := ⟨1084760785254490182778880, 1812374158497889736720384, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2594 : ∀ c : ℂ, ‖c - (⟨((117613 / 131072) : ℚ), ((98249 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2594
  apply criticalBallCertificate_not_mem (P := ⟨1084788455370600747106304, 1812374158497889736720384, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2595 : ∀ c : ℂ, ‖c - (⟨((117615 / 131072) : ℚ), ((98249 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2595
  apply criticalBallCertificate_not_mem (P := ⟨1084806902114674456657920, 1812374158497889736720384, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2596 : ∀ c : ℂ, ‖c - (⟨((58809 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2596
  apply criticalBallCertificate_not_mem (P := ⟨1084834572230785020985344, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2597 : ∀ c : ℂ, ‖c - (⟨((58809 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2597
  apply criticalBallCertificate_not_mem (P := ⟨1084834572230785020985344, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2598 : ∀ c : ℂ, ‖c - (⟨((58811 / 65536) : ℚ), ((98241 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2598
  apply criticalBallCertificate_not_mem (P := ⟨1084871465718932440088576, 1812226584545300060307456, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2599 : ∀ c : ℂ, ‖c - (⟨((58811 / 65536) : ℚ), ((98243 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2599
  apply criticalBallCertificate_not_mem (P := ⟨1084871465718932440088576, 1812263478033447479410688, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2600 : ∀ c : ℂ, ‖c - (⟨((58809 / 65536) : ℚ), ((98245 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2600
  apply criticalBallCertificate_not_mem (P := ⟨1084834572230785020985344, 1812300371521594898513920, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2601 : ∀ c : ℂ, ‖c - (⟨((117617 / 131072) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2601
  apply criticalBallCertificate_not_mem (P := ⟨1084825348858748166209536, 1812337265009742317617152, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2602 : ∀ c : ℂ, ‖c - (⟨((117619 / 131072) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2602
  apply criticalBallCertificate_not_mem (P := ⟨1084843795602821875761152, 1812337265009742317617152, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2603 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2603
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812337265009742317617152, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2604 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((98247 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2604
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812337265009742317617152, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2605 : ∀ c : ℂ, ‖c - (⟨((117617 / 131072) : ℚ), ((98249 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2605
  apply criticalBallCertificate_not_mem (P := ⟨1084825348858748166209536, 1812374158497889736720384, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2606 : ∀ c : ℂ, ‖c - (⟨((117619 / 131072) : ℚ), ((98249 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2606
  apply criticalBallCertificate_not_mem (P := ⟨1084843795602821875761152, 1812374158497889736720384, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2607 : ∀ c : ℂ, ‖c - (⟨((117617 / 131072) : ℚ), ((98251 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2607
  apply criticalBallCertificate_not_mem (P := ⟨1084825348858748166209536, 1812411051986037155823616, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2608 : ∀ c : ℂ, ‖c - (⟨((117619 / 131072) : ℚ), ((196501 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2608
  apply criticalBallCertificate_not_mem (P := ⟨1084843795602821875761152, 1812401828614000301047808, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2609 : ∀ c : ℂ, ‖c - (⟨((117619 / 131072) : ℚ), ((196503 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2609
  apply criticalBallCertificate_not_mem (P := ⟨1084843795602821875761152, 1812420275358074010599424, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2610 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196497 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2610
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812364935125852881944576, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2611 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196499 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2611
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812383381869926591496192, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2612 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196497 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2612
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812364935125852881944576, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2613 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196499 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2613
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812383381869926591496192, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2614 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196501 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2614
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812401828614000301047808, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2615 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196503 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2615
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812420275358074010599424, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2616 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196501 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2616
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812401828614000301047808, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2617 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196503 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2617
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812420275358074010599424, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2618 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196505 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2618
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812438722102147720151040, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2619 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2619
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812457168846221429702656, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2620 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196505 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2620
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812438722102147720151040, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2621 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2621
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812457168846221429702656, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2622 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2622
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812475615590295139254272, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2623 : ∀ c : ℂ, ‖c - (⟨((117621 / 131072) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2623
  apply criticalBallCertificate_not_mem (P := ⟨1084862242346895585312768, 1812494062334368848805888, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2624 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2624
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812475615590295139254272, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2625 : ∀ c : ℂ, ‖c - (⟨((117623 / 131072) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2625
  apply criticalBallCertificate_not_mem (P := ⟨1084880689090969294864384, 1812494062334368848805888, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2626 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196501 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2626
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812401828614000301047808, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2627 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196503 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2627
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812420275358074010599424, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2628 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196505 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2628
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812438722102147720151040, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2629 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2629
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812457168846221429702656, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2630 : ∀ c : ℂ, ‖c - (⟨((235253 / 262144) : ℚ), ((196505 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2630
  apply criticalBallCertificate_not_mem (P := ⟨1084912970893098286579712, 1812438722102147720151040, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2631 : ∀ c : ℂ, ‖c - (⟨((235255 / 262144) : ℚ), ((196505 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2631
  apply criticalBallCertificate_not_mem (P := ⟨1084922194265135141355520, 1812438722102147720151040, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2632 : ∀ c : ℂ, ‖c - (⟨((117627 / 131072) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2632
  apply criticalBallCertificate_not_mem (P := ⟨1084917582579116713967616, 1812457168846221429702656, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2633 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2633
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812475615590295139254272, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2634 : ∀ c : ℂ, ‖c - (⟨((117625 / 131072) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2634
  apply criticalBallCertificate_not_mem (P := ⟨1084899135835043004416000, 1812494062334368848805888, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2635 : ∀ c : ℂ, ‖c - (⟨((117627 / 131072) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2635
  apply criticalBallCertificate_not_mem (P := ⟨1084917582579116713967616, 1812475615590295139254272, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2636 : ∀ c : ℂ, ‖c - (⟨((117627 / 131072) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2636
  apply criticalBallCertificate_not_mem (P := ⟨1084917582579116713967616, 1812494062334368848805888, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2637 : ∀ c : ℂ, ‖c - (⟨((235257 / 262144) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2637
  apply criticalBallCertificate_not_mem (P := ⟨1084931417637171996131328, 1812457168846221429702656, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2638 : ∀ c : ℂ, ‖c - (⟨((235259 / 262144) : ℚ), ((196507 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2638
  apply criticalBallCertificate_not_mem (P := ⟨1084940641009208850907136, 1812457168846221429702656, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2639 : ∀ c : ℂ, ‖c - (⟨((235257 / 262144) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2639
  apply criticalBallCertificate_not_mem (P := ⟨1084931417637171996131328, 1812475615590295139254272, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2640 : ∀ c : ℂ, ‖c - (⟨((235259 / 262144) : ℚ), ((196509 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2640
  apply criticalBallCertificate_not_mem (P := ⟨1084940641009208850907136, 1812475615590295139254272, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2641 : ∀ c : ℂ, ‖c - (⟨((235257 / 262144) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2641
  apply criticalBallCertificate_not_mem (P := ⟨1084931417637171996131328, 1812494062334368848805888, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2642 : ∀ c : ℂ, ‖c - (⟨((235259 / 262144) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2642
  apply criticalBallCertificate_not_mem (P := ⟨1084940641009208850907136, 1812494062334368848805888, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2643 : ∀ c : ℂ, ‖c - (⟨((235261 / 262144) : ℚ), ((196511 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2643
  apply criticalBallCertificate_not_mem (P := ⟨1084949864381245705682944, 1812494062334368848805888, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2644 : ∀ c : ℂ, ‖c - (⟨((921 / 1024) : ℚ), ((1521 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2644
  apply criticalBallCertificate_not_mem (P := ⟨1087324882680735810453504, 1795679855111182592507904, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2645 : ∀ c : ℂ, ‖c - (⟨((923 / 1024) : ℚ), ((1521 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2645
  apply criticalBallCertificate_not_mem (P := ⟨1089686065922170633060352, 1795679855111182592507904, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2646 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((369 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2646
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1742553232178899083853824, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2647 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((371 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2647
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1751997965144638374281216, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2648 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((185 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2648
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1747275598661768729067520, 10559532470363122838505⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2649 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2649
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1761442698110377664708608, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2650 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((375 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2650
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1770887431076116955136000, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2651 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((373 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2651
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1761442698110377664708608, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2652 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((375 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2652
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1770887431076116955136000, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2653 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((185 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2653
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 1747275598661768729067520, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2654 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((187 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2654
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 1766165064593247309922304, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2655 : ∀ c : ℂ, ‖c - (⟨((465 / 512) : ℚ), ((753 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2655
  apply criticalBallCertificate_not_mem (P := ⟨1097950207267192512184320, 1777970980800421422956544, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2656 : ∀ c : ℂ, ‖c - (⟨((465 / 512) : ℚ), ((755 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2656
  apply criticalBallCertificate_not_mem (P := ⟨1097950207267192512184320, 1782693347283291068170240, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2657 : ∀ c : ℂ, ‖c - (⟨((467 / 512) : ℚ), ((377 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2657
  apply criticalBallCertificate_not_mem (P := ⟨1102672573750062157398016, 1780332164041856245563392, 5279766235181561419253⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2658 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((377 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2658
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1780332164041856245563392, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2659 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((379 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2659
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1789776897007595535990784, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2660 : ∀ c : ℂ, ‖c - (⟨((235 / 256) : ℚ), ((381 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2660
  apply criticalBallCertificate_not_mem (P := ⟨1109756123474366625218560, 1799221629973334826418176, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2661 : ∀ c : ℂ, ‖c - (⟨((119 / 128) : ℚ), ((189 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2661
  apply criticalBallCertificate_not_mem (P := ⟨1123923222922975560859648, 1785054530524725890777088, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2662 : ∀ c : ℂ, ‖c - (⟨((61 / 64) : ℚ), ((89 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2662
  apply criticalBallCertificate_not_mem (P := ⟨1152257421820193432141824, 1681162467901593696075776, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2663 : ∀ c : ℂ, ‖c - (⟨((61 / 64) : ℚ), ((91 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2663
  apply criticalBallCertificate_not_mem (P := ⟨1152257421820193432141824, 1718941399764550857785344, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2664 : ∀ c : ℂ, ‖c - (⟨((63 / 64) : ℚ), ((89 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2664
  apply criticalBallCertificate_not_mem (P := ⟨1190036353683150593851392, 1681162467901593696075776, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2665 : ∀ c : ℂ, ‖c - (⟨((63 / 64) : ℚ), ((91 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2665
  apply criticalBallCertificate_not_mem (P := ⟨1190036353683150593851392, 1718941399764550857785344, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2666 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((93 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2666
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, 1756720331627508019494912, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2667 : ∀ c : ℂ, ‖c - (⟨((123 / 128) : ℚ), ((93 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2667
  apply criticalBallCertificate_not_mem (P := ⟨1161702154785932722569216, 1756720331627508019494912, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2668 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((189 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2668
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, 1785054530524725890777088, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2669 : ∀ c : ℂ, ‖c - (⟨((121 / 128) : ℚ), ((191 / 128) : ℚ)⟩ : ℂ)‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2669
  apply criticalBallCertificate_not_mem (P := ⟨1142812688854454141714432, 1803943996456204471631872, 13356869453140768985447⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2670 : ∀ c : ℂ, ‖c - (⟨((123 / 128) : ℚ), ((95 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2670
  apply criticalBallCertificate_not_mem (P := ⟨1161702154785932722569216, 1794499263490465181204480, 21119064940726245677008⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2671 : ∀ c : ℂ, ‖c - (⟨((63 / 64) : ℚ), ((93 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2671
  apply criticalBallCertificate_not_mem (P := ⟨1190036353683150593851392, 1756720331627508019494912, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2672 : ∀ c : ℂ, ‖c - (⟨((63 / 64) : ℚ), ((95 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2672
  apply criticalBallCertificate_not_mem (P := ⟨1190036353683150593851392, 1794499263490465181204480, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2673 : ∀ c : ℂ, ‖c - (⟨((17 / 32) : ℚ), ((25 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2673
  apply criticalBallCertificate_not_mem (P := ⟨642241841670271749062656, 1888946593147858085478400, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2674 : ∀ c : ℂ, ‖c - (⟨((19 / 32) : ℚ), ((49 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2674
  apply criticalBallCertificate_not_mem (P := ⟨717799705396186072481792, 1851167661284900923768832, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2675 : ∀ c : ℂ, ‖c - (⟨((19 / 32) : ℚ), ((51 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2675
  apply criticalBallCertificate_not_mem (P := ⟨717799705396186072481792, 1926725525010815247187968, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2676 : ∀ c : ℂ, ‖c - (⟨((9 / 16) : ℚ), ((27 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2676
  apply criticalBallCertificate_not_mem (P := ⟨680020773533228910772224, 2040062320599686732316672, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2677 : ∀ c : ℂ, ‖c - (⟨((9 / 16) : ℚ), ((15 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((168952519525809965416053 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2677
  apply criticalBallCertificate_not_mem (P := ⟨680020773533228910772224, 2266735911777429702574080, 168952519525809965416053⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2678 : ∀ c : ℂ, ‖c - (⟨((11 / 16) : ℚ), ((29 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2678
  apply criticalBallCertificate_not_mem (P := ⟨831136500985057557610496, 2191178048051515379154944, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2679 : ∀ c : ℂ, ‖c - (⟨((11 / 16) : ℚ), ((31 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2679
  apply criticalBallCertificate_not_mem (P := ⟨831136500985057557610496, 2342293775503344025993216, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2680 : ∀ c : ℂ, ‖c - (⟨((53 / 64) : ℚ), ((103 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2680
  apply criticalBallCertificate_not_mem (P := ⟨1001141694368364785303552, 1945614990942293828042752, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2681 : ∀ c : ℂ, ‖c - (⟨((25 / 32) : ℚ), ((55 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2681
  apply criticalBallCertificate_not_mem (P := ⟨944473296573929042739200, 2077841252462643894026240, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2682 : ∀ c : ℂ, ‖c - (⟨((53 / 64) : ℚ), ((105 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2682
  apply criticalBallCertificate_not_mem (P := ⟨1001141694368364785303552, 1983393922805250989752320, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2683 : ∀ c : ℂ, ‖c - (⟨((53 / 64) : ℚ), ((107 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2683
  apply criticalBallCertificate_not_mem (P := ⟨1001141694368364785303552, 2021172854668208151461888, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2684 : ∀ c : ℂ, ‖c - (⟨((55 / 64) : ℚ), ((107 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2684
  apply criticalBallCertificate_not_mem (P := ⟨1038920626231321947013120, 2021172854668208151461888, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2685 : ∀ c : ℂ, ‖c - (⟨((53 / 64) : ℚ), ((55 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2685
  apply criticalBallCertificate_not_mem (P := ⟨1001141694368364785303552, 2077841252462643894026240, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2686 : ∀ c : ℂ, ‖c - (⟨((55 / 64) : ℚ), ((55 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2686
  apply criticalBallCertificate_not_mem (P := ⟨1038920626231321947013120, 2077841252462643894026240, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2687 : ∀ c : ℂ, ‖c - (⟨((233 / 256) : ℚ), ((415 / 256) : ℚ)⟩ : ℂ)‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2687
  apply criticalBallCertificate_not_mem (P := ⟨1100311390508627334791168, 1959782090390902763683840, 6678434726570384492724⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
