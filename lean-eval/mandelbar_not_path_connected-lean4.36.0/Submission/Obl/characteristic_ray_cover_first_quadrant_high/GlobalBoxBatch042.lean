import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox5376 (h : ∀ c : ℂ, ‖c - (⟨(959 / 1024), (1675 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(479 / 512), (15 / 16), (837 / 512), (419 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(959 / 1024), (1675 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5377 (h : ∀ c : ℂ, ‖c - (⟨(957 / 1024), (1677 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 256), (479 / 512), (419 / 256), (839 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(957 / 1024), (1677 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5378 (h : ∀ c : ℂ, ‖c - (⟨(957 / 1024), (1679 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 256), (479 / 512), (839 / 512), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(957 / 1024), (1679 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5379 (h : ∀ c : ℂ, ‖c - (⟨(959 / 1024), (1677 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(479 / 512), (15 / 16), (419 / 256), (839 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(959 / 1024), (1677 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5380 (h : ∀ c : ℂ, ‖c - (⟨(959 / 1024), (1679 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(479 / 512), (15 / 16), (839 / 512), (105 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(959 / 1024), (1679 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5381 (h : ∀ c : ℂ, ‖c - (⟨(473 / 512), (421 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (237 / 256), (105 / 64), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(473 / 512), (421 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5382 (h : ∀ c : ℂ, ‖c - (⟨(475 / 512), (841 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 256), (119 / 128), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 512), (841 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5383 (h : ∀ c : ℂ, ‖c - (⟨(475 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(237 / 256), (119 / 128), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(475 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5384 (h : ∀ c : ℂ, ‖c - (⟨(237 / 256), (423 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (119 / 128), (211 / 128), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(237 / 256), (423 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5385 (h : ∀ c : ℂ, ‖c - (⟨(477 / 512), (841 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 128), (239 / 256), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 512), (841 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5386 (h : ∀ c : ℂ, ‖c - (⟨(477 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 128), (239 / 256), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5387 (h : IntegerParameterRepelling ⟨935546875000, 1642578125000, 2817378585⟩) : (⟨(239 / 256), (15 / 16), (105 / 64), (421 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5388 (h : ∀ c : ℂ, ‖c - (⟨(479 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 256), (15 / 16), (421 / 256), (211 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 512), (843 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5389 (h : ∀ c : ℂ, ‖c - (⟨(477 / 512), (845 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 128), (239 / 256), (211 / 128), (423 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 512), (845 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5390 (h : ∀ c : ℂ, ‖c - (⟨(477 / 512), (847 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 128), (239 / 256), (423 / 256), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(477 / 512), (847 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5391 (h : ∀ c : ℂ, ‖c - (⟨(479 / 512), (845 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 256), (15 / 16), (211 / 128), (423 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 512), (845 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5392 (h : ∀ c : ℂ, ‖c - (⟨(479 / 512), (847 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(239 / 256), (15 / 16), (423 / 256), (53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(479 / 512), (847 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5393 (h : ∀ c : ℂ, ‖c - (⟨(233 / 256), (213 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (117 / 128), (53 / 32), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(233 / 256), (213 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5394 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (425 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (425 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5395 (h : ∀ c : ℂ, ‖c - (⟨(235 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(117 / 128), (59 / 64), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(235 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5396 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (215 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (215 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5397 (h : ∀ c : ℂ, ‖c - (⟨(237 / 256), (425 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (119 / 128), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(237 / 256), (425 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5398 (h : ∀ c : ℂ, ‖c - (⟨(237 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (119 / 128), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(237 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5399 (h : IntegerParameterRepelling ⟨933593750000, 1660156250000, 5634757166⟩) : (⟨(119 / 128), (15 / 16), (53 / 32), (213 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5400 (h : ∀ c : ℂ, ‖c - (⟨(239 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(119 / 128), (15 / 16), (213 / 128), (107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(239 / 256), (427 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5401 (h : IntegerParameterRepelling ⟨929687500000, 1679687500000, 11269514329⟩) : (⟨(59 / 64), (15 / 16), (107 / 64), (27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5402 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (109 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (27 / 16), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (109 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5403 (h : ∀ c : ℂ, ‖c - (⟨(57 / 64), (111 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7 / 8), (29 / 32), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(57 / 64), (111 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5404 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (27 / 16), (109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5405 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (109 / 64), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5406 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (27 / 16), (109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (217 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5407 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (109 / 64), (55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (219 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5408 (h : ∀ c : ℂ, ‖c - (⟨(117 / 128), (111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(29 / 32), (59 / 64), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(117 / 128), (111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5409 (h : ∀ c : ℂ, ‖c - (⟨(119 / 128), (111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(59 / 64), (15 / 16), (55 / 32), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(119 / 128), (111 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5410 (h : IntegerParameterRepelling ⟨938476562500, 1625976562500, 1408689294⟩) : (⟨(15 / 16), (481 / 512), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5411 (h : IntegerParameterRepelling ⟨937988281250, 1627441406250, 704344649⟩) : (⟨(15 / 16), (961 / 1024), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5412 (h : IntegerParameterRepelling ⟨937988281250, 1628417968750, 704344649⟩) : (⟨(15 / 16), (961 / 1024), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5413 (h : IntegerParameterRepelling ⟨938964843750, 1627441406250, 704344649⟩) : (⟨(961 / 1024), (481 / 512), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5414 (h : IntegerParameterRepelling ⟨938964843750, 1628417968750, 704344649⟩) : (⟨(961 / 1024), (481 / 512), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5415 (h : IntegerParameterRepelling ⟨940429687500, 1625976562500, 1408689294⟩) : (⟨(481 / 512), (241 / 256), (13 / 8), (833 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5416 (h : IntegerParameterRepelling ⟨939941406250, 1627441406250, 704344649⟩) : (⟨(481 / 512), (963 / 1024), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5417 (h : IntegerParameterRepelling ⟨939941406250, 1628417968750, 704344649⟩) : (⟨(481 / 512), (963 / 1024), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5418 (h : IntegerParameterRepelling ⟨940917968750, 1627441406250, 704344649⟩) : (⟨(963 / 1024), (241 / 256), (833 / 512), (1667 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5419 (h : IntegerParameterRepelling ⟨940917968750, 1628417968750, 704344649⟩) : (⟨(963 / 1024), (241 / 256), (1667 / 1024), (417 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5420 (h : ∀ c : ℂ, ‖c - (⟨(3841 / 4096), (6673 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (1921 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3841 / 4096), (6673 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5421 (h : ∀ c : ℂ, ‖c - (⟨(3841 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (1921 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3841 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5422 (h : ∀ c : ℂ, ‖c - (⟨(3843 / 4096), (6673 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1921 / 2048), (961 / 1024), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3843 / 4096), (6673 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5423 (h : ∀ c : ℂ, ‖c - (⟨(3843 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1921 / 2048), (961 / 1024), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3843 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5424 (h : ∀ c : ℂ, ‖c - (⟨(3841 / 4096), (3339 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (1921 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3841 / 4096), (3339 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5425 (h : ∀ c : ℂ, ‖c - (⟨(3843 / 4096), (6677 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1921 / 2048), (961 / 1024), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3843 / 4096), (6677 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5426 (h : ∀ c : ℂ, ‖c - (⟨(3843 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1921 / 2048), (961 / 1024), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3843 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5427 (h : IntegerParameterRepelling ⟨938720703125, 1629150390625, 352172326⟩) : (⟨(961 / 1024), (1923 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5428 (h : ∀ c : ℂ, ‖c - (⟨(3845 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (1923 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3845 / 4096), (6675 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5429 (h : IntegerParameterRepelling ⟨939208984375, 1629150390625, 352172326⟩) : (⟨(1923 / 2048), (481 / 512), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5430 (h : ∀ c : ℂ, ‖c - (⟨(7693 / 8192), (6675 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1923 / 2048), (3847 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7693 / 8192), (6675 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5431 (h : ∀ c : ℂ, ‖c - (⟨(7695 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3847 / 4096), (481 / 512), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7695 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5432 (h : ∀ c : ℂ, ‖c - (⟨(7695 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3847 / 4096), (481 / 512), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7695 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5433 (h : ∀ c : ℂ, ‖c - (⟨(3845 / 4096), (6677 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (1923 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3845 / 4096), (6677 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5434 (h : ∀ c : ℂ, ‖c - (⟨(3845 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (1923 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3845 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5435 (h : ∀ c : ℂ, ‖c - (⟨(7693 / 8192), (6677 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1923 / 2048), (3847 / 4096), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7693 / 8192), (6677 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5436 (h : ∀ c : ℂ, ‖c - (⟨(7695 / 8192), (6677 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3847 / 4096), (481 / 512), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7695 / 8192), (6677 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5437 (h : ∀ c : ℂ, ‖c - (⟨(3847 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1923 / 2048), (481 / 512), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3847 / 4096), (6679 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5438 (h : ∀ c : ℂ, ‖c - (⟨(1921 / 2048), (3341 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (961 / 1024), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1921 / 2048), (3341 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5439 (h : ∀ c : ℂ, ‖c - (⟨(1921 / 2048), (3343 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (961 / 1024), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1921 / 2048), (3343 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5440 (h : ∀ c : ℂ, ‖c - (⟨(3845 / 4096), (3341 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (1923 / 2048), (835 / 512), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3845 / 4096), (3341 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5441 (h : ∀ c : ℂ, ‖c - (⟨(3847 / 4096), (6681 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1923 / 2048), (481 / 512), (835 / 512), (3341 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3847 / 4096), (6681 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5442 (h : ∀ c : ℂ, ‖c - (⟨(3847 / 4096), (6683 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1923 / 2048), (481 / 512), (3341 / 2048), (1671 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3847 / 4096), (6683 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5443 (h : ∀ c : ℂ, ‖c - (⟨(1923 / 2048), (3343 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(961 / 1024), (481 / 512), (1671 / 1024), (209 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1923 / 2048), (3343 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5444 (h : IntegerParameterRepelling ⟨939697265625, 1629150390625, 352172326⟩) : (⟨(481 / 512), (1925 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5445 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5446 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5447 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13349 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5448 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13351 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5449 (h : IntegerParameterRepelling ⟨940185546875, 1629150390625, 352172326⟩) : (⟨(1925 / 2048), (963 / 1024), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5450 (h : IntegerParameterRepelling ⟨940063476562, 1629516601562, 176086165⟩) : (⟨(1925 / 2048), (3851 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5451 (h : ∀ c : ℂ, ‖c - (⟨(15401 / 16384), (13351 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1925 / 2048), (7701 / 8192), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15401 / 16384), (13351 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5452 (h : ∀ c : ℂ, ‖c - (⟨(15403 / 16384), (13351 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7701 / 8192), (3851 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15403 / 16384), (13351 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5453 (h : IntegerParameterRepelling ⟨940307617188, 1629516601562, 176086165⟩) : (⟨(3851 / 4096), (963 / 1024), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5454 (h : ∀ c : ℂ, ‖c - (⟨(15405 / 16384), (26701 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (7703 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15405 / 16384), (26701 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5455 (h : ∀ c : ℂ, ‖c - (⟨(15405 / 16384), (26703 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (7703 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15405 / 16384), (26703 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5456 (h : IntegerParameterRepelling ⟨940368652344, 1629699707031, 88043084⟩) : (⟨(7703 / 8192), (963 / 1024), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5457 (h : ∀ c : ℂ, ‖c - (⟨(15407 / 16384), (26703 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7703 / 8192), (963 / 1024), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15407 / 16384), (26703 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5458 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5459 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5460 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5461 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5462 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5463 (h : ∀ c : ℂ, ‖c - (⟨(7697 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(481 / 512), (3849 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7697 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5464 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5465 (h : ∀ c : ℂ, ‖c - (⟨(7699 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3849 / 4096), (1925 / 2048), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7699 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5466 (h : ∀ c : ℂ, ‖c - (⟨(7701 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1925 / 2048), (3851 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7701 / 8192), (13353 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5467 (h : ∀ c : ℂ, ‖c - (⟨(7701 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1925 / 2048), (3851 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7701 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5468 (h : ∀ c : ℂ, ‖c - (⟨(15405 / 16384), (13353 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (7703 / 8192), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15405 / 16384), (13353 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5469 (h : ∀ c : ℂ, ‖c - (⟨(15407 / 16384), (13353 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7703 / 8192), (963 / 1024), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15407 / 16384), (13353 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5470 (h : ∀ c : ℂ, ‖c - (⟨(7703 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (963 / 1024), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7703 / 8192), (13355 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5471 (h : ∀ c : ℂ, ‖c - (⟨(7701 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1925 / 2048), (3851 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7701 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5472 (h : ∀ c : ℂ, ‖c - (⟨(7701 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1925 / 2048), (3851 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7701 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5473 (h : ∀ c : ℂ, ‖c - (⟨(7703 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (963 / 1024), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7703 / 8192), (13357 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5474 (h : ∀ c : ℂ, ‖c - (⟨(7703 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3851 / 4096), (963 / 1024), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7703 / 8192), (13359 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5475 (h : IntegerParameterRepelling ⟨940673828125, 1629150390625, 352172326⟩) : (⟨(963 / 1024), (1927 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5476 (h : IntegerParameterRepelling ⟨940551757812, 1629516601562, 176086165⟩) : (⟨(963 / 1024), (3853 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5477 (h : IntegerParameterRepelling ⟨940490722656, 1629699707031, 88043084⟩) : (⟨(963 / 1024), (7705 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5478 (h : IntegerParameterRepelling ⟨940490722656, 1629821777344, 88043084⟩) : (⟨(963 / 1024), (7705 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5479 (h : IntegerParameterRepelling ⟨940612792969, 1629699707031, 88043084⟩) : (⟨(7705 / 8192), (3853 / 4096), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5480 (h : IntegerParameterRepelling ⟨940612792969, 1629821777344, 88043084⟩) : (⟨(7705 / 8192), (3853 / 4096), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5481 (h : IntegerParameterRepelling ⟨940795898438, 1629516601562, 176086165⟩) : (⟨(3853 / 4096), (1927 / 2048), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5482 (h : IntegerParameterRepelling ⟨940734863281, 1629699707031, 88043084⟩) : (⟨(3853 / 4096), (7707 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5483 (h : IntegerParameterRepelling ⟨940734863281, 1629821777344, 88043084⟩) : (⟨(3853 / 4096), (7707 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5484 (h : IntegerParameterRepelling ⟨940856933594, 1629699707031, 88043084⟩) : (⟨(7707 / 8192), (1927 / 2048), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5485 (h : IntegerParameterRepelling ⟨940856933594, 1629821777344, 88043084⟩) : (⟨(7707 / 8192), (1927 / 2048), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5486 (h : IntegerParameterRepelling ⟨941162109375, 1629150390625, 352172326⟩) : (⟨(1927 / 2048), (241 / 256), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5487 (h : IntegerParameterRepelling ⟨941040039062, 1629516601562, 176086165⟩) : (⟨(1927 / 2048), (3855 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5488 (h : IntegerParameterRepelling ⟨941040039062, 1629760742188, 176086165⟩) : (⟨(1927 / 2048), (3855 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5489 (h : IntegerParameterRepelling ⟨941284179688, 1629516601562, 176086165⟩) : (⟨(3855 / 4096), (241 / 256), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5490 (h : IntegerParameterRepelling ⟨941284179688, 1629760742188, 176086165⟩) : (⟨(3855 / 4096), (241 / 256), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5491 (h : ∀ c : ℂ, ‖c - (⟨(15409 / 16384), (26705 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(963 / 1024), (7705 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15409 / 16384), (26705 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5492 (h : ∀ c : ℂ, ‖c - (⟨(15409 / 16384), (26707 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(963 / 1024), (7705 / 8192), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15409 / 16384), (26707 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5493 (h : ∀ c : ℂ, ‖c - (⟨(30821 / 32768), (26705 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7705 / 8192), (15411 / 16384), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30821 / 32768), (26705 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5494 (h : ∀ c : ℂ, ‖c - (⟨(30823 / 32768), (53409 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15411 / 16384), (3853 / 4096), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30823 / 32768), (53409 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5495 (h : ∀ c : ℂ, ‖c - (⟨(30823 / 32768), (53411 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15411 / 16384), (3853 / 4096), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30823 / 32768), (53411 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5496 (h : ∀ c : ℂ, ‖c - (⟨(15411 / 16384), (26707 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7705 / 8192), (3853 / 4096), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15411 / 16384), (26707 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5497 (h : ∀ c : ℂ, ‖c - (⟨(15409 / 16384), (13355 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(963 / 1024), (7705 / 8192), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15409 / 16384), (13355 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5498 (h : ∀ c : ℂ, ‖c - (⟨(15411 / 16384), (26709 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7705 / 8192), (3853 / 4096), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15411 / 16384), (26709 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5499 (h : ∀ c : ℂ, ‖c - (⟨(15411 / 16384), (26711 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7705 / 8192), (3853 / 4096), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15411 / 16384), (26711 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5500 (h : ∀ c : ℂ, ‖c - (⟨(30825 / 32768), (53409 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (15413 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30825 / 32768), (53409 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5501 (h : ∀ c : ℂ, ‖c - (⟨(30825 / 32768), (53411 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3853 / 4096), (15413 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(30825 / 32768), (53411 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox5502 (h : IntegerParameterRepelling ⟨940765380859, 1629913330078, 44021544⟩) : (⟨(15413 / 16384), (7707 / 8192), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox5503 (h : ∀ c : ℂ, ‖c - (⟨(61653 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15413 / 16384), (30827 / 32768), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(61653 / 65536), (53411 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
