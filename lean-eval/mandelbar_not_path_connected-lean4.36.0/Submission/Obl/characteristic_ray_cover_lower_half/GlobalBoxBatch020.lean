import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2560 (h : IntegerParameterRepelling ⟨998657226562, -1729614257812, 176086165⟩) : (⟨(2045 / 2048), (4091 / 4096), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2561 (h : IntegerParameterRepelling ⟨998901367188, -1729858398438, 176086165⟩) : (⟨(4091 / 4096), (1023 / 1024), (-3543 / 2048), (-7085 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2562 (h : IntegerParameterRepelling ⟨998901367188, -1729614257812, 176086165⟩) : (⟨(4091 / 4096), (1023 / 1024), (-7085 / 4096), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2563 (h : IntegerParameterRepelling ⟨998168945312, -1729370117188, 176086165⟩) : (⟨(511 / 512), (4089 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2564 (h : IntegerParameterRepelling ⟨998107910156, -1729187011719, 88043084⟩) : (⟨(511 / 512), (8177 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2565 (h : IntegerParameterRepelling ⟨998107910156, -1729064941406, 88043084⟩) : (⟨(511 / 512), (8177 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2566 (h : IntegerParameterRepelling ⟨998229980469, -1729187011719, 88043084⟩) : (⟨(8177 / 8192), (4089 / 4096), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2567 (h : IntegerParameterRepelling ⟨998229980469, -1729064941406, 88043084⟩) : (⟨(8177 / 8192), (4089 / 4096), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2568 (h : IntegerParameterRepelling ⟨998352050781, -1729431152344, 88043084⟩) : (⟨(4089 / 4096), (8179 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2569 (h : IntegerParameterRepelling ⟨998321533203, -1729339599609, 44021544⟩) : (⟨(4089 / 4096), (16357 / 16384), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2570 (h : IntegerParameterRepelling ⟨998321533203, -1729278564453, 44021544⟩) : (⟨(4089 / 4096), (16357 / 16384), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2571 (h : IntegerParameterRepelling ⟨998382568359, -1729339599609, 44021544⟩) : (⟨(16357 / 16384), (8179 / 8192), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2572 (h : IntegerParameterRepelling ⟨998367309570, -1729293823242, 22010774⟩) : (⟨(16357 / 16384), (32715 / 32768), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2573 (h : IntegerParameterRepelling ⟨998367309570, -1729263305664, 22010774⟩) : (⟨(16357 / 16384), (32715 / 32768), (-56665 / 32768), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2574 (h : IntegerParameterRepelling ⟨998390197754, -1729301452637, 11005389⟩) : (⟨(32715 / 32768), (65431 / 65536), (-28333 / 16384), (-113331 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2575 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(32715 / 32768), (130861 / 131072), (-113331 / 65536), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2576 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(130861 / 131072), (65431 / 65536), (-113331 / 65536), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2577 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(65431 / 65536), (8179 / 8192), (-28333 / 16384), (-56665 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2578 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(32715 / 32768), (8179 / 8192), (-56665 / 32768), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2579 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(8179 / 8192), (2045 / 2048), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2580 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(4089 / 4096), (8179 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2581 (h : IntegerParameterRepelling ⟨998352050781, -1729064941406, 88043084⟩) : (⟨(4089 / 4096), (8179 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2582 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(8179 / 8192), (2045 / 2048), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2583 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(8179 / 8192), (16359 / 16384), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2584 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(16359 / 16384), (2045 / 2048), (-14165 / 8192), (-28329 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2585 (h : ∀ c : ℂ, ‖c - (⟨(32719 / 32768), (-56657 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(16359 / 16384), (2045 / 2048), (-28329 / 16384), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32719 / 32768), (-56657 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2586 (h : IntegerParameterRepelling ⟨998168945312, -1728881835938, 176086165⟩) : (⟨(511 / 512), (4089 / 4096), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2587 (h : IntegerParameterRepelling ⟨998168945312, -1728637695312, 176086165⟩) : (⟨(511 / 512), (4089 / 4096), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2588 (h : IntegerParameterRepelling ⟨998352050781, -1728942871094, 88043084⟩) : (⟨(4089 / 4096), (8179 / 8192), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2589 (h : IntegerParameterRepelling ⟨998352050781, -1728820800781, 88043084⟩) : (⟨(4089 / 4096), (8179 / 8192), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2590 (h : IntegerParameterRepelling ⟨998474121094, -1728942871094, 88043084⟩) : (⟨(8179 / 8192), (2045 / 2048), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2591 (h : ∀ c : ℂ, ‖c - (⟨(16359 / 16384), (-28325 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(8179 / 8192), (2045 / 2048), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16359 / 16384), (-28325 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2592 (h : IntegerParameterRepelling ⟨998413085938, -1728637695312, 176086165⟩) : (⟨(4089 / 4096), (2045 / 2048), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2593 (h : IntegerParameterRepelling ⟨998596191406, -1729431152344, 88043084⟩) : (⟨(2045 / 2048), (8181 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2594 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(2045 / 2048), (8181 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2595 (h : IntegerParameterRepelling ⟨998718261719, -1729431152344, 88043084⟩) : (⟨(8181 / 8192), (4091 / 4096), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2596 (h : ∀ c : ℂ, ‖c - (⟨(32725 / 32768), (-56667 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (16363 / 16384), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32725 / 32768), (-56667 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2597 (h : ∀ c : ℂ, ‖c - (⟨(32725 / 32768), (-56665 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (16363 / 16384), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32725 / 32768), (-56665 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2598 (h : ∀ c : ℂ, ‖c - (⟨(32727 / 32768), (-56667 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(16363 / 16384), (4091 / 4096), (-14167 / 8192), (-28333 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32727 / 32768), (-56667 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2599 (h : ∀ c : ℂ, ‖c - (⟨(32727 / 32768), (-56665 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(16363 / 16384), (4091 / 4096), (-28333 / 16384), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32727 / 32768), (-56665 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2600 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(2045 / 2048), (8181 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2601 (h : IntegerParameterNotCommon ⟨998402276371, -1729283469067, 300000100⟩) : (⟨(2045 / 2048), (16361 / 16384), (-14165 / 8192), (-28329 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2602 (h : ∀ c : ℂ, ‖c - (⟨(32721 / 32768), (-56657 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2045 / 2048), (16361 / 16384), (-28329 / 16384), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32721 / 32768), (-56657 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2603 (h : ∀ c : ℂ, ‖c - (⟨(32723 / 32768), (-28329 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(16361 / 16384), (8181 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32723 / 32768), (-28329 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2604 (h : ∀ c : ℂ, ‖c - (⟨(32725 / 32768), (-56663 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (16363 / 16384), (-7083 / 4096), (-28331 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32725 / 32768), (-56663 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2605 (h : ∀ c : ℂ, ‖c - (⟨(32725 / 32768), (-56661 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (16363 / 16384), (-28331 / 16384), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32725 / 32768), (-56661 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2606 (h : ∀ c : ℂ, ‖c - (⟨(32727 / 32768), (-28331 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(16363 / 16384), (4091 / 4096), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(32727 / 32768), (-28331 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2607 (h : ∀ c : ℂ, ‖c - (⟨(16363 / 16384), (-28329 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (4091 / 4096), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16363 / 16384), (-28329 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2608 (h : IntegerParameterRepelling ⟨998840332031, -1729431152344, 88043084⟩) : (⟨(4091 / 4096), (8183 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2609 (h : IntegerParameterRepelling ⟨998840332031, -1729309082031, 88043084⟩) : (⟨(4091 / 4096), (8183 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2610 (h : ∀ c : ℂ, ‖c - (⟨(16367 / 16384), (-28335 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(8183 / 8192), (1023 / 1024), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16367 / 16384), (-28335 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2611 (h : ∀ c : ℂ, ‖c - (⟨(16367 / 16384), (-28333 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(8183 / 8192), (1023 / 1024), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16367 / 16384), (-28333 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2612 (h : ∀ c : ℂ, ‖c - (⟨(16365 / 16384), (-28331 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(4091 / 4096), (8183 / 8192), (-7083 / 4096), (-14165 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16365 / 16384), (-28331 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2613 (h : ∀ c : ℂ, ‖c - (⟨(16365 / 16384), (-28329 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(4091 / 4096), (8183 / 8192), (-14165 / 8192), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16365 / 16384), (-28329 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2614 (h : ∀ c : ℂ, ‖c - (⟨(16367 / 16384), (-14165 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8183 / 8192), (1023 / 1024), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16367 / 16384), (-14165 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2615 (h : ∀ c : ℂ, ‖c - (⟨(16361 / 16384), (-28327 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2045 / 2048), (8181 / 8192), (-3541 / 2048), (-14163 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16361 / 16384), (-28327 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2616 (h : ∀ c : ℂ, ‖c - (⟨(16361 / 16384), (-28325 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(2045 / 2048), (8181 / 8192), (-14163 / 8192), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16361 / 16384), (-28325 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2617 (h : ∀ c : ℂ, ‖c - (⟨(16363 / 16384), (-14163 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8181 / 8192), (4091 / 4096), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16363 / 16384), (-14163 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2618 (h : ∀ c : ℂ, ‖c - (⟨(8181 / 8192), (-14161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2045 / 2048), (4091 / 4096), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8181 / 8192), (-14161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2619 (h : ∀ c : ℂ, ‖c - (⟨(8183 / 8192), (-14163 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(4091 / 4096), (1023 / 1024), (-3541 / 2048), (-7081 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8183 / 8192), (-14163 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2620 (h : ∀ c : ℂ, ‖c - (⟨(8183 / 8192), (-14161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(4091 / 4096), (1023 / 1024), (-7081 / 4096), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8183 / 8192), (-14161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2621 (h : IntegerParameterRepelling ⟨999267578125, -1730224609375, 352172326⟩) : (⟨(1023 / 1024), (2047 / 2048), (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2622 (h : IntegerParameterRepelling ⟨999267578125, -1729736328125, 352172326⟩) : (⟨(1023 / 1024), (2047 / 2048), (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2623 (h : IntegerParameterRepelling ⟨999755859375, -1730224609375, 352172326⟩) : (⟨(2047 / 2048), 1, (-443 / 256), (-3543 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2624 (h : IntegerParameterRepelling ⟨999755859375, -1729736328125, 352172326⟩) : (⟨(2047 / 2048), 1, (-3543 / 2048), (-1771 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2625 (h : ∀ c : ℂ, ‖c - (⟨(16369 / 16384), (-28335 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (8185 / 8192), (-1771 / 1024), (-14167 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16369 / 16384), (-28335 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2626 (h : ∀ c : ℂ, ‖c - (⟨(16369 / 16384), (-28333 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (8185 / 8192), (-14167 / 8192), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16369 / 16384), (-28333 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2627 (h : ∀ c : ℂ, ‖c - (⟨(16371 / 16384), (-14167 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(8185 / 8192), (4093 / 4096), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(16371 / 16384), (-14167 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2628 (h : ∀ c : ℂ, ‖c - (⟨(8185 / 8192), (-14165 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (4093 / 4096), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8185 / 8192), (-14165 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2629 (h : ∀ c : ℂ, ‖c - (⟨(8187 / 8192), (-14167 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(4093 / 4096), (2047 / 2048), (-1771 / 1024), (-7083 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8187 / 8192), (-14167 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2630 (h : ∀ c : ℂ, ‖c - (⟨(8187 / 8192), (-14165 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(4093 / 4096), (2047 / 2048), (-7083 / 4096), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(8187 / 8192), (-14165 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2631 (h : ∀ c : ℂ, ‖c - (⟨(4093 / 4096), (-7081 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (2047 / 2048), (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4093 / 4096), (-7081 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2632 (h : ∀ c : ℂ, ‖c - (⟨(4095 / 4096), (-7083 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2047 / 2048), 1, (-1771 / 1024), (-3541 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4095 / 4096), (-7083 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2633 (h : ∀ c : ℂ, ‖c - (⟨(4095 / 4096), (-7081 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(2047 / 2048), 1, (-3541 / 2048), (-885 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4095 / 4096), (-7081 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2634 (h : IntegerParameterRepelling ⟨998291015625, -1728271484375, 352172326⟩) : (⟨(511 / 512), (2045 / 2048), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2635 (h : IntegerParameterRepelling ⟨998291015625, -1727783203125, 352172326⟩) : (⟨(511 / 512), (2045 / 2048), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2636 (h : IntegerParameterRepelling ⟨998779296875, -1728271484375, 352172326⟩) : (⟨(2045 / 2048), (1023 / 1024), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2637 (h : IntegerParameterRepelling ⟨998779296875, -1727783203125, 352172326⟩) : (⟨(2045 / 2048), (1023 / 1024), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2638 (h : IntegerParameterRepelling ⟨998535156250, -1727050781250, 704344649⟩) : (⟨(511 / 512), (1023 / 1024), (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2639 (h : ∀ c : ℂ, ‖c - (⟨(4093 / 4096), (-7079 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (2047 / 2048), (-885 / 512), (-3539 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4093 / 4096), (-7079 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2640 (h : ∀ c : ℂ, ‖c - (⟨(4093 / 4096), (-7077 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1023 / 1024), (2047 / 2048), (-3539 / 2048), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4093 / 4096), (-7077 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2641 (h : ∀ c : ℂ, ‖c - (⟨(4095 / 4096), (-3539 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(2047 / 2048), 1, (-885 / 512), (-1769 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(4095 / 4096), (-3539 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2642 (h : IntegerParameterRepelling ⟨999511718750, -1727050781250, 704344649⟩) : (⟨(1023 / 1024), 1, (-1769 / 1024), (-221 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2643 (h : IntegerParameterRepelling ⟨994140625000, -1724609375000, 2817378585⟩) : (⟨(127 / 128), (255 / 256), (-221 / 128), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2644 (h : IntegerParameterRepelling ⟨994140625000, -1720703125000, 2817378585⟩) : (⟨(127 / 128), (255 / 256), (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2645 (h : IntegerParameterRepelling ⟨997070312500, -1725585937500, 1408689294⟩) : (⟨(255 / 256), (511 / 512), (-221 / 128), (-883 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2646 (h : IntegerParameterRepelling ⟨997070312500, -1723632812500, 1408689294⟩) : (⟨(255 / 256), (511 / 512), (-883 / 512), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2647 (h : IntegerParameterRepelling ⟨999023437500, -1725585937500, 1408689294⟩) : (⟨(511 / 512), 1, (-221 / 128), (-883 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2648 (h : IntegerParameterRepelling ⟨999023437500, -1723632812500, 1408689294⟩) : (⟨(511 / 512), 1, (-883 / 512), (-441 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2649 (h : IntegerParameterRepelling ⟨998046875000, -1720703125000, 2817378585⟩) : (⟨(255 / 256), 1, (-441 / 256), (-55 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2650 (h : IntegerParameterRepelling ⟨976562500000, -1710937500000, 11269514329⟩) : (⟨(31 / 32), (63 / 64), (-55 / 32), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2651 (h : IntegerParameterRepelling ⟨972656250000, -1699218750000, 5634757166⟩) : (⟨(31 / 32), (125 / 128), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2652 (h : IntegerParameterRepelling ⟨970703125000, -1693359375000, 2817378585⟩) : (⟨(31 / 32), (249 / 256), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2653 (h : IntegerParameterRepelling ⟨969726562500, -1690429687500, 1408689294⟩) : (⟨(31 / 32), (497 / 512), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2654 (h : IntegerParameterRepelling ⟨969726562500, -1688476562500, 1408689294⟩) : (⟨(31 / 32), (497 / 512), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2655 (h : IntegerParameterRepelling ⟨971679687500, -1690429687500, 1408689294⟩) : (⟨(497 / 512), (249 / 256), (-433 / 256), (-865 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2656 (h : IntegerParameterRepelling ⟨971679687500, -1688476562500, 1408689294⟩) : (⟨(497 / 512), (249 / 256), (-865 / 512), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2657 (h : IntegerParameterRepelling ⟨974609375000, -1693359375000, 2817378585⟩) : (⟨(249 / 256), (125 / 128), (-217 / 128), (-433 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2658 (h : IntegerParameterRepelling ⟨974609375000, -1689453125000, 2817378585⟩) : (⟨(249 / 256), (125 / 128), (-433 / 256), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2659 (h : IntegerParameterRepelling ⟨980468750000, -1699218750000, 5634757166⟩) : (⟨(125 / 128), (63 / 64), (-109 / 64), (-217 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2660 (h : IntegerParameterRepelling ⟨980468750000, -1691406250000, 5634757166⟩) : (⟨(125 / 128), (63 / 64), (-217 / 128), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2661 (h : IntegerParameterRepelling ⟨988281250000, -1714843750000, 5634757166⟩) : (⟨(63 / 64), (127 / 128), (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2662 (h : IntegerParameterRepelling ⟨988281250000, -1707031250000, 5634757166⟩) : (⟨(63 / 64), (127 / 128), (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2663 (h : IntegerParameterRepelling ⟨996093750000, -1714843750000, 5634757166⟩) : (⟨(127 / 128), 1, (-55 / 32), (-219 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2664 (h : IntegerParameterRepelling ⟨996093750000, -1707031250000, 5634757166⟩) : (⟨(127 / 128), 1, (-219 / 128), (-109 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2665 (h : IntegerParameterRepelling ⟨992187500000, -1695312500000, 11269514329⟩) : (⟨(63 / 64), 1, (-109 / 64), (-27 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2666 (h : ∀ c : ℂ, ‖c - (⟨(241 / 256), (-431 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(15 / 16), (121 / 128), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(241 / 256), (-431 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2667 (h : IntegerParameterRepelling ⟨941406250000, -1675781250000, 5634757166⟩) : (⟨(15 / 16), (121 / 128), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2668 (h : ∀ c : ℂ, ‖c - (⟨(243 / 256), (-431 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(121 / 128), (61 / 64), (-27 / 16), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(243 / 256), (-431 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2669 (h : IntegerParameterRepelling ⟨949218750000, -1675781250000, 5634757166⟩) : (⟨(121 / 128), (61 / 64), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2670 (h : IntegerParameterRepelling ⟨945312500000, -1664062500000, 11269514329⟩) : (⟨(15 / 16), (61 / 64), (-107 / 64), (-53 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2671 (h : ∀ c : ℂ, ‖c - (⟨(489 / 512), (-863 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (245 / 256), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(489 / 512), (-863 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2672 (h : ∀ c : ℂ, ‖c - (⟨(489 / 512), (-861 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(61 / 64), (245 / 256), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(489 / 512), (-861 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2673 (h : ∀ c : ℂ, ‖c - (⟨(491 / 512), (-863 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(245 / 256), (123 / 128), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(491 / 512), (-863 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2674 (h : IntegerParameterRepelling ⟨958984375000, -1681640625000, 2817378585⟩) : (⟨(245 / 256), (123 / 128), (-431 / 256), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2675 (h : IntegerParameterRepelling ⟨957031250000, -1675781250000, 5634757166⟩) : (⟨(61 / 64), (123 / 128), (-215 / 128), (-107 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2676 (h : ∀ c : ℂ, ‖c - (⟨(985 / 1024), (-863 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (493 / 512), (-27 / 16), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(985 / 1024), (-863 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2677 (h : ∀ c : ℂ, ‖c - (⟨(987 / 1024), (-1727 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(493 / 512), (247 / 256), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(987 / 1024), (-1727 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2678 (h : ∀ c : ℂ, ‖c - (⟨(987 / 1024), (-1725 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(493 / 512), (247 / 256), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(987 / 1024), (-1725 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2679 (h : ∀ c : ℂ, ‖c - (⟨(985 / 1024), (-1723 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (493 / 512), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(985 / 1024), (-1723 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2680 (h : ∀ c : ℂ, ‖c - (⟨(985 / 1024), (-1721 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(123 / 128), (493 / 512), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(985 / 1024), (-1721 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2681 (h : IntegerParameterRepelling ⟨963867187500, -1682617187500, 1408689294⟩) : (⟨(493 / 512), (247 / 256), (-431 / 256), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2682 (h : IntegerParameterRepelling ⟨963867187500, -1680664062500, 1408689294⟩) : (⟨(493 / 512), (247 / 256), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2683 (h : ∀ c : ℂ, ‖c - (⟨(989 / 1024), (-1727 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (495 / 512), (-27 / 16), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(989 / 1024), (-1727 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2684 (h : ∀ c : ℂ, ‖c - (⟨(1977 / 2048), (-1725 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (989 / 1024), (-863 / 512), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1977 / 2048), (-1725 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2685 (h : ∀ c : ℂ, ‖c - (⟨(1979 / 2048), (-3451 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(989 / 1024), (495 / 512), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1979 / 2048), (-3451 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2686 (h : ∀ c : ℂ, ‖c - (⟨(1979 / 2048), (-3449 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(989 / 1024), (495 / 512), (-1725 / 1024), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1979 / 2048), (-3449 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2687 (h : ∀ c : ℂ, ‖c - (⟨(1981 / 2048), (-3455 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (991 / 1024), (-27 / 16), (-1727 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1981 / 2048), (-3455 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
