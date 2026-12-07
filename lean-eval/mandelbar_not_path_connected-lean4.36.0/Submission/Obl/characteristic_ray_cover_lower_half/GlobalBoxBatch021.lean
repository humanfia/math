import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox2688 (h : ∀ c : ℂ, ‖c - (⟨(1981 / 2048), (-3453 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (991 / 1024), (-1727 / 1024), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1981 / 2048), (-3453 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2689 (h : IntegerParameterRepelling ⟨968261718750, -1687011718750, 704344649⟩) : (⟨(991 / 1024), (31 / 32), (-27 / 16), (-1727 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2690 (h : IntegerParameterRepelling ⟨968261718750, -1686035156250, 704344649⟩) : (⟨(991 / 1024), (31 / 32), (-1727 / 1024), (-863 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2691 (h : ∀ c : ℂ, ‖c - (⟨(3961 / 4096), (-3451 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (1981 / 2048), (-863 / 512), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3961 / 4096), (-3451 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2692 (h : ∀ c : ℂ, ‖c - (⟨(3963 / 4096), (-6903 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (991 / 1024), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3963 / 4096), (-6903 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2693 (h : ∀ c : ℂ, ‖c - (⟨(7925 / 8192), (-6901 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (3963 / 4096), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7925 / 8192), (-6901 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2694 (h : ∀ c : ℂ, ‖c - (⟨(7927 / 8192), (-6901 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3963 / 4096), (991 / 1024), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7927 / 8192), (-6901 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2695 (h : ∀ c : ℂ, ‖c - (⟨(3961 / 4096), (-6899 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (1981 / 2048), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3961 / 4096), (-6899 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2696 (h : ∀ c : ℂ, ‖c - (⟨(7921 / 8192), (-6897 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (3961 / 4096), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7921 / 8192), (-6897 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2697 (h : ∀ c : ℂ, ‖c - (⟨(7923 / 8192), (-13795 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3961 / 4096), (1981 / 2048), (-3449 / 2048), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7923 / 8192), (-13795 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2698 (h : ∀ c : ℂ, ‖c - (⟨(15845 / 16384), (-13793 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3961 / 4096), (7923 / 8192), (-6897 / 4096), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15845 / 16384), (-13793 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2699 (h : ∀ c : ℂ, ‖c - (⟨(15847 / 16384), (-27587 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7923 / 8192), (1981 / 2048), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15847 / 16384), (-27587 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2700 (h : IntegerParameterRepelling ⟨967224121094, -1683654785156, 88043084⟩) : (⟨(7923 / 8192), (1981 / 2048), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2701 (h : ∀ c : ℂ, ‖c - (⟨(7925 / 8192), (-13799 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (3963 / 4096), (-1725 / 1024), (-6899 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7925 / 8192), (-13799 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2702 (h : ∀ c : ℂ, ‖c - (⟨(7925 / 8192), (-13797 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (3963 / 4096), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7925 / 8192), (-13797 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2703 (h : ∀ c : ℂ, ‖c - (⟨(7927 / 8192), (-13799 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3963 / 4096), (991 / 1024), (-1725 / 1024), (-6899 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7927 / 8192), (-13799 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2704 (h : ∀ c : ℂ, ‖c - (⟨(15853 / 16384), (-13797 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3963 / 4096), (7927 / 8192), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15853 / 16384), (-13797 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2705 (h : ∀ c : ℂ, ‖c - (⟨(15855 / 16384), (-13797 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7927 / 8192), (991 / 1024), (-6899 / 4096), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15855 / 16384), (-13797 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2706 (h : ∀ c : ℂ, ‖c - (⟨(15849 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (7925 / 8192), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15849 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2707 (h : ∀ c : ℂ, ‖c - (⟨(15849 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (7925 / 8192), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15849 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2708 (h : ∀ c : ℂ, ‖c - (⟨(15851 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (3963 / 4096), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15851 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2709 (h : ∀ c : ℂ, ‖c - (⟨(15851 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (3963 / 4096), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15851 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2710 (h : ∀ c : ℂ, ‖c - (⟨(31697 / 32768), (-27587 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (15849 / 16384), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31697 / 32768), (-27587 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2711 (h : ∀ c : ℂ, ‖c - (⟨(31699 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (7925 / 8192), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31699 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2712 (h : ∀ c : ℂ, ‖c - (⟨(31699 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (7925 / 8192), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31699 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2713 (h : ∀ c : ℂ, ‖c - (⟨(31697 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1981 / 2048), (15849 / 16384), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31697 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2714 (h : IntegerParameterRepelling ⟨967315673828, -1683624267578, 44021544⟩) : (⟨(1981 / 2048), (15849 / 16384), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2715 (h : ∀ c : ℂ, ‖c - (⟨(31699 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (7925 / 8192), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31699 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2716 (h : ∀ c : ℂ, ‖c - (⟨(63397 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (31699 / 32768), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63397 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2717 (h : ∀ c : ℂ, ‖c - (⟨(63399 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31699 / 32768), (7925 / 8192), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63399 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2718 (h : ∀ c : ℂ, ‖c - (⟨(31701 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (15851 / 16384), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31701 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2719 (h : ∀ c : ℂ, ‖c - (⟨(31701 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (15851 / 16384), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31701 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2720 (h : ∀ c : ℂ, ‖c - (⟨(31703 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15851 / 16384), (3963 / 4096), (-6897 / 4096), (-27587 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31703 / 32768), (-55175 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2721 (h : ∀ c : ℂ, ‖c - (⟨(31703 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15851 / 16384), (3963 / 4096), (-27587 / 16384), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31703 / 32768), (-55173 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2722 (h : ∀ c : ℂ, ‖c - (⟨(31701 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (15851 / 16384), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31701 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2723 (h : ∀ c : ℂ, ‖c - (⟨(63401 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7925 / 8192), (31701 / 32768), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63401 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2724 (h : ∀ c : ℂ, ‖c - (⟨(63403 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(31701 / 32768), (15851 / 16384), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63403 / 65536), (-55169 / 32768), (41248173712355948589 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2725 (h : ∀ c : ℂ, ‖c - (⟨(31703 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15851 / 16384), (3963 / 4096), (-13793 / 8192), (-27585 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(31703 / 32768), (-55171 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2726 (h : IntegerParameterRepelling ⟨967498779297, -1683624267578, 44021544⟩) : (⟨(15851 / 16384), (3963 / 4096), (-27585 / 16384), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2727 (h : ∀ c : ℂ, ‖c - (⟨(15853 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3963 / 4096), (7927 / 8192), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15853 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2728 (h : ∀ c : ℂ, ‖c - (⟨(15853 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3963 / 4096), (7927 / 8192), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15853 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2729 (h : ∀ c : ℂ, ‖c - (⟨(15855 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7927 / 8192), (991 / 1024), (-3449 / 2048), (-13795 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15855 / 16384), (-27591 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2730 (h : ∀ c : ℂ, ‖c - (⟨(15855 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7927 / 8192), (991 / 1024), (-13795 / 8192), (-6897 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15855 / 16384), (-27589 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2731 (h : IntegerParameterRepelling ⟨967590332031, -1683776855469, 88043084⟩) : (⟨(3963 / 4096), (7927 / 8192), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2732 (h : IntegerParameterRepelling ⟨967590332031, -1683654785156, 88043084⟩) : (⟨(3963 / 4096), (7927 / 8192), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2733 (h : IntegerParameterRepelling ⟨967712402344, -1683776855469, 88043084⟩) : (⟨(7927 / 8192), (991 / 1024), (-6897 / 4096), (-13793 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2734 (h : IntegerParameterRepelling ⟨967712402344, -1683654785156, 88043084⟩) : (⟨(7927 / 8192), (991 / 1024), (-13793 / 8192), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2735 (h : ∀ c : ℂ, ‖c - (⟨(3965 / 4096), (-6903 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(991 / 1024), (1983 / 2048), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3965 / 4096), (-6903 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2736 (h : IntegerParameterRepelling ⟨968017578125, -1684814453125, 352172326⟩) : (⟨(991 / 1024), (1983 / 2048), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2737 (h : IntegerParameterRepelling ⟨968505859375, -1685302734375, 352172326⟩) : (⟨(1983 / 2048), (31 / 32), (-863 / 512), (-3451 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2738 (h : IntegerParameterRepelling ⟨968505859375, -1684814453125, 352172326⟩) : (⟨(1983 / 2048), (31 / 32), (-3451 / 2048), (-1725 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2739 (h : IntegerParameterRepelling ⟨968017578125, -1684326171875, 352172326⟩) : (⟨(991 / 1024), (1983 / 2048), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2740 (h : IntegerParameterRepelling ⟨968017578125, -1683837890625, 352172326⟩) : (⟨(991 / 1024), (1983 / 2048), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2741 (h : IntegerParameterRepelling ⟨968505859375, -1684326171875, 352172326⟩) : (⟨(1983 / 2048), (31 / 32), (-1725 / 1024), (-3449 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2742 (h : IntegerParameterRepelling ⟨968505859375, -1683837890625, 352172326⟩) : (⟨(1983 / 2048), (31 / 32), (-3449 / 2048), (-431 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2743 (h : ∀ c : ℂ, ‖c - (⟨(1977 / 2048), (-3447 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(247 / 256), (989 / 1024), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(1977 / 2048), (-3447 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2744 (h : IntegerParameterRepelling ⟨965332031250, -1682128906250, 704344649⟩) : (⟨(247 / 256), (989 / 1024), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2745 (h : ∀ c : ℂ, ‖c - (⟨(3957 / 4096), (-6895 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(989 / 1024), (1979 / 2048), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3957 / 4096), (-6895 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2746 (h : ∀ c : ℂ, ‖c - (⟨(3957 / 4096), (-6893 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(989 / 1024), (1979 / 2048), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(3957 / 4096), (-6893 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2747 (h : IntegerParameterRepelling ⟨966552734375, -1683349609375, 352172326⟩) : (⟨(1979 / 2048), (495 / 512), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2748 (h : IntegerParameterRepelling ⟨966552734375, -1682861328125, 352172326⟩) : (⟨(1979 / 2048), (495 / 512), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2749 (h : IntegerParameterRepelling ⟨966308593750, -1682128906250, 704344649⟩) : (⟨(989 / 1024), (495 / 512), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2750 (h : IntegerParameterRepelling ⟨965332031250, -1681152343750, 704344649⟩) : (⟨(247 / 256), (989 / 1024), (-861 / 512), (-1721 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2751 (h : IntegerParameterRepelling ⟨965332031250, -1680175781250, 704344649⟩) : (⟨(247 / 256), (989 / 1024), (-1721 / 1024), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2752 (h : IntegerParameterRepelling ⟨966308593750, -1681152343750, 704344649⟩) : (⟨(989 / 1024), (495 / 512), (-861 / 512), (-1721 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2753 (h : IntegerParameterRepelling ⟨966308593750, -1680175781250, 704344649⟩) : (⟨(989 / 1024), (495 / 512), (-1721 / 1024), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2754 (h : ∀ c : ℂ, ‖c - (⟨(7921 / 8192), (-13791 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(495 / 512), (3961 / 4096), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7921 / 8192), (-13791 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2755 (h : IntegerParameterRepelling ⟨966918945312, -1683227539062, 176086165⟩) : (⟨(495 / 512), (3961 / 4096), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2756 (h : ∀ c : ℂ, ‖c - (⟨(15845 / 16384), (-27583 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3961 / 4096), (7923 / 8192), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(15845 / 16384), (-27583 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2757 (h : IntegerParameterRepelling ⟨967102050781, -1683410644531, 88043084⟩) : (⟨(3961 / 4096), (7923 / 8192), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2758 (h : IntegerParameterRepelling ⟨967224121094, -1683532714844, 88043084⟩) : (⟨(7923 / 8192), (1981 / 2048), (-431 / 256), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2759 (h : IntegerParameterRepelling ⟨967193603516, -1683441162109, 44021544⟩) : (⟨(7923 / 8192), (15847 / 16384), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2760 (h : IntegerParameterRepelling ⟨967193603516, -1683380126953, 44021544⟩) : (⟨(7923 / 8192), (15847 / 16384), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2761 (h : IntegerParameterRepelling ⟨967254638672, -1683441162109, 44021544⟩) : (⟨(15847 / 16384), (1981 / 2048), (-13791 / 8192), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2762 (h : IntegerParameterRepelling ⟨967254638672, -1683380126953, 44021544⟩) : (⟨(15847 / 16384), (1981 / 2048), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2763 (h : IntegerParameterRepelling ⟨967102050781, -1683288574219, 88043084⟩) : (⟨(3961 / 4096), (7923 / 8192), (-6895 / 4096), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2764 (h : IntegerParameterRepelling ⟨967102050781, -1683166503906, 88043084⟩) : (⟨(3961 / 4096), (7923 / 8192), (-13789 / 8192), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2765 (h : IntegerParameterRepelling ⟨967193603516, -1683319091797, 44021544⟩) : (⟨(7923 / 8192), (15847 / 16384), (-6895 / 4096), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2766 (h : IntegerParameterRepelling ⟨967193603516, -1683258056641, 44021544⟩) : (⟨(7923 / 8192), (15847 / 16384), (-27579 / 16384), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2767 (h : IntegerParameterRepelling ⟨967239379883, -1683334350586, 22010774⟩) : (⟨(15847 / 16384), (31695 / 32768), (-6895 / 4096), (-55159 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2768 (h : IntegerParameterRepelling ⟨967239379883, -1683303833008, 22010774⟩) : (⟨(15847 / 16384), (31695 / 32768), (-55159 / 32768), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2769 (h : IntegerParameterRepelling ⟨967269897461, -1683334350586, 22010774⟩) : (⟨(31695 / 32768), (1981 / 2048), (-6895 / 4096), (-55159 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2770 (h : IntegerParameterRepelling ⟨967269897461, -1683303833008, 22010774⟩) : (⟨(31695 / 32768), (1981 / 2048), (-55159 / 32768), (-27579 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2771 (h : IntegerParameterRepelling ⟨967254638672, -1683258056641, 44021544⟩) : (⟨(15847 / 16384), (1981 / 2048), (-27579 / 16384), (-13789 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2772 (h : IntegerParameterRepelling ⟨967224121094, -1683166503906, 88043084⟩) : (⟨(7923 / 8192), (1981 / 2048), (-13789 / 8192), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2773 (h : IntegerParameterRepelling ⟨966918945312, -1682983398438, 176086165⟩) : (⟨(495 / 512), (3961 / 4096), (-3447 / 2048), (-6893 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2774 (h : IntegerParameterRepelling ⟨966918945312, -1682739257812, 176086165⟩) : (⟨(495 / 512), (3961 / 4096), (-6893 / 4096), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2775 (h : IntegerParameterRepelling ⟨967163085938, -1682983398438, 176086165⟩) : (⟨(3961 / 4096), (1981 / 2048), (-3447 / 2048), (-6893 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2776 (h : IntegerParameterRepelling ⟨967163085938, -1682739257812, 176086165⟩) : (⟨(3961 / 4096), (1981 / 2048), (-6893 / 4096), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2777 (h : IntegerParameterRepelling ⟨967315673828, -1683563232422, 44021544⟩) : (⟨(1981 / 2048), (15849 / 16384), (-431 / 256), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2778 (h : IntegerParameterRepelling ⟨967300415039, -1683517456055, 22010774⟩) : (⟨(1981 / 2048), (31697 / 32768), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2779 (h : IntegerParameterRepelling ⟨967300415039, -1683486938477, 22010774⟩) : (⟨(1981 / 2048), (31697 / 32768), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2780 (h : IntegerParameterRepelling ⟨967330932617, -1683517456055, 22010774⟩) : (⟨(31697 / 32768), (15849 / 16384), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2781 (h : ∀ c : ℂ, ‖c - (⟨(126789 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(31697 / 32768), (63395 / 65536), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126789 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2782 (h : IntegerParameterRepelling ⟨967323303223, -1683479309082, 11005389⟩) : (⟨(31697 / 32768), (63395 / 65536), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2783 (h : ∀ c : ℂ, ‖c - (⟨(126791 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(63395 / 65536), (15849 / 16384), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126791 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2784 (h : ∀ c : ℂ, ‖c - (⟨(126791 / 131072), (-220657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(63395 / 65536), (15849 / 16384), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126791 / 131072), (-220657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2785 (h : ∀ c : ℂ, ‖c - (⟨(63397 / 65536), (-110335 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (31699 / 32768), (-431 / 256), (-55167 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63397 / 65536), (-110335 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2786 (h : ∀ c : ℂ, ‖c - (⟨(63397 / 65536), (-110333 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (31699 / 32768), (-55167 / 32768), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63397 / 65536), (-110333 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2787 (h : ∀ c : ℂ, ‖c - (⟨(63399 / 65536), (-110335 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(31699 / 32768), (7925 / 8192), (-431 / 256), (-55167 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63399 / 65536), (-110335 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2788 (h : ∀ c : ℂ, ‖c - (⟨(63399 / 65536), (-110333 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(31699 / 32768), (7925 / 8192), (-55167 / 32768), (-27583 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63399 / 65536), (-110333 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2789 (h : ∀ c : ℂ, ‖c - (⟨(126793 / 131072), (-110331 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (63397 / 65536), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126793 / 131072), (-110331 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2790 (h : ∀ c : ℂ, ‖c - (⟨(126795 / 131072), (-110331 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(63397 / 65536), (31699 / 32768), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126795 / 131072), (-110331 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2791 (h : ∀ c : ℂ, ‖c - (⟨(126793 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (63397 / 65536), (-55165 / 32768), (-110329 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126793 / 131072), (-220659 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2792 (h : ∀ c : ℂ, ‖c - (⟨(126793 / 131072), (-220657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(15849 / 16384), (63397 / 65536), (-110329 / 65536), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126793 / 131072), (-220657 / 131072), (6521908912666391107 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2793 (h : ∀ c : ℂ, ‖c - (⟨(126795 / 131072), (-110329 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(63397 / 65536), (31699 / 32768), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(126795 / 131072), (-110329 / 65536), (20624086856177974295 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2794 (h : ∀ c : ℂ, ‖c - (⟨(63399 / 65536), (-110331 / 65536), (13043817825332782213 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(31699 / 32768), (7925 / 8192), (-27583 / 16384), (-55165 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(63399 / 65536), (-110331 / 65536), (13043817825332782213 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2795 (h : IntegerParameterRepelling ⟨967391967773, -1683486938477, 22010774⟩) : (⟨(31699 / 32768), (7925 / 8192), (-55165 / 32768), (-13791 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2796 (h : IntegerParameterRepelling ⟨967300415039, -1683456420898, 22010774⟩) : (⟨(1981 / 2048), (31697 / 32768), (-13791 / 8192), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2797 (h : IntegerParameterRepelling ⟨967300415039, -1683425903320, 22010774⟩) : (⟨(1981 / 2048), (31697 / 32768), (-55163 / 32768), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2798 (h : IntegerParameterRepelling ⟨967323303223, -1683464050293, 11005389⟩) : (⟨(31697 / 32768), (63395 / 65536), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2799 (h : IntegerParameterRepelling ⟨967323303223, -1683448791504, 11005389⟩) : (⟨(31697 / 32768), (63395 / 65536), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2800 (h : ∀ c : ℂ, ‖c - (⟨(253581 / 262144), (-220655 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(63395 / 65536), (126791 / 131072), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(253581 / 262144), (-220655 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2801 (h : ∀ c : ℂ, ‖c - (⟨(253583 / 262144), (-220655 / 131072), (2578010857022246787 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(126791 / 131072), (15849 / 16384), (-13791 / 8192), (-110327 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(253583 / 262144), (-220655 / 131072), (2578010857022246787 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2802 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(63395 / 65536), (126791 / 131072), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2803 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(126791 / 131072), (15849 / 16384), (-110327 / 65536), (-55163 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2804 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(31697 / 32768), (15849 / 16384), (-55163 / 32768), (-27581 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2805 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(1981 / 2048), (15849 / 16384), (-27581 / 16384), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2806 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(15849 / 16384), (7925 / 8192), (-13791 / 8192), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2807 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(7925 / 8192), (3963 / 4096), (-431 / 256), (-6895 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2808 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(1981 / 2048), (3963 / 4096), (-6895 / 4096), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2809 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(3963 / 4096), (991 / 1024), (-431 / 256), (-3447 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2810 (h : IntegerParameterNotCommon ⟨967318887463, -1683379212662, 1000000100⟩) : (⟨(1981 / 2048), (991 / 1024), (-3447 / 2048), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox2811 (h : IntegerParameterRepelling ⟨967285156250, -1682128906250, 704344649⟩) : (⟨(495 / 512), (991 / 1024), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2812 (h : IntegerParameterRepelling ⟨968261718750, -1683105468750, 704344649⟩) : (⟨(991 / 1024), (31 / 32), (-431 / 256), (-1723 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2813 (h : IntegerParameterRepelling ⟨968261718750, -1682128906250, 704344649⟩) : (⟨(991 / 1024), (31 / 32), (-1723 / 1024), (-861 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2814 (h : IntegerParameterRepelling ⟨967773437500, -1680664062500, 1408689294⟩) : (⟨(495 / 512), (31 / 32), (-861 / 512), (-215 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2815 (h : IntegerParameterRepelling ⟨962890625000, -1677734375000, 2817378585⟩) : (⟨(123 / 128), (247 / 256), (-215 / 128), (-429 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
