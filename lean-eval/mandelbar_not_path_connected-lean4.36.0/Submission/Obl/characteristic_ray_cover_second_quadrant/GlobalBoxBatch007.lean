import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch006

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0896 (h : ∀ c : ℂ, ‖c - (⟨(-15123 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-7561 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15123 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0897 (h : ∀ c : ℂ, ‖c - (⟨(-15121 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7561 / 4096), (-945 / 512), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15121 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0898 (h : ∀ c : ℂ, ‖c - (⟨(-7567 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-3783 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7567 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0899 (h : ∀ c : ℂ, ‖c - (⟨(-7567 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-3783 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7567 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0900 (h : ∀ c : ℂ, ‖c - (⟨(-7565 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3783 / 2048), (-1891 / 1024), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7565 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0901 (h : ∀ c : ℂ, ‖c - (⟨(-7565 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3783 / 2048), (-1891 / 1024), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7565 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0902 (h : ∀ c : ℂ, ‖c - (⟨(-7567 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-3783 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7567 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0903 (h : ∀ c : ℂ, ‖c - (⟨(-7565 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3783 / 2048), (-1891 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7565 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0904 (h : ∀ c : ℂ, ‖c - (⟨(-7563 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-3781 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7563 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0905 (h : ∀ c : ℂ, ‖c - (⟨(-7563 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-3781 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7563 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0906 (h : ∀ c : ℂ, ‖c - (⟨(-7561 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-945 / 512), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7561 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0907 (h : ∀ c : ℂ, ‖c - (⟨(-7561 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-945 / 512), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7561 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0908 (h : ∀ c : ℂ, ‖c - (⟨(-7563 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-3781 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7563 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0909 (h : ∀ c : ℂ, ‖c - (⟨(-7561 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3781 / 2048), (-945 / 512), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7561 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0910 (h : IntegerParameterRepelling ⟨-1845581054688, 122070312, 176086165⟩) : (⟨(-945 / 512), (-7559 / 4096), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0911 (h : IntegerParameterRepelling ⟨-1845581054688, 366210938, 176086165⟩) : (⟨(-945 / 512), (-7559 / 4096), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0912 (h : IntegerParameterRepelling ⟨-1845336914062, 122070312, 176086165⟩) : (⟨(-7559 / 4096), (-3779 / 2048), 0, (1 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0913 (h : IntegerParameterRepelling ⟨-1845336914062, 366210938, 176086165⟩) : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 4096), (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0914 (h : IntegerParameterRepelling ⟨-1845581054688, 610351562, 176086165⟩) : (⟨(-945 / 512), (-7559 / 4096), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0915 (h : ∀ c : ℂ, ‖c - (⟨(-30239 / 16384), (7 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-15119 / 8192), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30239 / 16384), (7 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0916 (h : ∀ c : ℂ, ‖c - (⟨(-30237 / 16384), (7 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15119 / 8192), (-7559 / 4096), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-30237 / 16384), (7 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0917 (h : IntegerParameterRepelling ⟨-1845336914062, 610351562, 176086165⟩) : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 2048), (3 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0918 (h : IntegerParameterRepelling ⟨-1845336914062, 854492188, 176086165⟩) : (⟨(-7559 / 4096), (-3779 / 2048), (3 / 4096), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0919 (h : IntegerParameterRepelling ⟨-1844970703125, 244140625, 352172326⟩) : (⟨(-3779 / 2048), (-1889 / 1024), 0, (1 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0920 (h : IntegerParameterRepelling ⟨-1844970703125, 732421875, 352172326⟩) : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 2048), (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0921 (h : ∀ c : ℂ, ‖c - (⟨(-15119 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-7559 / 4096), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15119 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0922 (h : ∀ c : ℂ, ‖c - (⟨(-15119 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-7559 / 4096), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15119 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0923 (h : ∀ c : ℂ, ‖c - (⟨(-15117 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7559 / 4096), (-3779 / 2048), (1 / 1024), (5 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15117 / 8192), (9 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0924 (h : ∀ c : ℂ, ‖c - (⟨(-15117 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7559 / 4096), (-3779 / 2048), (5 / 4096), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15117 / 8192), (11 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0925 (h : ∀ c : ℂ, ‖c - (⟨(-15119 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-7559 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15119 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0926 (h : ∀ c : ℂ, ‖c - (⟨(-15117 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7559 / 4096), (-3779 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15117 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0927 (h : IntegerParameterRepelling ⟨-1844970703125, 1220703125, 352172326⟩) : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0928 (h : ∀ c : ℂ, ‖c - (⟨(-15115 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3779 / 2048), (-7557 / 4096), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15115 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0929 (h : ∀ c : ℂ, ‖c - (⟨(-15113 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7557 / 4096), (-1889 / 1024), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-15113 / 8192), (7 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0930 (h : IntegerParameterRepelling ⟨-1844238281250, 488281250, 704344649⟩) : (⟨(-1889 / 1024), (-59 / 32), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0931 (h : IntegerParameterRepelling ⟨-1844482421875, 1220703125, 352172326⟩) : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0932 (h : IntegerParameterRepelling ⟨-1844482421875, 1708984375, 352172326⟩) : (⟨(-1889 / 1024), (-3777 / 2048), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0933 (h : IntegerParameterRepelling ⟨-1843994140625, 1220703125, 352172326⟩) : (⟨(-3777 / 2048), (-59 / 32), (1 / 1024), (3 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0934 (h : IntegerParameterRepelling ⟨-1843994140625, 1708984375, 352172326⟩) : (⟨(-3777 / 2048), (-59 / 32), (3 / 2048), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0935 (h : ∀ c : ℂ, ‖c - (⟨(-7559 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-3779 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7559 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0936 (h : ∀ c : ℂ, ‖c - (⟨(-7559 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-3779 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7559 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0937 (h : ∀ c : ℂ, ‖c - (⟨(-7557 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3779 / 2048), (-1889 / 1024), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7557 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0938 (h : ∀ c : ℂ, ‖c - (⟨(-7557 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3779 / 2048), (-1889 / 1024), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7557 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0939 (h : ∀ c : ℂ, ‖c - (⟨(-7559 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-3779 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7559 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0940 (h : ∀ c : ℂ, ‖c - (⟨(-7557 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3779 / 2048), (-1889 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7557 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0941 (h : ∀ c : ℂ, ‖c - (⟨(-7555 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-3777 / 2048), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7555 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0942 (h : ∀ c : ℂ, ‖c - (⟨(-7555 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-3777 / 2048), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7555 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0943 (h : ∀ c : ℂ, ‖c - (⟨(-7553 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3777 / 2048), (-59 / 32), (1 / 512), (5 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7553 / 4096), (9 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0944 (h : ∀ c : ℂ, ‖c - (⟨(-7553 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3777 / 2048), (-59 / 32), (5 / 2048), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7553 / 4096), (11 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0945 (h : ∀ c : ℂ, ‖c - (⟨(-7555 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-3777 / 2048), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7555 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0946 (h : ∀ c : ℂ, ‖c - (⟨(-7553 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3777 / 2048), (-59 / 32), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7553 / 4096), (7 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0947 (h : ∀ c : ℂ, ‖c - (⟨(-3783 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-1891 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3783 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0948 (h : ∀ c : ℂ, ‖c - (⟨(-3783 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-1891 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3783 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0949 (h : ∀ c : ℂ, ‖c - (⟨(-3781 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-945 / 512), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3781 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0950 (h : ∀ c : ℂ, ‖c - (⟨(-3781 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-945 / 512), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3781 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0951 (h : ∀ c : ℂ, ‖c - (⟨(-3783 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-1891 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3783 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0952 (h : ∀ c : ℂ, ‖c - (⟨(-3781 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1891 / 1024), (-945 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3781 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0953 (h : ∀ c : ℂ, ‖c - (⟨(-3779 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-1889 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3779 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0954 (h : ∀ c : ℂ, ‖c - (⟨(-3779 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-1889 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3779 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0955 (h : ∀ c : ℂ, ‖c - (⟨(-3777 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-59 / 32), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3777 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0956 (h : ∀ c : ℂ, ‖c - (⟨(-3777 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-59 / 32), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3777 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0957 (h : ∀ c : ℂ, ‖c - (⟨(-3779 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-1889 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3779 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0958 (h : ∀ c : ℂ, ‖c - (⟨(-3777 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1889 / 1024), (-59 / 32), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3777 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0959 (h : ∀ c : ℂ, ‖c - (⟨(-1895 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-947 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1895 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0960 (h : ∀ c : ℂ, ‖c - (⟨(-1895 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-947 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1895 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0961 (h : ∀ c : ℂ, ‖c - (⟨(-1893 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-947 / 512), (-473 / 256), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1893 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0962 (h : ∀ c : ℂ, ‖c - (⟨(-1893 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-947 / 512), (-473 / 256), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1893 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0963 (h : ∀ c : ℂ, ‖c - (⟨(-947 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-473 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-947 / 512), (7 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0964 (h : ∀ c : ℂ, ‖c - (⟨(-1891 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-945 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1891 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0965 (h : ∀ c : ℂ, ‖c - (⟨(-1891 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-945 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1891 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0966 (h : ∀ c : ℂ, ‖c - (⟨(-1889 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-59 / 32), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1889 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0967 (h : ∀ c : ℂ, ‖c - (⟨(-1889 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-59 / 32), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1889 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0968 (h : ∀ c : ℂ, ‖c - (⟨(-1891 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-945 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1891 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0969 (h : ∀ c : ℂ, ‖c - (⟨(-1889 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-945 / 512), (-59 / 32), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1889 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0970 (h : ∀ c : ℂ, ‖c - (⟨(-951 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-475 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-951 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0971 (h : ∀ c : ℂ, ‖c - (⟨(-949 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-475 / 256), (-237 / 128), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-949 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0972 (h : ∀ c : ℂ, ‖c - (⟨(-475 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-237 / 128), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-475 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0973 (h : ∀ c : ℂ, ‖c - (⟨(-947 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-473 / 256), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-947 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0974 (h : ∀ c : ℂ, ‖c - (⟨(-945 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-473 / 256), (-59 / 32), (1 / 64), (3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-945 / 512), (5 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0975 (h : ∀ c : ℂ, ‖c - (⟨(-473 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-59 / 32), (3 / 128), (1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-473 / 256), (7 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0976 (h : ∀ c : ℂ, ‖c - (⟨(-479 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-239 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-479 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0977 (h : ∀ c : ℂ, ‖c - (⟨(-479 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-239 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-479 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0978 (h : ∀ c : ℂ, ‖c - (⟨(-477 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-239 / 128), (-119 / 64), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-477 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0979 (h : ∀ c : ℂ, ‖c - (⟨(-477 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-239 / 128), (-119 / 64), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-477 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0980 (h : ∀ c : ℂ, ‖c - (⟨(-239 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-15 / 8), (-119 / 64), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-239 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0981 (h : ∀ c : ℂ, ‖c - (⟨(-475 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-237 / 128), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-475 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0982 (h : ∀ c : ℂ, ‖c - (⟨(-475 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-237 / 128), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-475 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0983 (h : ∀ c : ℂ, ‖c - (⟨(-473 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-59 / 32), (1 / 32), (5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-473 / 256), (9 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0984 (h : ∀ c : ℂ, ‖c - (⟨(-473 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-237 / 128), (-59 / 32), (5 / 128), (3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-473 / 256), (11 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0985 (h : ∀ c : ℂ, ‖c - (⟨(-237 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-119 / 64), (-59 / 32), (3 / 64), (1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-237 / 128), (7 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0986 (h : IntegerParameterRepelling ⟨-1843261718750, 488281250, 704344649⟩) : (⟨(-59 / 32), (-1887 / 1024), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0987 (h : IntegerParameterRepelling ⟨-1843261718750, 1464843750, 704344649⟩) : (⟨(-59 / 32), (-1887 / 1024), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0988 (h : IntegerParameterRepelling ⟨-1842285156250, 488281250, 704344649⟩) : (⟨(-1887 / 1024), (-943 / 512), 0, (1 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0989 (h : IntegerParameterRepelling ⟨-1842285156250, 1464843750, 704344649⟩) : (⟨(-1887 / 1024), (-943 / 512), (1 / 1024), (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0990 (h : IntegerParameterRepelling ⟨-1843261718750, 2441406250, 704344649⟩) : (⟨(-59 / 32), (-1887 / 1024), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0991 (h : IntegerParameterRepelling ⟨-1843261718750, 3417968750, 704344649⟩) : (⟨(-59 / 32), (-1887 / 1024), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0992 (h : IntegerParameterRepelling ⟨-1842285156250, 2441406250, 704344649⟩) : (⟨(-1887 / 1024), (-943 / 512), (1 / 512), (3 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0993 (h : IntegerParameterRepelling ⟨-1842285156250, 3417968750, 704344649⟩) : (⟨(-1887 / 1024), (-943 / 512), (3 / 1024), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0994 (h : IntegerParameterRepelling ⟨-1840820312500, 976562500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), 0, (1 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0995 (h : IntegerParameterRepelling ⟨-1840820312500, 2929687500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), (1 / 512), (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0996 (h : ∀ c : ℂ, ‖c - (⟨(-3775 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-1887 / 1024), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3775 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0997 (h : ∀ c : ℂ, ‖c - (⟨(-3775 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-1887 / 1024), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3775 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0998 (h : ∀ c : ℂ, ‖c - (⟨(-3773 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1887 / 1024), (-943 / 512), (1 / 256), (5 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3773 / 2048), (9 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0999 (h : ∀ c : ℂ, ‖c - (⟨(-3773 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1887 / 1024), (-943 / 512), (5 / 1024), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3773 / 2048), (11 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1000 (h : ∀ c : ℂ, ‖c - (⟨(-3775 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-1887 / 1024), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3775 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1001 (h : ∀ c : ℂ, ‖c - (⟨(-3773 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1887 / 1024), (-943 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3773 / 2048), (7 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1002 (h : IntegerParameterRepelling ⟨-1840820312500, 4882812500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1003 (h : IntegerParameterRepelling ⟨-1840820312500, 6835937500, 1408689294⟩) : (⟨(-943 / 512), (-471 / 256), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1004 (h : IntegerParameterRepelling ⟨-1837890625000, 1953125000, 2817378585⟩) : (⟨(-471 / 256), (-235 / 128), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1005 (h : IntegerParameterRepelling ⟨-1838867187500, 4882812500, 1408689294⟩) : (⟨(-471 / 256), (-941 / 512), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1006 (h : ∀ c : ℂ, ‖c - (⟨(-1883 / 1024), (7 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-941 / 512), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1883 / 1024), (7 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1007 (h : IntegerParameterRepelling ⟨-1836914062500, 4882812500, 1408689294⟩) : (⟨(-941 / 512), (-235 / 128), (1 / 256), (3 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1008 (h : ∀ c : ℂ, ‖c - (⟨(-1881 / 1024), (7 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-941 / 512), (-235 / 128), (3 / 512), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1881 / 1024), (7 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1009 (h : ∀ c : ℂ, ‖c - (⟨(-1887 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-943 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1887 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1010 (h : ∀ c : ℂ, ‖c - (⟨(-1887 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-943 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1887 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1011 (h : ∀ c : ℂ, ‖c - (⟨(-1885 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-943 / 512), (-471 / 256), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1885 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1012 (h : ∀ c : ℂ, ‖c - (⟨(-1885 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-943 / 512), (-471 / 256), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1885 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1013 (h : ∀ c : ℂ, ‖c - (⟨(-1887 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-59 / 32), (-943 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1887 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1014 (h : ∀ c : ℂ, ‖c - (⟨(-1885 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-943 / 512), (-471 / 256), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1885 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1015 (h : ∀ c : ℂ, ‖c - (⟨(-1883 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-941 / 512), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1883 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1016 (h : ∀ c : ℂ, ‖c - (⟨(-1883 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-941 / 512), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1883 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1017 (h : ∀ c : ℂ, ‖c - (⟨(-1881 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-941 / 512), (-235 / 128), (1 / 128), (5 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1881 / 1024), (9 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1018 (h : ∀ c : ℂ, ‖c - (⟨(-1881 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-941 / 512), (-235 / 128), (5 / 512), (3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1881 / 1024), (11 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1019 (h : ∀ c : ℂ, ‖c - (⟨(-1883 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-471 / 256), (-941 / 512), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1883 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1020 (h : ∀ c : ℂ, ‖c - (⟨(-1881 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-941 / 512), (-235 / 128), (3 / 256), (1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1881 / 1024), (7 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1021 (h : IntegerParameterRepelling ⟨-1833984375000, 1953125000, 2817378585⟩) : (⟨(-235 / 128), (-469 / 256), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1022 (h : IntegerParameterRepelling ⟨-1833984375000, 5859375000, 2817378585⟩) : (⟨(-235 / 128), (-469 / 256), (1 / 256), (1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1023 (h : IntegerParameterRepelling ⟨-1830078125000, 1953125000, 2817378585⟩) : (⟨(-469 / 256), (-117 / 64), 0, (1 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
