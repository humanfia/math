import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalBoxBatch014

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox1920 (h : ∀ c : ℂ, ‖c - (⟨(-9497 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4749 / 4096), (-1187 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9497 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1921 (h : ∀ c : ℂ, ‖c - (⟨(-9499 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2375 / 2048), (-4749 / 4096), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9499 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1922 (h : ∀ c : ℂ, ‖c - (⟨(-9497 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4749 / 4096), (-1187 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9497 / 8192), (739 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1923 (h : IntegerParameterRepelling ⟨-1159667968750, 181152343750, 704344649⟩) : (⟨(-297 / 256), (-1187 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1924 (h : ∀ c : ℂ, ‖c - (⟨(-9495 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1187 / 1024), (-4747 / 4096), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9495 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1925 (h : ∀ c : ℂ, ‖c - (⟨(-9493 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-4747 / 4096), (-2373 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9493 / 8192), (737 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1926 (h : ∀ c : ℂ, ‖c - (⟨(-4747 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1187 / 1024), (-2373 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4747 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1927 (h : ∀ c : ℂ, ‖c - (⟨(-4745 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2373 / 2048), (-593 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4745 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1928 (h : ∀ c : ℂ, ‖c - (⟨(-4745 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2373 / 2048), (-593 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4745 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1929 (h : IntegerParameterRepelling ⟨-1158935546875, 180908203125, 352172326⟩) : (⟨(-1187 / 1024), (-2373 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1930 (h : IntegerParameterRepelling ⟨-1158935546875, 181396484375, 352172326⟩) : (⟨(-1187 / 1024), (-2373 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1931 (h : ∀ c : ℂ, ‖c - (⟨(-4745 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2373 / 2048), (-593 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4745 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1932 (h : IntegerParameterRepelling ⟨-1158447265625, 181396484375, 352172326⟩) : (⟨(-2373 / 2048), (-593 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1933 (h : IntegerParameterRepelling ⟨-1159179687500, 182617187500, 1408689294⟩) : (⟨(-297 / 256), (-593 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1934 (h : ∀ c : ℂ, ‖c - (⟨(-4743 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-593 / 512), (-2371 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4743 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1935 (h : ∀ c : ℂ, ‖c - (⟨(-4743 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-593 / 512), (-2371 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4743 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1936 (h : ∀ c : ℂ, ‖c - (⟨(-4741 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2371 / 2048), (-1185 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4741 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1937 (h : ∀ c : ℂ, ‖c - (⟨(-4741 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2371 / 2048), (-1185 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4741 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1938 (h : ∀ c : ℂ, ‖c - (⟨(-4743 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-593 / 512), (-2371 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4743 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1939 (h : ∀ c : ℂ, ‖c - (⟨(-4743 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-593 / 512), (-2371 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4743 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1940 (h : ∀ c : ℂ, ‖c - (⟨(-4741 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2371 / 2048), (-1185 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4741 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1941 (h : ∀ c : ℂ, ‖c - (⟨(-4741 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2371 / 2048), (-1185 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4741 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1942 (h : ∀ c : ℂ, ‖c - (⟨(-4739 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1185 / 1024), (-2369 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4739 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1943 (h : ∀ c : ℂ, ‖c - (⟨(-4739 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1185 / 1024), (-2369 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4739 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1944 (h : ∀ c : ℂ, ‖c - (⟨(-4737 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2369 / 2048), (-37 / 32), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4737 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1945 (h : ∀ c : ℂ, ‖c - (⟨(-4737 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2369 / 2048), (-37 / 32), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4737 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1946 (h : ∀ c : ℂ, ‖c - (⟨(-4739 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1185 / 1024), (-2369 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4739 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1947 (h : ∀ c : ℂ, ‖c - (⟨(-4739 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1185 / 1024), (-2369 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4739 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1948 (h : ∀ c : ℂ, ‖c - (⟨(-4737 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2369 / 2048), (-37 / 32), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4737 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1949 (h : ∀ c : ℂ, ‖c - (⟨(-4737 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2369 / 2048), (-37 / 32), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4737 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1950 (h : IntegerParameterRepelling ⟨-1157714843750, 182128906250, 704344649⟩) : (⟨(-593 / 512), (-1185 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1951 (h : IntegerParameterRepelling ⟨-1157714843750, 183105468750, 704344649⟩) : (⟨(-593 / 512), (-1185 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1952 (h : IntegerParameterRepelling ⟨-1156982421875, 181884765625, 352172326⟩) : (⟨(-1185 / 1024), (-2369 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1953 (h : IntegerParameterRepelling ⟨-1156982421875, 182373046875, 352172326⟩) : (⟨(-1185 / 1024), (-2369 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1954 (h : ∀ c : ℂ, ‖c - (⟨(-4737 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2369 / 2048), (-37 / 32), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4737 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1955 (h : IntegerParameterRepelling ⟨-1156494140625, 182373046875, 352172326⟩) : (⟨(-2369 / 2048), (-37 / 32), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1956 (h : IntegerParameterRepelling ⟨-1156738281250, 183105468750, 704344649⟩) : (⟨(-1185 / 1024), (-37 / 32), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1957 (h : IntegerParameterRepelling ⟨-1159179687500, 184570312500, 1408689294⟩) : (⟨(-297 / 256), (-593 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1958 (h : IntegerParameterRepelling ⟨-1159179687500, 186523437500, 1408689294⟩) : (⟨(-297 / 256), (-593 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1959 (h : IntegerParameterRepelling ⟨-1157226562500, 184570312500, 1408689294⟩) : (⟨(-593 / 512), (-37 / 32), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1960 (h : IntegerParameterRepelling ⟨-1157226562500, 186523437500, 1408689294⟩) : (⟨(-593 / 512), (-37 / 32), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1961 (h : IntegerParameterRepelling ⟨-1148437500000, 132812500000, 11269514329⟩) : (⟨(-37 / 32), (-73 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1962 (h : IntegerParameterRepelling ⟨-1148437500000, 148437500000, 11269514329⟩) : (⟨(-37 / 32), (-73 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1963 (h : IntegerParameterRepelling ⟨-1132812500000, 132812500000, 11269514329⟩) : (⟨(-73 / 64), (-9 / 8), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1964 (h : IntegerParameterRepelling ⟨-1132812500000, 148437500000, 11269514329⟩) : (⟨(-73 / 64), (-9 / 8), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1965 (h : IntegerParameterRepelling ⟨-1152343750000, 160156250000, 5634757166⟩) : (⟨(-37 / 32), (-147 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1966 (h : IntegerParameterRepelling ⟨-1152343750000, 167968750000, 5634757166⟩) : (⟨(-37 / 32), (-147 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1967 (h : IntegerParameterRepelling ⟨-1144531250000, 160156250000, 5634757166⟩) : (⟨(-147 / 128), (-73 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1968 (h : IntegerParameterRepelling ⟨-1144531250000, 167968750000, 5634757166⟩) : (⟨(-147 / 128), (-73 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1969 (h : IntegerParameterRepelling ⟨-1154296875000, 173828125000, 2817378585⟩) : (⟨(-37 / 32), (-295 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1970 (h : IntegerParameterRepelling ⟨-1155273437500, 176757812500, 1408689294⟩) : (⟨(-37 / 32), (-591 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1971 (h : IntegerParameterRepelling ⟨-1155273437500, 178710937500, 1408689294⟩) : (⟨(-37 / 32), (-591 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1972 (h : IntegerParameterRepelling ⟨-1153320312500, 176757812500, 1408689294⟩) : (⟨(-591 / 512), (-295 / 256), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1973 (h : IntegerParameterRepelling ⟨-1153320312500, 178710937500, 1408689294⟩) : (⟨(-591 / 512), (-295 / 256), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1974 (h : IntegerParameterRepelling ⟨-1150390625000, 173828125000, 2817378585⟩) : (⟨(-295 / 256), (-147 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1975 (h : IntegerParameterRepelling ⟨-1150390625000, 177734375000, 2817378585⟩) : (⟨(-295 / 256), (-147 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1976 (h : ∀ c : ℂ, ‖c - (⟨(-4735 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-2367 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4735 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1977 (h : ∀ c : ℂ, ‖c - (⟨(-4735 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-2367 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4735 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1978 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (737 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1979 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (739 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1980 (h : ∀ c : ℂ, ‖c - (⟨(-4735 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-2367 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4735 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1981 (h : ∀ c : ℂ, ‖c - (⟨(-4735 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-2367 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4735 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1982 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1983 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1984 (h : IntegerParameterRepelling ⟨-1154785156250, 180175781250, 704344649⟩) : (⟨(-1183 / 1024), (-591 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1985 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1986 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1987 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1988 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1989 (h : ∀ c : ℂ, ‖c - (⟨(-4735 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-37 / 32), (-2367 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4735 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1990 (h : IntegerParameterRepelling ⟨-1156005859375, 182373046875, 352172326⟩) : (⟨(-37 / 32), (-2367 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1991 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1992 (h : ∀ c : ℂ, ‖c - (⟨(-4733 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2367 / 2048), (-1183 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4733 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1993 (h : IntegerParameterRepelling ⟨-1155761718750, 183105468750, 704344649⟩) : (⟨(-37 / 32), (-1183 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox1994 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1995 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1996 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1997 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1998 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox1999 (h : ∀ c : ℂ, ‖c - (⟨(-4731 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1183 / 1024), (-2365 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4731 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2000 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2001 (h : ∀ c : ℂ, ‖c - (⟨(-4729 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2365 / 2048), (-591 / 512), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4729 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2002 (h : IntegerParameterRepelling ⟨-1153808593750, 180175781250, 704344649⟩) : (⟨(-591 / 512), (-1181 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2003 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2004 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2005 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (741 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2006 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (743 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2007 (h : IntegerParameterRepelling ⟨-1152832031250, 180175781250, 704344649⟩) : (⟨(-1181 / 1024), (-295 / 256), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2008 (h : IntegerParameterRepelling ⟨-1152832031250, 181152343750, 704344649⟩) : (⟨(-1181 / 1024), (-295 / 256), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2009 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2010 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2011 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2012 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2013 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2014 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2015 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2016 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2017 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2018 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2019 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (745 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2020 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (747 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2021 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2022 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2023 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (749 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2024 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (751 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2025 (h : IntegerParameterRepelling ⟨-1155761718750, 184082031250, 704344649⟩) : (⟨(-37 / 32), (-1183 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2026 (h : IntegerParameterRepelling ⟨-1155761718750, 185058593750, 704344649⟩) : (⟨(-37 / 32), (-1183 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2027 (h : IntegerParameterRepelling ⟨-1154785156250, 184082031250, 704344649⟩) : (⟨(-1183 / 1024), (-591 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2028 (h : IntegerParameterRepelling ⟨-1154785156250, 185058593750, 704344649⟩) : (⟨(-1183 / 1024), (-591 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2029 (h : IntegerParameterRepelling ⟨-1155273437500, 186523437500, 1408689294⟩) : (⟨(-37 / 32), (-591 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2030 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2031 (h : ∀ c : ℂ, ‖c - (⟨(-4727 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-2363 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4727 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2032 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2033 (h : ∀ c : ℂ, ‖c - (⟨(-4725 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-2363 / 2048), (-1181 / 1024), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4725 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2034 (h : IntegerParameterRepelling ⟨-1153808593750, 185058593750, 704344649⟩) : (⟨(-591 / 512), (-1181 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2035 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (753 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2036 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (755 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2037 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (377 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2038 (h : ∀ c : ℂ, ‖c - (⟨(-4723 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-2361 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4723 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2039 (h : ∀ c : ℂ, ‖c - (⟨(-4721 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-2361 / 2048), (-295 / 256), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-4721 / 4096), (379 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2040 (h : IntegerParameterRepelling ⟨-1153808593750, 186035156250, 704344649⟩) : (⟨(-591 / 512), (-1181 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2041 (h : ∀ c : ℂ, ‖c - (⟨(-2363 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-591 / 512), (-1181 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2363 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2042 (h : IntegerParameterRepelling ⟨-1152832031250, 186035156250, 704344649⟩) : (⟨(-1181 / 1024), (-295 / 256), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2043 (h : ∀ c : ℂ, ‖c - (⟨(-2361 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1181 / 1024), (-295 / 256), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-2361 / 2048), (383 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox2044 (h : IntegerParameterRepelling ⟨-1151855468750, 180175781250, 704344649⟩) : (⟨(-295 / 256), (-1179 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2045 (h : IntegerParameterRepelling ⟨-1151855468750, 181152343750, 704344649⟩) : (⟨(-295 / 256), (-1179 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2046 (h : IntegerParameterRepelling ⟨-1150878906250, 180175781250, 704344649⟩) : (⟨(-1179 / 1024), (-589 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox2047 (h : IntegerParameterRepelling ⟨-1150878906250, 181152343750, 704344649⟩) : (⟨(-1179 / 1024), (-589 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
