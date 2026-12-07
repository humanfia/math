import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionCover

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox3072 (h : ∀ c : ℂ, ‖c - (⟨(149 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(37 / 128), (75 / 256), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(149 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3073 (h : ∀ c : ℂ, ‖c - (⟨(151 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(75 / 256), (19 / 64), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(151 / 512), (441 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3074 (h : ∀ c : ℂ, ‖c - (⟨(151 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(75 / 256), (19 / 64), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(151 / 512), (443 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3075 (h : ∀ c : ℂ, ‖c - (⟨(149 / 512), (223 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(37 / 128), (75 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(149 / 512), (223 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3076 (h : ∀ c : ℂ, ‖c - (⟨(151 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(75 / 256), (19 / 64), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(151 / 512), (445 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3077 (h : ∀ c : ℂ, ‖c - (⟨(151 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(75 / 256), (19 / 64), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(151 / 512), (447 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox3078 (h : IntegerParameterRepelling ⟨298828125000, 845703125000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3079 (h : IntegerParameterRepelling ⟨298828125000, 849609375000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3080 (h : IntegerParameterRepelling ⟨302734375000, 845703125000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3081 (h : IntegerParameterRepelling ⟨301757812500, 848632812500, 1408689294⟩) : (⟨(77 / 256), (155 / 512), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3082 (h : IntegerParameterRepelling ⟨301757812500, 850585937500, 1408689294⟩) : (⟨(77 / 256), (155 / 512), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3083 (h : IntegerParameterRepelling ⟨303710937500, 848632812500, 1408689294⟩) : (⟨(155 / 512), (39 / 128), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3084 (h : IntegerParameterRepelling ⟨303710937500, 850585937500, 1408689294⟩) : (⟨(155 / 512), (39 / 128), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3085 (h : IntegerParameterRepelling ⟨298828125000, 853515625000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3086 (h : IntegerParameterRepelling ⟨298828125000, 857421875000, 2817378585⟩) : (⟨(19 / 64), (77 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3087 (h : IntegerParameterRepelling ⟨301757812500, 852539062500, 1408689294⟩) : (⟨(77 / 256), (155 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3088 (h : IntegerParameterRepelling ⟨301757812500, 854492187500, 1408689294⟩) : (⟨(77 / 256), (155 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3089 (h : IntegerParameterRepelling ⟨303710937500, 852539062500, 1408689294⟩) : (⟨(155 / 512), (39 / 128), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3090 (h : IntegerParameterRepelling ⟨303710937500, 854492187500, 1408689294⟩) : (⟨(155 / 512), (39 / 128), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3091 (h : IntegerParameterRepelling ⟨302734375000, 857421875000, 2817378585⟩) : (⟨(77 / 256), (39 / 128), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3092 (h : IntegerParameterRepelling ⟨306640625000, 845703125000, 2817378585⟩) : (⟨(39 / 128), (79 / 256), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3093 (h : IntegerParameterRepelling ⟨305664062500, 848632812500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3094 (h : IntegerParameterRepelling ⟨305664062500, 850585937500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3095 (h : IntegerParameterRepelling ⟨307617187500, 848632812500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (217 / 256), (435 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3096 (h : IntegerParameterRepelling ⟨307617187500, 850585937500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (435 / 512), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3097 (h : IntegerParameterRepelling ⟨310546875000, 845703125000, 2817378585⟩) : (⟨(79 / 256), (5 / 16), (27 / 32), (217 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3098 (h : IntegerParameterRepelling ⟨310546875000, 849609375000, 2817378585⟩) : (⟨(79 / 256), (5 / 16), (217 / 256), (109 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3099 (h : IntegerParameterRepelling ⟨305175781250, 852050781250, 704344649⟩) : (⟨(39 / 128), (313 / 1024), (109 / 128), (873 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3100 (h : IntegerParameterRepelling ⟨305175781250, 853027343750, 704344649⟩) : (⟨(39 / 128), (313 / 1024), (873 / 1024), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3101 (h : IntegerParameterRepelling ⟨306152343750, 852050781250, 704344649⟩) : (⟨(313 / 1024), (157 / 512), (109 / 128), (873 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3102 (h : IntegerParameterRepelling ⟨306152343750, 853027343750, 704344649⟩) : (⟨(313 / 1024), (157 / 512), (873 / 1024), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3103 (h : IntegerParameterRepelling ⟨305175781250, 854003906250, 704344649⟩) : (⟨(39 / 128), (313 / 1024), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3104 (h : IntegerParameterRepelling ⟨305175781250, 854980468750, 704344649⟩) : (⟨(39 / 128), (313 / 1024), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3105 (h : IntegerParameterRepelling ⟨306152343750, 854003906250, 704344649⟩) : (⟨(313 / 1024), (157 / 512), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3106 (h : IntegerParameterRepelling ⟨306152343750, 854980468750, 704344649⟩) : (⟨(313 / 1024), (157 / 512), (875 / 1024), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3107 (h : IntegerParameterRepelling ⟨307617187500, 852539062500, 1408689294⟩) : (⟨(157 / 512), (79 / 256), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3108 (h : IntegerParameterRepelling ⟨307128906250, 854003906250, 704344649⟩) : (⟨(157 / 512), (315 / 1024), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3109 (h : IntegerParameterRepelling ⟨306884765625, 854736328125, 352172326⟩) : (⟨(157 / 512), (629 / 2048), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3110 (h : IntegerParameterRepelling ⟨306884765625, 855224609375, 352172326⟩) : (⟨(157 / 512), (629 / 2048), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3111 (h : IntegerParameterRepelling ⟨307373046875, 854736328125, 352172326⟩) : (⟨(629 / 2048), (315 / 1024), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3112 (h : IntegerParameterRepelling ⟨307373046875, 855224609375, 352172326⟩) : (⟨(629 / 2048), (315 / 1024), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3113 (h : IntegerParameterRepelling ⟨308105468750, 854003906250, 704344649⟩) : (⟨(315 / 1024), (79 / 256), (437 / 512), (875 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3114 (h : IntegerParameterRepelling ⟨307861328125, 854736328125, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3115 (h : IntegerParameterRepelling ⟨307861328125, 855224609375, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3116 (h : IntegerParameterRepelling ⟨308349609375, 854736328125, 352172326⟩) : (⟨(631 / 2048), (79 / 256), (875 / 1024), (1751 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3117 (h : IntegerParameterRepelling ⟨308349609375, 855224609375, 352172326⟩) : (⟨(631 / 2048), (79 / 256), (1751 / 2048), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3118 (h : IntegerParameterRepelling ⟨305664062500, 856445312500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (219 / 256), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3119 (h : IntegerParameterRepelling ⟨305664062500, 858398437500, 1408689294⟩) : (⟨(39 / 128), (157 / 512), (439 / 512), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3120 (h : IntegerParameterRepelling ⟨307128906250, 855957031250, 704344649⟩) : (⟨(157 / 512), (315 / 1024), (219 / 256), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3121 (h : IntegerParameterRepelling ⟨307128906250, 856933593750, 704344649⟩) : (⟨(157 / 512), (315 / 1024), (877 / 1024), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3122 (h : IntegerParameterRepelling ⟨307861328125, 855712890625, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3123 (h : IntegerParameterRepelling ⟨307861328125, 856201171875, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3124 (h : IntegerParameterRepelling ⟨308349609375, 855712890625, 352172326⟩) : (⟨(631 / 2048), (79 / 256), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3125 (h : IntegerParameterRepelling ⟨308227539062, 856079101562, 176086165⟩) : (⟨(631 / 2048), (1263 / 4096), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3126 (h : IntegerParameterRepelling ⟨308227539062, 856323242188, 176086165⟩) : (⟨(631 / 2048), (1263 / 4096), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3127 (h : IntegerParameterRepelling ⟨308471679688, 856079101562, 176086165⟩) : (⟨(1263 / 4096), (79 / 256), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3128 (h : IntegerParameterRepelling ⟨308471679688, 856323242188, 176086165⟩) : (⟨(1263 / 4096), (79 / 256), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3129 (h : IntegerParameterRepelling ⟨307861328125, 856689453125, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (877 / 1024), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3130 (h : IntegerParameterRepelling ⟨307861328125, 857177734375, 352172326⟩) : (⟨(315 / 1024), (631 / 2048), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3131 (h : IntegerParameterRepelling ⟨308227539062, 856567382812, 176086165⟩) : (⟨(631 / 2048), (1263 / 4096), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3132 (h : IntegerParameterRepelling ⟨308227539062, 856811523438, 176086165⟩) : (⟨(631 / 2048), (1263 / 4096), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3133 (h : IntegerParameterRepelling ⟨308471679688, 856567382812, 176086165⟩) : (⟨(1263 / 4096), (79 / 256), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3134 (h : IntegerParameterRepelling ⟨308471679688, 856811523438, 176086165⟩) : (⟨(1263 / 4096), (79 / 256), (3509 / 4096), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3135 (h : IntegerParameterRepelling ⟨308349609375, 857177734375, 352172326⟩) : (⟨(631 / 2048), (79 / 256), (1755 / 2048), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3136 (h : IntegerParameterRepelling ⟨307128906250, 857910156250, 704344649⟩) : (⟨(157 / 512), (315 / 1024), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3137 (h : IntegerParameterRepelling ⟨307128906250, 858886718750, 704344649⟩) : (⟨(157 / 512), (315 / 1024), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3138 (h : IntegerParameterRepelling ⟨308105468750, 857910156250, 704344649⟩) : (⟨(315 / 1024), (79 / 256), (439 / 512), (879 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3139 (h : IntegerParameterRepelling ⟨308105468750, 858886718750, 704344649⟩) : (⟨(315 / 1024), (79 / 256), (879 / 1024), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3140 (h : IntegerParameterRepelling ⟨309570312500, 852539062500, 1408689294⟩) : (⟨(79 / 256), (159 / 512), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3141 (h : IntegerParameterRepelling ⟨309570312500, 854492187500, 1408689294⟩) : (⟨(79 / 256), (159 / 512), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3142 (h : IntegerParameterRepelling ⟨311523437500, 852539062500, 1408689294⟩) : (⟨(159 / 512), (5 / 16), (109 / 128), (437 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3143 (h : IntegerParameterRepelling ⟨311523437500, 854492187500, 1408689294⟩) : (⟨(159 / 512), (5 / 16), (437 / 512), (219 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3144 (h : IntegerParameterRepelling ⟨308837890625, 855712890625, 352172326⟩) : (⟨(79 / 256), (633 / 2048), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3145 (h : IntegerParameterRepelling ⟨308715820312, 856079101562, 176086165⟩) : (⟨(79 / 256), (1265 / 4096), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3146 (h : IntegerParameterRepelling ⟨308715820312, 856323242188, 176086165⟩) : (⟨(79 / 256), (1265 / 4096), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3147 (h : IntegerParameterRepelling ⟨308959960938, 856079101562, 176086165⟩) : (⟨(1265 / 4096), (633 / 2048), (1753 / 2048), (3507 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3148 (h : IntegerParameterRepelling ⟨308959960938, 856323242188, 176086165⟩) : (⟨(1265 / 4096), (633 / 2048), (3507 / 4096), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3149 (h : IntegerParameterRepelling ⟨309326171875, 855712890625, 352172326⟩) : (⟨(633 / 2048), (317 / 1024), (219 / 256), (1753 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3150 (h : IntegerParameterRepelling ⟨309326171875, 856201171875, 352172326⟩) : (⟨(633 / 2048), (317 / 1024), (1753 / 2048), (877 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3151 (h : IntegerParameterRepelling ⟨308654785156, 856506347656, 88043084⟩) : (⟨(79 / 256), (2529 / 8192), (877 / 1024), (7017 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3152 (h : IntegerParameterRepelling ⟨308654785156, 856628417969, 88043084⟩) : (⟨(79 / 256), (2529 / 8192), (7017 / 8192), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3153 (h : IntegerParameterRepelling ⟨308776855469, 856506347656, 88043084⟩) : (⟨(2529 / 8192), (1265 / 4096), (877 / 1024), (7017 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3154 (h : IntegerParameterRepelling ⟨308776855469, 856628417969, 88043084⟩) : (⟨(2529 / 8192), (1265 / 4096), (7017 / 8192), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3155 (h : IntegerParameterRepelling ⟨308654785156, 856750488281, 88043084⟩) : (⟨(79 / 256), (2529 / 8192), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3156 (h : IntegerParameterRepelling ⟨308654785156, 856872558594, 88043084⟩) : (⟨(79 / 256), (2529 / 8192), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3157 (h : IntegerParameterRepelling ⟨308776855469, 856750488281, 88043084⟩) : (⟨(2529 / 8192), (1265 / 4096), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3158 (h : IntegerParameterRepelling ⟨308776855469, 856872558594, 88043084⟩) : (⟨(2529 / 8192), (1265 / 4096), (7019 / 8192), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3159 (h : IntegerParameterRepelling ⟨308959960938, 856567382812, 176086165⟩) : (⟨(1265 / 4096), (633 / 2048), (877 / 1024), (3509 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3160 (h : IntegerParameterRepelling ⟨308898925781, 856750488281, 88043084⟩) : (⟨(1265 / 4096), (2531 / 8192), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3161 (h : IntegerParameterRepelling ⟨308868408203, 856842041016, 44021544⟩) : (⟨(1265 / 4096), (5061 / 16384), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3162 (h : IntegerParameterRepelling ⟨308868408203, 856903076172, 44021544⟩) : (⟨(1265 / 4096), (5061 / 16384), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3163 (h : IntegerParameterRepelling ⟨308929443359, 856842041016, 44021544⟩) : (⟨(5061 / 16384), (2531 / 8192), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3164 (h : IntegerParameterRepelling ⟨308929443359, 856903076172, 44021544⟩) : (⟨(5061 / 16384), (2531 / 8192), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3165 (h : IntegerParameterRepelling ⟨309020996094, 856750488281, 88043084⟩) : (⟨(2531 / 8192), (633 / 2048), (3509 / 4096), (7019 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3166 (h : IntegerParameterRepelling ⟨308990478516, 856842041016, 44021544⟩) : (⟨(2531 / 8192), (5063 / 16384), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3167 (h : IntegerParameterRepelling ⟨308990478516, 856903076172, 44021544⟩) : (⟨(2531 / 8192), (5063 / 16384), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3168 (h : IntegerParameterRepelling ⟨309051513672, 856842041016, 44021544⟩) : (⟨(5063 / 16384), (633 / 2048), (7019 / 8192), (14039 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3169 (h : IntegerParameterRepelling ⟨309051513672, 856903076172, 44021544⟩) : (⟨(5063 / 16384), (633 / 2048), (14039 / 16384), (1755 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3170 (h : IntegerParameterRepelling ⟨308715820312, 857055664062, 176086165⟩) : (⟨(79 / 256), (1265 / 4096), (1755 / 2048), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3171 (h : IntegerParameterRepelling ⟨308715820312, 857299804688, 176086165⟩) : (⟨(79 / 256), (1265 / 4096), (3511 / 4096), (439 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3172 (h : IntegerParameterRepelling ⟨308868408203, 856964111328, 44021544⟩) : (⟨(1265 / 4096), (5061 / 16384), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3173 (h : IntegerParameterRepelling ⟨308868408203, 857025146484, 44021544⟩) : (⟨(1265 / 4096), (5061 / 16384), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3174 (h : IntegerParameterRepelling ⟨308929443359, 856964111328, 44021544⟩) : (⟨(5061 / 16384), (2531 / 8192), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3175 (h : IntegerParameterRepelling ⟨308929443359, 857025146484, 44021544⟩) : (⟨(5061 / 16384), (2531 / 8192), (14041 / 16384), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3176 (h : IntegerParameterRepelling ⟨308898925781, 857116699219, 88043084⟩) : (⟨(1265 / 4096), (2531 / 8192), (7021 / 8192), (3511 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3177 (h : IntegerParameterRepelling ⟨308975219727, 856948852539, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (1755 / 2048), (28081 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3178 (h : IntegerParameterRepelling ⟨308975219727, 856979370117, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (28081 / 32768), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3179 (h : IntegerParameterRepelling ⟨309005737305, 856948852539, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (1755 / 2048), (28081 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3180 (h : IntegerParameterRepelling ⟨309005737305, 856979370117, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (28081 / 32768), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3181 (h : IntegerParameterRepelling ⟨308975219727, 857009887695, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3182 (h : IntegerParameterRepelling ⟨308975219727, 857040405273, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3183 (h : IntegerParameterRepelling ⟨309005737305, 857009887695, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3184 (h : IntegerParameterRepelling ⟨309005737305, 857040405273, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (28083 / 32768), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3185 (h : IntegerParameterRepelling ⟨309051513672, 856964111328, 44021544⟩) : (⟨(5063 / 16384), (633 / 2048), (1755 / 2048), (14041 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3186 (h : IntegerParameterRepelling ⟨309036254883, 857009887695, 22010774⟩) : (⟨(5063 / 16384), (10127 / 32768), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3187 (h : IntegerParameterRepelling ⟨309028625488, 857032775879, 11005389⟩) : (⟨(5063 / 16384), (20253 / 65536), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3188 (h : IntegerParameterRepelling ⟨309028625488, 857048034668, 11005389⟩) : (⟨(5063 / 16384), (20253 / 65536), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3189 (h : IntegerParameterRepelling ⟨309043884277, 857032775879, 11005389⟩) : (⟨(20253 / 65536), (10127 / 32768), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3190 (h : IntegerParameterRepelling ⟨309043884277, 857048034668, 11005389⟩) : (⟨(20253 / 65536), (10127 / 32768), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3191 (h : IntegerParameterRepelling ⟨309066772461, 857009887695, 22010774⟩) : (⟨(10127 / 32768), (633 / 2048), (14041 / 16384), (28083 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3192 (h : IntegerParameterRepelling ⟨309059143066, 857032775879, 11005389⟩) : (⟨(10127 / 32768), (20255 / 65536), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3193 (h : IntegerParameterRepelling ⟨309059143066, 857048034668, 11005389⟩) : (⟨(10127 / 32768), (20255 / 65536), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3194 (h : IntegerParameterRepelling ⟨309074401855, 857032775879, 11005389⟩) : (⟨(20255 / 65536), (633 / 2048), (28083 / 32768), (56167 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3195 (h : IntegerParameterRepelling ⟨309074401855, 857048034668, 11005389⟩) : (⟨(20255 / 65536), (633 / 2048), (56167 / 65536), (7021 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3196 (h : IntegerParameterRepelling ⟨308975219727, 857070922852, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3197 (h : IntegerParameterRepelling ⟨308975219727, 857101440430, 22010774⟩) : (⟨(2531 / 8192), (10125 / 32768), (28085 / 32768), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3198 (h : IntegerParameterRepelling ⟨309005737305, 857070922852, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (7021 / 8192), (28085 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox3199 (h : IntegerParameterRepelling ⟨309005737305, 857101440430, 22010774⟩) : (⟨(10125 / 32768), (5063 / 16384), (28085 / 32768), (14043 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
