import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue016

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10121 : (⟨(7351 / 8192), (14703 / 16384), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29405 / 32768) globalCoverNode10117 globalCoverNode10120

theorem globalCoverNode10122 : (⟨(7351 / 8192), (29405 / 32768), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  globalBox5072 globalEscape2600

theorem globalCoverNode10123 : (⟨(7351 / 8192), (58809 / 65536), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5073 globalEscape2601

theorem globalCoverNode10124 : (⟨(58809 / 65536), (29405 / 32768), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5074 globalEscape2602

theorem globalCoverNode10125 : (⟨(7351 / 8192), (29405 / 32768), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58809 / 65536) globalCoverNode10123 globalCoverNode10124

theorem globalCoverNode10126 : (⟨(7351 / 8192), (29405 / 32768), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49123 / 32768) globalCoverNode10122 globalCoverNode10125

theorem globalCoverNode10127 : (⟨(29405 / 32768), (14703 / 16384), (24561 / 16384), (49123 / 32768)⟩ : Rectangle).Covered :=
  globalBox5075 globalRepelling2326

theorem globalCoverNode10128 : (⟨(29405 / 32768), (58811 / 65536), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5076 globalEscape2603

theorem globalCoverNode10129 : (⟨(58811 / 65536), (14703 / 16384), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5077 globalEscape2604

theorem globalCoverNode10130 : (⟨(29405 / 32768), (14703 / 16384), (49123 / 32768), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58811 / 65536) globalCoverNode10128 globalCoverNode10129

theorem globalCoverNode10131 : (⟨(29405 / 32768), (14703 / 16384), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49123 / 32768) globalCoverNode10127 globalCoverNode10130

theorem globalCoverNode10132 : (⟨(7351 / 8192), (14703 / 16384), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29405 / 32768) globalCoverNode10126 globalCoverNode10131

theorem globalCoverNode10133 : (⟨(7351 / 8192), (14703 / 16384), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24561 / 16384) globalCoverNode10121 globalCoverNode10132

theorem globalCoverNode10134 : (⟨(14703 / 16384), (919 / 1024), (1535 / 1024), (24561 / 16384)⟩ : Rectangle).Covered :=
  globalBox5078 globalRepelling2327

theorem globalCoverNode10135 : (⟨(14703 / 16384), (919 / 1024), (24561 / 16384), (12281 / 8192)⟩ : Rectangle).Covered :=
  globalBox5079 globalRepelling2328

theorem globalCoverNode10136 : (⟨(14703 / 16384), (919 / 1024), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24561 / 16384) globalCoverNode10134 globalCoverNode10135

theorem globalCoverNode10137 : (⟨(7351 / 8192), (919 / 1024), (1535 / 1024), (12281 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14703 / 16384) globalCoverNode10133 globalCoverNode10136

theorem globalCoverNode10138 : (⟨(7351 / 8192), (58809 / 65536), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5080 globalEscape2605

theorem globalCoverNode10139 : (⟨(58809 / 65536), (29405 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5081 globalEscape2606

theorem globalCoverNode10140 : (⟨(7351 / 8192), (29405 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58809 / 65536) globalCoverNode10138 globalCoverNode10139

theorem globalCoverNode10141 : (⟨(7351 / 8192), (58809 / 65536), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5082 globalEscape2607

theorem globalCoverNode10142 : (⟨(58809 / 65536), (29405 / 32768), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  globalBox5083 globalEscape2608

theorem globalCoverNode10143 : (⟨(58809 / 65536), (29405 / 32768), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5084 globalEscape2609

theorem globalCoverNode10144 : (⟨(58809 / 65536), (29405 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98251 / 65536) globalCoverNode10142 globalCoverNode10143

theorem globalCoverNode10145 : (⟨(7351 / 8192), (29405 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58809 / 65536) globalCoverNode10141 globalCoverNode10144

theorem globalCoverNode10146 : (⟨(7351 / 8192), (29405 / 32768), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10140 globalCoverNode10145

theorem globalCoverNode10147 : (⟨(29405 / 32768), (58811 / 65536), (12281 / 8192), (98249 / 65536)⟩ : Rectangle).Covered :=
  globalBox5085 globalEscape2610

theorem globalCoverNode10148 : (⟨(29405 / 32768), (58811 / 65536), (98249 / 65536), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5086 globalEscape2611

theorem globalCoverNode10149 : (⟨(29405 / 32768), (58811 / 65536), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98249 / 65536) globalCoverNode10147 globalCoverNode10148

theorem globalCoverNode10150 : (⟨(58811 / 65536), (14703 / 16384), (12281 / 8192), (98249 / 65536)⟩ : Rectangle).Covered :=
  globalBox5087 globalEscape2612

theorem globalCoverNode10151 : (⟨(58811 / 65536), (14703 / 16384), (98249 / 65536), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5088 globalEscape2613

theorem globalCoverNode10152 : (⟨(58811 / 65536), (14703 / 16384), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98249 / 65536) globalCoverNode10150 globalCoverNode10151

theorem globalCoverNode10153 : (⟨(29405 / 32768), (14703 / 16384), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58811 / 65536) globalCoverNode10149 globalCoverNode10152

theorem globalCoverNode10154 : (⟨(29405 / 32768), (58811 / 65536), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  globalBox5089 globalEscape2614

theorem globalCoverNode10155 : (⟨(29405 / 32768), (58811 / 65536), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5090 globalEscape2615

theorem globalCoverNode10156 : (⟨(29405 / 32768), (58811 / 65536), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98251 / 65536) globalCoverNode10154 globalCoverNode10155

theorem globalCoverNode10157 : (⟨(58811 / 65536), (14703 / 16384), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  globalBox5091 globalEscape2616

theorem globalCoverNode10158 : (⟨(58811 / 65536), (14703 / 16384), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5092 globalEscape2617

theorem globalCoverNode10159 : (⟨(58811 / 65536), (14703 / 16384), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98251 / 65536) globalCoverNode10157 globalCoverNode10158

theorem globalCoverNode10160 : (⟨(29405 / 32768), (14703 / 16384), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58811 / 65536) globalCoverNode10156 globalCoverNode10159

theorem globalCoverNode10161 : (⟨(29405 / 32768), (14703 / 16384), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10153 globalCoverNode10160

theorem globalCoverNode10162 : (⟨(7351 / 8192), (14703 / 16384), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29405 / 32768) globalCoverNode10146 globalCoverNode10161

theorem globalCoverNode10163 : (⟨(7351 / 8192), (29405 / 32768), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5093 globalRepelling2329

theorem globalCoverNode10164 : (⟨(7351 / 8192), (29405 / 32768), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5094 globalRepelling2330

theorem globalCoverNode10165 : (⟨(7351 / 8192), (29405 / 32768), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49127 / 32768) globalCoverNode10163 globalCoverNode10164

theorem globalCoverNode10166 : (⟨(29405 / 32768), (58811 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5095 globalEscape2618

theorem globalCoverNode10167 : (⟨(29405 / 32768), (58811 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5096 globalEscape2619

theorem globalCoverNode10168 : (⟨(29405 / 32768), (58811 / 65536), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10166 globalCoverNode10167

theorem globalCoverNode10169 : (⟨(58811 / 65536), (14703 / 16384), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5097 globalEscape2620

theorem globalCoverNode10170 : (⟨(58811 / 65536), (14703 / 16384), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5098 globalEscape2621

theorem globalCoverNode10171 : (⟨(58811 / 65536), (14703 / 16384), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10169 globalCoverNode10170

theorem globalCoverNode10172 : (⟨(29405 / 32768), (14703 / 16384), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58811 / 65536) globalCoverNode10168 globalCoverNode10171

theorem globalCoverNode10173 : (⟨(29405 / 32768), (58811 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5099 globalEscape2622

theorem globalCoverNode10174 : (⟨(29405 / 32768), (58811 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5100 globalEscape2623

theorem globalCoverNode10175 : (⟨(29405 / 32768), (58811 / 65536), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10173 globalCoverNode10174

theorem globalCoverNode10176 : (⟨(58811 / 65536), (14703 / 16384), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5101 globalEscape2624

theorem globalCoverNode10177 : (⟨(58811 / 65536), (14703 / 16384), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5102 globalEscape2625

theorem globalCoverNode10178 : (⟨(58811 / 65536), (14703 / 16384), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10176 globalCoverNode10177

theorem globalCoverNode10179 : (⟨(29405 / 32768), (14703 / 16384), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58811 / 65536) globalCoverNode10175 globalCoverNode10178

theorem globalCoverNode10180 : (⟨(29405 / 32768), (14703 / 16384), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49127 / 32768) globalCoverNode10172 globalCoverNode10179

theorem globalCoverNode10181 : (⟨(7351 / 8192), (14703 / 16384), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29405 / 32768) globalCoverNode10165 globalCoverNode10180

theorem globalCoverNode10182 : (⟨(7351 / 8192), (14703 / 16384), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24563 / 16384) globalCoverNode10162 globalCoverNode10181

theorem globalCoverNode10183 : (⟨(14703 / 16384), (29407 / 32768), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5103 globalRepelling2331

theorem globalCoverNode10184 : (⟨(14703 / 16384), (58813 / 65536), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  globalBox5104 globalEscape2626

theorem globalCoverNode10185 : (⟨(14703 / 16384), (58813 / 65536), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5105 globalEscape2627

theorem globalCoverNode10186 : (⟨(14703 / 16384), (58813 / 65536), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98251 / 65536) globalCoverNode10184 globalCoverNode10185

theorem globalCoverNode10187 : (⟨(58813 / 65536), (29407 / 32768), (49125 / 32768), (98251 / 65536)⟩ : Rectangle).Covered :=
  globalBox5106 globalRepelling2332

theorem globalCoverNode10188 : (⟨(58813 / 65536), (29407 / 32768), (98251 / 65536), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5107 globalRepelling2333

theorem globalCoverNode10189 : (⟨(58813 / 65536), (29407 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98251 / 65536) globalCoverNode10187 globalCoverNode10188

theorem globalCoverNode10190 : (⟨(14703 / 16384), (29407 / 32768), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58813 / 65536) globalCoverNode10186 globalCoverNode10189

theorem globalCoverNode10191 : (⟨(14703 / 16384), (29407 / 32768), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10183 globalCoverNode10190

theorem globalCoverNode10192 : (⟨(29407 / 32768), (919 / 1024), (12281 / 8192), (49125 / 32768)⟩ : Rectangle).Covered :=
  globalBox5108 globalRepelling2334

theorem globalCoverNode10193 : (⟨(29407 / 32768), (919 / 1024), (49125 / 32768), (24563 / 16384)⟩ : Rectangle).Covered :=
  globalBox5109 globalRepelling2335

theorem globalCoverNode10194 : (⟨(29407 / 32768), (919 / 1024), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49125 / 32768) globalCoverNode10192 globalCoverNode10193

theorem globalCoverNode10195 : (⟨(14703 / 16384), (919 / 1024), (12281 / 8192), (24563 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29407 / 32768) globalCoverNode10191 globalCoverNode10194

theorem globalCoverNode10196 : (⟨(14703 / 16384), (58813 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5110 globalEscape2628

theorem globalCoverNode10197 : (⟨(14703 / 16384), (58813 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5111 globalEscape2629

theorem globalCoverNode10198 : (⟨(14703 / 16384), (58813 / 65536), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10196 globalCoverNode10197

theorem globalCoverNode10199 : (⟨(58813 / 65536), (117627 / 131072), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5112 globalEscape2630

theorem globalCoverNode10200 : (⟨(117627 / 131072), (29407 / 32768), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5113 globalEscape2631

theorem globalCoverNode10201 : (⟨(58813 / 65536), (29407 / 32768), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117627 / 131072) globalCoverNode10199 globalCoverNode10200

theorem globalCoverNode10202 : (⟨(58813 / 65536), (29407 / 32768), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5114 globalEscape2632

theorem globalCoverNode10203 : (⟨(58813 / 65536), (29407 / 32768), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10201 globalCoverNode10202

theorem globalCoverNode10204 : (⟨(14703 / 16384), (29407 / 32768), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58813 / 65536) globalCoverNode10198 globalCoverNode10203

theorem globalCoverNode10205 : (⟨(14703 / 16384), (58813 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5115 globalEscape2633

theorem globalCoverNode10206 : (⟨(14703 / 16384), (58813 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5116 globalEscape2634

theorem globalCoverNode10207 : (⟨(14703 / 16384), (58813 / 65536), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10205 globalCoverNode10206

theorem globalCoverNode10208 : (⟨(58813 / 65536), (29407 / 32768), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5117 globalEscape2635

theorem globalCoverNode10209 : (⟨(58813 / 65536), (29407 / 32768), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5118 globalEscape2636

theorem globalCoverNode10210 : (⟨(58813 / 65536), (29407 / 32768), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10208 globalCoverNode10209

theorem globalCoverNode10211 : (⟨(14703 / 16384), (29407 / 32768), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58813 / 65536) globalCoverNode10207 globalCoverNode10210

theorem globalCoverNode10212 : (⟨(14703 / 16384), (29407 / 32768), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49127 / 32768) globalCoverNode10204 globalCoverNode10211

theorem globalCoverNode10213 : (⟨(29407 / 32768), (58815 / 65536), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5119 globalRepelling2336

theorem globalCoverNode10214 : (⟨(29407 / 32768), (117629 / 131072), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5120 globalEscape2637

theorem globalCoverNode10215 : (⟨(117629 / 131072), (58815 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5121 globalEscape2638

theorem globalCoverNode10216 : (⟨(29407 / 32768), (58815 / 65536), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117629 / 131072) globalCoverNode10214 globalCoverNode10215

theorem globalCoverNode10217 : (⟨(29407 / 32768), (58815 / 65536), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10213 globalCoverNode10216

theorem globalCoverNode10218 : (⟨(58815 / 65536), (919 / 1024), (24563 / 16384), (98253 / 65536)⟩ : Rectangle).Covered :=
  globalBox5122 globalRepelling2337

theorem globalCoverNode10219 : (⟨(58815 / 65536), (919 / 1024), (98253 / 65536), (49127 / 32768)⟩ : Rectangle).Covered :=
  globalBox5123 globalRepelling2338

theorem globalCoverNode10220 : (⟨(58815 / 65536), (919 / 1024), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98253 / 65536) globalCoverNode10218 globalCoverNode10219

theorem globalCoverNode10221 : (⟨(29407 / 32768), (919 / 1024), (24563 / 16384), (49127 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58815 / 65536) globalCoverNode10217 globalCoverNode10220

theorem globalCoverNode10222 : (⟨(29407 / 32768), (117629 / 131072), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5124 globalEscape2639

theorem globalCoverNode10223 : (⟨(117629 / 131072), (58815 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5125 globalEscape2640

theorem globalCoverNode10224 : (⟨(29407 / 32768), (58815 / 65536), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117629 / 131072) globalCoverNode10222 globalCoverNode10223

theorem globalCoverNode10225 : (⟨(29407 / 32768), (117629 / 131072), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5126 globalEscape2641

theorem globalCoverNode10226 : (⟨(117629 / 131072), (58815 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5127 globalEscape2642

theorem globalCoverNode10227 : (⟨(29407 / 32768), (58815 / 65536), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117629 / 131072) globalCoverNode10225 globalCoverNode10226

theorem globalCoverNode10228 : (⟨(29407 / 32768), (58815 / 65536), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10224 globalCoverNode10227

theorem globalCoverNode10229 : (⟨(58815 / 65536), (919 / 1024), (49127 / 32768), (98255 / 65536)⟩ : Rectangle).Covered :=
  globalBox5128 globalRepelling2339

theorem globalCoverNode10230 : (⟨(58815 / 65536), (117631 / 131072), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5129 globalEscape2643

theorem globalCoverNode10231 : (⟨(117631 / 131072), (919 / 1024), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  globalBox5130 globalNotCommon06

theorem globalCoverNode10232 : (⟨(58815 / 65536), (919 / 1024), (98255 / 65536), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117631 / 131072) globalCoverNode10230 globalCoverNode10231

theorem globalCoverNode10233 : (⟨(58815 / 65536), (919 / 1024), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (98255 / 65536) globalCoverNode10229 globalCoverNode10232

theorem globalCoverNode10234 : (⟨(29407 / 32768), (919 / 1024), (49127 / 32768), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (58815 / 65536) globalCoverNode10228 globalCoverNode10233

theorem globalCoverNode10235 : (⟨(29407 / 32768), (919 / 1024), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (49127 / 32768) globalCoverNode10221 globalCoverNode10234

theorem globalCoverNode10236 : (⟨(14703 / 16384), (919 / 1024), (24563 / 16384), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29407 / 32768) globalCoverNode10212 globalCoverNode10235

theorem globalCoverNode10237 : (⟨(14703 / 16384), (919 / 1024), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24563 / 16384) globalCoverNode10195 globalCoverNode10236

theorem globalCoverNode10238 : (⟨(7351 / 8192), (919 / 1024), (12281 / 8192), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14703 / 16384) globalCoverNode10182 globalCoverNode10237

theorem globalCoverNode10239 : (⟨(7351 / 8192), (919 / 1024), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12281 / 8192) globalCoverNode10137 globalCoverNode10238

theorem globalCoverNode10240 : (⟨(3675 / 4096), (919 / 1024), (1535 / 1024), (6141 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7351 / 8192) globalCoverNode10114 globalCoverNode10239

theorem globalCoverNode10241 : (⟨(3675 / 4096), (919 / 1024), (6141 / 4096), (3071 / 2048)⟩ : Rectangle).Covered :=
  globalBox5131 globalNotCommon06

theorem globalCoverNode10242 : (⟨(3675 / 4096), (919 / 1024), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6141 / 4096) globalCoverNode10240 globalCoverNode10241

theorem globalCoverNode10243 : (⟨(1837 / 2048), (919 / 1024), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode10073 globalCoverNode10242

theorem globalCoverNode10244 : (⟨(1837 / 2048), (919 / 1024), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5132 globalNotCommon06

theorem globalCoverNode10245 : (⟨(1837 / 2048), (919 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3071 / 2048) globalCoverNode10243 globalCoverNode10244

theorem globalCoverNode10246 : (⟨(459 / 512), (919 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode10064 globalCoverNode10245

theorem globalCoverNode10247 : (⟨(459 / 512), (919 / 1024), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode10061 globalCoverNode10246

theorem globalCoverNode10248 : (⟨(919 / 1024), (1839 / 2048), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox5133 globalRepelling2340

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
