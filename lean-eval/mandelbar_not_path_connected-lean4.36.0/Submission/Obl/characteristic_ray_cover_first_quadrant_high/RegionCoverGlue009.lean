import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue008

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09097 : (⟨(15 / 32), (61 / 128), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode09095 globalCoverNode09096

theorem globalCoverNode09098 : (⟨(61 / 128), (31 / 64), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4554 globalRepelling2144

theorem globalCoverNode09099 : (⟨(61 / 128), (31 / 64), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4555 globalRepelling2145

theorem globalCoverNode09100 : (⟨(61 / 128), (31 / 64), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode09098 globalCoverNode09099

theorem globalCoverNode09101 : (⟨(15 / 32), (31 / 64), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09097 globalCoverNode09100

theorem globalCoverNode09102 : (⟨(15 / 32), (31 / 64), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (73 / 64) globalCoverNode09094 globalCoverNode09101

theorem globalCoverNode09103 : (⟨(31 / 64), (1 / 2), (9 / 8), (73 / 64)⟩ : Rectangle).Covered :=
  globalBox4556 globalRepelling2146

theorem globalCoverNode09104 : (⟨(31 / 64), (1 / 2), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4557 globalRepelling2147

theorem globalCoverNode09105 : (⟨(31 / 64), (1 / 2), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (73 / 64) globalCoverNode09103 globalCoverNode09104

theorem globalCoverNode09106 : (⟨(15 / 32), (1 / 2), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 64) globalCoverNode09102 globalCoverNode09105

theorem globalCoverNode09107 : (⟨(15 / 32), (121 / 256), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4558 globalRepelling2148

theorem globalCoverNode09108 : (⟨(15 / 32), (241 / 512), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4559 globalEscape2264

theorem globalCoverNode09109 : (⟨(241 / 512), (121 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4560 globalEscape2265

theorem globalCoverNode09110 : (⟨(15 / 32), (121 / 256), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (241 / 512) globalCoverNode09108 globalCoverNode09109

theorem globalCoverNode09111 : (⟨(15 / 32), (121 / 256), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09107 globalCoverNode09110

theorem globalCoverNode09112 : (⟨(121 / 256), (61 / 128), (37 / 32), (297 / 256)⟩ : Rectangle).Covered :=
  globalBox4561 globalEscape2266

theorem globalCoverNode09113 : (⟨(121 / 256), (61 / 128), (297 / 256), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4562 globalEscape2267

theorem globalCoverNode09114 : (⟨(121 / 256), (61 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (297 / 256) globalCoverNode09112 globalCoverNode09113

theorem globalCoverNode09115 : (⟨(15 / 32), (61 / 128), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 256) globalCoverNode09111 globalCoverNode09114

theorem globalCoverNode09116 : (⟨(15 / 32), (121 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4563 globalEscape2268

theorem globalCoverNode09117 : (⟨(15 / 32), (121 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4564 globalEscape2269

theorem globalCoverNode09118 : (⟨(15 / 32), (121 / 256), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09116 globalCoverNode09117

theorem globalCoverNode09119 : (⟨(121 / 256), (61 / 128), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4565 globalEscape2270

theorem globalCoverNode09120 : (⟨(121 / 256), (61 / 128), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4566 globalEscape2271

theorem globalCoverNode09121 : (⟨(121 / 256), (61 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09119 globalCoverNode09120

theorem globalCoverNode09122 : (⟨(15 / 32), (61 / 128), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 256) globalCoverNode09118 globalCoverNode09121

theorem globalCoverNode09123 : (⟨(15 / 32), (61 / 128), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09115 globalCoverNode09122

theorem globalCoverNode09124 : (⟨(61 / 128), (31 / 64), (37 / 32), (149 / 128)⟩ : Rectangle).Covered :=
  globalBox4567 globalRepelling2149

theorem globalCoverNode09125 : (⟨(61 / 128), (123 / 256), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4568 globalEscape2272

theorem globalCoverNode09126 : (⟨(61 / 128), (123 / 256), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4569 globalEscape2273

theorem globalCoverNode09127 : (⟨(61 / 128), (123 / 256), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09125 globalCoverNode09126

theorem globalCoverNode09128 : (⟨(123 / 256), (31 / 64), (149 / 128), (299 / 256)⟩ : Rectangle).Covered :=
  globalBox4570 globalEscape2274

theorem globalCoverNode09129 : (⟨(123 / 256), (31 / 64), (299 / 256), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4571 globalEscape2275

theorem globalCoverNode09130 : (⟨(123 / 256), (31 / 64), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (299 / 256) globalCoverNode09128 globalCoverNode09129

theorem globalCoverNode09131 : (⟨(61 / 128), (31 / 64), (149 / 128), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 256) globalCoverNode09127 globalCoverNode09130

theorem globalCoverNode09132 : (⟨(61 / 128), (31 / 64), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (149 / 128) globalCoverNode09124 globalCoverNode09131

theorem globalCoverNode09133 : (⟨(15 / 32), (31 / 64), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09123 globalCoverNode09132

theorem globalCoverNode09134 : (⟨(15 / 32), (121 / 256), (75 / 64), (301 / 256)⟩ : Rectangle).Covered :=
  globalBox4572 globalEscape2276

theorem globalCoverNode09135 : (⟨(15 / 32), (121 / 256), (301 / 256), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4573 globalEscape2277

theorem globalCoverNode09136 : (⟨(15 / 32), (121 / 256), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (301 / 256) globalCoverNode09134 globalCoverNode09135

theorem globalCoverNode09137 : (⟨(121 / 256), (61 / 128), (75 / 64), (301 / 256)⟩ : Rectangle).Covered :=
  globalBox4574 globalEscape2278

theorem globalCoverNode09138 : (⟨(121 / 256), (61 / 128), (301 / 256), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4575 globalEscape2279

theorem globalCoverNode09139 : (⟨(121 / 256), (61 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (301 / 256) globalCoverNode09137 globalCoverNode09138

theorem globalCoverNode09140 : (⟨(15 / 32), (61 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 256) globalCoverNode09136 globalCoverNode09139

theorem globalCoverNode09141 : (⟨(15 / 32), (121 / 256), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4576 globalEscape2280

theorem globalCoverNode09142 : (⟨(121 / 256), (61 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4577 globalEscape2281

theorem globalCoverNode09143 : (⟨(15 / 32), (61 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (121 / 256) globalCoverNode09141 globalCoverNode09142

theorem globalCoverNode09144 : (⟨(15 / 32), (61 / 128), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09140 globalCoverNode09143

theorem globalCoverNode09145 : (⟨(61 / 128), (123 / 256), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4578 globalEscape2282

theorem globalCoverNode09146 : (⟨(123 / 256), (31 / 64), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4579 globalEscape2283

theorem globalCoverNode09147 : (⟨(61 / 128), (31 / 64), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 256) globalCoverNode09145 globalCoverNode09146

theorem globalCoverNode09148 : (⟨(61 / 128), (123 / 256), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4580 globalEscape2284

theorem globalCoverNode09149 : (⟨(123 / 256), (31 / 64), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4581 globalEscape2285

theorem globalCoverNode09150 : (⟨(61 / 128), (31 / 64), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (123 / 256) globalCoverNode09148 globalCoverNode09149

theorem globalCoverNode09151 : (⟨(61 / 128), (31 / 64), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09147 globalCoverNode09150

theorem globalCoverNode09152 : (⟨(15 / 32), (31 / 64), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09144 globalCoverNode09151

theorem globalCoverNode09153 : (⟨(15 / 32), (31 / 64), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75 / 64) globalCoverNode09133 globalCoverNode09152

theorem globalCoverNode09154 : (⟨(31 / 64), (1 / 2), (37 / 32), (75 / 64)⟩ : Rectangle).Covered :=
  globalBox4582 globalRepelling2150

theorem globalCoverNode09155 : (⟨(31 / 64), (63 / 128), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4583 globalRepelling2151

theorem globalCoverNode09156 : (⟨(31 / 64), (63 / 128), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4584 globalEscape2286

theorem globalCoverNode09157 : (⟨(31 / 64), (63 / 128), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09155 globalCoverNode09156

theorem globalCoverNode09158 : (⟨(63 / 128), (1 / 2), (75 / 64), (151 / 128)⟩ : Rectangle).Covered :=
  globalBox4585 globalEscape2287

theorem globalCoverNode09159 : (⟨(63 / 128), (1 / 2), (151 / 128), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4586 globalEscape2288

theorem globalCoverNode09160 : (⟨(63 / 128), (1 / 2), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (151 / 128) globalCoverNode09158 globalCoverNode09159

theorem globalCoverNode09161 : (⟨(31 / 64), (1 / 2), (75 / 64), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 128) globalCoverNode09157 globalCoverNode09160

theorem globalCoverNode09162 : (⟨(31 / 64), (1 / 2), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75 / 64) globalCoverNode09154 globalCoverNode09161

theorem globalCoverNode09163 : (⟨(15 / 32), (1 / 2), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 64) globalCoverNode09153 globalCoverNode09162

theorem globalCoverNode09164 : (⟨(15 / 32), (1 / 2), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37 / 32) globalCoverNode09106 globalCoverNode09163

theorem globalCoverNode09165 : (⟨(7 / 16), (1 / 2), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 32) globalCoverNode09093 globalCoverNode09164

theorem globalCoverNode09166 : (⟨(7 / 16), (29 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4587 globalRepelling2152

theorem globalCoverNode09167 : (⟨(7 / 16), (29 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4588 globalRepelling2153

theorem globalCoverNode09168 : (⟨(7 / 16), (29 / 64), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09166 globalCoverNode09167

theorem globalCoverNode09169 : (⟨(29 / 64), (15 / 32), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4589 globalRepelling2154

theorem globalCoverNode09170 : (⟨(29 / 64), (15 / 32), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4590 globalRepelling2155

theorem globalCoverNode09171 : (⟨(29 / 64), (15 / 32), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09169 globalCoverNode09170

theorem globalCoverNode09172 : (⟨(7 / 16), (15 / 32), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 64) globalCoverNode09168 globalCoverNode09171

theorem globalCoverNode09173 : (⟨(7 / 16), (29 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4591 globalEscape2289

theorem globalCoverNode09174 : (⟨(7 / 16), (29 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4592 globalEscape2290

theorem globalCoverNode09175 : (⟨(7 / 16), (29 / 64), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09173 globalCoverNode09174

theorem globalCoverNode09176 : (⟨(29 / 64), (15 / 32), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4593 globalEscape2291

theorem globalCoverNode09177 : (⟨(29 / 64), (15 / 32), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4594 globalEscape2292

theorem globalCoverNode09178 : (⟨(29 / 64), (15 / 32), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09176 globalCoverNode09177

theorem globalCoverNode09179 : (⟨(7 / 16), (15 / 32), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 64) globalCoverNode09175 globalCoverNode09178

theorem globalCoverNode09180 : (⟨(7 / 16), (15 / 32), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 32) globalCoverNode09172 globalCoverNode09179

theorem globalCoverNode09181 : (⟨(15 / 32), (61 / 128), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  globalBox4595 globalEscape2293

theorem globalCoverNode09182 : (⟨(15 / 32), (61 / 128), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4596 globalEscape2294

theorem globalCoverNode09183 : (⟨(15 / 32), (61 / 128), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (153 / 128) globalCoverNode09181 globalCoverNode09182

theorem globalCoverNode09184 : (⟨(61 / 128), (31 / 64), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  globalBox4597 globalEscape2295

theorem globalCoverNode09185 : (⟨(61 / 128), (31 / 64), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4598 globalEscape2296

theorem globalCoverNode09186 : (⟨(61 / 128), (31 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (153 / 128) globalCoverNode09184 globalCoverNode09185

theorem globalCoverNode09187 : (⟨(15 / 32), (31 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09183 globalCoverNode09186

theorem globalCoverNode09188 : (⟨(15 / 32), (61 / 128), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4599 globalEscape2297

theorem globalCoverNode09189 : (⟨(61 / 128), (31 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4600 globalEscape2298

theorem globalCoverNode09190 : (⟨(15 / 32), (31 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09188 globalCoverNode09189

theorem globalCoverNode09191 : (⟨(15 / 32), (31 / 64), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09187 globalCoverNode09190

theorem globalCoverNode09192 : (⟨(31 / 64), (63 / 128), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  globalBox4601 globalEscape2299

theorem globalCoverNode09193 : (⟨(31 / 64), (63 / 128), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4602 globalEscape2300

theorem globalCoverNode09194 : (⟨(31 / 64), (63 / 128), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (153 / 128) globalCoverNode09192 globalCoverNode09193

theorem globalCoverNode09195 : (⟨(63 / 128), (1 / 2), (19 / 16), (153 / 128)⟩ : Rectangle).Covered :=
  globalBox4603 globalEscape2301

theorem globalCoverNode09196 : (⟨(63 / 128), (1 / 2), (153 / 128), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4604 globalEscape2302

theorem globalCoverNode09197 : (⟨(63 / 128), (1 / 2), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (153 / 128) globalCoverNode09195 globalCoverNode09196

theorem globalCoverNode09198 : (⟨(31 / 64), (1 / 2), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 128) globalCoverNode09194 globalCoverNode09197

theorem globalCoverNode09199 : (⟨(31 / 64), (63 / 128), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4605 globalEscape2303

theorem globalCoverNode09200 : (⟨(63 / 128), (1 / 2), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4606 globalEscape2304

theorem globalCoverNode09201 : (⟨(31 / 64), (1 / 2), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 128) globalCoverNode09199 globalCoverNode09200

theorem globalCoverNode09202 : (⟨(31 / 64), (1 / 2), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09198 globalCoverNode09201

theorem globalCoverNode09203 : (⟨(15 / 32), (1 / 2), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 64) globalCoverNode09191 globalCoverNode09202

theorem globalCoverNode09204 : (⟨(15 / 32), (61 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4607 globalEscape2305

theorem globalCoverNode09205 : (⟨(61 / 128), (31 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4608 globalEscape2306

theorem globalCoverNode09206 : (⟨(15 / 32), (31 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 128) globalCoverNode09204 globalCoverNode09205

theorem globalCoverNode09207 : (⟨(15 / 32), (31 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4609 globalEscape2307

theorem globalCoverNode09208 : (⟨(15 / 32), (31 / 64), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09206 globalCoverNode09207

theorem globalCoverNode09209 : (⟨(31 / 64), (63 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4610 globalEscape2308

theorem globalCoverNode09210 : (⟨(63 / 128), (1 / 2), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4611 globalEscape2309

theorem globalCoverNode09211 : (⟨(31 / 64), (1 / 2), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (63 / 128) globalCoverNode09209 globalCoverNode09210

theorem globalCoverNode09212 : (⟨(31 / 64), (1 / 2), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4612 globalEscape2310

theorem globalCoverNode09213 : (⟨(31 / 64), (1 / 2), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09211 globalCoverNode09212

theorem globalCoverNode09214 : (⟨(15 / 32), (1 / 2), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 64) globalCoverNode09208 globalCoverNode09213

theorem globalCoverNode09215 : (⟨(15 / 32), (1 / 2), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 32) globalCoverNode09203 globalCoverNode09214

theorem globalCoverNode09216 : (⟨(7 / 16), (1 / 2), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 32) globalCoverNode09180 globalCoverNode09215

theorem globalCoverNode09217 : (⟨(7 / 16), (1 / 2), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 16) globalCoverNode09165 globalCoverNode09216

theorem globalCoverNode09218 : (⟨(3 / 8), (1 / 2), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 16) globalCoverNode08052 globalCoverNode09217

theorem globalCoverNode09219 : (⟨(3 / 8), (1 / 2), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 8) globalCoverNode08025 globalCoverNode09218

theorem globalCoverNode09220 : (⟨(1 / 4), (1 / 2), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 8) globalCoverNode07982 globalCoverNode09219

theorem globalCoverNode09221 : (⟨(1 / 4), (3 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4613 globalEscape2311

theorem globalCoverNode09222 : (⟨(1 / 4), (3 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4614 globalEscape2312

theorem globalCoverNode09223 : (⟨(1 / 4), (3 / 8), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09221 globalCoverNode09222

theorem globalCoverNode09224 : (⟨(3 / 8), (13 / 32), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4615 globalEscape2313

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
