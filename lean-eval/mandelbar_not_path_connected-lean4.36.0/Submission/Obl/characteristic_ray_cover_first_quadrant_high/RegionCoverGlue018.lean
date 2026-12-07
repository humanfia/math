import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue017

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10249 : (⟨(919 / 1024), (1839 / 2048), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5134 globalNotCommon06

theorem globalCoverNode10250 : (⟨(919 / 1024), (1839 / 2048), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3069 / 2048) globalCoverNode10248 globalCoverNode10249

theorem globalCoverNode10251 : (⟨(1839 / 2048), (115 / 128), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox5135 globalRepelling2341

theorem globalCoverNode10252 : (⟨(1839 / 2048), (115 / 128), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5136 globalRepelling2342

theorem globalCoverNode10253 : (⟨(1839 / 2048), (115 / 128), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3069 / 2048) globalCoverNode10251 globalCoverNode10252

theorem globalCoverNode10254 : (⟨(919 / 1024), (115 / 128), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1839 / 2048) globalCoverNode10250 globalCoverNode10253

theorem globalCoverNode10255 : (⟨(919 / 1024), (1839 / 2048), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5137 globalNotCommon06

theorem globalCoverNode10256 : (⟨(1839 / 2048), (115 / 128), (1535 / 1024), (3071 / 2048)⟩ : Rectangle).Covered :=
  globalBox5138 globalNotCommon06

theorem globalCoverNode10257 : (⟨(1839 / 2048), (115 / 128), (3071 / 2048), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5139 globalRepelling2343

theorem globalCoverNode10258 : (⟨(1839 / 2048), (115 / 128), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3071 / 2048) globalCoverNode10256 globalCoverNode10257

theorem globalCoverNode10259 : (⟨(919 / 1024), (115 / 128), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1839 / 2048) globalCoverNode10255 globalCoverNode10258

theorem globalCoverNode10260 : (⟨(919 / 1024), (115 / 128), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode10254 globalCoverNode10259

theorem globalCoverNode10261 : (⟨(459 / 512), (115 / 128), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode10247 globalCoverNode10260

theorem globalCoverNode10262 : (⟨(459 / 512), (115 / 128), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (767 / 512) globalCoverNode09872 globalCoverNode10261

theorem globalCoverNode10263 : (⟨(229 / 256), (115 / 128), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (459 / 512) globalCoverNode09767 globalCoverNode10262

theorem globalCoverNode10264 : (⟨(229 / 256), (115 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (383 / 256) globalCoverNode09728 globalCoverNode10263

theorem globalCoverNode10265 : (⟨(57 / 64), (115 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 256) globalCoverNode09637 globalCoverNode10264

theorem globalCoverNode10266 : (⟨(57 / 64), (115 / 128), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode09628 globalCoverNode10265

theorem globalCoverNode10267 : (⟨(115 / 128), (461 / 512), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox5140 globalEscape2644

theorem globalCoverNode10268 : (⟨(115 / 128), (461 / 512), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox5141 globalRepelling2344

theorem globalCoverNode10269 : (⟨(115 / 128), (461 / 512), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode10267 globalCoverNode10268

theorem globalCoverNode10270 : (⟨(461 / 512), (231 / 256), (95 / 64), (761 / 512)⟩ : Rectangle).Covered :=
  globalBox5142 globalEscape2645

theorem globalCoverNode10271 : (⟨(461 / 512), (231 / 256), (761 / 512), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox5143 globalRepelling2345

theorem globalCoverNode10272 : (⟨(461 / 512), (231 / 256), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (761 / 512) globalCoverNode10270 globalCoverNode10271

theorem globalCoverNode10273 : (⟨(115 / 128), (231 / 256), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10269 globalCoverNode10272

theorem globalCoverNode10274 : (⟨(115 / 128), (461 / 512), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox5144 globalRepelling2346

theorem globalCoverNode10275 : (⟨(115 / 128), (461 / 512), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox5145 globalRepelling2347

theorem globalCoverNode10276 : (⟨(115 / 128), (461 / 512), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode10274 globalCoverNode10275

theorem globalCoverNode10277 : (⟨(461 / 512), (231 / 256), (381 / 256), (763 / 512)⟩ : Rectangle).Covered :=
  globalBox5146 globalRepelling2348

theorem globalCoverNode10278 : (⟨(461 / 512), (231 / 256), (763 / 512), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox5147 globalRepelling2349

theorem globalCoverNode10279 : (⟨(461 / 512), (231 / 256), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (763 / 512) globalCoverNode10277 globalCoverNode10278

theorem globalCoverNode10280 : (⟨(115 / 128), (231 / 256), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10276 globalCoverNode10279

theorem globalCoverNode10281 : (⟨(115 / 128), (231 / 256), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (381 / 256) globalCoverNode10273 globalCoverNode10280

theorem globalCoverNode10282 : (⟨(231 / 256), (29 / 32), (95 / 64), (381 / 256)⟩ : Rectangle).Covered :=
  globalBox5148 globalRepelling2350

theorem globalCoverNode10283 : (⟨(231 / 256), (29 / 32), (381 / 256), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox5149 globalRepelling2351

theorem globalCoverNode10284 : (⟨(231 / 256), (29 / 32), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (381 / 256) globalCoverNode10282 globalCoverNode10283

theorem globalCoverNode10285 : (⟨(115 / 128), (29 / 32), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode10281 globalCoverNode10284

theorem globalCoverNode10286 : (⟨(115 / 128), (461 / 512), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox5150 globalRepelling2352

theorem globalCoverNode10287 : (⟨(115 / 128), (461 / 512), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox5151 globalRepelling2353

theorem globalCoverNode10288 : (⟨(115 / 128), (461 / 512), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode10286 globalCoverNode10287

theorem globalCoverNode10289 : (⟨(461 / 512), (231 / 256), (191 / 128), (765 / 512)⟩ : Rectangle).Covered :=
  globalBox5152 globalRepelling2354

theorem globalCoverNode10290 : (⟨(461 / 512), (231 / 256), (765 / 512), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox5153 globalRepelling2355

theorem globalCoverNode10291 : (⟨(461 / 512), (231 / 256), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (765 / 512) globalCoverNode10289 globalCoverNode10290

theorem globalCoverNode10292 : (⟨(115 / 128), (231 / 256), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10288 globalCoverNode10291

theorem globalCoverNode10293 : (⟨(115 / 128), (461 / 512), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox5154 globalRepelling2356

theorem globalCoverNode10294 : (⟨(115 / 128), (921 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5155 globalRepelling2357

theorem globalCoverNode10295 : (⟨(115 / 128), (921 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5156 globalRepelling2358

theorem globalCoverNode10296 : (⟨(115 / 128), (921 / 1024), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode10294 globalCoverNode10295

theorem globalCoverNode10297 : (⟨(921 / 1024), (461 / 512), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5157 globalRepelling2359

theorem globalCoverNode10298 : (⟨(921 / 1024), (461 / 512), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5158 globalRepelling2360

theorem globalCoverNode10299 : (⟨(921 / 1024), (461 / 512), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1535 / 1024) globalCoverNode10297 globalCoverNode10298

theorem globalCoverNode10300 : (⟨(115 / 128), (461 / 512), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (921 / 1024) globalCoverNode10296 globalCoverNode10299

theorem globalCoverNode10301 : (⟨(115 / 128), (461 / 512), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (767 / 512) globalCoverNode10293 globalCoverNode10300

theorem globalCoverNode10302 : (⟨(461 / 512), (231 / 256), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox5159 globalRepelling2361

theorem globalCoverNode10303 : (⟨(461 / 512), (231 / 256), (767 / 512), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5160 globalRepelling2362

theorem globalCoverNode10304 : (⟨(461 / 512), (231 / 256), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (767 / 512) globalCoverNode10302 globalCoverNode10303

theorem globalCoverNode10305 : (⟨(115 / 128), (231 / 256), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 512) globalCoverNode10301 globalCoverNode10304

theorem globalCoverNode10306 : (⟨(115 / 128), (231 / 256), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (383 / 256) globalCoverNode10292 globalCoverNode10305

theorem globalCoverNode10307 : (⟨(231 / 256), (29 / 32), (191 / 128), (383 / 256)⟩ : Rectangle).Covered :=
  globalBox5161 globalRepelling2363

theorem globalCoverNode10308 : (⟨(231 / 256), (29 / 32), (383 / 256), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5162 globalRepelling2364

theorem globalCoverNode10309 : (⟨(231 / 256), (29 / 32), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (383 / 256) globalCoverNode10307 globalCoverNode10308

theorem globalCoverNode10310 : (⟨(115 / 128), (29 / 32), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 256) globalCoverNode10306 globalCoverNode10309

theorem globalCoverNode10311 : (⟨(115 / 128), (29 / 32), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode10285 globalCoverNode10310

theorem globalCoverNode10312 : (⟨(57 / 64), (29 / 32), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 128) globalCoverNode10266 globalCoverNode10311

theorem globalCoverNode10313 : (⟨(57 / 64), (29 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 64) globalCoverNode09551 globalCoverNode10312

theorem globalCoverNode10314 : (⟨(7 / 8), (29 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (57 / 64) globalCoverNode09482 globalCoverNode10313

theorem globalCoverNode10315 : (⟨(7 / 8), (29 / 32), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode09467 globalCoverNode10314

theorem globalCoverNode10316 : (⟨(29 / 32), (117 / 128), (23 / 16), (185 / 128)⟩ : Rectangle).Covered :=
  globalBox5163 globalEscape2646

theorem globalCoverNode10317 : (⟨(29 / 32), (117 / 128), (185 / 128), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox5164 globalEscape2647

theorem globalCoverNode10318 : (⟨(29 / 32), (117 / 128), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 128) globalCoverNode10316 globalCoverNode10317

theorem globalCoverNode10319 : (⟨(117 / 128), (59 / 64), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox5165 globalEscape2648

theorem globalCoverNode10320 : (⟨(29 / 32), (59 / 64), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10318 globalCoverNode10319

theorem globalCoverNode10321 : (⟨(29 / 32), (117 / 128), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox5166 globalEscape2649

theorem globalCoverNode10322 : (⟨(29 / 32), (117 / 128), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5167 globalEscape2650

theorem globalCoverNode10323 : (⟨(29 / 32), (117 / 128), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode10321 globalCoverNode10322

theorem globalCoverNode10324 : (⟨(117 / 128), (59 / 64), (93 / 64), (187 / 128)⟩ : Rectangle).Covered :=
  globalBox5168 globalEscape2651

theorem globalCoverNode10325 : (⟨(117 / 128), (59 / 64), (187 / 128), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5169 globalEscape2652

theorem globalCoverNode10326 : (⟨(117 / 128), (59 / 64), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 128) globalCoverNode10324 globalCoverNode10325

theorem globalCoverNode10327 : (⟨(29 / 32), (59 / 64), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10323 globalCoverNode10326

theorem globalCoverNode10328 : (⟨(29 / 32), (59 / 64), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 64) globalCoverNode10320 globalCoverNode10327

theorem globalCoverNode10329 : (⟨(59 / 64), (15 / 16), (23 / 16), (93 / 64)⟩ : Rectangle).Covered :=
  globalBox5170 globalEscape2653

theorem globalCoverNode10330 : (⟨(59 / 64), (15 / 16), (93 / 64), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5171 globalEscape2654

theorem globalCoverNode10331 : (⟨(59 / 64), (15 / 16), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 64) globalCoverNode10329 globalCoverNode10330

theorem globalCoverNode10332 : (⟨(29 / 32), (15 / 16), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10328 globalCoverNode10331

theorem globalCoverNode10333 : (⟨(29 / 32), (233 / 256), (47 / 32), (377 / 256)⟩ : Rectangle).Covered :=
  globalBox5172 globalEscape2655

theorem globalCoverNode10334 : (⟨(29 / 32), (233 / 256), (377 / 256), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox5173 globalEscape2656

theorem globalCoverNode10335 : (⟨(29 / 32), (233 / 256), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 256) globalCoverNode10333 globalCoverNode10334

theorem globalCoverNode10336 : (⟨(233 / 256), (117 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox5174 globalEscape2657

theorem globalCoverNode10337 : (⟨(29 / 32), (117 / 128), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (233 / 256) globalCoverNode10335 globalCoverNode10336

theorem globalCoverNode10338 : (⟨(29 / 32), (117 / 128), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox5175 globalRepelling2365

theorem globalCoverNode10339 : (⟨(29 / 32), (117 / 128), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode10337 globalCoverNode10338

theorem globalCoverNode10340 : (⟨(117 / 128), (59 / 64), (47 / 32), (189 / 128)⟩ : Rectangle).Covered :=
  globalBox5176 globalEscape2658

theorem globalCoverNode10341 : (⟨(117 / 128), (59 / 64), (189 / 128), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox5177 globalEscape2659

theorem globalCoverNode10342 : (⟨(117 / 128), (59 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 128) globalCoverNode10340 globalCoverNode10341

theorem globalCoverNode10343 : (⟨(29 / 32), (59 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10339 globalCoverNode10342

theorem globalCoverNode10344 : (⟨(29 / 32), (117 / 128), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox5178 globalRepelling2366

theorem globalCoverNode10345 : (⟨(29 / 32), (117 / 128), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5179 globalRepelling2367

theorem globalCoverNode10346 : (⟨(29 / 32), (117 / 128), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode10344 globalCoverNode10345

theorem globalCoverNode10347 : (⟨(117 / 128), (59 / 64), (95 / 64), (191 / 128)⟩ : Rectangle).Covered :=
  globalBox5180 globalEscape2660

theorem globalCoverNode10348 : (⟨(117 / 128), (59 / 64), (191 / 128), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5181 globalRepelling2368

theorem globalCoverNode10349 : (⟨(117 / 128), (59 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 128) globalCoverNode10347 globalCoverNode10348

theorem globalCoverNode10350 : (⟨(29 / 32), (59 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (117 / 128) globalCoverNode10346 globalCoverNode10349

theorem globalCoverNode10351 : (⟨(29 / 32), (59 / 64), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 64) globalCoverNode10343 globalCoverNode10350

theorem globalCoverNode10352 : (⟨(59 / 64), (15 / 16), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox5182 globalEscape2661

theorem globalCoverNode10353 : (⟨(59 / 64), (15 / 16), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5183 globalRepelling2369

theorem globalCoverNode10354 : (⟨(59 / 64), (15 / 16), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 64) globalCoverNode10352 globalCoverNode10353

theorem globalCoverNode10355 : (⟨(29 / 32), (15 / 16), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59 / 64) globalCoverNode10351 globalCoverNode10354

theorem globalCoverNode10356 : (⟨(29 / 32), (15 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode10332 globalCoverNode10355

theorem globalCoverNode10357 : (⟨(7 / 8), (15 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 32) globalCoverNode10315 globalCoverNode10356

theorem globalCoverNode10358 : (⟨(7 / 8), (15 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09426 globalCoverNode10357

theorem globalCoverNode10359 : (⟨(15 / 16), (31 / 32), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox5184 globalEscape2662

theorem globalCoverNode10360 : (⟨(15 / 16), (31 / 32), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox5185 globalEscape2663

theorem globalCoverNode10361 : (⟨(15 / 16), (31 / 32), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode10359 globalCoverNode10360

theorem globalCoverNode10362 : (⟨(31 / 32), 1, (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox5186 globalEscape2664

theorem globalCoverNode10363 : (⟨(31 / 32), 1, (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox5187 globalEscape2665

theorem globalCoverNode10364 : (⟨(31 / 32), 1, (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode10362 globalCoverNode10363

theorem globalCoverNode10365 : (⟨(15 / 16), 1, (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 32) globalCoverNode10361 globalCoverNode10364

theorem globalCoverNode10366 : (⟨(15 / 16), (61 / 64), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5188 globalEscape2666

theorem globalCoverNode10367 : (⟨(61 / 64), (31 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5189 globalEscape2667

theorem globalCoverNode10368 : (⟨(15 / 16), (31 / 32), (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode10366 globalCoverNode10367

theorem globalCoverNode10369 : (⟨(15 / 16), (61 / 64), (47 / 32), (95 / 64)⟩ : Rectangle).Covered :=
  globalBox5190 globalEscape2668

theorem globalCoverNode10370 : (⟨(15 / 16), (61 / 64), (95 / 64), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5191 globalEscape2669

theorem globalCoverNode10371 : (⟨(15 / 16), (61 / 64), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 64) globalCoverNode10369 globalCoverNode10370

theorem globalCoverNode10372 : (⟨(61 / 64), (31 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5192 globalEscape2670

theorem globalCoverNode10373 : (⟨(15 / 16), (31 / 32), (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61 / 64) globalCoverNode10371 globalCoverNode10372

theorem globalCoverNode10374 : (⟨(15 / 16), (31 / 32), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 32) globalCoverNode10368 globalCoverNode10373

theorem globalCoverNode10375 : (⟨(31 / 32), 1, (23 / 16), (47 / 32)⟩ : Rectangle).Covered :=
  globalBox5193 globalEscape2671

theorem globalCoverNode10376 : (⟨(31 / 32), 1, (47 / 32), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox5194 globalEscape2672

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
