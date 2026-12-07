import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue009

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09225 : (⟨(13 / 32), (7 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4616 globalEscape2314

theorem globalCoverNode09226 : (⟨(3 / 8), (7 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (13 / 32) globalCoverNode09224 globalCoverNode09225

theorem globalCoverNode09227 : (⟨(3 / 8), (7 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4617 globalEscape2315

theorem globalCoverNode09228 : (⟨(3 / 8), (7 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09226 globalCoverNode09227

theorem globalCoverNode09229 : (⟨(7 / 16), (29 / 64), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4618 globalEscape2316

theorem globalCoverNode09230 : (⟨(29 / 64), (15 / 32), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4619 globalEscape2317

theorem globalCoverNode09231 : (⟨(7 / 16), (15 / 32), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29 / 64) globalCoverNode09229 globalCoverNode09230

theorem globalCoverNode09232 : (⟨(7 / 16), (15 / 32), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4620 globalEscape2318

theorem globalCoverNode09233 : (⟨(7 / 16), (15 / 32), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 32) globalCoverNode09231 globalCoverNode09232

theorem globalCoverNode09234 : (⟨(15 / 32), (31 / 64), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4621 globalEscape2319

theorem globalCoverNode09235 : (⟨(31 / 64), (1 / 2), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  globalBox4622 globalEscape2320

theorem globalCoverNode09236 : (⟨(31 / 64), (1 / 2), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4623 globalEscape2321

theorem globalCoverNode09237 : (⟨(31 / 64), (1 / 2), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 64) globalCoverNode09235 globalCoverNode09236

theorem globalCoverNode09238 : (⟨(15 / 32), (1 / 2), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (31 / 64) globalCoverNode09234 globalCoverNode09237

theorem globalCoverNode09239 : (⟨(15 / 32), (1 / 2), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4624 globalEscape2322

theorem globalCoverNode09240 : (⟨(15 / 32), (1 / 2), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 32) globalCoverNode09238 globalCoverNode09239

theorem globalCoverNode09241 : (⟨(7 / 16), (1 / 2), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 32) globalCoverNode09233 globalCoverNode09240

theorem globalCoverNode09242 : (⟨(7 / 16), (15 / 32), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4625 globalEscape2323

theorem globalCoverNode09243 : (⟨(15 / 32), (1 / 2), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  globalBox4626 globalEscape2324

theorem globalCoverNode09244 : (⟨(15 / 32), (1 / 2), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4627 globalEscape2325

theorem globalCoverNode09245 : (⟨(15 / 32), (1 / 2), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 32) globalCoverNode09243 globalCoverNode09244

theorem globalCoverNode09246 : (⟨(7 / 16), (1 / 2), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15 / 32) globalCoverNode09242 globalCoverNode09245

theorem globalCoverNode09247 : (⟨(7 / 16), (1 / 2), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09241 globalCoverNode09246

theorem globalCoverNode09248 : (⟨(3 / 8), (1 / 2), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 16) globalCoverNode09228 globalCoverNode09247

theorem globalCoverNode09249 : (⟨(3 / 8), (7 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4628 globalEscape2326

theorem globalCoverNode09250 : (⟨(7 / 16), (1 / 2), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4629 globalEscape2327

theorem globalCoverNode09251 : (⟨(7 / 16), (1 / 2), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4630 globalEscape2328

theorem globalCoverNode09252 : (⟨(7 / 16), (1 / 2), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09250 globalCoverNode09251

theorem globalCoverNode09253 : (⟨(3 / 8), (1 / 2), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7 / 16) globalCoverNode09249 globalCoverNode09252

theorem globalCoverNode09254 : (⟨(3 / 8), (1 / 2), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 8) globalCoverNode09248 globalCoverNode09253

theorem globalCoverNode09255 : (⟨(1 / 4), (1 / 2), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 8) globalCoverNode09223 globalCoverNode09254

theorem globalCoverNode09256 : (⟨(1 / 4), (1 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode09220 globalCoverNode09255

theorem globalCoverNode09257 : (⟨0, (1 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode07961 globalCoverNode09256

theorem globalCoverNode09258 : (⟨0, (1 / 4), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox4631 globalEscape2329

theorem globalCoverNode09259 : (⟨0, (1 / 4), (7 / 4), 2⟩ : Rectangle).Covered :=
  globalBox4632 globalEscape2330

theorem globalCoverNode09260 : (⟨0, (1 / 4), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode09258 globalCoverNode09259

theorem globalCoverNode09261 : (⟨(1 / 4), (3 / 8), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox4633 globalEscape2331

theorem globalCoverNode09262 : (⟨(3 / 8), (1 / 2), (3 / 2), (13 / 8)⟩ : Rectangle).Covered :=
  globalBox4634 globalEscape2332

theorem globalCoverNode09263 : (⟨(3 / 8), (1 / 2), (13 / 8), (7 / 4)⟩ : Rectangle).Covered :=
  globalBox4635 globalEscape2333

theorem globalCoverNode09264 : (⟨(3 / 8), (1 / 2), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 8) globalCoverNode09262 globalCoverNode09263

theorem globalCoverNode09265 : (⟨(1 / 4), (1 / 2), (3 / 2), (7 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3 / 8) globalCoverNode09261 globalCoverNode09264

theorem globalCoverNode09266 : (⟨(1 / 4), (1 / 2), (7 / 4), 2⟩ : Rectangle).Covered :=
  globalBox4636 globalEscape2334

theorem globalCoverNode09267 : (⟨(1 / 4), (1 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 4) globalCoverNode09265 globalCoverNode09266

theorem globalCoverNode09268 : (⟨0, (1 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1 / 4) globalCoverNode09260 globalCoverNode09267

theorem globalCoverNode09269 : (⟨0, (1 / 2), 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode09257 globalCoverNode09268

theorem globalCoverNode09270 : (⟨(1 / 2), (9 / 16), 1, (17 / 16)⟩ : Rectangle).Covered :=
  globalBox4637 globalRepelling2156

theorem globalCoverNode09271 : (⟨(1 / 2), (9 / 16), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  globalBox4638 globalRepelling2157

theorem globalCoverNode09272 : (⟨(1 / 2), (9 / 16), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (17 / 16) globalCoverNode09270 globalCoverNode09271

theorem globalCoverNode09273 : (⟨(9 / 16), (5 / 8), 1, (17 / 16)⟩ : Rectangle).Covered :=
  globalBox4639 globalRepelling2158

theorem globalCoverNode09274 : (⟨(9 / 16), (5 / 8), (17 / 16), (9 / 8)⟩ : Rectangle).Covered :=
  globalBox4640 globalRepelling2159

theorem globalCoverNode09275 : (⟨(9 / 16), (5 / 8), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (17 / 16) globalCoverNode09273 globalCoverNode09274

theorem globalCoverNode09276 : (⟨(1 / 2), (5 / 8), 1, (9 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 16) globalCoverNode09272 globalCoverNode09275

theorem globalCoverNode09277 : (⟨(1 / 2), (17 / 32), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4641 globalRepelling2160

theorem globalCoverNode09278 : (⟨(1 / 2), (17 / 32), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4642 globalRepelling2161

theorem globalCoverNode09279 : (⟨(1 / 2), (17 / 32), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37 / 32) globalCoverNode09277 globalCoverNode09278

theorem globalCoverNode09280 : (⟨(17 / 32), (9 / 16), (9 / 8), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4643 globalRepelling2162

theorem globalCoverNode09281 : (⟨(17 / 32), (9 / 16), (37 / 32), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4644 globalRepelling2163

theorem globalCoverNode09282 : (⟨(17 / 32), (9 / 16), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37 / 32) globalCoverNode09280 globalCoverNode09281

theorem globalCoverNode09283 : (⟨(1 / 2), (9 / 16), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 32) globalCoverNode09279 globalCoverNode09282

theorem globalCoverNode09284 : (⟨(1 / 2), (33 / 64), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4645 globalRepelling2164

theorem globalCoverNode09285 : (⟨(1 / 2), (33 / 64), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4646 globalRepelling2165

theorem globalCoverNode09286 : (⟨(1 / 2), (33 / 64), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09284 globalCoverNode09285

theorem globalCoverNode09287 : (⟨(33 / 64), (17 / 32), (19 / 16), (77 / 64)⟩ : Rectangle).Covered :=
  globalBox4647 globalRepelling2166

theorem globalCoverNode09288 : (⟨(33 / 64), (17 / 32), (77 / 64), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4648 globalRepelling2167

theorem globalCoverNode09289 : (⟨(33 / 64), (17 / 32), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (77 / 64) globalCoverNode09287 globalCoverNode09288

theorem globalCoverNode09290 : (⟨(1 / 2), (17 / 32), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 64) globalCoverNode09286 globalCoverNode09289

theorem globalCoverNode09291 : (⟨(1 / 2), (65 / 128), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4649 globalEscape2335

theorem globalCoverNode09292 : (⟨(65 / 128), (33 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4650 globalEscape2336

theorem globalCoverNode09293 : (⟨(1 / 2), (33 / 64), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (65 / 128) globalCoverNode09291 globalCoverNode09292

theorem globalCoverNode09294 : (⟨(1 / 2), (33 / 64), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4651 globalEscape2337

theorem globalCoverNode09295 : (⟨(1 / 2), (33 / 64), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09293 globalCoverNode09294

theorem globalCoverNode09296 : (⟨(33 / 64), (17 / 32), (39 / 32), (79 / 64)⟩ : Rectangle).Covered :=
  globalBox4652 globalRepelling2168

theorem globalCoverNode09297 : (⟨(33 / 64), (17 / 32), (79 / 64), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4653 globalEscape2338

theorem globalCoverNode09298 : (⟨(33 / 64), (17 / 32), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (79 / 64) globalCoverNode09296 globalCoverNode09297

theorem globalCoverNode09299 : (⟨(1 / 2), (17 / 32), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 64) globalCoverNode09295 globalCoverNode09298

theorem globalCoverNode09300 : (⟨(1 / 2), (17 / 32), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 32) globalCoverNode09290 globalCoverNode09299

theorem globalCoverNode09301 : (⟨(17 / 32), (9 / 16), (19 / 16), (39 / 32)⟩ : Rectangle).Covered :=
  globalBox4654 globalRepelling2169

theorem globalCoverNode09302 : (⟨(17 / 32), (9 / 16), (39 / 32), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4655 globalRepelling2170

theorem globalCoverNode09303 : (⟨(17 / 32), (9 / 16), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (39 / 32) globalCoverNode09301 globalCoverNode09302

theorem globalCoverNode09304 : (⟨(1 / 2), (9 / 16), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 32) globalCoverNode09300 globalCoverNode09303

theorem globalCoverNode09305 : (⟨(1 / 2), (9 / 16), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 16) globalCoverNode09283 globalCoverNode09304

theorem globalCoverNode09306 : (⟨(9 / 16), (5 / 8), (9 / 8), (19 / 16)⟩ : Rectangle).Covered :=
  globalBox4656 globalRepelling2171

theorem globalCoverNode09307 : (⟨(9 / 16), (5 / 8), (19 / 16), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4657 globalRepelling2172

theorem globalCoverNode09308 : (⟨(9 / 16), (5 / 8), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (19 / 16) globalCoverNode09306 globalCoverNode09307

theorem globalCoverNode09309 : (⟨(1 / 2), (5 / 8), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 16) globalCoverNode09305 globalCoverNode09308

theorem globalCoverNode09310 : (⟨(1 / 2), (5 / 8), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 8) globalCoverNode09276 globalCoverNode09309

theorem globalCoverNode09311 : (⟨(5 / 8), (3 / 4), 1, (9 / 8)⟩ : Rectangle).Covered :=
  globalBox4658 globalRepelling2173

theorem globalCoverNode09312 : (⟨(5 / 8), (3 / 4), (9 / 8), (5 / 4)⟩ : Rectangle).Covered :=
  globalBox4659 globalRepelling2174

theorem globalCoverNode09313 : (⟨(5 / 8), (3 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 8) globalCoverNode09311 globalCoverNode09312

theorem globalCoverNode09314 : (⟨(1 / 2), (3 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (5 / 8) globalCoverNode09310 globalCoverNode09313

theorem globalCoverNode09315 : (⟨(1 / 2), (33 / 64), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  globalBox4660 globalEscape2339

theorem globalCoverNode09316 : (⟨(1 / 2), (33 / 64), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4661 globalEscape2340

theorem globalCoverNode09317 : (⟨(1 / 2), (33 / 64), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 64) globalCoverNode09315 globalCoverNode09316

theorem globalCoverNode09318 : (⟨(33 / 64), (17 / 32), (5 / 4), (81 / 64)⟩ : Rectangle).Covered :=
  globalBox4662 globalEscape2341

theorem globalCoverNode09319 : (⟨(33 / 64), (17 / 32), (81 / 64), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4663 globalEscape2342

theorem globalCoverNode09320 : (⟨(33 / 64), (17 / 32), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (81 / 64) globalCoverNode09318 globalCoverNode09319

theorem globalCoverNode09321 : (⟨(1 / 2), (17 / 32), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 64) globalCoverNode09317 globalCoverNode09320

theorem globalCoverNode09322 : (⟨(1 / 2), (33 / 64), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4664 globalEscape2343

theorem globalCoverNode09323 : (⟨(33 / 64), (17 / 32), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4665 globalEscape2344

theorem globalCoverNode09324 : (⟨(1 / 2), (17 / 32), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (33 / 64) globalCoverNode09322 globalCoverNode09323

theorem globalCoverNode09325 : (⟨(1 / 2), (17 / 32), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 32) globalCoverNode09321 globalCoverNode09324

theorem globalCoverNode09326 : (⟨(17 / 32), (9 / 16), (5 / 4), (41 / 32)⟩ : Rectangle).Covered :=
  globalBox4666 globalRepelling2175

theorem globalCoverNode09327 : (⟨(17 / 32), (9 / 16), (41 / 32), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4667 globalRepelling2176

theorem globalCoverNode09328 : (⟨(17 / 32), (9 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (41 / 32) globalCoverNode09326 globalCoverNode09327

theorem globalCoverNode09329 : (⟨(1 / 2), (9 / 16), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 32) globalCoverNode09325 globalCoverNode09328

theorem globalCoverNode09330 : (⟨(1 / 2), (17 / 32), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  globalBox4668 globalEscape2345

theorem globalCoverNode09331 : (⟨(1 / 2), (17 / 32), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4669 globalEscape2346

theorem globalCoverNode09332 : (⟨(1 / 2), (17 / 32), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 32) globalCoverNode09330 globalCoverNode09331

theorem globalCoverNode09333 : (⟨(17 / 32), (9 / 16), (21 / 16), (43 / 32)⟩ : Rectangle).Covered :=
  globalBox4670 globalRepelling2177

theorem globalCoverNode09334 : (⟨(17 / 32), (9 / 16), (43 / 32), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4671 globalEscape2347

theorem globalCoverNode09335 : (⟨(17 / 32), (9 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (43 / 32) globalCoverNode09333 globalCoverNode09334

theorem globalCoverNode09336 : (⟨(1 / 2), (9 / 16), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 32) globalCoverNode09332 globalCoverNode09335

theorem globalCoverNode09337 : (⟨(1 / 2), (9 / 16), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09329 globalCoverNode09336

theorem globalCoverNode09338 : (⟨(9 / 16), (5 / 8), (5 / 4), (21 / 16)⟩ : Rectangle).Covered :=
  globalBox4672 globalRepelling2178

theorem globalCoverNode09339 : (⟨(9 / 16), (5 / 8), (21 / 16), (11 / 8)⟩ : Rectangle).Covered :=
  globalBox4673 globalRepelling2179

theorem globalCoverNode09340 : (⟨(9 / 16), (5 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 16) globalCoverNode09338 globalCoverNode09339

theorem globalCoverNode09341 : (⟨(1 / 2), (5 / 8), (5 / 4), (11 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 16) globalCoverNode09337 globalCoverNode09340

theorem globalCoverNode09342 : (⟨(1 / 2), (17 / 32), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4674 globalEscape2348

theorem globalCoverNode09343 : (⟨(17 / 32), (9 / 16), (11 / 8), (45 / 32)⟩ : Rectangle).Covered :=
  globalBox4675 globalEscape2349

theorem globalCoverNode09344 : (⟨(17 / 32), (9 / 16), (45 / 32), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4676 globalEscape2350

theorem globalCoverNode09345 : (⟨(17 / 32), (9 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 32) globalCoverNode09343 globalCoverNode09344

theorem globalCoverNode09346 : (⟨(1 / 2), (9 / 16), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (17 / 32) globalCoverNode09342 globalCoverNode09345

theorem globalCoverNode09347 : (⟨(1 / 2), (9 / 16), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4677 globalEscape2351

theorem globalCoverNode09348 : (⟨(1 / 2), (9 / 16), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09346 globalCoverNode09347

theorem globalCoverNode09349 : (⟨(9 / 16), (5 / 8), (11 / 8), (23 / 16)⟩ : Rectangle).Covered :=
  globalBox4678 globalRepelling2180

theorem globalCoverNode09350 : (⟨(9 / 16), (5 / 8), (23 / 16), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox4679 globalRepelling2181

theorem globalCoverNode09351 : (⟨(9 / 16), (5 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 16) globalCoverNode09349 globalCoverNode09350

theorem globalCoverNode09352 : (⟨(1 / 2), (5 / 8), (11 / 8), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 16) globalCoverNode09348 globalCoverNode09351

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
