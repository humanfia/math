import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0012
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0013
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0014
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0015
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0016
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0017
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0018
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0019

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode00256 : (⟨(-55 / 32), (-27 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00254 globalCoverNode00255

theorem globalCoverNode00257 : (⟨(-7 / 4), (-27 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-55 / 32) globalCoverNode00253 globalCoverNode00256

theorem globalCoverNode00258 : (⟨(-7 / 4), (-55 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0132 globalRepelling0097

theorem globalCoverNode00259 : (⟨(-7 / 4), (-55 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0133 globalRepelling0098

theorem globalCoverNode00260 : (⟨(-7 / 4), (-55 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00258 globalCoverNode00259

theorem globalCoverNode00261 : (⟨(-55 / 32), (-27 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0134 globalRepelling0099

theorem globalCoverNode00262 : (⟨(-55 / 32), (-27 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0135 globalRepelling0100

theorem globalCoverNode00263 : (⟨(-55 / 32), (-27 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00261 globalCoverNode00262

theorem globalCoverNode00264 : (⟨(-7 / 4), (-27 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-55 / 32) globalCoverNode00260 globalCoverNode00263

theorem globalCoverNode00265 : (⟨(-7 / 4), (-27 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00257 globalCoverNode00264

theorem globalCoverNode00266 : (⟨(-27 / 16), (-107 / 64), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0136 globalEscape0027

theorem globalCoverNode00267 : (⟨(-107 / 64), (-53 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0137 globalEscape0028

theorem globalCoverNode00268 : (⟨(-27 / 16), (-53 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-107 / 64) globalCoverNode00266 globalCoverNode00267

theorem globalCoverNode00269 : (⟨(-27 / 16), (-107 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0138 globalEscape0029

theorem globalCoverNode00270 : (⟨(-27 / 16), (-107 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0139 globalRepelling0101

theorem globalCoverNode00271 : (⟨(-27 / 16), (-107 / 64), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00269 globalCoverNode00270

theorem globalCoverNode00272 : (⟨(-107 / 64), (-53 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0140 globalEscape0030

theorem globalCoverNode00273 : (⟨(-107 / 64), (-53 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0141 globalRepelling0102

theorem globalCoverNode00274 : (⟨(-107 / 64), (-53 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00272 globalCoverNode00273

theorem globalCoverNode00275 : (⟨(-27 / 16), (-53 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-107 / 64) globalCoverNode00271 globalCoverNode00274

theorem globalCoverNode00276 : (⟨(-27 / 16), (-53 / 32), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00268 globalCoverNode00275

theorem globalCoverNode00277 : (⟨(-53 / 32), (-105 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0142 globalEscape0031

theorem globalCoverNode00278 : (⟨(-53 / 32), (-105 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0143 globalEscape0032

theorem globalCoverNode00279 : (⟨(-53 / 32), (-105 / 64), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00277 globalCoverNode00278

theorem globalCoverNode00280 : (⟨(-105 / 64), (-13 / 8), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0144 globalEscape0033

theorem globalCoverNode00281 : (⟨(-105 / 64), (-13 / 8), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0145 globalEscape0034

theorem globalCoverNode00282 : (⟨(-105 / 64), (-13 / 8), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00280 globalCoverNode00281

theorem globalCoverNode00283 : (⟨(-53 / 32), (-13 / 8), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-105 / 64) globalCoverNode00279 globalCoverNode00282

theorem globalCoverNode00284 : (⟨(-53 / 32), (-105 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0146 globalEscape0035

theorem globalCoverNode00285 : (⟨(-53 / 32), (-105 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0147 globalRepelling0103

theorem globalCoverNode00286 : (⟨(-53 / 32), (-105 / 64), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00284 globalCoverNode00285

theorem globalCoverNode00287 : (⟨(-105 / 64), (-13 / 8), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0148 globalEscape0036

theorem globalCoverNode00288 : (⟨(-105 / 64), (-209 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0149 globalEscape0037

theorem globalCoverNode00289 : (⟨(-209 / 128), (-13 / 8), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0150 globalEscape0038

theorem globalCoverNode00290 : (⟨(-105 / 64), (-13 / 8), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-209 / 128) globalCoverNode00288 globalCoverNode00289

theorem globalCoverNode00291 : (⟨(-105 / 64), (-13 / 8), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00287 globalCoverNode00290

theorem globalCoverNode00292 : (⟨(-53 / 32), (-13 / 8), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-105 / 64) globalCoverNode00286 globalCoverNode00291

theorem globalCoverNode00293 : (⟨(-53 / 32), (-13 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00283 globalCoverNode00292

theorem globalCoverNode00294 : (⟨(-27 / 16), (-13 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53 / 32) globalCoverNode00276 globalCoverNode00293

theorem globalCoverNode00295 : (⟨(-27 / 16), (-53 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0151 globalRepelling0104

theorem globalCoverNode00296 : (⟨(-27 / 16), (-107 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0152 globalRepelling0105

theorem globalCoverNode00297 : (⟨(-27 / 16), (-107 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0153 globalRepelling0106

theorem globalCoverNode00298 : (⟨(-27 / 16), (-107 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00296 globalCoverNode00297

theorem globalCoverNode00299 : (⟨(-107 / 64), (-53 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0154 globalRepelling0107

theorem globalCoverNode00300 : (⟨(-107 / 64), (-53 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0155 globalRepelling0108

theorem globalCoverNode00301 : (⟨(-107 / 64), (-53 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00299 globalCoverNode00300

theorem globalCoverNode00302 : (⟨(-27 / 16), (-53 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-107 / 64) globalCoverNode00298 globalCoverNode00301

theorem globalCoverNode00303 : (⟨(-27 / 16), (-53 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00295 globalCoverNode00302

theorem globalCoverNode00304 : (⟨(-53 / 32), (-105 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0156 globalRepelling0109

theorem globalCoverNode00305 : (⟨(-53 / 32), (-105 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0157 globalRepelling0110

theorem globalCoverNode00306 : (⟨(-53 / 32), (-105 / 64), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode00304 globalCoverNode00305

theorem globalCoverNode00307 : (⟨(-105 / 64), (-209 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0158 globalEscape0039

theorem globalCoverNode00308 : (⟨(-105 / 64), (-209 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0159 globalEscape0040

theorem globalCoverNode00309 : (⟨(-105 / 64), (-209 / 128), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00307 globalCoverNode00308

theorem globalCoverNode00310 : (⟨(-209 / 128), (-13 / 8), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0160 globalEscape0041

theorem globalCoverNode00311 : (⟨(-209 / 128), (-13 / 8), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0161 globalEscape0042

theorem globalCoverNode00312 : (⟨(-209 / 128), (-13 / 8), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00310 globalCoverNode00311

theorem globalCoverNode00313 : (⟨(-105 / 64), (-13 / 8), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-209 / 128) globalCoverNode00309 globalCoverNode00312

theorem globalCoverNode00314 : (⟨(-105 / 64), (-209 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0162 globalRepelling0111

theorem globalCoverNode00315 : (⟨(-105 / 64), (-209 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0163 globalRepelling0112

theorem globalCoverNode00316 : (⟨(-105 / 64), (-209 / 128), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00314 globalCoverNode00315

theorem globalCoverNode00317 : (⟨(-209 / 128), (-13 / 8), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0164 globalRepelling0113

theorem globalCoverNode00318 : (⟨(-209 / 128), (-13 / 8), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0165 globalRepelling0114

theorem globalCoverNode00319 : (⟨(-209 / 128), (-13 / 8), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00317 globalCoverNode00318

theorem globalCoverNode00320 : (⟨(-105 / 64), (-13 / 8), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-209 / 128) globalCoverNode00316 globalCoverNode00319

theorem globalCoverNode00321 : (⟨(-105 / 64), (-13 / 8), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode00313 globalCoverNode00320

theorem globalCoverNode00322 : (⟨(-53 / 32), (-13 / 8), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-105 / 64) globalCoverNode00306 globalCoverNode00321

theorem globalCoverNode00323 : (⟨(-53 / 32), (-211 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0166 globalRepelling0115

theorem globalCoverNode00324 : (⟨(-53 / 32), (-211 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0167 globalRepelling0116

theorem globalCoverNode00325 : (⟨(-53 / 32), (-211 / 128), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode00323 globalCoverNode00324

theorem globalCoverNode00326 : (⟨(-211 / 128), (-105 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0168 globalRepelling0117

theorem globalCoverNode00327 : (⟨(-211 / 128), (-105 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0169 globalRepelling0118

theorem globalCoverNode00328 : (⟨(-211 / 128), (-105 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode00326 globalCoverNode00327

theorem globalCoverNode00329 : (⟨(-53 / 32), (-105 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-211 / 128) globalCoverNode00325 globalCoverNode00328

theorem globalCoverNode00330 : (⟨(-53 / 32), (-211 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0170 globalRepelling0119

theorem globalCoverNode00331 : (⟨(-53 / 32), (-211 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0171 globalRepelling0120

theorem globalCoverNode00332 : (⟨(-53 / 32), (-211 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00330 globalCoverNode00331

theorem globalCoverNode00333 : (⟨(-211 / 128), (-105 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0172 globalRepelling0121

theorem globalCoverNode00334 : (⟨(-211 / 128), (-105 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0173 globalRepelling0122

theorem globalCoverNode00335 : (⟨(-211 / 128), (-105 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00333 globalCoverNode00334

theorem globalCoverNode00336 : (⟨(-53 / 32), (-105 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-211 / 128) globalCoverNode00332 globalCoverNode00335

theorem globalCoverNode00337 : (⟨(-53 / 32), (-105 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00329 globalCoverNode00336

theorem globalCoverNode00338 : (⟨(-105 / 64), (-209 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0174 globalRepelling0123

theorem globalCoverNode00339 : (⟨(-105 / 64), (-419 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0175 globalRepelling0124

theorem globalCoverNode00340 : (⟨(-105 / 64), (-419 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0176 globalRepelling0125

theorem globalCoverNode00341 : (⟨(-105 / 64), (-419 / 256), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00339 globalCoverNode00340

theorem globalCoverNode00342 : (⟨(-419 / 256), (-209 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0177 globalRepelling0126

theorem globalCoverNode00343 : (⟨(-419 / 256), (-209 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0178 globalRepelling0127

theorem globalCoverNode00344 : (⟨(-419 / 256), (-209 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00342 globalCoverNode00343

theorem globalCoverNode00345 : (⟨(-105 / 64), (-209 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-419 / 256) globalCoverNode00341 globalCoverNode00344

theorem globalCoverNode00346 : (⟨(-105 / 64), (-209 / 128), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode00338 globalCoverNode00345

theorem globalCoverNode00347 : (⟨(-209 / 128), (-13 / 8), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0179 globalRepelling0128

theorem globalCoverNode00348 : (⟨(-209 / 128), (-417 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0180 globalRepelling0129

theorem globalCoverNode00349 : (⟨(-209 / 128), (-417 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0181 globalRepelling0130

theorem globalCoverNode00350 : (⟨(-209 / 128), (-417 / 256), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00348 globalCoverNode00349

theorem globalCoverNode00351 : (⟨(-417 / 256), (-833 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0182 globalRepelling0131

theorem globalCoverNode00352 : (⟨(-417 / 256), (-833 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0183 globalRepelling0132

theorem globalCoverNode00353 : (⟨(-417 / 256), (-833 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00351 globalCoverNode00352

theorem globalCoverNode00354 : (⟨(-833 / 512), (-13 / 8), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0184 globalRepelling0133

theorem globalCoverNode00355 : (⟨(-833 / 512), (-13 / 8), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0185 globalRepelling0134

theorem globalCoverNode00356 : (⟨(-833 / 512), (-13 / 8), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00354 globalCoverNode00355

theorem globalCoverNode00357 : (⟨(-417 / 256), (-13 / 8), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-833 / 512) globalCoverNode00353 globalCoverNode00356

theorem globalCoverNode00358 : (⟨(-417 / 256), (-833 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0186 globalRepelling0135

theorem globalCoverNode00359 : (⟨(-417 / 256), (-833 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0187 globalRepelling0136

theorem globalCoverNode00360 : (⟨(-417 / 256), (-833 / 512), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode00358 globalCoverNode00359

theorem globalCoverNode00361 : (⟨(-833 / 512), (-1665 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0188 globalRepelling0137

theorem globalCoverNode00362 : (⟨(-833 / 512), (-1665 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0189 globalRepelling0138

theorem globalCoverNode00363 : (⟨(-833 / 512), (-1665 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00361 globalCoverNode00362

theorem globalCoverNode00364 : (⟨(-1665 / 1024), (-13 / 8), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0190 globalRepelling0139

theorem globalCoverNode00365 : (⟨(-1665 / 1024), (-13 / 8), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0191 globalRepelling0140

theorem globalCoverNode00366 : (⟨(-1665 / 1024), (-13 / 8), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00364 globalCoverNode00365

theorem globalCoverNode00367 : (⟨(-833 / 512), (-13 / 8), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1665 / 1024) globalCoverNode00363 globalCoverNode00366

theorem globalCoverNode00368 : (⟨(-833 / 512), (-13 / 8), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0192 globalRepelling0141

theorem globalCoverNode00369 : (⟨(-833 / 512), (-13 / 8), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode00367 globalCoverNode00368

theorem globalCoverNode00370 : (⟨(-417 / 256), (-13 / 8), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-833 / 512) globalCoverNode00360 globalCoverNode00369

theorem globalCoverNode00371 : (⟨(-417 / 256), (-13 / 8), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00357 globalCoverNode00370

theorem globalCoverNode00372 : (⟨(-209 / 128), (-13 / 8), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-417 / 256) globalCoverNode00350 globalCoverNode00371

theorem globalCoverNode00373 : (⟨(-209 / 128), (-13 / 8), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode00347 globalCoverNode00372

theorem globalCoverNode00374 : (⟨(-105 / 64), (-13 / 8), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-209 / 128) globalCoverNode00346 globalCoverNode00373

theorem globalCoverNode00375 : (⟨(-105 / 64), (-209 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0193 globalRepelling0142

theorem globalCoverNode00376 : (⟨(-105 / 64), (-209 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0194 globalRepelling0143

theorem globalCoverNode00377 : (⟨(-105 / 64), (-209 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00375 globalCoverNode00376

theorem globalCoverNode00378 : (⟨(-209 / 128), (-417 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0195 globalRepelling0144

theorem globalCoverNode00379 : (⟨(-209 / 128), (-417 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0196 globalRepelling0145

theorem globalCoverNode00380 : (⟨(-209 / 128), (-417 / 256), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode00378 globalCoverNode00379

theorem globalCoverNode00381 : (⟨(-417 / 256), (-13 / 8), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  globalBox0197 globalRepelling0146

theorem globalCoverNode00382 : (⟨(-417 / 256), (-13 / 8), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0198 globalRepelling0147

theorem globalCoverNode00383 : (⟨(-417 / 256), (-13 / 8), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 256) globalCoverNode00381 globalCoverNode00382

theorem globalCoverNode00384 : (⟨(-209 / 128), (-13 / 8), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-417 / 256) globalCoverNode00380 globalCoverNode00383

theorem globalCoverNode00385 : (⟨(-209 / 128), (-13 / 8), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0199 globalRepelling0148

theorem globalCoverNode00386 : (⟨(-209 / 128), (-13 / 8), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00384 globalCoverNode00385

theorem globalCoverNode00387 : (⟨(-105 / 64), (-13 / 8), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-209 / 128) globalCoverNode00377 globalCoverNode00386

theorem globalCoverNode00388 : (⟨(-105 / 64), (-13 / 8), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00374 globalCoverNode00387

theorem globalCoverNode00389 : (⟨(-53 / 32), (-13 / 8), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-105 / 64) globalCoverNode00337 globalCoverNode00388

theorem globalCoverNode00390 : (⟨(-53 / 32), (-13 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00322 globalCoverNode00389

theorem globalCoverNode00391 : (⟨(-27 / 16), (-13 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53 / 32) globalCoverNode00303 globalCoverNode00390

theorem globalCoverNode00392 : (⟨(-27 / 16), (-13 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00294 globalCoverNode00391

theorem globalCoverNode00393 : (⟨(-7 / 4), (-13 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-27 / 16) globalCoverNode00265 globalCoverNode00392

theorem globalCoverNode00394 : (⟨(-7 / 4), (-13 / 8), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode00250 globalCoverNode00393

theorem globalCoverNode00395 : (⟨(-13 / 8), (-51 / 32), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0200 globalEscape0043

theorem globalCoverNode00396 : (⟨(-51 / 32), (-25 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0201 globalEscape0044

theorem globalCoverNode00397 : (⟨(-13 / 8), (-25 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-51 / 32) globalCoverNode00395 globalCoverNode00396

theorem globalCoverNode00398 : (⟨(-13 / 8), (-51 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0202 globalEscape0045

theorem globalCoverNode00399 : (⟨(-13 / 8), (-51 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0203 globalEscape0046

theorem globalCoverNode00400 : (⟨(-13 / 8), (-51 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00398 globalCoverNode00399

theorem globalCoverNode00401 : (⟨(-51 / 32), (-25 / 16), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0204 globalEscape0047

theorem globalCoverNode00402 : (⟨(-51 / 32), (-101 / 64), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0205 globalEscape0048

theorem globalCoverNode00403 : (⟨(-101 / 64), (-25 / 16), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0206 globalEscape0049

theorem globalCoverNode00404 : (⟨(-51 / 32), (-25 / 16), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-101 / 64) globalCoverNode00402 globalCoverNode00403

theorem globalCoverNode00405 : (⟨(-51 / 32), (-25 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00401 globalCoverNode00404

theorem globalCoverNode00406 : (⟨(-13 / 8), (-25 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-51 / 32) globalCoverNode00400 globalCoverNode00405

theorem globalCoverNode00407 : (⟨(-13 / 8), (-25 / 16), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00397 globalCoverNode00406

theorem globalCoverNode00408 : (⟨(-25 / 16), (-3 / 2), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0207 globalRepelling0149

theorem globalCoverNode00409 : (⟨(-25 / 16), (-49 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0208 globalEscape0050

theorem globalCoverNode00410 : (⟨(-25 / 16), (-49 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0209 globalRepelling0150

theorem globalCoverNode00411 : (⟨(-25 / 16), (-49 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00409 globalCoverNode00410

theorem globalCoverNode00412 : (⟨(-49 / 32), (-3 / 2), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0210 globalEscape0051

theorem globalCoverNode00413 : (⟨(-49 / 32), (-3 / 2), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0211 globalRepelling0151

theorem globalCoverNode00414 : (⟨(-49 / 32), (-3 / 2), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00412 globalCoverNode00413

theorem globalCoverNode00415 : (⟨(-25 / 16), (-3 / 2), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-49 / 32) globalCoverNode00411 globalCoverNode00414

theorem globalCoverNode00416 : (⟨(-25 / 16), (-3 / 2), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00408 globalCoverNode00415

theorem globalCoverNode00417 : (⟨(-13 / 8), (-3 / 2), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-25 / 16) globalCoverNode00407 globalCoverNode00416

theorem globalCoverNode00418 : (⟨(-13 / 8), (-103 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0212 globalEscape0052

theorem globalCoverNode00419 : (⟨(-13 / 8), (-103 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0213 globalEscape0053

theorem globalCoverNode00420 : (⟨(-13 / 8), (-103 / 64), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00418 globalCoverNode00419

theorem globalCoverNode00421 : (⟨(-103 / 64), (-51 / 32), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0214 globalEscape0054

theorem globalCoverNode00422 : (⟨(-103 / 64), (-51 / 32), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0215 globalEscape0055

theorem globalCoverNode00423 : (⟨(-103 / 64), (-51 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00421 globalCoverNode00422

theorem globalCoverNode00424 : (⟨(-13 / 8), (-51 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-103 / 64) globalCoverNode00420 globalCoverNode00423

theorem globalCoverNode00425 : (⟨(-13 / 8), (-103 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0216 globalEscape0056

theorem globalCoverNode00426 : (⟨(-13 / 8), (-207 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0217 globalEscape0057

theorem globalCoverNode00427 : (⟨(-207 / 128), (-103 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0218 globalEscape0058

theorem globalCoverNode00428 : (⟨(-13 / 8), (-103 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-207 / 128) globalCoverNode00426 globalCoverNode00427

theorem globalCoverNode00429 : (⟨(-13 / 8), (-103 / 64), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00425 globalCoverNode00428

theorem globalCoverNode00430 : (⟨(-103 / 64), (-51 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0219 globalEscape0059

theorem globalCoverNode00431 : (⟨(-103 / 64), (-205 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0220 globalEscape0060

theorem globalCoverNode00432 : (⟨(-205 / 128), (-51 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0221 globalEscape0061

theorem globalCoverNode00433 : (⟨(-103 / 64), (-51 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-205 / 128) globalCoverNode00431 globalCoverNode00432

theorem globalCoverNode00434 : (⟨(-103 / 64), (-51 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00430 globalCoverNode00433

theorem globalCoverNode00435 : (⟨(-13 / 8), (-51 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-103 / 64) globalCoverNode00429 globalCoverNode00434

theorem globalCoverNode00436 : (⟨(-13 / 8), (-51 / 32), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00424 globalCoverNode00435

theorem globalCoverNode00437 : (⟨(-51 / 32), (-101 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0222 globalEscape0062

theorem globalCoverNode00438 : (⟨(-51 / 32), (-101 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0223 globalEscape0063

theorem globalCoverNode00439 : (⟨(-51 / 32), (-101 / 64), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00437 globalCoverNode00438

theorem globalCoverNode00440 : (⟨(-101 / 64), (-25 / 16), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  globalBox0224 globalEscape0064

theorem globalCoverNode00441 : (⟨(-101 / 64), (-25 / 16), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0225 globalEscape0065

theorem globalCoverNode00442 : (⟨(-101 / 64), (-25 / 16), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 64) globalCoverNode00440 globalCoverNode00441

theorem globalCoverNode00443 : (⟨(-51 / 32), (-25 / 16), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-101 / 64) globalCoverNode00439 globalCoverNode00442

theorem globalCoverNode00444 : (⟨(-51 / 32), (-101 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0226 globalEscape0066

theorem globalCoverNode00445 : (⟨(-51 / 32), (-203 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0227 globalEscape0067

theorem globalCoverNode00446 : (⟨(-203 / 128), (-101 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0228 globalEscape0068

theorem globalCoverNode00447 : (⟨(-51 / 32), (-101 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-203 / 128) globalCoverNode00445 globalCoverNode00446

theorem globalCoverNode00448 : (⟨(-51 / 32), (-101 / 64), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00444 globalCoverNode00447

theorem globalCoverNode00449 : (⟨(-101 / 64), (-25 / 16), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  globalBox0229 globalRepelling0152

theorem globalCoverNode00450 : (⟨(-101 / 64), (-25 / 16), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0230 globalRepelling0153

theorem globalCoverNode00451 : (⟨(-101 / 64), (-25 / 16), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 64) globalCoverNode00449 globalCoverNode00450

theorem globalCoverNode00452 : (⟨(-51 / 32), (-25 / 16), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-101 / 64) globalCoverNode00448 globalCoverNode00451

theorem globalCoverNode00453 : (⟨(-51 / 32), (-25 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00443 globalCoverNode00452

theorem globalCoverNode00454 : (⟨(-13 / 8), (-25 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-51 / 32) globalCoverNode00436 globalCoverNode00453

theorem globalCoverNode00455 : (⟨(-13 / 8), (-207 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0231 globalEscape0069

theorem globalCoverNode00456 : (⟨(-13 / 8), (-207 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0232 globalEscape0070

theorem globalCoverNode00457 : (⟨(-13 / 8), (-207 / 128), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00455 globalCoverNode00456

theorem globalCoverNode00458 : (⟨(-207 / 128), (-103 / 64), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0233 globalEscape0071

theorem globalCoverNode00459 : (⟨(-207 / 128), (-103 / 64), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0234 globalEscape0072

theorem globalCoverNode00460 : (⟨(-207 / 128), (-103 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00458 globalCoverNode00459

theorem globalCoverNode00461 : (⟨(-13 / 8), (-103 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-207 / 128) globalCoverNode00457 globalCoverNode00460

theorem globalCoverNode00462 : (⟨(-13 / 8), (-207 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0235 globalRepelling0154

theorem globalCoverNode00463 : (⟨(-13 / 8), (-415 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0236 globalEscape0073

theorem globalCoverNode00464 : (⟨(-13 / 8), (-415 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0237 globalEscape0074

theorem globalCoverNode00465 : (⟨(-13 / 8), (-415 / 256), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00463 globalCoverNode00464

theorem globalCoverNode00466 : (⟨(-415 / 256), (-207 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0238 globalEscape0075

theorem globalCoverNode00467 : (⟨(-415 / 256), (-207 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0239 globalEscape0076

theorem globalCoverNode00468 : (⟨(-415 / 256), (-207 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00466 globalCoverNode00467

theorem globalCoverNode00469 : (⟨(-13 / 8), (-207 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-415 / 256) globalCoverNode00465 globalCoverNode00468

theorem globalCoverNode00470 : (⟨(-13 / 8), (-207 / 128), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00462 globalCoverNode00469

theorem globalCoverNode00471 : (⟨(-207 / 128), (-413 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0240 globalEscape0077

theorem globalCoverNode00472 : (⟨(-413 / 256), (-103 / 64), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0241 globalEscape0078

theorem globalCoverNode00473 : (⟨(-207 / 128), (-103 / 64), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-413 / 256) globalCoverNode00471 globalCoverNode00472

theorem globalCoverNode00474 : (⟨(-207 / 128), (-413 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0242 globalEscape0079

theorem globalCoverNode00475 : (⟨(-207 / 128), (-413 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0243 globalRepelling0155

theorem globalCoverNode00476 : (⟨(-207 / 128), (-413 / 256), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00474 globalCoverNode00475

theorem globalCoverNode00477 : (⟨(-413 / 256), (-103 / 64), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0244 globalEscape0080

theorem globalCoverNode00478 : (⟨(-413 / 256), (-825 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0245 globalEscape0081

theorem globalCoverNode00479 : (⟨(-825 / 512), (-103 / 64), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0246 globalEscape0082

theorem globalCoverNode00480 : (⟨(-413 / 256), (-103 / 64), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-825 / 512) globalCoverNode00478 globalCoverNode00479

theorem globalCoverNode00481 : (⟨(-413 / 256), (-103 / 64), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00477 globalCoverNode00480

theorem globalCoverNode00482 : (⟨(-207 / 128), (-103 / 64), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-413 / 256) globalCoverNode00476 globalCoverNode00481

theorem globalCoverNode00483 : (⟨(-207 / 128), (-103 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00473 globalCoverNode00482

theorem globalCoverNode00484 : (⟨(-13 / 8), (-103 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-207 / 128) globalCoverNode00470 globalCoverNode00483

theorem globalCoverNode00485 : (⟨(-13 / 8), (-103 / 64), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 64) globalCoverNode00461 globalCoverNode00484

theorem globalCoverNode00486 : (⟨(-103 / 64), (-205 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0247 globalEscape0083

theorem globalCoverNode00487 : (⟨(-103 / 64), (-205 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0248 globalEscape0084

theorem globalCoverNode00488 : (⟨(-103 / 64), (-205 / 128), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00486 globalCoverNode00487

theorem globalCoverNode00489 : (⟨(-205 / 128), (-51 / 32), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  globalBox0249 globalEscape0085

theorem globalCoverNode00490 : (⟨(-205 / 128), (-51 / 32), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  globalBox0250 globalEscape0086

theorem globalCoverNode00491 : (⟨(-205 / 128), (-51 / 32), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 128) globalCoverNode00489 globalCoverNode00490

theorem globalCoverNode00492 : (⟨(-103 / 64), (-51 / 32), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-205 / 128) globalCoverNode00488 globalCoverNode00491

theorem globalCoverNode00493 : (⟨(-103 / 64), (-411 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0251 globalEscape0087

theorem globalCoverNode00494 : (⟨(-411 / 256), (-205 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0252 globalEscape0088

theorem globalCoverNode00495 : (⟨(-103 / 64), (-205 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-411 / 256) globalCoverNode00493 globalCoverNode00494

theorem globalCoverNode00496 : (⟨(-103 / 64), (-411 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0253 globalEscape0089

theorem globalCoverNode00497 : (⟨(-103 / 64), (-823 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0254 globalEscape0090

theorem globalCoverNode00498 : (⟨(-823 / 512), (-411 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0255 globalEscape0091

theorem globalCoverNode00499 : (⟨(-103 / 64), (-411 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-823 / 512) globalCoverNode00497 globalCoverNode00498

theorem globalCoverNode00500 : (⟨(-103 / 64), (-411 / 256), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00496 globalCoverNode00499

theorem globalCoverNode00501 : (⟨(-411 / 256), (-205 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0256 globalEscape0092

theorem globalCoverNode00502 : (⟨(-411 / 256), (-821 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0257 globalEscape0093

theorem globalCoverNode00503 : (⟨(-821 / 512), (-205 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0258 globalEscape0094

theorem globalCoverNode00504 : (⟨(-411 / 256), (-205 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-821 / 512) globalCoverNode00502 globalCoverNode00503

theorem globalCoverNode00505 : (⟨(-411 / 256), (-205 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 256) globalCoverNode00501 globalCoverNode00504

theorem globalCoverNode00506 : (⟨(-103 / 64), (-205 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-411 / 256) globalCoverNode00500 globalCoverNode00505

theorem globalCoverNode00507 : (⟨(-103 / 64), (-205 / 128), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 128) globalCoverNode00495 globalCoverNode00506

theorem globalCoverNode00508 : (⟨(-205 / 128), (-409 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0259 globalEscape0095

theorem globalCoverNode00509 : (⟨(-409 / 256), (-51 / 32), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  globalBox0260 globalEscape0096

theorem globalCoverNode00510 : (⟨(-205 / 128), (-51 / 32), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-409 / 256) globalCoverNode00508 globalCoverNode00509

theorem globalCoverNode00511 : (⟨(-205 / 128), (-409 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  globalBox0261 globalEscape0097

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
