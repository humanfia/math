import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue001

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08201 : (⟨(7419 / 16384), (14839 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4111 globalRepelling1975

theorem globalCoverNode08202 : (⟨(7419 / 16384), (14839 / 32768), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08200 globalCoverNode08201

theorem globalCoverNode08203 : (⟨(14839 / 32768), (1855 / 4096), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4112 globalRepelling1976

theorem globalCoverNode08204 : (⟨(14839 / 32768), (1855 / 4096), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4113 globalRepelling1977

theorem globalCoverNode08205 : (⟨(14839 / 32768), (1855 / 4096), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08203 globalCoverNode08204

theorem globalCoverNode08206 : (⟨(7419 / 16384), (1855 / 4096), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14839 / 32768) globalCoverNode08202 globalCoverNode08205

theorem globalCoverNode08207 : (⟨(7419 / 16384), (14839 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4114 globalRepelling1978

theorem globalCoverNode08208 : (⟨(7419 / 16384), (14839 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4115 globalRepelling1979

theorem globalCoverNode08209 : (⟨(7419 / 16384), (14839 / 32768), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08207 globalCoverNode08208

theorem globalCoverNode08210 : (⟨(14839 / 32768), (29679 / 65536), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  globalBox4116 globalEscape2009

theorem globalCoverNode08211 : (⟨(14839 / 32768), (29679 / 65536), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4117 globalRepelling1980

theorem globalCoverNode08212 : (⟨(14839 / 32768), (29679 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75389 / 65536) globalCoverNode08210 globalCoverNode08211

theorem globalCoverNode08213 : (⟨(29679 / 65536), (1855 / 4096), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  globalBox4118 globalEscape2010

theorem globalCoverNode08214 : (⟨(29679 / 65536), (1855 / 4096), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4119 globalEscape2011

theorem globalCoverNode08215 : (⟨(29679 / 65536), (1855 / 4096), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75389 / 65536) globalCoverNode08213 globalCoverNode08214

theorem globalCoverNode08216 : (⟨(14839 / 32768), (1855 / 4096), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29679 / 65536) globalCoverNode08212 globalCoverNode08215

theorem globalCoverNode08217 : (⟨(14839 / 32768), (29679 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4120 globalRepelling1981

theorem globalCoverNode08218 : (⟨(14839 / 32768), (29679 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4121 globalRepelling1982

theorem globalCoverNode08219 : (⟨(14839 / 32768), (29679 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08217 globalCoverNode08218

theorem globalCoverNode08220 : (⟨(29679 / 65536), (1855 / 4096), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4122 globalRepelling1983

theorem globalCoverNode08221 : (⟨(29679 / 65536), (1855 / 4096), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4123 globalRepelling1984

theorem globalCoverNode08222 : (⟨(29679 / 65536), (1855 / 4096), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08220 globalCoverNode08221

theorem globalCoverNode08223 : (⟨(14839 / 32768), (1855 / 4096), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29679 / 65536) globalCoverNode08219 globalCoverNode08222

theorem globalCoverNode08224 : (⟨(14839 / 32768), (1855 / 4096), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08216 globalCoverNode08223

theorem globalCoverNode08225 : (⟨(7419 / 16384), (1855 / 4096), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14839 / 32768) globalCoverNode08209 globalCoverNode08224

theorem globalCoverNode08226 : (⟨(7419 / 16384), (1855 / 4096), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08206 globalCoverNode08225

theorem globalCoverNode08227 : (⟨(3709 / 8192), (1855 / 4096), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7419 / 16384) globalCoverNode08199 globalCoverNode08226

theorem globalCoverNode08228 : (⟨(3709 / 8192), (1855 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08196 globalCoverNode08227

theorem globalCoverNode08229 : (⟨(927 / 2048), (1855 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3709 / 8192) globalCoverNode08183 globalCoverNode08228

theorem globalCoverNode08230 : (⟨(927 / 2048), (1855 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08180 globalCoverNode08229

theorem globalCoverNode08231 : (⟨(1855 / 4096), (3711 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4124 globalRepelling1985

theorem globalCoverNode08232 : (⟨(1855 / 4096), (7421 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4125 globalRepelling1986

theorem globalCoverNode08233 : (⟨(1855 / 4096), (7421 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4126 globalRepelling1987

theorem globalCoverNode08234 : (⟨(1855 / 4096), (7421 / 16384), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08232 globalCoverNode08233

theorem globalCoverNode08235 : (⟨(7421 / 16384), (3711 / 8192), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4127 globalRepelling1988

theorem globalCoverNode08236 : (⟨(7421 / 16384), (3711 / 8192), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4128 globalRepelling1989

theorem globalCoverNode08237 : (⟨(7421 / 16384), (3711 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08235 globalCoverNode08236

theorem globalCoverNode08238 : (⟨(1855 / 4096), (3711 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7421 / 16384) globalCoverNode08234 globalCoverNode08237

theorem globalCoverNode08239 : (⟨(1855 / 4096), (3711 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08231 globalCoverNode08238

theorem globalCoverNode08240 : (⟨(3711 / 8192), (29 / 64), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4129 globalRepelling1990

theorem globalCoverNode08241 : (⟨(3711 / 8192), (7423 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4130 globalRepelling1991

theorem globalCoverNode08242 : (⟨(3711 / 8192), (7423 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4131 globalRepelling1992

theorem globalCoverNode08243 : (⟨(3711 / 8192), (7423 / 16384), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08241 globalCoverNode08242

theorem globalCoverNode08244 : (⟨(7423 / 16384), (29 / 64), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4132 globalEscape2012

theorem globalCoverNode08245 : (⟨(7423 / 16384), (29 / 64), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4133 globalRepelling1993

theorem globalCoverNode08246 : (⟨(7423 / 16384), (29 / 64), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08244 globalCoverNode08245

theorem globalCoverNode08247 : (⟨(3711 / 8192), (29 / 64), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7423 / 16384) globalCoverNode08243 globalCoverNode08246

theorem globalCoverNode08248 : (⟨(3711 / 8192), (29 / 64), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08240 globalCoverNode08247

theorem globalCoverNode08249 : (⟨(1855 / 4096), (29 / 64), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3711 / 8192) globalCoverNode08239 globalCoverNode08248

theorem globalCoverNode08250 : (⟨(1855 / 4096), (14841 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  globalBox4134 globalEscape2013

theorem globalCoverNode08251 : (⟨(1855 / 4096), (14841 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4135 globalEscape2014

theorem globalCoverNode08252 : (⟨(1855 / 4096), (14841 / 32768), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37689 / 32768) globalCoverNode08250 globalCoverNode08251

theorem globalCoverNode08253 : (⟨(14841 / 32768), (7421 / 16384), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  globalBox4136 globalEscape2015

theorem globalCoverNode08254 : (⟨(14841 / 32768), (7421 / 16384), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4137 globalEscape2016

theorem globalCoverNode08255 : (⟨(14841 / 32768), (7421 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37689 / 32768) globalCoverNode08253 globalCoverNode08254

theorem globalCoverNode08256 : (⟨(1855 / 4096), (7421 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14841 / 32768) globalCoverNode08252 globalCoverNode08255

theorem globalCoverNode08257 : (⟨(1855 / 4096), (14841 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4138 globalEscape2017

theorem globalCoverNode08258 : (⟨(1855 / 4096), (14841 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4139 globalEscape2018

theorem globalCoverNode08259 : (⟨(1855 / 4096), (14841 / 32768), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08257 globalCoverNode08258

theorem globalCoverNode08260 : (⟨(14841 / 32768), (7421 / 16384), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4140 globalEscape2019

theorem globalCoverNode08261 : (⟨(14841 / 32768), (7421 / 16384), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4141 globalEscape2020

theorem globalCoverNode08262 : (⟨(14841 / 32768), (7421 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08260 globalCoverNode08261

theorem globalCoverNode08263 : (⟨(1855 / 4096), (7421 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14841 / 32768) globalCoverNode08259 globalCoverNode08262

theorem globalCoverNode08264 : (⟨(1855 / 4096), (7421 / 16384), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08256 globalCoverNode08263

theorem globalCoverNode08265 : (⟨(7421 / 16384), (14843 / 32768), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  globalBox4142 globalEscape2021

theorem globalCoverNode08266 : (⟨(7421 / 16384), (14843 / 32768), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4143 globalEscape2022

theorem globalCoverNode08267 : (⟨(7421 / 16384), (14843 / 32768), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37689 / 32768) globalCoverNode08265 globalCoverNode08266

theorem globalCoverNode08268 : (⟨(14843 / 32768), (3711 / 8192), (4711 / 4096), (37689 / 32768)⟩ : Rectangle).Covered :=
  globalBox4144 globalEscape2023

theorem globalCoverNode08269 : (⟨(14843 / 32768), (3711 / 8192), (37689 / 32768), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4145 globalEscape2024

theorem globalCoverNode08270 : (⟨(14843 / 32768), (3711 / 8192), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37689 / 32768) globalCoverNode08268 globalCoverNode08269

theorem globalCoverNode08271 : (⟨(7421 / 16384), (3711 / 8192), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14843 / 32768) globalCoverNode08267 globalCoverNode08270

theorem globalCoverNode08272 : (⟨(7421 / 16384), (14843 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4146 globalEscape2025

theorem globalCoverNode08273 : (⟨(7421 / 16384), (14843 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4147 globalEscape2026

theorem globalCoverNode08274 : (⟨(7421 / 16384), (14843 / 32768), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08272 globalCoverNode08273

theorem globalCoverNode08275 : (⟨(14843 / 32768), (3711 / 8192), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4148 globalEscape2027

theorem globalCoverNode08276 : (⟨(14843 / 32768), (3711 / 8192), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4149 globalEscape2028

theorem globalCoverNode08277 : (⟨(14843 / 32768), (3711 / 8192), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08275 globalCoverNode08276

theorem globalCoverNode08278 : (⟨(7421 / 16384), (3711 / 8192), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14843 / 32768) globalCoverNode08274 globalCoverNode08277

theorem globalCoverNode08279 : (⟨(7421 / 16384), (3711 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08271 globalCoverNode08278

theorem globalCoverNode08280 : (⟨(1855 / 4096), (3711 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7421 / 16384) globalCoverNode08264 globalCoverNode08279

theorem globalCoverNode08281 : (⟨(1855 / 4096), (29681 / 65536), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4150 globalEscape2029

theorem globalCoverNode08282 : (⟨(29681 / 65536), (14841 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4151 globalEscape2030

theorem globalCoverNode08283 : (⟨(1855 / 4096), (14841 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29681 / 65536) globalCoverNode08281 globalCoverNode08282

theorem globalCoverNode08284 : (⟨(1855 / 4096), (29681 / 65536), (37693 / 32768), (75387 / 65536)⟩ : Rectangle).Covered :=
  globalBox4152 globalEscape2031

theorem globalCoverNode08285 : (⟨(1855 / 4096), (29681 / 65536), (75387 / 65536), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4153 globalEscape2032

theorem globalCoverNode08286 : (⟨(1855 / 4096), (29681 / 65536), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75387 / 65536) globalCoverNode08284 globalCoverNode08285

theorem globalCoverNode08287 : (⟨(29681 / 65536), (14841 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4154 globalEscape2033

theorem globalCoverNode08288 : (⟨(1855 / 4096), (14841 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29681 / 65536) globalCoverNode08286 globalCoverNode08287

theorem globalCoverNode08289 : (⟨(1855 / 4096), (14841 / 32768), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08283 globalCoverNode08288

theorem globalCoverNode08290 : (⟨(14841 / 32768), (7421 / 16384), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4155 globalEscape2034

theorem globalCoverNode08291 : (⟨(14841 / 32768), (29683 / 65536), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4156 globalEscape2035

theorem globalCoverNode08292 : (⟨(29683 / 65536), (7421 / 16384), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4157 globalEscape2036

theorem globalCoverNode08293 : (⟨(14841 / 32768), (7421 / 16384), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29683 / 65536) globalCoverNode08291 globalCoverNode08292

theorem globalCoverNode08294 : (⟨(14841 / 32768), (7421 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08290 globalCoverNode08293

theorem globalCoverNode08295 : (⟨(1855 / 4096), (7421 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14841 / 32768) globalCoverNode08289 globalCoverNode08294

theorem globalCoverNode08296 : (⟨(1855 / 4096), (29681 / 65536), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  globalBox4158 globalEscape2037

theorem globalCoverNode08297 : (⟨(1855 / 4096), (29681 / 65536), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4159 globalEscape2038

theorem globalCoverNode08298 : (⟨(1855 / 4096), (29681 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75389 / 65536) globalCoverNode08296 globalCoverNode08297

theorem globalCoverNode08299 : (⟨(29681 / 65536), (14841 / 32768), (18847 / 16384), (75389 / 65536)⟩ : Rectangle).Covered :=
  globalBox4160 globalEscape2039

theorem globalCoverNode08300 : (⟨(29681 / 65536), (14841 / 32768), (75389 / 65536), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4161 globalEscape2040

theorem globalCoverNode08301 : (⟨(29681 / 65536), (14841 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75389 / 65536) globalCoverNode08299 globalCoverNode08300

theorem globalCoverNode08302 : (⟨(1855 / 4096), (14841 / 32768), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29681 / 65536) globalCoverNode08298 globalCoverNode08301

theorem globalCoverNode08303 : (⟨(1855 / 4096), (29681 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4162 globalEscape2041

theorem globalCoverNode08304 : (⟨(1855 / 4096), (59361 / 131072), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4163 globalEscape2042

theorem globalCoverNode08305 : (⟨(59361 / 131072), (29681 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4164 globalEscape2043

theorem globalCoverNode08306 : (⟨(1855 / 4096), (29681 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (59361 / 131072) globalCoverNode08304 globalCoverNode08305

theorem globalCoverNode08307 : (⟨(1855 / 4096), (29681 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08303 globalCoverNode08306

theorem globalCoverNode08308 : (⟨(29681 / 65536), (14841 / 32768), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4165 globalEscape2044

theorem globalCoverNode08309 : (⟨(29681 / 65536), (14841 / 32768), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4166 globalEscape2045

theorem globalCoverNode08310 : (⟨(29681 / 65536), (14841 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08308 globalCoverNode08309

theorem globalCoverNode08311 : (⟨(1855 / 4096), (14841 / 32768), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29681 / 65536) globalCoverNode08307 globalCoverNode08310

theorem globalCoverNode08312 : (⟨(1855 / 4096), (14841 / 32768), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08302 globalCoverNode08311

theorem globalCoverNode08313 : (⟨(14841 / 32768), (29683 / 65536), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4167 globalEscape2046

theorem globalCoverNode08314 : (⟨(29683 / 65536), (7421 / 16384), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  globalBox4168 globalEscape2047

theorem globalCoverNode08315 : (⟨(14841 / 32768), (7421 / 16384), (18847 / 16384), (37695 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29683 / 65536) globalCoverNode08313 globalCoverNode08314

theorem globalCoverNode08316 : (⟨(14841 / 32768), (29683 / 65536), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4169 globalEscape2048

theorem globalCoverNode08317 : (⟨(14841 / 32768), (29683 / 65536), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4170 globalEscape2049

theorem globalCoverNode08318 : (⟨(14841 / 32768), (29683 / 65536), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08316 globalCoverNode08317

theorem globalCoverNode08319 : (⟨(29683 / 65536), (7421 / 16384), (37695 / 32768), (75391 / 65536)⟩ : Rectangle).Covered :=
  globalBox4171 globalEscape2050

theorem globalCoverNode08320 : (⟨(29683 / 65536), (7421 / 16384), (75391 / 65536), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4172 globalEscape2051

theorem globalCoverNode08321 : (⟨(29683 / 65536), (7421 / 16384), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (75391 / 65536) globalCoverNode08319 globalCoverNode08320

theorem globalCoverNode08322 : (⟨(14841 / 32768), (7421 / 16384), (37695 / 32768), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (29683 / 65536) globalCoverNode08318 globalCoverNode08321

theorem globalCoverNode08323 : (⟨(14841 / 32768), (7421 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37695 / 32768) globalCoverNode08315 globalCoverNode08322

theorem globalCoverNode08324 : (⟨(1855 / 4096), (7421 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14841 / 32768) globalCoverNode08312 globalCoverNode08323

theorem globalCoverNode08325 : (⟨(1855 / 4096), (7421 / 16384), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08295 globalCoverNode08324

theorem globalCoverNode08326 : (⟨(7421 / 16384), (14843 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4173 globalEscape2052

theorem globalCoverNode08327 : (⟨(7421 / 16384), (14843 / 32768), (37693 / 32768), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4174 globalEscape2053

theorem globalCoverNode08328 : (⟨(7421 / 16384), (14843 / 32768), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37693 / 32768) globalCoverNode08326 globalCoverNode08327

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
