import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch028
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalBoxBatch029
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch013
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeBatch014
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0212
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0213
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0214
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0215
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingBatch0216
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue023
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue024
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue027

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode07168 : (⟨(1273 / 4096), (2547 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3592 globalEscape1767

theorem globalCoverNode07169 : (⟨(1273 / 4096), (2547 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3593 globalEscape1768

theorem globalCoverNode07170 : (⟨(1273 / 4096), (2547 / 8192), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07168 globalCoverNode07169

theorem globalCoverNode07171 : (⟨(2547 / 8192), (637 / 2048), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3594 globalEscape1769

theorem globalCoverNode07172 : (⟨(2547 / 8192), (637 / 2048), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3595 globalEscape1770

theorem globalCoverNode07173 : (⟨(2547 / 8192), (637 / 2048), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07171 globalCoverNode07172

theorem globalCoverNode07174 : (⟨(1273 / 4096), (637 / 2048), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2547 / 8192) globalCoverNode07170 globalCoverNode07173

theorem globalCoverNode07175 : (⟨(1273 / 4096), (637 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07167 globalCoverNode07174

theorem globalCoverNode07176 : (⟨(159 / 512), (637 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1273 / 4096) globalCoverNode07160 globalCoverNode07175

theorem globalCoverNode07177 : (⟨(159 / 512), (637 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3596 globalRepelling1698

theorem globalCoverNode07178 : (⟨(159 / 512), (637 / 2048), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07176 globalCoverNode07177

theorem globalCoverNode07179 : (⟨(637 / 2048), (2549 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3597 globalEscape1771

theorem globalCoverNode07180 : (⟨(637 / 2048), (2549 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3598 globalEscape1772

theorem globalCoverNode07181 : (⟨(637 / 2048), (2549 / 8192), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07179 globalCoverNode07180

theorem globalCoverNode07182 : (⟨(2549 / 8192), (1275 / 4096), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3599 globalEscape1773

theorem globalCoverNode07183 : (⟨(2549 / 8192), (1275 / 4096), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3600 globalEscape1774

theorem globalCoverNode07184 : (⟨(2549 / 8192), (1275 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07182 globalCoverNode07183

theorem globalCoverNode07185 : (⟨(637 / 2048), (1275 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2549 / 8192) globalCoverNode07181 globalCoverNode07184

theorem globalCoverNode07186 : (⟨(637 / 2048), (2549 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3601 globalEscape1775

theorem globalCoverNode07187 : (⟨(637 / 2048), (2549 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3602 globalEscape1776

theorem globalCoverNode07188 : (⟨(637 / 2048), (2549 / 8192), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07186 globalCoverNode07187

theorem globalCoverNode07189 : (⟨(2549 / 8192), (1275 / 4096), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3603 globalEscape1777

theorem globalCoverNode07190 : (⟨(2549 / 8192), (1275 / 4096), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3604 globalEscape1778

theorem globalCoverNode07191 : (⟨(2549 / 8192), (1275 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07189 globalCoverNode07190

theorem globalCoverNode07192 : (⟨(637 / 2048), (1275 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2549 / 8192) globalCoverNode07188 globalCoverNode07191

theorem globalCoverNode07193 : (⟨(637 / 2048), (1275 / 4096), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07185 globalCoverNode07192

theorem globalCoverNode07194 : (⟨(1275 / 4096), (2551 / 8192), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3605 globalEscape1779

theorem globalCoverNode07195 : (⟨(1275 / 4096), (2551 / 8192), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3606 globalEscape1780

theorem globalCoverNode07196 : (⟨(1275 / 4096), (2551 / 8192), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07194 globalCoverNode07195

theorem globalCoverNode07197 : (⟨(2551 / 8192), (319 / 1024), (881 / 1024), (7049 / 8192)⟩ : Rectangle).Covered :=
  globalBox3607 globalEscape1781

theorem globalCoverNode07198 : (⟨(2551 / 8192), (319 / 1024), (7049 / 8192), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3608 globalEscape1782

theorem globalCoverNode07199 : (⟨(2551 / 8192), (319 / 1024), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7049 / 8192) globalCoverNode07197 globalCoverNode07198

theorem globalCoverNode07200 : (⟨(1275 / 4096), (319 / 1024), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2551 / 8192) globalCoverNode07196 globalCoverNode07199

theorem globalCoverNode07201 : (⟨(1275 / 4096), (2551 / 8192), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3609 globalEscape1783

theorem globalCoverNode07202 : (⟨(1275 / 4096), (2551 / 8192), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3610 globalEscape1784

theorem globalCoverNode07203 : (⟨(1275 / 4096), (2551 / 8192), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07201 globalCoverNode07202

theorem globalCoverNode07204 : (⟨(2551 / 8192), (319 / 1024), (3525 / 4096), (7051 / 8192)⟩ : Rectangle).Covered :=
  globalBox3611 globalEscape1785

theorem globalCoverNode07205 : (⟨(2551 / 8192), (319 / 1024), (7051 / 8192), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3612 globalEscape1786

theorem globalCoverNode07206 : (⟨(2551 / 8192), (319 / 1024), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7051 / 8192) globalCoverNode07204 globalCoverNode07205

theorem globalCoverNode07207 : (⟨(1275 / 4096), (319 / 1024), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2551 / 8192) globalCoverNode07203 globalCoverNode07206

theorem globalCoverNode07208 : (⟨(1275 / 4096), (319 / 1024), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07200 globalCoverNode07207

theorem globalCoverNode07209 : (⟨(637 / 2048), (319 / 1024), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1275 / 4096) globalCoverNode07193 globalCoverNode07208

theorem globalCoverNode07210 : (⟨(637 / 2048), (2549 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3613 globalEscape1787

theorem globalCoverNode07211 : (⟨(637 / 2048), (2549 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3614 globalEscape1788

theorem globalCoverNode07212 : (⟨(637 / 2048), (2549 / 8192), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07210 globalCoverNode07211

theorem globalCoverNode07213 : (⟨(2549 / 8192), (1275 / 4096), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3615 globalEscape1789

theorem globalCoverNode07214 : (⟨(2549 / 8192), (1275 / 4096), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3616 globalEscape1790

theorem globalCoverNode07215 : (⟨(2549 / 8192), (1275 / 4096), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07213 globalCoverNode07214

theorem globalCoverNode07216 : (⟨(637 / 2048), (1275 / 4096), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2549 / 8192) globalCoverNode07212 globalCoverNode07215

theorem globalCoverNode07217 : (⟨(637 / 2048), (1275 / 4096), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3617 globalRepelling1699

theorem globalCoverNode07218 : (⟨(637 / 2048), (1275 / 4096), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3527 / 4096) globalCoverNode07216 globalCoverNode07217

theorem globalCoverNode07219 : (⟨(1275 / 4096), (2551 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3618 globalEscape1791

theorem globalCoverNode07220 : (⟨(1275 / 4096), (2551 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3619 globalEscape1792

theorem globalCoverNode07221 : (⟨(1275 / 4096), (2551 / 8192), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07219 globalCoverNode07220

theorem globalCoverNode07222 : (⟨(2551 / 8192), (319 / 1024), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3620 globalEscape1793

theorem globalCoverNode07223 : (⟨(2551 / 8192), (319 / 1024), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3621 globalEscape1794

theorem globalCoverNode07224 : (⟨(2551 / 8192), (319 / 1024), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07222 globalCoverNode07223

theorem globalCoverNode07225 : (⟨(1275 / 4096), (319 / 1024), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2551 / 8192) globalCoverNode07221 globalCoverNode07224

theorem globalCoverNode07226 : (⟨(1275 / 4096), (2551 / 8192), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  globalBox3622 globalEscape1795

theorem globalCoverNode07227 : (⟨(1275 / 4096), (2551 / 8192), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3623 globalEscape1796

theorem globalCoverNode07228 : (⟨(1275 / 4096), (2551 / 8192), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7055 / 8192) globalCoverNode07226 globalCoverNode07227

theorem globalCoverNode07229 : (⟨(2551 / 8192), (319 / 1024), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  globalBox3624 globalEscape1797

theorem globalCoverNode07230 : (⟨(2551 / 8192), (319 / 1024), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3625 globalEscape1798

theorem globalCoverNode07231 : (⟨(2551 / 8192), (319 / 1024), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7055 / 8192) globalCoverNode07229 globalCoverNode07230

theorem globalCoverNode07232 : (⟨(1275 / 4096), (319 / 1024), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2551 / 8192) globalCoverNode07228 globalCoverNode07231

theorem globalCoverNode07233 : (⟨(1275 / 4096), (319 / 1024), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3527 / 4096) globalCoverNode07225 globalCoverNode07232

theorem globalCoverNode07234 : (⟨(637 / 2048), (319 / 1024), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1275 / 4096) globalCoverNode07218 globalCoverNode07233

theorem globalCoverNode07235 : (⟨(637 / 2048), (319 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07209 globalCoverNode07234

theorem globalCoverNode07236 : (⟨(159 / 512), (319 / 1024), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (637 / 2048) globalCoverNode07178 globalCoverNode07235

theorem globalCoverNode07237 : (⟨(159 / 512), (319 / 1024), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode07157 globalCoverNode07236

theorem globalCoverNode07238 : (⟨(319 / 1024), (5 / 16), (55 / 64), (881 / 1024)⟩ : Rectangle).Covered :=
  globalBox3626 globalRepelling1700

theorem globalCoverNode07239 : (⟨(319 / 1024), (1277 / 4096), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3627 globalRepelling1701

theorem globalCoverNode07240 : (⟨(319 / 1024), (1277 / 4096), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3628 globalRepelling1702

theorem globalCoverNode07241 : (⟨(319 / 1024), (1277 / 4096), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07239 globalCoverNode07240

theorem globalCoverNode07242 : (⟨(1277 / 4096), (639 / 2048), (881 / 1024), (3525 / 4096)⟩ : Rectangle).Covered :=
  globalBox3629 globalRepelling1703

theorem globalCoverNode07243 : (⟨(1277 / 4096), (639 / 2048), (3525 / 4096), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3630 globalRepelling1704

theorem globalCoverNode07244 : (⟨(1277 / 4096), (639 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3525 / 4096) globalCoverNode07242 globalCoverNode07243

theorem globalCoverNode07245 : (⟨(319 / 1024), (639 / 2048), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1277 / 4096) globalCoverNode07241 globalCoverNode07244

theorem globalCoverNode07246 : (⟨(319 / 1024), (2553 / 8192), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3631 globalEscape1799

theorem globalCoverNode07247 : (⟨(319 / 1024), (2553 / 8192), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3632 globalEscape1800

theorem globalCoverNode07248 : (⟨(319 / 1024), (2553 / 8192), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07246 globalCoverNode07247

theorem globalCoverNode07249 : (⟨(2553 / 8192), (1277 / 4096), (1763 / 2048), (7053 / 8192)⟩ : Rectangle).Covered :=
  globalBox3633 globalEscape1801

theorem globalCoverNode07250 : (⟨(2553 / 8192), (1277 / 4096), (7053 / 8192), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3634 globalEscape1802

theorem globalCoverNode07251 : (⟨(2553 / 8192), (1277 / 4096), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7053 / 8192) globalCoverNode07249 globalCoverNode07250

theorem globalCoverNode07252 : (⟨(319 / 1024), (1277 / 4096), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2553 / 8192) globalCoverNode07248 globalCoverNode07251

theorem globalCoverNode07253 : (⟨(319 / 1024), (2553 / 8192), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  globalBox3635 globalEscape1803

theorem globalCoverNode07254 : (⟨(319 / 1024), (2553 / 8192), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3636 globalEscape1804

theorem globalCoverNode07255 : (⟨(319 / 1024), (2553 / 8192), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7055 / 8192) globalCoverNode07253 globalCoverNode07254

theorem globalCoverNode07256 : (⟨(2553 / 8192), (1277 / 4096), (3527 / 4096), (7055 / 8192)⟩ : Rectangle).Covered :=
  globalBox3637 globalEscape1805

theorem globalCoverNode07257 : (⟨(2553 / 8192), (1277 / 4096), (7055 / 8192), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3638 globalEscape1806

theorem globalCoverNode07258 : (⟨(2553 / 8192), (1277 / 4096), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7055 / 8192) globalCoverNode07256 globalCoverNode07257

theorem globalCoverNode07259 : (⟨(319 / 1024), (1277 / 4096), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2553 / 8192) globalCoverNode07255 globalCoverNode07258

theorem globalCoverNode07260 : (⟨(319 / 1024), (1277 / 4096), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3527 / 4096) globalCoverNode07252 globalCoverNode07259

theorem globalCoverNode07261 : (⟨(1277 / 4096), (639 / 2048), (1763 / 2048), (3527 / 4096)⟩ : Rectangle).Covered :=
  globalBox3639 globalRepelling1705

theorem globalCoverNode07262 : (⟨(1277 / 4096), (639 / 2048), (3527 / 4096), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3640 globalRepelling1706

theorem globalCoverNode07263 : (⟨(1277 / 4096), (639 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3527 / 4096) globalCoverNode07261 globalCoverNode07262

theorem globalCoverNode07264 : (⟨(319 / 1024), (639 / 2048), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1277 / 4096) globalCoverNode07260 globalCoverNode07263

theorem globalCoverNode07265 : (⟨(319 / 1024), (639 / 2048), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07245 globalCoverNode07264

theorem globalCoverNode07266 : (⟨(639 / 2048), (5 / 16), (881 / 1024), (1763 / 2048)⟩ : Rectangle).Covered :=
  globalBox3641 globalRepelling1707

theorem globalCoverNode07267 : (⟨(639 / 2048), (5 / 16), (1763 / 2048), (441 / 512)⟩ : Rectangle).Covered :=
  globalBox3642 globalRepelling1708

theorem globalCoverNode07268 : (⟨(639 / 2048), (5 / 16), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1763 / 2048) globalCoverNode07266 globalCoverNode07267

theorem globalCoverNode07269 : (⟨(319 / 1024), (5 / 16), (881 / 1024), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (639 / 2048) globalCoverNode07265 globalCoverNode07268

theorem globalCoverNode07270 : (⟨(319 / 1024), (5 / 16), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (881 / 1024) globalCoverNode07238 globalCoverNode07269

theorem globalCoverNode07271 : (⟨(159 / 512), (5 / 16), (55 / 64), (441 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode07237 globalCoverNode07270

theorem globalCoverNode07272 : (⟨(159 / 512), (637 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3643 globalRepelling1709

theorem globalCoverNode07273 : (⟨(159 / 512), (637 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3644 globalRepelling1710

theorem globalCoverNode07274 : (⟨(159 / 512), (637 / 2048), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07272 globalCoverNode07273

theorem globalCoverNode07275 : (⟨(637 / 2048), (1275 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3645 globalRepelling1711

theorem globalCoverNode07276 : (⟨(637 / 2048), (1275 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3646 globalRepelling1712

theorem globalCoverNode07277 : (⟨(637 / 2048), (1275 / 4096), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07275 globalCoverNode07276

theorem globalCoverNode07278 : (⟨(1275 / 4096), (2551 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3647 globalEscape1807

theorem globalCoverNode07279 : (⟨(2551 / 8192), (319 / 1024), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3648 globalEscape1808

theorem globalCoverNode07280 : (⟨(1275 / 4096), (319 / 1024), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2551 / 8192) globalCoverNode07278 globalCoverNode07279

theorem globalCoverNode07281 : (⟨(1275 / 4096), (319 / 1024), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3649 globalRepelling1713

theorem globalCoverNode07282 : (⟨(1275 / 4096), (319 / 1024), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07280 globalCoverNode07281

theorem globalCoverNode07283 : (⟨(637 / 2048), (319 / 1024), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1275 / 4096) globalCoverNode07277 globalCoverNode07282

theorem globalCoverNode07284 : (⟨(637 / 2048), (319 / 1024), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3650 globalRepelling1714

theorem globalCoverNode07285 : (⟨(637 / 2048), (319 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07283 globalCoverNode07284

theorem globalCoverNode07286 : (⟨(159 / 512), (319 / 1024), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (637 / 2048) globalCoverNode07274 globalCoverNode07285

theorem globalCoverNode07287 : (⟨(159 / 512), (319 / 1024), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3651 globalRepelling1715

theorem globalCoverNode07288 : (⟨(159 / 512), (319 / 1024), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07286 globalCoverNode07287

theorem globalCoverNode07289 : (⟨(319 / 1024), (2553 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3652 globalEscape1809

theorem globalCoverNode07290 : (⟨(2553 / 8192), (1277 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3653 globalEscape1810

theorem globalCoverNode07291 : (⟨(319 / 1024), (1277 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2553 / 8192) globalCoverNode07289 globalCoverNode07290

theorem globalCoverNode07292 : (⟨(319 / 1024), (2553 / 8192), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3654 globalEscape1811

theorem globalCoverNode07293 : (⟨(2553 / 8192), (1277 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3655 globalEscape1812

theorem globalCoverNode07294 : (⟨(319 / 1024), (1277 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2553 / 8192) globalCoverNode07292 globalCoverNode07293

theorem globalCoverNode07295 : (⟨(319 / 1024), (1277 / 4096), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07291 globalCoverNode07294

theorem globalCoverNode07296 : (⟨(1277 / 4096), (2555 / 8192), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3656 globalEscape1813

theorem globalCoverNode07297 : (⟨(2555 / 8192), (639 / 2048), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3657 globalEscape1814

theorem globalCoverNode07298 : (⟨(1277 / 4096), (639 / 2048), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2555 / 8192) globalCoverNode07296 globalCoverNode07297

theorem globalCoverNode07299 : (⟨(1277 / 4096), (2555 / 8192), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3658 globalEscape1815

theorem globalCoverNode07300 : (⟨(2555 / 8192), (639 / 2048), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3659 globalEscape1816

theorem globalCoverNode07301 : (⟨(1277 / 4096), (639 / 2048), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (2555 / 8192) globalCoverNode07299 globalCoverNode07300

theorem globalCoverNode07302 : (⟨(1277 / 4096), (639 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07298 globalCoverNode07301

theorem globalCoverNode07303 : (⟨(319 / 1024), (639 / 2048), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1277 / 4096) globalCoverNode07295 globalCoverNode07302

theorem globalCoverNode07304 : (⟨(319 / 1024), (1277 / 4096), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  globalBox3660 globalEscape1817

theorem globalCoverNode07305 : (⟨(319 / 1024), (1277 / 4096), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3661 globalEscape1818

theorem globalCoverNode07306 : (⟨(319 / 1024), (1277 / 4096), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3531 / 4096) globalCoverNode07304 globalCoverNode07305

theorem globalCoverNode07307 : (⟨(1277 / 4096), (639 / 2048), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  globalBox3662 globalEscape1819

theorem globalCoverNode07308 : (⟨(1277 / 4096), (639 / 2048), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3663 globalEscape1820

theorem globalCoverNode07309 : (⟨(1277 / 4096), (639 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3531 / 4096) globalCoverNode07307 globalCoverNode07308

theorem globalCoverNode07310 : (⟨(319 / 1024), (639 / 2048), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1277 / 4096) globalCoverNode07306 globalCoverNode07309

theorem globalCoverNode07311 : (⟨(319 / 1024), (639 / 2048), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07303 globalCoverNode07310

theorem globalCoverNode07312 : (⟨(639 / 2048), (1279 / 4096), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3664 globalRepelling1716

theorem globalCoverNode07313 : (⟨(639 / 2048), (1279 / 4096), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3665 globalEscape1821

theorem globalCoverNode07314 : (⟨(639 / 2048), (1279 / 4096), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07312 globalCoverNode07313

theorem globalCoverNode07315 : (⟨(1279 / 4096), (5 / 16), (441 / 512), (3529 / 4096)⟩ : Rectangle).Covered :=
  globalBox3666 globalRepelling1717

theorem globalCoverNode07316 : (⟨(1279 / 4096), (5 / 16), (3529 / 4096), (1765 / 2048)⟩ : Rectangle).Covered :=
  globalBox3667 globalRepelling1718

theorem globalCoverNode07317 : (⟨(1279 / 4096), (5 / 16), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3529 / 4096) globalCoverNode07315 globalCoverNode07316

theorem globalCoverNode07318 : (⟨(639 / 2048), (5 / 16), (441 / 512), (1765 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1279 / 4096) globalCoverNode07314 globalCoverNode07317

theorem globalCoverNode07319 : (⟨(639 / 2048), (1279 / 4096), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  globalBox3668 globalEscape1822

theorem globalCoverNode07320 : (⟨(639 / 2048), (1279 / 4096), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3669 globalEscape1823

theorem globalCoverNode07321 : (⟨(639 / 2048), (1279 / 4096), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3531 / 4096) globalCoverNode07319 globalCoverNode07320

theorem globalCoverNode07322 : (⟨(1279 / 4096), (5 / 16), (1765 / 2048), (3531 / 4096)⟩ : Rectangle).Covered :=
  globalBox3670 globalEscape1824

theorem globalCoverNode07323 : (⟨(1279 / 4096), (5 / 16), (3531 / 4096), (883 / 1024)⟩ : Rectangle).Covered :=
  globalBox3671 globalEscape1825

theorem globalCoverNode07324 : (⟨(1279 / 4096), (5 / 16), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3531 / 4096) globalCoverNode07322 globalCoverNode07323

theorem globalCoverNode07325 : (⟨(639 / 2048), (5 / 16), (1765 / 2048), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1279 / 4096) globalCoverNode07321 globalCoverNode07324

theorem globalCoverNode07326 : (⟨(639 / 2048), (5 / 16), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1765 / 2048) globalCoverNode07318 globalCoverNode07325

theorem globalCoverNode07327 : (⟨(319 / 1024), (5 / 16), (441 / 512), (883 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (639 / 2048) globalCoverNode07311 globalCoverNode07326

theorem globalCoverNode07328 : (⟨(319 / 1024), (1277 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3672 globalEscape1826

theorem globalCoverNode07329 : (⟨(319 / 1024), (1277 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3673 globalEscape1827

theorem globalCoverNode07330 : (⟨(319 / 1024), (1277 / 4096), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07328 globalCoverNode07329

theorem globalCoverNode07331 : (⟨(1277 / 4096), (639 / 2048), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3674 globalEscape1828

theorem globalCoverNode07332 : (⟨(1277 / 4096), (639 / 2048), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3675 globalEscape1829

theorem globalCoverNode07333 : (⟨(1277 / 4096), (639 / 2048), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07331 globalCoverNode07332

theorem globalCoverNode07334 : (⟨(319 / 1024), (639 / 2048), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1277 / 4096) globalCoverNode07330 globalCoverNode07333

theorem globalCoverNode07335 : (⟨(319 / 1024), (639 / 2048), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3676 globalRepelling1719

theorem globalCoverNode07336 : (⟨(319 / 1024), (639 / 2048), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1767 / 2048) globalCoverNode07334 globalCoverNode07335

theorem globalCoverNode07337 : (⟨(639 / 2048), (1279 / 4096), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3677 globalEscape1830

theorem globalCoverNode07338 : (⟨(639 / 2048), (1279 / 4096), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3678 globalEscape1831

theorem globalCoverNode07339 : (⟨(639 / 2048), (1279 / 4096), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07337 globalCoverNode07338

theorem globalCoverNode07340 : (⟨(1279 / 4096), (5 / 16), (883 / 1024), (3533 / 4096)⟩ : Rectangle).Covered :=
  globalBox3679 globalEscape1832

theorem globalCoverNode07341 : (⟨(1279 / 4096), (5 / 16), (3533 / 4096), (1767 / 2048)⟩ : Rectangle).Covered :=
  globalBox3680 globalEscape1833

theorem globalCoverNode07342 : (⟨(1279 / 4096), (5 / 16), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3533 / 4096) globalCoverNode07340 globalCoverNode07341

theorem globalCoverNode07343 : (⟨(639 / 2048), (5 / 16), (883 / 1024), (1767 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1279 / 4096) globalCoverNode07339 globalCoverNode07342

theorem globalCoverNode07344 : (⟨(639 / 2048), (1279 / 4096), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3681 globalEscape1834

theorem globalCoverNode07345 : (⟨(1279 / 4096), (5 / 16), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  globalBox3682 globalEscape1835

theorem globalCoverNode07346 : (⟨(639 / 2048), (5 / 16), (1767 / 2048), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1279 / 4096) globalCoverNode07344 globalCoverNode07345

theorem globalCoverNode07347 : (⟨(639 / 2048), (5 / 16), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1767 / 2048) globalCoverNode07343 globalCoverNode07346

theorem globalCoverNode07348 : (⟨(319 / 1024), (5 / 16), (883 / 1024), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (639 / 2048) globalCoverNode07336 globalCoverNode07347

theorem globalCoverNode07349 : (⟨(319 / 1024), (5 / 16), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (883 / 1024) globalCoverNode07327 globalCoverNode07348

theorem globalCoverNode07350 : (⟨(159 / 512), (5 / 16), (441 / 512), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode07288 globalCoverNode07349

theorem globalCoverNode07351 : (⟨(159 / 512), (5 / 16), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (441 / 512) globalCoverNode07271 globalCoverNode07350

theorem globalCoverNode07352 : (⟨(79 / 256), (5 / 16), (55 / 64), (221 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode07070 globalCoverNode07351

theorem globalCoverNode07353 : (⟨(79 / 256), (159 / 512), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3683 globalRepelling1720

theorem globalCoverNode07354 : (⟨(79 / 256), (159 / 512), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3684 globalRepelling1721

theorem globalCoverNode07355 : (⟨(79 / 256), (159 / 512), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07353 globalCoverNode07354

theorem globalCoverNode07356 : (⟨(159 / 512), (319 / 1024), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3685 globalRepelling1722

theorem globalCoverNode07357 : (⟨(159 / 512), (319 / 1024), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3686 globalEscape1836

theorem globalCoverNode07358 : (⟨(159 / 512), (319 / 1024), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07356 globalCoverNode07357

theorem globalCoverNode07359 : (⟨(319 / 1024), (639 / 2048), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3687 globalEscape1837

theorem globalCoverNode07360 : (⟨(319 / 1024), (639 / 2048), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3688 globalEscape1838

theorem globalCoverNode07361 : (⟨(319 / 1024), (639 / 2048), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07359 globalCoverNode07360

theorem globalCoverNode07362 : (⟨(639 / 2048), (1279 / 4096), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3689 globalEscape1839

theorem globalCoverNode07363 : (⟨(1279 / 4096), (5 / 16), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  globalBox3690 globalEscape1840

theorem globalCoverNode07364 : (⟨(639 / 2048), (5 / 16), (221 / 256), (1769 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1279 / 4096) globalCoverNode07362 globalCoverNode07363

theorem globalCoverNode07365 : (⟨(639 / 2048), (5 / 16), (1769 / 2048), (885 / 1024)⟩ : Rectangle).Covered :=
  globalBox3691 globalEscape1841

theorem globalCoverNode07366 : (⟨(639 / 2048), (5 / 16), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1769 / 2048) globalCoverNode07364 globalCoverNode07365

theorem globalCoverNode07367 : (⟨(319 / 1024), (5 / 16), (221 / 256), (885 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (639 / 2048) globalCoverNode07361 globalCoverNode07366

theorem globalCoverNode07368 : (⟨(319 / 1024), (639 / 2048), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3692 globalEscape1842

theorem globalCoverNode07369 : (⟨(639 / 2048), (5 / 16), (885 / 1024), (1771 / 2048)⟩ : Rectangle).Covered :=
  globalBox3693 globalEscape1843

theorem globalCoverNode07370 : (⟨(639 / 2048), (5 / 16), (1771 / 2048), (443 / 512)⟩ : Rectangle).Covered :=
  globalBox3694 globalEscape1844

theorem globalCoverNode07371 : (⟨(639 / 2048), (5 / 16), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1771 / 2048) globalCoverNode07369 globalCoverNode07370

theorem globalCoverNode07372 : (⟨(319 / 1024), (5 / 16), (885 / 1024), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (639 / 2048) globalCoverNode07368 globalCoverNode07371

theorem globalCoverNode07373 : (⟨(319 / 1024), (5 / 16), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (885 / 1024) globalCoverNode07367 globalCoverNode07372

theorem globalCoverNode07374 : (⟨(159 / 512), (5 / 16), (221 / 256), (443 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode07358 globalCoverNode07373

theorem globalCoverNode07375 : (⟨(159 / 512), (319 / 1024), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3695 globalEscape1845

theorem globalCoverNode07376 : (⟨(159 / 512), (319 / 1024), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3696 globalEscape1846

theorem globalCoverNode07377 : (⟨(159 / 512), (319 / 1024), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07375 globalCoverNode07376

theorem globalCoverNode07378 : (⟨(319 / 1024), (5 / 16), (443 / 512), (887 / 1024)⟩ : Rectangle).Covered :=
  globalBox3697 globalEscape1847

theorem globalCoverNode07379 : (⟨(319 / 1024), (5 / 16), (887 / 1024), (111 / 128)⟩ : Rectangle).Covered :=
  globalBox3698 globalEscape1848

theorem globalCoverNode07380 : (⟨(319 / 1024), (5 / 16), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (887 / 1024) globalCoverNode07378 globalCoverNode07379

theorem globalCoverNode07381 : (⟨(159 / 512), (5 / 16), (443 / 512), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode07377 globalCoverNode07380

theorem globalCoverNode07382 : (⟨(159 / 512), (5 / 16), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (443 / 512) globalCoverNode07374 globalCoverNode07381

theorem globalCoverNode07383 : (⟨(79 / 256), (5 / 16), (221 / 256), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode07355 globalCoverNode07382

theorem globalCoverNode07384 : (⟨(79 / 256), (5 / 16), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (221 / 256) globalCoverNode07352 globalCoverNode07383

theorem globalCoverNode07385 : (⟨(39 / 128), (5 / 16), (55 / 64), (111 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode06981 globalCoverNode07384

theorem globalCoverNode07386 : (⟨(39 / 128), (157 / 512), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3699 globalEscape1849

theorem globalCoverNode07387 : (⟨(157 / 512), (79 / 256), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3700 globalEscape1850

theorem globalCoverNode07388 : (⟨(157 / 512), (79 / 256), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3701 globalEscape1851

theorem globalCoverNode07389 : (⟨(157 / 512), (79 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07387 globalCoverNode07388

theorem globalCoverNode07390 : (⟨(39 / 128), (79 / 256), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (157 / 512) globalCoverNode07386 globalCoverNode07389

theorem globalCoverNode07391 : (⟨(39 / 128), (79 / 256), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3702 globalEscape1852

theorem globalCoverNode07392 : (⟨(39 / 128), (79 / 256), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07390 globalCoverNode07391

theorem globalCoverNode07393 : (⟨(79 / 256), (159 / 512), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3703 globalEscape1853

theorem globalCoverNode07394 : (⟨(79 / 256), (159 / 512), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3704 globalEscape1854

theorem globalCoverNode07395 : (⟨(79 / 256), (159 / 512), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07393 globalCoverNode07394

theorem globalCoverNode07396 : (⟨(159 / 512), (319 / 1024), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3705 globalEscape1855

theorem globalCoverNode07397 : (⟨(319 / 1024), (5 / 16), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  globalBox3706 globalEscape1856

theorem globalCoverNode07398 : (⟨(159 / 512), (5 / 16), (111 / 128), (445 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (319 / 1024) globalCoverNode07396 globalCoverNode07397

theorem globalCoverNode07399 : (⟨(159 / 512), (5 / 16), (445 / 512), (223 / 256)⟩ : Rectangle).Covered :=
  globalBox3707 globalEscape1857

theorem globalCoverNode07400 : (⟨(159 / 512), (5 / 16), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (445 / 512) globalCoverNode07398 globalCoverNode07399

theorem globalCoverNode07401 : (⟨(79 / 256), (5 / 16), (111 / 128), (223 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode07395 globalCoverNode07400

theorem globalCoverNode07402 : (⟨(79 / 256), (159 / 512), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3708 globalEscape1858

theorem globalCoverNode07403 : (⟨(159 / 512), (5 / 16), (223 / 256), (447 / 512)⟩ : Rectangle).Covered :=
  globalBox3709 globalEscape1859

theorem globalCoverNode07404 : (⟨(159 / 512), (5 / 16), (447 / 512), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox3710 globalEscape1860

theorem globalCoverNode07405 : (⟨(159 / 512), (5 / 16), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (447 / 512) globalCoverNode07403 globalCoverNode07404

theorem globalCoverNode07406 : (⟨(79 / 256), (5 / 16), (223 / 256), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (159 / 512) globalCoverNode07402 globalCoverNode07405

theorem globalCoverNode07407 : (⟨(79 / 256), (5 / 16), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (223 / 256) globalCoverNode07401 globalCoverNode07406

theorem globalCoverNode07408 : (⟨(39 / 128), (5 / 16), (111 / 128), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (79 / 256) globalCoverNode07392 globalCoverNode07407

theorem globalCoverNode07409 : (⟨(39 / 128), (5 / 16), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (111 / 128) globalCoverNode07385 globalCoverNode07408

theorem globalCoverNode07410 : (⟨(19 / 64), (5 / 16), (55 / 64), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (39 / 128) globalCoverNode06966 globalCoverNode07409

theorem globalCoverNode07411 : (⟨(19 / 64), (5 / 16), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (55 / 64) globalCoverNode06951 globalCoverNode07410

theorem globalCoverNode07412 : (⟨(9 / 32), (5 / 16), (27 / 32), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (19 / 64) globalCoverNode06146 globalCoverNode07411

theorem globalCoverNode07413 : (⟨(9 / 32), (5 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (27 / 32) globalCoverNode06117 globalCoverNode07412

theorem globalCoverNode07414 : (⟨(1 / 4), (5 / 16), (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (9 / 32) globalCoverNode06080 globalCoverNode07413

theorem globalCoverNode07415 : (⟨(1 / 4), (5 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode06047 globalCoverNode07414

theorem globalCoverNode07416 : (⟨(5 / 16), (3 / 8), (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox3711 globalRepelling1723

theorem globalCoverNode07417 : (⟨(5 / 16), (11 / 32), (13 / 16), (27 / 32)⟩ : Rectangle).Covered :=
  globalBox3712 globalRepelling1724

theorem globalCoverNode07418 : (⟨(5 / 16), (41 / 128), (27 / 32), (109 / 128)⟩ : Rectangle).Covered :=
  globalBox3713 globalRepelling1725

theorem globalCoverNode07419 : (⟨(5 / 16), (81 / 256), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3714 globalRepelling1726

theorem globalCoverNode07420 : (⟨(5 / 16), (81 / 256), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3715 globalRepelling1727

theorem globalCoverNode07421 : (⟨(5 / 16), (81 / 256), (109 / 128), (55 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (219 / 256) globalCoverNode07419 globalCoverNode07420

theorem globalCoverNode07422 : (⟨(81 / 256), (41 / 128), (109 / 128), (219 / 256)⟩ : Rectangle).Covered :=
  globalBox3716 globalRepelling1728

theorem globalCoverNode07423 : (⟨(81 / 256), (41 / 128), (219 / 256), (55 / 64)⟩ : Rectangle).Covered :=
  globalBox3717 globalRepelling1729

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
