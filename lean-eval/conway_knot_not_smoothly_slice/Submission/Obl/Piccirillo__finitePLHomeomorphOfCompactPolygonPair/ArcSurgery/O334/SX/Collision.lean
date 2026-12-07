
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Complexity
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Facts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Rounded
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
section General
variable {Y : Type*} [TopologicalSpace Y]
variable {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.collisionUX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:23-26, lib 73afa41051ce.
/-- The double points of `d` with both parameters in the open side `eβ '' {0 < im}`. -/
def collisionUX (ad : ArcData d) : Set (collisionPairs id d) :=
  {zw | zw.1.1 ∈ ad.eβ '' {z : Disk | 0 < (z : ℂ).im} ∧
    zw.1.2 ∈ ad.eβ '' {z : Disk | 0 < (z : ℂ).im}}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isClopen_collisionUX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:28-50, lib 73afa41051ce.
theorem isClopen_collisionUX (ad : ArcData d) : IsClopen (collisionUX ad) := by
  have hβo : IsOpen (ad.eβ '' {z : Disk | 0 < (z : ℂ).im}) :=
    ad.eβ.isOpenMap _ isOpen_im_pos
  have hβc : IsClosed (ad.eβ '' {z : Disk | 0 ≤ (z : ℂ).im}) :=
    ad.eβ.isClosedMap _ isClosed_im_nonneg
  have h1 : Continuous (fun zw : collisionPairs id d => zw.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun zw : collisionPairs id d => zw.1.2) :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨?_, (hβo.preimage h1).inter (hβo.preimage h2)⟩
  have heq : collisionUX ad =
      (fun zw : collisionPairs id d => zw.1.1) ⁻¹' (ad.eβ '' {z : Disk | 0 ≤ (z : ℂ).im}) ∩
        (fun zw : collisionPairs id d => zw.1.2) ⁻¹' (ad.eβ '' {z : Disk | 0 ≤ (z : ℂ).im}) := by
    ext ⟨⟨z', w'⟩, hne, hdz⟩
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
      exact ⟨⟨z, show 0 ≤ (z : ℂ).im from le_of_lt hz, rfl⟩,
        ⟨w, show 0 ≤ (w : ℂ).im from le_of_lt hw, rfl⟩⟩
    · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
      exact ⟨⟨z, im_pos_of_collision_D₃ ad hz hw hne hdz, rfl⟩,
        ⟨w, im_pos_of_collision_D₃ ad hw hz (Ne.symm hne) hdz.symm, rfl⟩⟩
  rw [heq]
  exact (hβc.preimage h1).inter (hβc.preimage h2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.collisionUX_ne_univ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:52-65, lib 73afa41051ce.
theorem collisionUX_ne_univ (ad : ArcData d) : collisionUX ad ≠ univ := by
  intro h
  have him : ((realDiameter 0 : Disk) : ℂ).im = 0 :=
    (mem_range_realDiameter_iff _).mp ⟨0, rfl⟩
  have hmem : ((ad.α 0, ad.β 0) : Disk × Disk) ∈ collisionPairs id d := by
    refine ⟨?_, ad.d_αβ 0⟩
    show ad.α 0 ≠ ad.β 0
    rw [← ad.eα_diam, ← ad.eβ_diam]
    exact ad.sides_disjoint _ _ him.le him.ge
  have hU : (⟨_, hmem⟩ : collisionPairs id d) ∈ collisionUX ad := by
    rw [h]
    exact mem_univ _
  obtain ⟨⟨z, hz, hzα⟩, -⟩ := hU
  exact ad.away z (le_of_lt hz) 0 hzα

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.im_eβ_symm_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:67-71, lib 73afa41051ce.
theorem im_eβ_symm_pos (ad : ArcData d) {z' : Disk}
    (h : z' ∈ ad.eβ '' {z : Disk | 0 < (z : ℂ).im}) : 0 < ((ad.eβ.symm z' : Disk) : ℂ).im := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [ad.eβ.symm_apply_apply]
  exact hz

end General
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (T : TubeData q ρ d ad)
section Rounded
variable {ε : ℝ} {e : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_collision_of_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:83-86, lib 73afa41051ce.
theorem mem_collision_of_eX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) (zw : collisionPairs id e) :
    ((ad.eβ zw.1.1, ad.eβ zw.1.2) : Disk × Disk) ∈ collisionPairs id d :=
  ⟨fun h => zw.2.1 (ad.eβ.injective h), (double_eX ad T hε hεr he zw.2.1 zw.2.2).2.2.1⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_collisionUX_of_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:88-92, lib 73afa41051ce.
theorem mem_collisionUX_of_eX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) (zw : collisionPairs id e) :
    (⟨_, mem_collision_of_eX ad T hε hεr he zw⟩ : collisionPairs id d) ∈ collisionUX ad :=
  ⟨⟨zw.1.1, (double_eX ad T hε hεr he zw.2.1 zw.2.2).1, rfl⟩,
    ⟨zw.1.2, (double_eX ad T hε hεr he zw.2.1 zw.2.2).2.1, rfl⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_collision_eX_of_UX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:94-101, lib 73afa41051ce.
theorem mem_collision_eX_of_UX (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z))
    (zw : collisionUX ad) :
    ((ad.eβ.symm zw.1.1.1, ad.eβ.symm zw.1.1.2) : Disk × Disk) ∈ collisionPairs id e := by
  have hne : ad.eβ.symm zw.1.1.1 ≠ ad.eβ.symm zw.1.1.2 :=
    fun h => zw.1.2.1 (ad.eβ.symm.injective h)
  refine ⟨hne, ?_⟩
  exact eX_eq_of_double ad T he (im_eβ_symm_pos ad zw.2.1) (im_eβ_symm_pos ad zw.2.2) hne
    (by rw [ad.eβ.apply_symm_apply, ad.eβ.apply_symm_apply]; exact zw.1.2.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.collisionHomeomorphX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:103-129, lib 73afa41051ce.
/-- The double locus of the rounded candidate is homeomorphic to `collisionUX`. -/
noncomputable def collisionHomeomorphX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) :
    collisionPairs id e ≃ₜ collisionUX ad where
  toFun zw := ⟨⟨_, mem_collision_of_eX ad T hε hεr he zw⟩, mem_collisionUX_of_eX ad T hε hεr he zw⟩
  invFun zw := ⟨_, mem_collision_eX_of_UX ad T he zw⟩
  left_inv zw := by
    apply Subtype.ext
    apply Prod.ext
    · exact ad.eβ.symm_apply_apply zw.1.1
    · exact ad.eβ.symm_apply_apply zw.1.2
  right_inv zw := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact ad.eβ.apply_symm_apply zw.1.1.1
    · exact ad.eβ.apply_symm_apply zw.1.1.2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (ad.eβ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (ad.eβ.continuous.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ad.eβ.symm.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
      (ad.eβ.symm.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.complexity_eX_lt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Collision.lean:131-137, lib 73afa41051ce.
theorem complexity_eX_lt (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) :
    diagramComplexity e < diagramComplexity d := by
  have := hn.finite_components hq hd
  exact diagramComplexity_lt_of_clopen_model (isClopen_collisionUX ad)
    (collisionUX_ne_univ ad) (collisionHomeomorphX ad T hε hεr he)

end Rounded
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

end
