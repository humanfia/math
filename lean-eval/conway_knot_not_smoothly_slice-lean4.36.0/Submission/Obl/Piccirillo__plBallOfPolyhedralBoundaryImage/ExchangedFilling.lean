import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CellReduction
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.WingCharts
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SlabSplice
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.StackFilling

open Set Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space)
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Use one ambient chart on the exchanged sphere. Outside the clipping
interval it straightens the full original surface, so all inherited caps
remain horizontal. Between the clips it straightens the exchanged wall. -/
theorem fill_exchanged_surfaces : FillsExchangedSurfaces := by
  classical
  intro s P B q v r m hp hb hf hT orig hv hr S h hs hav span l u hal hl hu hub gap
  intro C W agree marked prod
  let c := height q v
  let a := c - r
  let b := c + r
  have hlu := hl.trans hu
  have al (p : R3) (hx : p ∈ B.vertices) (hz : height q p ∈ Icc a l) : False := by
    have eq := m.isolated p hx ⟨hz.1,hz.2.trans (hlu.le.trans hub.le)⟩
    exact hl.not_ge (eq ▸ hz.2)
  have ub (p : R3) (hx : p ∈ B.vertices) (hz : height q p ∈ Icc u b) : False := by
    have eq := m.isolated p hx ⟨hal.le.trans (hlu.le.trans hz.1),hz.2⟩
    exact hu.not_ge (eq ▸ hz.1)
  obtain ⟨L,hL,lz,ls⟩ := regular_wing B hb hT q hal al
  obtain ⟨U,hU,uz,us⟩ := regular_wing B hb hT q hub ub
  obtain ⟨G,f,k,hG,_,_,gz,low,middle,upp⟩ := Slab.three_height_charts (height q)
    (height q).continuous_of_finiteDimensional L m.chart U hL m.affine hU lz m.leaves uz hlu.le
  let Z := G ⁻¹' W
  let Q := G ⁻¹' P
  have hpQ : IsClosed Q := hp.preimage G.continuous
  have boundary : frontier Q = G ⁻¹' B.space := by rw [hf,← G.preimage_frontier]
  have loS : Stationary (G ⁻¹' B.space) (Icc a l) := by
    intro w t ht t' ht'
    change G (w,t) ∈ B.space ↔ G (w,t') ∈ B.space
    rw [low w t ht.2,low w t' ht'.2]
    exact ls (f w) t ht t' ht'
  have hiS : Stationary (G ⁻¹' B.space) (Icc u b) := by
    intro w t ht t' ht'
    change G (w,t) ∈ B.space ↔ G (w,t') ∈ B.space
    rw [upp w t ht.1,upp w t' ht'.1]
    exact us (k w) t ht t' ht'
  have midS : Stationary Z (Ioo l u) := by
    intro w t ht t' ht'
    change G (w,t) ∈ W ↔ G (w,t') ∈ W
    rw [middle w t (Ioo_subset_Icc_self ht),middle w t' (Ioo_subset_Icc_self ht')]
    exact (prod w t ht).trans (prod w t' ht').symm
  obtain ⟨L'⟩ := family_of_marked orig G hG loS hal Ioo_subset_Icc_self
  obtain ⟨M'⟩ := family_of_marked marked G hG midS hlu Subset.rfl
  obtain ⟨U'⟩ := family_of_marked orig G hG hiS hub Ioo_subset_Icc_self
  let H := insert a (insert l (insert u (insert b (h.finite_caps.image Prod.fst).toFinset)))
  have closedC : IsClosed C := ((finite_range m.core).isCompact_convexHull ℝ).isClosed.inter
    (isClosed_Icc.preimage (height q).continuous_of_finiteDimensional)
  have zw (x : Space) (hx : x ∈ Z) (outside : x.2 ∉ Icc l u) : G x ∈ S := by
    rcases hx with hw|hw
    · exact hw.1
    · exact (outside (gz x ▸ (closedC.frontier_subset hw.1).2)).elim
  have rangeZ (x : Space) (hx : x ∈ Z) : x.2 ∈ Ioo a b := by
    by_cases ht : x.2 ∈ Icc l u
    · exact ⟨hal.trans_le ht.1,ht.2.trans_lt hub⟩
    · exact gz x ▸ span (G x) (zw x hx ht)
  have inside (x : Space) (hx : x ∈ Z) (hz : x.2 ∈ Ioo l u) : x ∈ Q := by
    rcases hx with hret|hblock
    · have fresh := disjoint_left.mp gap (Ioo_subset_Icc_self hz)
      exact hp.frontier_subset (hf ▸ h.wall_subset (h.at_fresh fresh hret.1 (gz x)))
    · exact hblock.2
  have wing (x : Space) (hx : x ∈ Z) (fresh : x.2 ∉ H) (ht : x.2 ∉ Icc l u) : x ∈ frontier Q := by
    rw [boundary]
    apply h.wall_subset (h.at_fresh _ (zw x hx ht) (gz x))
    exact fun he => fresh (by simp [H,he])
  obtain ⟨F,stack,panels⟩ := stack_of_stationary_sections hpQ hal hlu hub
    (boundary.symm ▸ L') M' (boundary.symm ▸ U')
    ((boundary.symm ▸ loS).closed_solid hpQ hal.le) ((boundary.symm ▸ hiS).closed_solid hpQ hub.le)
    inside H (show a ∈ H by simp [H]) (show l ∈ H by simp [H]) (show u ∈ H by simp [H]) (show b ∈ H by simp [H]) rangeZ wing
  have im : G '' Z = W := G.surjective.image_preimage W
  exact im ▸ Prism.bounds_stacked_panels s G hG H F stack (im.symm ▸ marked) panels

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
