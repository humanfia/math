-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/KinkRemoval.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.EdgeMotion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology

private theorem compact_segment (p q : R3) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem segment_cut_planes (p q : R3) : HasCutPlanes (segment ℝ p q) := by
  classical
  rw [← convexHull_pair]
  simpa using cuts_convexHull ({p,q} : Finset R3)

/-- The open-from-the-base part of a directed edge misses K. -/
def ClearEdge (K : Set R3) (q d : R3) : Prop :=
  ∀ s ∈ Ioc (0 : ℝ) 1, q + s • d ∉ K

private theorem vector_motion {K : Set R3} (cK : IsCompact K) (cuts : HasCutPlanes K)
    (q : R3) (d : unitInterval → R3) (cd : Continuous d) (nz : ∀ t, d t ≠ 0)
    (clear : ∀ t, ClearEdge K q (d t)) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id K ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G (q + s • d 0) = q + s • d 1 := by
  simpa only [AffineMap.lineMap_apply_module',add_sub_cancel_left,add_comm _ q] using
    move_free_edge cK cuts q (fun t => q+d t) (continuous_const.add cd)
      (fun t eq => nz t (by simpa using eq.symm)) (fun t s hs => by
        simpa only [AffineMap.lineMap_apply_module',add_sub_cancel_left,add_comm _ q] using clear t s hs)

private theorem shrink_free_edge {K : Set R3} (cK : IsCompact K) (cuts : HasCutPlanes K)
    (q : R3) {w : R3} (hw : w ≠ 0) (clear : ClearEdge K q w)
    {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id K ∧
      ∀ s ∈ Icc (0:ℝ) 1, G (q+s • w) = q+s • (k • w) := by
  let m (t : unitInterval) := (1-(t:ℝ))+(t:ℝ)*k
  have bm (t : unitInterval) : m t ∈ Ioc (0:ℝ) 1 := by
    have tl := t.2.1
    have tr := t.2.2
    dsimp [m]
    constructor
    · by_cases ht : (t:ℝ)=0
      · simp [ht]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr tr) (mul_pos (lt_of_le_of_ne tl (Ne.symm ht)) hk.1)
    · nlinarith [mul_nonneg tl (sub_nonneg.mpr hk.2)]
  obtain ⟨G,cg,fix,act⟩ := vector_motion cK cuts q (fun t => m t • w) (by dsimp [m]; fun_prop)
    (fun t => smul_ne_zero (bm t).1.ne' hw) (fun t s hs => by
      rw [smul_smul]
      exact clear _ ⟨mul_pos hs.1 (bm t).1, (mul_le_of_le_one_left (bm t).1.le hs.2).trans (bm t).2⟩)
  exact ⟨G,cg,fix,fun s hs => by simpa [m] using act s hs⟩

/-- A simple two-edge turn admits a linear height increasing along both
of its incident directions. -/
private theorem turn_height (p q r : R3) (hpq : p ≠ q)
    (clear : ClearEdge (segment ℝ p q) q (r-q)) :
    ∃ L : R3 →L[ℝ] ℝ, 0 < L (q-p) ∧ 0 < L (r-q) := by
  have away : (0:R3) ∉ segment ℝ (q-p) (r-q) := by
    rintro ⟨a,b,ha,hb,hab,eq⟩
    rcases hb.eq_or_lt with hz | hpos
    · have aa : a = 1 := by linarith
      have e : q-p=0 := by simpa [aa,← hz] using eq
      exact hpq (sub_eq_zero.mp e).symm
    · apply clear b ⟨hpos,by linarith⟩
      have e : q + b • (r-q) = AffineMap.lineMap q p a := by
        rw [AffineMap.lineMap_apply_module',show p-q=-(q-p) by abel,smul_neg]
        calc
          q + b • (r-q) = q + (a • (q-p)+b • (r-q)) - a • (q-p) := by abel
          _ = -(a • (q-p)) + q := by rw [eq]; abel
      rw [e,segment_symm]
      exact lineMap_mem_segment ℝ _ _ ⟨ha,by linarith⟩
  obtain ⟨L,s,lo,hi⟩ := geometric_hahn_banach_point_closed (convex_segment ..)
    (compact_segment (q-p) (r-q)).isClosed away
  have h : 0 < s := by simpa using lo
  exact ⟨L,h.trans (hi _ (left_mem_segment ..)),h.trans (hi _ (right_mem_segment ..))⟩

/-- Slide the last vertex onto a short positive continuation of its predecessor.
The earlier polyhedron and the complete incoming segment stay fixed. -/
theorem turn_free_tip {K : Set R3} (cK : IsCompact K) (cuts : HasCutPlanes K)
    (p q r : R3) (qK : q ∉ K) (hpq : p ≠ q) (hqr : q ≠ r)
    (clear : ClearEdge (K ∪ segment ℝ p q) q (r-q)) :
    ∃ (G : R3 ≃ₜ R3) (k : ℝ), 0 < k ∧ AffineCharts G ∧ EqOn G id (K ∪ segment ℝ p q) ∧
      ClearEdge K q (k • (q-p)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, G (q+s • (r-q)) = q+s • (k • (q-p)) := by
  obtain ⟨ρ,hρ,free⟩ := Metric.mem_nhds_iff.mp (cK.isClosed.isOpen_compl.mem_nhds qK)
  obtain ⟨L,hu,hw⟩ := turn_height p q r hpq (fun s hs hy => clear s hs (Or.inr hy))
  let d (t : unitInterval) := AffineMap.lineMap (q-p) (r-q) (1-(t:ℝ))
  have cd : Continuous d := by dsimp [d,AffineMap.lineMap_apply_module']; fun_prop
  have d₀ : d 0 = r-q := by simp [d]
  have d₁ : d 1 = q-p := by simp [d]
  have pos (t : unitInterval) : 0 < L (d t) := by
    change 0 < L (AffineMap.lineMap (q-p) (r-q) (1-(t:ℝ)))
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul]
    simp only [smul_eq_mul,sub_sub_cancel]
    rcases t.2.1.eq_or_lt with ht | ht
    · simpa only [← ht,zero_mul,sub_zero,one_mul,zero_add] using hw
    · exact add_pos_of_pos_of_nonneg (mul_pos ht hu) (mul_nonneg (sub_nonneg.mpr t.2.2) hw.le)
  obtain ⟨M,bound⟩ := (isCompact_range cd).exists_bound_of_continuousOn continuous_id.continuousOn
  let B := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let k := min 1 (ρ/(2*B))
  have hk : k ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (div_pos hρ (by positivity)),min_le_left ..⟩
  have kr : k*B < ρ := by
    have small := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (min_le_right 1 (ρ/(2*B)))
    change min 1 (ρ/(2*B)) * B < ρ
    nlinarith
  have away (t : unitInterval) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      q+s • (k • d t) ∉ K := by
    apply free
    have bm : ‖d t‖ ≤ B := (bound _ (mem_range_self _)).trans (by dsimp [B]; exact (le_max_left ..).trans (by linarith))
    change dist (q+s • (k • d t)) q < ρ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hs.1,abs_of_pos hk.1]
    exact (mul_le_of_le_one_left (mul_nonneg hk.1.le (norm_nonneg _)) hs.2).trans_lt
      ((mul_le_mul_of_nonneg_left bm hk.1.le).trans_lt kr)
  have cT := cK.union (compact_segment p q)
  have tcut := cuts.union (segment_cut_planes p q)
  obtain ⟨g,cg,fg,ag⟩ := shrink_free_edge cT tcut q (sub_ne_zero.mpr hqr.symm) clear hk
  obtain ⟨f,cf,ff,af⟩ := vector_motion cT tcut q (fun t => k • d t) (by fun_prop)
    (fun t => smul_ne_zero hk.1.ne' (fun e => (pos t).ne' (by rw [e,map_zero])))
    (fun t s hs hy => by
      rcases hy with h | h
      · exact away t s hs h
      · obtain ⟨a,b,ha,hb,hab,eq⟩ := h
        have eq' : s • (k • d t) = -(a • (q-p)) := by
          calc
            s • (k • d t) = (a • p + b • q) - q := by rw [eq]; abel
            _ = -(a • (q-p)) := by rw [show b = 1-a by linarith]; module
        have rel := congrArg L eq'
        simp only [map_smul,map_neg,smul_eq_mul] at rel
        linarith [mul_pos hs.1 (mul_pos hk.1 (pos t)),mul_nonneg ha hu.le])
  refine ⟨g.trans f,k,hk.1,cg.trans cf,fun x hx => (congrArg f (fg hx)).trans (ff hx),?_,?_⟩
  · intro s hs
    simpa [d₁] using away 1 s hs
  · intro s hs
    rw [Homeomorph.trans_apply,ag s hs]
    simpa [d₀,d₁] using af s hs

private theorem segment_slide_image {G : R3 ≃ₜ R3} {q a b : R3}
    (move : ∀ s ∈ Icc (0:ℝ) 1, G (q+s • (a-q)) = q+s • (b-q)) :
    G '' segment ℝ q a = segment ℝ q b := by
  rw [segment_eq_image',segment_eq_image',image_image]
  exact EqOn.image_eq move

private theorem segment_consecutive (p q : R3) {k : ℝ} (hk : 0 ≤ k) :
    segment ℝ p q ∪ segment ℝ q (q+k • (q-p)) = segment ℝ p (q+k • (q-p)) := by
  let L := AffineMap.lineMap (k := ℝ) p q
  have a : L 0 = p := AffineMap.lineMap_apply_zero _ _
  have b : L 1 = q := AffineMap.lineMap_apply_one _ _
  have z : L (1+k) = q+k • (q-p) := by rw [AffineMap.lineMap_apply_module']; module
  rw [← z,← b,← a,← image_segment,← image_segment,← image_segment,← image_union]
  rw [segment_eq_Icc zero_le_one,segment_eq_Icc (by linarith : (1:ℝ) ≤ 1+k),
    segment_eq_Icc (by linarith : (0:ℝ) ≤ 1+k),Icc_union_Icc_eq_Icc zero_le_one (by linarith)]

private theorem meet_edge_base {K : Set R3} {p q : R3} (clear : ClearEdge K p (q-p))
    {x : R3} (hx : x ∈ segment ℝ p q) (kx : x ∈ K) : x = p := by
  rw [segment_eq_image'] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  rcases hs.1.eq_or_lt with eq | pos
  · simp [← eq]
  · exact (clear s ⟨pos,hs.2⟩ kx).elim

/-- Fold the last two edges of a polygonal interval onto its penultimate
edge, fixing the earlier polyhedron pointwise. The free endpoint lands on
the old end of the shorter interval. -/
theorem shorten_polygonal_tip {K : Set R3} (cK : IsCompact K) (cuts : HasCutPlanes K)
    (p q r : R3) (hpq : p ≠ q) (hqr : q ≠ r)
    (first : ClearEdge K p (q-p)) (last : ClearEdge (K ∪ segment ℝ p q) q (r-q)) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id K ∧ G p = p ∧ G r = q ∧
      G '' (K ∪ segment ℝ p q ∪ segment ℝ q r) = K ∪ segment ℝ p q := by
  have qK : q ∉ K := by simpa using first 1 ⟨zero_lt_one,le_rfl⟩
  obtain ⟨g,k,hk,cg,fg,clear,move⟩ := turn_free_tip cK cuts p q r qK hpq hqr last
  let z := q+k • (q-p)
  have zq : z-q = k • (q-p) := add_sub_cancel_left _ _
  have zp : z-p = (1+k) • (q-p) := by dsimp [z]; module
  have nz : z-p ≠ 0 := zp ▸ smul_ne_zero (by linarith) (sub_ne_zero.mpr hpq.symm)
  have union' : segment ℝ p q ∪ segment ℝ q z = segment ℝ p z := segment_consecutive _ _ hk.le
  have merged : ClearEdge K p (z-p) := by
    intro s hs hit
    have mem : p+s • (z-p) ∈ segment ℝ p z := by
      rw [segment_eq_image']
      exact ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    rw [← union'] at mem
    rcases mem with hp | ht
    · have eq := meet_edge_base first hp hit
      exact (smul_ne_zero hs.1.ne' nz) (by simpa using eq)
    · have eq := meet_edge_base (show ClearEdge K q (z-q) from zq.symm ▸ clear) ht hit
      exact qK (eq ▸ hit)
  let t := (1+k)⁻¹
  have bound : t ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩
  have tq : t • (z-p) = q-p := by rw [zp,smul_smul,inv_mul_cancel₀ (by linarith),one_smul]
  obtain ⟨f,cf,ff,act⟩ := shrink_free_edge cK cuts p nz merged bound
  have gseg : g '' segment ℝ q r = segment ℝ q z := segment_slide_image (by simpa only [zq] using move)
  have fseg : f '' segment ℝ p z = segment ℝ p q := segment_slide_image (by simpa only [tq] using act)
  refine ⟨g.trans f,cg.trans cf,fun x hx => (congrArg f (fg (Or.inl hx))).trans (ff hx),?_,?_,?_⟩
  · rw [Homeomorph.trans_apply,fg (Or.inr (left_mem_segment ..)),id_eq]
    simpa using act 0 ⟨le_rfl,zero_le_one⟩
  · have gr : g r = z := by simpa [z] using move 1 ⟨zero_le_one,le_rfl⟩
    rw [Homeomorph.trans_apply,gr]
    simpa [tq] using act 1 ⟨zero_le_one,le_rfl⟩
  · change (f ∘ g) '' _ = _
    calc
      _ = f '' (g '' (K ∪ segment ℝ p q ∪ segment ℝ q r)) := (image_image ..).symm
      _ = _ := by rw [image_union,fg.image_eq_self,gseg,union_assoc,union',image_union,ff.image_eq_self,fseg]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
