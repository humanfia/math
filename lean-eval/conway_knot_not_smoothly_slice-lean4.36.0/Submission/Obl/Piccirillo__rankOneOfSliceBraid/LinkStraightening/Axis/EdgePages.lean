-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/EdgePages.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph
import Submission.Obl.Piccirillo__roundFacesAndEdgesWithConicalEnds.EdgeGeometry.Faces

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Geometry AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__roundFacesAndEdgesWithConicalEnds.EdgeGeometry (edge_star mem_of_contraction)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

abbrev EdgePlane := ℝ × ℝ

noncomputable abbrev pageTriangle (p q r : R3) := convexHull ℝ (({p,q,r} : Finset R3) : Set R3)

theorem germ_of_edge_cofaces (K : Mesh) (fin : K.faces.Finite) {p q : R3}
    (edge : {p,q} ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {S : Set R3} (incl : insert p (insert q (thirds K p q)) ⊆ S) :
    ∀ᶠ y in 𝓝 (lineMap p q t), y ∈ K.space → y ∈ convexHull ℝ S := by
  classical
  filter_upwards [edge_star fin edge ht] with y hy hK
  obtain ⟨s,hs,hys⟩ := K.mem_space_iff.mp hK
  obtain ⟨hp,hq⟩ := hy s hs hys
  apply convexHull_mono (s := (s : Set R3)) _ hys
  intro r hr
  change r ∈ s at hr
  apply incl
  by_cases ep : r = p
  · exact mem_insert_iff.mpr (Or.inl ep)
  by_cases eq : r = q
  · exact mem_insert_of_mem _ (mem_insert_iff.mpr (Or.inl eq))
  exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨ep,eq,K.down_closed hs (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp (And.intro hq hr)) (Finset.insert_nonempty ..)⟩)

private noncomputable def leaf (p q r : R3) (u t : ℝ) : R3 := lineMap (lineMap p q u) r t

private theorem leaf_continuous (p q r : R3) :
    Continuous (fun z : EdgePlane => leaf p q r z.1 z.2) := by
  simp only [leaf,lineMap_apply_module]
  fun_prop

private theorem leaf_mem (p q r : R3) {u t : ℝ} (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    leaf p q r u t ∈ pageTriangle p q r := by
  have cv := convex_convexHull ℝ (({p,q,r} : Finset R3) : Set R3)
  have base := cv.segment_subset (subset_convexHull ℝ _ (by simp : p ∈ ({p,q,r} : Finset R3)))
    (subset_convexHull ℝ _ (by simp : q ∈ ({p,q,r} : Finset R3))) (lineMap_mem_segment ℝ p q hu)
  exact cv.segment_subset base (subset_convexHull ℝ _ (by simp)) (lineMap_mem_segment ℝ _ _ ht)

private theorem leaf_not_in (K : Mesh) {p q r : R3} (third : r ∈ thirds K p q)
    {s : Finset R3} (hs : s ∈ K.faces) (out : r ∉ s) {u t : ℝ}
    (hu : u ∈ Icc 0 1) (ht : t ∈ Ioc 0 1) : leaf p q r u t ∉ convexHull ℝ (s : Set R3) := by
  intro inside
  have rIn := mem_of_contraction third.2.2 hs (leaf_mem p q r hu (t := 0) (by simp) |>
    (by simpa [leaf] using ·)) (subset_convexHull ℝ _ (by simp)) ht inside
  have hv : {r} ∈ K.faces := K.down_closed third.2.2 (by simp) (by simp)
  exact out ((K.vertex_mem_convexHull_iff hv hs).mp rIn)

theorem third_accumulates (K : Mesh) {p q r : R3} (third : r ∈ thirds K p q)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {A B : Finset R3} (hA : A ∈ K.faces) (hB : B ∈ K.faces)
    (rA : r ∉ A) (rB : r ∉ B) :
    ∃ᶠ y in 𝓝 (lineMap p q t), y ∈ K.space ∧
      y ∉ convexHull ℝ (A : Set R3) ∪ convexHull ℝ (B : Set R3) := by
  intro h
  let x := lineMap p q t
  let F := convexHull ℝ (A : Set R3) ∪ convexHull ℝ (B : Set R3)
  have c : Continuous (leaf p q r t) := (lineMap (k := ℝ) x r).continuous_of_finiteDimensional
  have hx : leaf p q r t 0 = x := lineMap_apply_zero ..
  have lim : Tendsto (leaf p q r t) (𝓝 0) (𝓝 x) := hx ▸ c.tendsto 0
  have near : ∀ᶠ v in 𝓝 (0:ℝ), ¬ (leaf p q r t v ∈ K.space ∧ leaf p q r t v ∉ F) := lim.eventually h
  obtain ⟨v,hv,avoid,small⟩ := (near.and (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).exists_gt
  exact avoid ⟨K.convexHull_subset_space third.2.2 (leaf_mem _ _ _ (Ioo_subset_Icc_self ht) ⟨hv.le,small.le⟩),
    fun mem => Or.elim mem (leaf_not_in K third hA rA (Ioo_subset_Icc_self ht) ⟨hv,small.le⟩)
      (leaf_not_in K third hB rB (Ioo_subset_Icc_self ht) ⟨hv,small.le⟩)⟩

/-- Two distinct triangles at an edge supply an embedded open planar disk
inside their union, with any prescribed interior edge point in the image. -/
theorem disk_of_two_thirds (K : Mesh) {p q r s : R3} (hpq : p ≠ q)
    (hr : r ∈ thirds K p q) (hs : s ∈ thirds K p q) (diff : r ≠ s)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ (f : EdgePlane → R3) (U : Set EdgePlane) (z : EdgePlane),
      Continuous f ∧ IsOpen U ∧ InjOn f U ∧ z ∈ U ∧ f z = lineMap p q u ∧
      f '' U ⊆ pageTriangle p q r ∪ pageTriangle p q s := by
  classical
  let f (z : EdgePlane) := if 0 ≤ z.2 then leaf p q r z.1 z.2 else leaf p q s z.1 (-z.2)
  let U : Set EdgePlane := Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
  have c : Continuous f := continuous_if_le continuous_const continuous_snd (leaf_continuous p q r).continuousOn
    ((leaf_continuous p q s).comp (continuous_fst.prodMk continuous_snd.neg)).continuousOn
    (fun z hz => by simp [hz.symm,leaf])
  have leafInj (w : R3) (hw : w ∈ thirds K p q) {a b t v : ℝ} (ht : t < 1)
      (eq : leaf p q w a t = leaf p q w b v) : a = b ∧ t = v := by
    obtain ⟨B,iB,ind,span⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep hw.2.2)
    let bse : AffineBasis B ℝ R3 := ⟨Subtype.val,ind,by rwa [Subtype.range_coe]⟩
    let W : B := ⟨w,iB (by simp)⟩
    let P : B := ⟨p,iB (by simp)⟩
    let Q : B := ⟨q,iB (by simp)⟩
    let L := bse.coord W
    have atp : L p = 0 := bse.coord_apply_ne (i := W) (j := P) (fun h => hw.1 (congrArg Subtype.val h))
    have atq : L q = 0 := bse.coord_apply_ne (i := W) (j := Q) (fun h => hw.2.1 (congrArg Subtype.val h))
    have atw : L w = 1 := bse.coord_apply_eq W
    have coord (i j : ℝ) : L (leaf p q w i j) = j := by
      simp only [leaf,apply_lineMap,atp,atq,atw,lineMap_same_apply]
      simp [lineMap_apply_module]
    have tv := (coord a t).symm.trans ((congrArg L eq).trans (coord b v))
    subst v
    unfold leaf at eq
    simp only [lineMap_apply_module (lineMap p q a) w t,lineMap_apply_module (lineMap p q b) w t,
      add_left_inj] at eq
    exact ⟨lineMap_injective ℝ hpq (smul_right_injective _ (sub_ne_zero.mpr ht.ne') eq),rfl⟩
  have mixed {a b : EdgePlane} (ha : a ∈ U) (hb : b ∈ U) (ap : 0 ≤ a.2) (bn : b.2 < 0)
      (eq : leaf p q r a.1 a.2 = leaf p q s b.1 (-b.2)) : False := by
    apply leaf_not_in K hs hr.2.2 (by simp [hs.1,hs.2.1,diff.symm])
      (Ioo_subset_Icc_self hb.1) (show -b.2 ∈ Ioc 0 1 from ⟨neg_pos.mpr bn,by linarith [hb.2.1]⟩)
    exact eq ▸ leaf_mem p q r (Ioo_subset_Icc_self ha.1) ⟨ap,ha.2.2.le⟩
  refine ⟨f,U,(u,0),c,isOpen_Ioo.prod isOpen_Ioo,?_,⟨hu,by norm_num⟩,by simp [f,leaf],?_⟩
  · intro a ha b hb eq
    dsimp only [f] at eq
    split_ifs at eq with ap bp bp
    · obtain ⟨e₁,e₂⟩ := leafInj r hr ha.2.2 eq
      exact Prod.ext e₁ e₂
    · exact (mixed ha hb ap (lt_of_not_ge bp) eq).elim
    · exact (mixed hb ha bp (lt_of_not_ge ap) eq.symm).elim
    · obtain ⟨e₁,e₂⟩ := leafInj s hs (show -a.2 < 1 from by linarith [ha.2.1]) eq
      exact Prod.ext e₁ (neg_injective e₂)
  · rintro _ ⟨z,hz,rfl⟩
    dsimp only [f]
    split_ifs with pos
    · exact Or.inl (leaf_mem _ _ _ (Ioo_subset_Icc_self hz.1) ⟨pos,hz.2.2.le⟩)
    · exact Or.inr (leaf_mem _ _ _ (Ioo_subset_Icc_self hz.1) ⟨by linarith,by linarith [hz.2.1]⟩)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
