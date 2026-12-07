-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SimplexAttachments.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FaceCompression

open Set Filter Topology LeanEval.KnotTheory
open scoped NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

noncomputable def simplexFace (b : AffineBasis (Fin 4) ℝ R3) (J : Finset (Fin 4)) : Set R3 :=
  convexHull ℝ (b '' (J : Set (Fin 4)))

noncomputable def attachingFacets (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4)) : Set R3 :=
  ⋃ i ∈ I, simplexFace b (J.erase i)

theorem mem_simplexFace_iff (b : AffineBasis (Fin 4) ℝ R3) (J : Finset (Fin 4)) (x : R3) :
    x ∈ simplexFace b J ↔ (∀ i, 0 ≤ b.coord i x) ∧ (∀ i ∉ J, b.coord i x = 0) := by
  classical
  constructor
  · intro hx
    have hfull : x ∈ convexHull ℝ (range b) := convexHull_mono (image_subset_range _ _) hx
    refine ⟨(congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hfull,fun i hi => ?_⟩
    have sub : b '' (J : Set (Fin 4)) ⊆ b.coord i ⁻¹' {0} := by
      rintro _ ⟨j,hj,rfl⟩
      exact b.coord_apply_ne (fun h => hi (h ▸ hj))
    exact convexHull_min sub (Convex.affine_preimage _ (convex_singleton _)) hx
  · rintro ⟨hn,hz⟩
    let w i := b.coord i x
    have hs : J.sum w = 1 := (Finset.sum_subset (Finset.subset_univ J) (fun i _ => hz i)).trans
      (b.sum_coord_apply_eq_one x)
    have hcomb : ∑ i ∈ J, w i • b i = x :=
      (Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [w,hz i hi])).trans
        (b.linear_combination_coord_eq_self x)
    have hm := J.centerMass_mem_convexHull (fun i _ => hn i) (hs ▸ zero_lt_one)
      (fun i hi => mem_image_of_mem b (show i ∈ (J:Set (Fin 4)) from hi))
    rwa [J.centerMass_eq_of_sum_1 b hs,hcomb] at hm

theorem mem_attachingFacets_iff (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4)) {x : R3}
    (hx : x ∈ simplexFace b J) : x ∈ attachingFacets b J I ↔ ∃ i ∈ I, b.coord i x = 0 := by
  obtain ⟨hn,hz⟩ := (mem_simplexFace_iff ..).mp hx
  constructor
  · intro h
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp h
    exact ⟨i,hi,((mem_simplexFace_iff ..).mp hs).2 i (by simp)⟩
  · rintro ⟨i,hi,he⟩
    refine mem_iUnion₂.mpr ⟨i,hi,(mem_simplexFace_iff ..).mpr ⟨hn,fun j hj => ?_⟩⟩
    rcases eq_or_ne j i with rfl | hji
    · exact he
    · exact hz j (fun h => hj (Finset.mem_erase.mpr ⟨hji,h⟩))

/-- Compress a simplex (of any positive dimension up to three) toward any nonempty
proper union of its facets. The support can avoid the entire attaching subcomplex. -/
theorem compress_simplex_to_facets (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4))
    (hI : I.Nonempty) (hIJ : I ⊆ J) (hproper : (J \ I).Nonempty)
    {U O : Set R3} (ho : IsOpen U) (hO : IsOpen O) (hbase : attachingFacets b J I ⊆ O)
    (hmove : simplexFace b J \ attachingFacets b J I ⊆ U) :
    ∃ (u : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn u id Kᶜ ∧
      Formulas u ∧ MapsTo u (simplexFace b J) (simplexFace b J ∩ O) := by
  classical
  obtain ⟨j,hj⟩ := hproper
  obtain ⟨hjJ,hjI⟩ := Finset.mem_sdiff.mp hj
  let T (x : R3) := I.inf' hI fun i => b.coord i x
  have minPt (x : R3) : ∃ i ∈ I, T x = b.coord i x := Finset.exists_mem_eq_inf' hI _
  have low (x : R3) {i : Fin 4} (hi : i ∈ I) : T x ≤ b.coord i x := Finset.inf'_le _ hi
  let v i := LinearMap.toContinuousLinearMap (b.coord i).linear
  let M := I.sup fun i => ‖v i‖₊
  have hLip : LipschitzWith M T := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    obtain ⟨i,hi,he⟩ := minPt y
    have lip : LipschitzWith ‖v i‖₊ (b.coord i) := by
      apply LipschitzWith.of_dist_le_mul
      intro a c
      have e : (v i) (a-c) = b.coord i a - b.coord i c := (b.coord i).linear_apply_vsub a c
      simpa only [dist_eq_norm, ← e, coe_nnNorm] using (v i).le_opNorm (a-c)
    exact he ▸ (low x hi).trans ((lip.weaken (Finset.le_sup (f := fun i => ‖v i‖₊) hi)).le_add_mul x y)
  have hPL : Formulas T := ⟨I.image b.coord,fun x => by
    obtain ⟨i,hi,he⟩ := minPt x
    exact ⟨_,Finset.mem_image_of_mem _ hi,he⟩⟩
  let d := ∑ i ∈ I, (b i - b j)
  have hd (m : Fin 4) : (b.coord m).linear d =
      (if m ∈ I then (1:ℝ) else 0) - (if m = j then (I.card:ℝ) else 0) := by
    calc
      _ = ∑ i ∈ I, (b.coord m).linear (b i - b j) := map_sum _ _ _
      _ = ∑ i ∈ I, (b.coord m (b i) - b.coord m (b j)) := Finset.sum_congr rfl
        (fun i _ => (b.coord m).linear_apply_vsub (b i) (b j))
      _ = _ := by
        simp only [b.coord_apply,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_const,nsmul_eq_mul]
        split_ifs <;> simp
  have coord (x : R3) (r : ℝ) (m : Fin 4) :
      b.coord m (x + r • d) = b.coord m x + r * (b.coord m).linear d := by
    rw [add_comm,← vadd_eq_add,AffineMap.map_vadd,map_smul,vadd_eq_add,smul_eq_mul,add_comm]
  have shift (x : R3) (r : ℝ) : T (x + r • d) = T x + r := by
    have e i (hi : i ∈ I) : b.coord i (x + r • d) = b.coord i x + r := by
      rw [coord,hd,ite_eq_left hi,ite_eq_right (fun (he : i = j) => hjI (he ▸ hi))]
      ring
    obtain ⟨i,hi,he⟩ := minPt x
    obtain ⟨m,hm,hm'⟩ := minPt (x+r • d)
    exact le_antisymm ((low _ hi).trans_eq ((e i hi).trans (congrArg (· + r) he.symm)))
      ((add_le_add_left (low x hm) r).trans_eq ((e m hm).symm.trans hm'.symm))
  have level (x : R3) (hx : x ∈ simplexFace b J) : T x ∈ Icc 0 1 := by
    have hn := ((mem_simplexFace_iff ..).mp hx).1
    obtain ⟨i,hi,he⟩ := minPt x
    exact ⟨he ▸ hn i,he ▸ (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i)).trans_eq
      (b.sum_coord_apply_eq_one x)⟩
  have foot (x : R3) (hx : x ∈ simplexFace b J) : x - (T x) • d ∈ simplexFace b J := by
    obtain ⟨hn,hz⟩ := (mem_simplexFace_iff ..).mp hx
    rw [sub_eq_add_neg,← neg_smul]
    apply (mem_simplexFace_iff ..).mpr
    constructor
    · intro i
      rw [coord,hd]
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi,ite_eq_right (fun (he : i = j) => hjI (he ▸ hi))]
        linarith [low x hi]
      · rw [ite_eq_right hi]
        split_ifs <;> nlinarith [hn i,mul_nonneg (level x hx).1 (Nat.cast_nonneg I.card : 0 ≤ (I.card:ℝ))]
    · intro i hi
      rw [coord,hd,ite_eq_right (fun hm => hi (hIJ hm)),ite_eq_right (fun (he : i = j) => hi (he ▸ hjJ)),hz i hi]
      ring
  apply compress_face_neighborhood ((J.finite_toSet.image b).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ho hO T hLip hPL d shift level foot
  · intro x hx he
    obtain ⟨i,hi,hm⟩ := minPt x
    exact hbase ((mem_attachingFacets_iff b J I hx).mpr ⟨i,hi,hm.symm.trans he⟩)
  · intro x hx hp
    apply hmove ⟨hx,?_⟩
    intro he
    obtain ⟨i,hi,hm⟩ := (mem_attachingFacets_iff b J I hx).mp he
    exact (hp.trans_le (low x hi)).ne hm.symm

/-- Straighten across an attached simplex while preserving all germs on an old
closed set. In dimension two the attaching portion can be either one or two
edges of the triangle. -/
theorem straighten_simplex_attachment (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4))
    (hI : I.Nonempty) (hIJ : I ⊆ J) (hproper : (J \ I).Nonempty)
    (h : R3 ≃ₜ R3) {U G : Set R3} (ho : IsOpen U) (hc : IsClosed G)
    (hcontact : simplexFace b J ∩ G ⊆ attachingFacets b J I)
    (hin : simplexFace b J \ G ⊆ U) (hPL : ∀ x ∈ attachingFacets b J I, HasAffineFormulasAt h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U \ G ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ simplexFace b J, HasAffineFormulasAt g x := by
  have hmove : simplexFace b J \ attachingFacets b J I ⊆ U \ G := by
    intro x hx
    have hn : x ∉ G := fun hm => hx.2 (hcontact ⟨hx.1,hm⟩)
    exact ⟨hin ⟨hx.1,hn⟩,hn⟩
  obtain ⟨v,K,hK,hKU,hfix,⟨F,hF⟩,hmap⟩ := compress_simplex_to_facets b J I hI hIJ hproper
    (ho.sdiff hc) (isOpen_affine_locus h) hPL hmove
  refine ⟨v.trans h,K,hK,hKU,fun x hx => congrArg h (hfix hx),fun x hx => ?_⟩
  exact ((hmap hx).2 : HasAffineFormulasAt h (v x)).comp
    ⟨F,Filter.Eventually.of_forall hF⟩ v.continuous.continuousAt

/-- A finite sequence of simplex attachments along nonempty proper unions
of facets. The construction also allows components of different dimensions. -/
inductive SimplexAttachments (U G : Set R3) : Set R3 → Prop
  | start : SimplexAttachments U G G
  | attach {S : Set R3} (prior : SimplexAttachments U G S)
      (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4))
      (nonemptyFaces : I.Nonempty) (contained : I ⊆ J) (proper : (J \ I).Nonempty)
      (contact : simplexFace b J ∩ S = attachingFacets b J I)
      (inside : simplexFace b J \ S ⊆ U) : SimplexAttachments U G (S ∪ simplexFace b J)

theorem SimplexAttachments.straighten {U G S : Set R3} (steps : SimplexAttachments U G S)
    (ho : IsOpen U) (hc : IsClosed G) (h : R3 ≃ₜ R3) (hOld : ∀ x ∈ G, HasAffineFormulasAt h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U \ G ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ S, HasAffineFormulasAt g x := by
  suffices IsClosed S ∧ G ⊆ S ∧ ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧
      K ⊆ U \ G ∧ EqOn g h Kᶜ ∧ ∀ x ∈ S, HasAffineFormulasAt g x from this.2.2
  induction steps with
  | start => exact ⟨hc,Subset.rfl,h,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,hOld⟩
  | @attach S _ b J I hI hIJ proper contact inside ih =>
    obtain ⟨hS,hGS,f,L,hL,hLU,hf,hPL⟩ := ih
    obtain ⟨g,K,hK,hKU,hg,hnew⟩ := straighten_simplex_attachment b J I hI hIJ proper f ho
      hS contact.subset inside (fun x hx => hPL x (contact ▸ hx).2)
    have hcl : IsClosed (simplexFace b J) := ((J.finite_toSet.image b).isCompact_convexHull ℝ).isClosed
    refine ⟨hS.union hcl,hGS.trans subset_union_left,g,L ∪ K,hL.union hK,
      union_subset hLU (fun x hx => ⟨(hKU hx).1,fun hy => (hKU hx).2 (hGS hy)⟩),
      fun x hx => (hg (fun hy => hx (Or.inr hy))).trans (hf (fun hy => hx (Or.inl hy))),?_⟩
    intro x hx
    rcases hx with hx | hx
    · have hout : x ∉ K := fun hk => (hKU hk).2 hx
      exact (hPL x hx).congr (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hout)
        fun y hy => (hg hy).symm)
    · exact hnew x hx

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
