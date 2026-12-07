-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PuncturedTetrahedron.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TriangleUnfolding
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereMesh

/-! A single piecewise affine planar chart around any proper compact
subset of the surface of a tetrahedron. -/

noncomputable section
open Set Filter Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

/-- Coordinates from a relatively open part of an embedded surface to an
open set of the plane. Both coordinate functions have ambient finite
affine formulas. -/
structure SurfacePatch (S : Set R3) extends PartialEquiv R3 DiskPlane where
  source_open : ∃ W : Set R3, IsOpen W ∧ source = S ∩ W
  target_open : IsOpen target
  continuous_forward : Continuous toFun
  continuous_backward : Continuous invFun
  forward_formulas : Formulas toFun
  backward_formulas : Formulas invFun

private theorem coord_sum (B : AffineBasis (Fin 4) ℝ R3) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1)
    (i : Fin 4) : B.coord i (∑ j, w j • B j) = w i := by
  rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hw]
  exact B.coord_apply_combination_of_mem (Finset.mem_univ _) hw

/-- Move a missing point into the relative interior of one facet, then
number that facet opposite vertex zero. -/
private theorem face_puncture (B : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hK : IsClosed K) (hproper : ¬ frontier (solid B) ⊆ K) :
    ∃ (b : AffineBasis (Fin 4) ℝ R3) (c : R3), solid b = solid B ∧ c ∉ K ∧
      b.coord 0 c = 0 ∧ ∀ i : Fin 4, i ≠ 0 → 0 < b.coord i c := by
  obtain ⟨x,hx,hout⟩ := not_subset.mp hproper
  obtain ⟨hpos,i,hi⟩ := (tetrahedron_frontier B x).mp hx
  let e := Equiv.swap (0 : Fin 4) i
  let b := B.reindex e
  have hsolid : solid b = solid B := by
    change convexHull ℝ (range (B ∘ e.symm)) = _
    rw [e.symm.surjective.range_comp]
  have hx0 : b.coord 0 x = 0 := by simpa [b,e,B.coord_reindex] using hi
  have hxb (j : Fin 4) : 0 ≤ b.coord j x := by
    rw [show b.coord j = B.coord (e.symm j) from B.coord_reindex ..]
    exact hpos _
  let w : Fin 4 → ℝ := ![0,1/3,1/3,1/3]
  have hw : ∑ j, w j = 1 := by norm_num [w,Fin.sum_univ_four]
  let q := ∑ j, w j • b j
  have hq (j : Fin 4) : b.coord j q = w j := coord_sum b w hw j
  let line : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap x q
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), line s ∉ K := by
    apply (hK.isOpen_compl.preimage line.continuous_of_finiteDimensional).mem_nhds
    change line 0 ∉ K
    simpa [line] using hout
  obtain ⟨s,hs,ho,hs'⟩ := (hn.and (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))).exists_gt
  refine ⟨b,line s,hsolid,ho,?_,?_⟩
  · change b.coord 0 (AffineMap.lineMap x q s) = 0
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,hx0,hq]
    simp [w]
  · intro j hj
    rw [show line s = AffineMap.lineMap x q s from rfl, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring,hq]
    apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs'.le) (hxb j))
    apply mul_pos hs
    fin_cases j <;> norm_num [w] at *

private theorem room_of_cutoff {h t R : ℝ} (hR : R < 1) (ht : t ≤ R) (hh : h ≤ 1)
    (hzero : h = 0 ∨ t = 0) : 2*t ≤ ((1+2/(1-R))-1)*(1-h-t) := by
  have hd : 0 < 1-R := sub_pos.mpr hR
  rw [add_sub_cancel_left]
  rcases hzero with rfl|rfl
  · rw [sub_zero]
    have he : 2/(1-R)*(1-R) = 2 := div_mul_cancel₀ _ hd.ne'
    calc
      2*t ≤ 2 := by linarith
      _ = 2/(1-R)*(1-R) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hd.le)
  · simp only [mul_zero,sub_zero]
    exact mul_nonneg (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hd.le) (sub_nonneg.mpr hh)

private theorem depth_le_one (p : FaceMark) (z : ℝ × ℝ) : p.planeDepth z ≤ 1 := by
  let m := p.planeDepth z
  obtain ⟨h₁,h₂,h₃,-⟩ := (p.depth_eq_iff z.1 (z.2-z.1) (1-z.2) m).mp rfl
  have hsum := congrArg (m * ·) p.sum_eq
  change m ≤ 1
  nlinarith

private theorem facet_data (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ frontier (solid b)) :
    (∀ i, 0 ≤ b.coord i x) ∧ b.coord 0 x + b.coord 1 x + b.coord 2 x + b.coord 3 x = 1 ∧
    (b.coord 0 x = 0 ∨ b.coord 1 x = 0 ∨ b.coord 2 x = 0 ∨ b.coord 3 x = 0) := by
  obtain ⟨hp,i,hi⟩ := (tetrahedron_frontier b x).mp hx
  exact ⟨hp,by simpa only [Fin.sum_univ_four,add_assoc] using b.sum_coord_apply_eq_one x,
    by fin_cases i <;> tauto⟩

private def planeEquiv : (ℝ × ℝ) ≃L[ℝ] DiskPlane :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [DiskPlane,Module.finrank_prod])

private theorem facet_patch (b : AffineBasis (Fin 4) ℝ R3) (p : FaceMark) {R : ℝ}
    (hR0 : 0 < R) (hR : R < 1) :
    ∃ e : SurfacePatch (frontier (solid b)), Convex ℝ e.target ∧ e.source =
      frontier (solid b) ∩ {x | p.depth (b.coord 1 x) (b.coord 2 x) (b.coord 3 x) < R} := by
  let r (x : R3) := p.depth (b.coord 1 x) (b.coord 2 x) (b.coord 3 x)
  let k := 1+2/(1-R)
  have hk : 0 < k := by dsimp [k]; positivity
  let f (x : R3) := p.unfold k (b.coord 0 x) (b.coord 1 x) (b.coord 2 x) (b.coord 3 x)
  let g (z : ℝ × ℝ) := ∑ i, p.fold k z i • b i
  let O := frontier (solid b) ∩ {x | r x < R}
  let V := {z : ℝ × ℝ | -R < p.planeDepth z}
  have hv : Convex ℝ V := by
    let u : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
    let v : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
    let w := AffineMap.const ℝ (ℝ × ℝ) (1 : ℝ)
    have he : V = u ⁻¹' Ioi (-R*p.a) ∩ ((v-u) ⁻¹' Ioi (-R*p.b) ∩ (w-v) ⁻¹' Ioi (-R*p.c)) := by
      ext z
      simp [V,FaceMark.planeDepth,FaceMark.depth,lt_min_iff,lt_div_iff₀ p.ha,
        lt_div_iff₀ p.hb,lt_div_iff₀ p.hc,u,v,w]
    rw [he]
    exact ((convex_Ioi _).affine_preimage u).inter
      (((convex_Ioi _).affine_preimage (v-u)).inter ((convex_Ioi _).affine_preimage (w-v)))
  have hF (x : R3) (hx : x ∈ O) : f x ∈ V ∧ g (f x) = x := by
    obtain ⟨hp,hs,he⟩ := facet_data b hx.1
    have hz : b.coord 0 x = 0 ∨ r x = 0 := by
      rcases he with h|h|h|h
      · exact Or.inl h
      all_goals
        right
        apply (p.depth_eq_iff _ _ _ _).mpr
        simp only [zero_mul]
        exact ⟨hp _,hp _,hp _,by tauto⟩
    have hrx : r x < R := hx.2
    have hroom := room_of_cutoff hR hrx.le
      (show b.coord 0 x ≤ 1 by linarith [hp 1,hp 2,hp 3]) hz
    have hm := p.planeDepth_unfold hk (hp 0) (hp 1) (hp 2) (hp 3) hs he hroom
    have hfold := p.fold_unfold hk (hp 0) (hp 1) (hp 2) (hp 3) hs he hroom
    change p.planeDepth (f x) = b.coord 0 x - r x at hm
    refine ⟨by change -R < p.planeDepth (f x); linarith [hp 0],?_⟩
    have heta : ![b.coord 0 x,b.coord 1 x,b.coord 2 x,b.coord 3 x] = fun i => b.coord i x := by
      funext i; fin_cases i <;> rfl
    change ∑ i, p.fold k (f x) i • b i = x
    rw [show p.fold k (f x) = _ from hfold,heta,b.linear_combination_coord_eq_self]
  have hG (z : ℝ × ℝ) (hz : z ∈ V) : g z ∈ O ∧ f (g z) = z := by
    let m := p.planeDepth z
    have hm : -R < m := hz
    have hr : max 0 (-m) < R := max_lt hR0 (by linarith)
    have hzero : max 0 m = 0 ∨ max 0 (-m) = 0 := by
      rcases le_total m 0 with h|h
      · exact Or.inl (max_eq_left h)
      · exact Or.inr (max_eq_left (neg_nonpos.mpr h))
    obtain ⟨hp,hs,he,hd,hf⟩ := p.fold_spec hk z (room_of_cutoff hR hr.le
      (max_le (by norm_num) (depth_le_one p z)) hzero)
    have hcoord (i : Fin 4) : b.coord i (g z) = p.fold k z i := coord_sum b _ hs i
    refine ⟨⟨(tetrahedron_frontier b _).mpr ⟨fun i => hcoord i ▸ hp i,?_⟩,?_⟩,?_⟩
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,(hcoord i).trans hi⟩
    · change p.depth (b.coord 1 (g z)) (b.coord 2 (g z)) (b.coord 3 (g z)) < R
      simpa only [hcoord,hd] using hr
    · simpa only [f,hcoord] using hf
  have hcont (i : Fin 4) : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
  have hcf : Continuous f := p.continuous_unfold k (hcont 0) (hcont 1) (hcont 2) (hcont 3)
  have hcg : Continuous g := continuous_finsetSum _ fun i _ => (p.continuous_fold k i).smul continuous_const
  have hfg (i : Fin 4) : Formulas (fun z => p.fold k z i • b i) :=
    (Formulas.affine (LinearMap.toSpanSingleton ℝ R3 (b i)).toAffineMap).comp (p.fold_formulas k i)
  have hgg : Formulas g := by
    simp only [g,Fin.sum_univ_four]
    exact (((hfg 0).add (hfg 1)).add (hfg 2)).add (hfg 3)
  let L := planeEquiv
  refine ⟨{
    toFun := L ∘ f
    invFun := g ∘ L.symm
    source := O
    target := L.symm ⁻¹' V
    map_source' := fun {x} hx => by change L.symm (L (f x)) ∈ V; simpa using (hF x hx).1
    map_target' := fun {_} hz => (hG _ hz).1
    left_inv' := fun {x} hx => by change g (L.symm (L (f x))) = x; simpa using (hF x hx).2
    right_inv' := fun {z} hz => by change L (f (g (L.symm z))) = z; rw [(hG _ hz).2,L.apply_symm_apply]
    source_open := ⟨_,isOpen_lt
      (((hcont 1).div_const p.a).min (((hcont 2).div_const p.b).min ((hcont 3).div_const p.c)))
      continuous_const,rfl⟩
    target_open := (isOpen_lt continuous_const (show Continuous p.planeDepth by
      unfold FaceMark.planeDepth FaceMark.depth; fun_prop)).preimage L.symm.continuous
    continuous_forward := L.continuous.comp hcf
    continuous_backward := hcg.comp L.symm.continuous
    forward_formulas := (Formulas.affine L.toLinearMap.toAffineMap).comp
      (p.unfold_formulas k (Formulas.affine _) (Formulas.affine _) (Formulas.affine _) (Formulas.affine _))
    backward_formulas := hgg.comp (Formulas.affine L.symm.toLinearMap.toAffineMap)
  },hv.linear_preimage L.symm.toLinearMap,rfl⟩

/-- Every proper compact subset of a tetrahedral sphere is contained in
one relatively open finite piecewise affine chart to the plane. -/
theorem tetrahedron_convex_patch (B : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hc : IsCompact K) (hsub : K ⊆ frontier (solid B)) (hproper : ¬ frontier (solid B) ⊆ K) :
    ∃ e : SurfacePatch (frontier (solid B)), K ⊆ e.source ∧ Convex ℝ e.target := by
  obtain ⟨b,c,hb,hcK,hz,hpos⟩ := face_puncture B hc.isClosed hproper
  have hfront : K ⊆ frontier (solid b) := hb ▸ hsub
  let p : FaceMark := ⟨b.coord 1 c,b.coord 2 c,b.coord 3 c,hpos _ (by decide),
    hpos _ (by decide),hpos _ (by decide),by simpa only [Fin.sum_univ_four,hz,zero_add,add_assoc] using b.sum_coord_apply_eq_one c⟩
  let r (x : R3) := p.depth (b.coord 1 x) (b.coord 2 x) (b.coord 3 x)
  have hl (x : R3) (hx : x ∈ K) : r x < 1 := by
    by_contra! he
    obtain ⟨ha,hb',hc',-⟩ := (p.depth_eq_iff _ _ _ (r x)).mp rfl
    have h₁ : p.a ≤ b.coord 1 x := (le_mul_of_one_le_left p.ha.le he).trans ha
    have h₂ : p.b ≤ b.coord 2 x := (le_mul_of_one_le_left p.hb.le he).trans hb'
    have h₃ : p.c ≤ b.coord 3 x := (le_mul_of_one_le_left p.hc.le he).trans hc'
    obtain ⟨hxx,hs,-⟩ := facet_data b (hfront hx)
    have hsum := p.sum_eq
    have heq : x = c := by
      apply b.ext_elem
      intro i
      fin_cases i
      · change b.coord 0 x = b.coord 0 c
        rw [hz]
        linarith [hxx 0]
      · change b.coord 1 x = p.a
        linarith [hxx 0]
      · change b.coord 2 x = p.b
        linarith [hxx 0]
      · change b.coord 3 x = p.c
        linarith [hxx 0]
    exact hcK (heq ▸ hx)
  have hr : Continuous r := ((b.coord 1).continuous_of_finiteDimensional.div_const _).min
    (((b.coord 2).continuous_of_finiteDimensional.div_const _).min ((b.coord 3).continuous_of_finiteDimensional.div_const _))
  obtain ⟨R,hR0,hR,hKR⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ x ∈ K, r x < R := by
    rcases K.eq_empty_or_nonempty with e|ne
    · exact ⟨1/2,by norm_num,by norm_num,by simp [e]⟩
    obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ne hr.continuousOn
    obtain ⟨R,hlo,hhi⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num) (hl x hx))
    exact ⟨R,(le_max_left ..).trans_lt hlo,hhi,fun y hy => (hm hy).trans_lt ((le_max_right ..).trans_lt hlo)⟩
  obtain ⟨e,hv,he⟩ := facet_patch b p hR0 hR
  rw [← hb]
  exact ⟨e,fun x hx => he ▸ ⟨hfront hx,hKR x hx⟩,hv⟩

theorem tetrahedron_planar_patch (B : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hc : IsCompact K) (hsub : K ⊆ frontier (solid B)) (hproper : ¬ frontier (solid B) ⊆ K) :
    ∃ e : SurfacePatch (frontier (solid B)), K ⊆ e.source := by
  obtain ⟨e,hs,_⟩ := tetrahedron_convex_patch B hc hsub hproper
  exact ⟨e,hs⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
