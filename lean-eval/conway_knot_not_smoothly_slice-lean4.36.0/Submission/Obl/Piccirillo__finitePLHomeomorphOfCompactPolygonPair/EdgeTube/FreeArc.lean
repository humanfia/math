-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FreeArc.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.KinkRemoval
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolygonalPieces

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolygonalArcs

private theorem arc_subdivision {f : ℝ → R3} {a b : ℝ} (hab : a < b)
    (cf : Continuous f) (F : Formulas f) :
    ∃ (n : ℕ) (_ : 0 < n) (k : ℕ → ℝ), k 0 = a ∧ k n = b ∧ Monotone k ∧
      ∀ m < n, k m < k (m+1) ∧
        ∃ A : ℝ →ᵃ[ℝ] R3, EqOn f A (Icc (k m) (k (m+1))) := by
  classical
  obtain ⟨T,hT⟩ := F
  let coeff (A : ℝ →ᵃ[ℝ] R3) := (A 0,A.linear 1)
  have pieces : Pieces a b f := by
    refine ⟨T.image coeff,fun t _ => ?_⟩
    obtain ⟨A,hA,eq⟩ := hT t
    refine ⟨coeff A,Finset.mem_image_of_mem _ hA,eq.trans ?_⟩
    have sc : A.linear t = t • A.linear 1 := by
      simpa only [smul_eq_mul,mul_one] using A.linear.map_smul t (1:ℝ)
    simpa only [coeff,formula,vadd_eq_add,add_zero,sc,add_comm _ (A 0)] using A.map_vadd (0 : ℝ) t
  obtain ⟨n,hn,T,first,last,parts⟩ := subdivision hab f cf pieces
  let idx (m : ℕ) : Fin (n+1) := ⟨min m n,by omega⟩
  let k (m : ℕ) := T (idx m)
  have mono : Monotone k := fun i j h => T.monotone (show min i n ≤ min j n from min_le_min_right _ h)
  refine ⟨n,hn,k,by simpa [k,idx] using first,?_,mono,?_⟩
  · have e : idx n = Fin.last n := Fin.ext (by simp [idx])
    exact (congrArg T e).trans last
  intro m hm
  let i : Fin n := ⟨m,hm⟩
  have left : idx m = i.castSucc := Fin.ext (min_eq_left hm.le)
  have right : idx (m+1) = i.succ := Fin.ext (min_eq_left hm)
  obtain ⟨c,hc⟩ := parts i
  refine ⟨T.strictMono (show idx m < idx (m+1) by rw [left,right]; exact i.castSucc_lt_succ),
    AffineMap.lineMap c.1 (c.1+c.2),?_⟩
  intro t ht
  have hit : t ∈ Icc (T i.castSucc) (T i.succ) := by simpa only [k,left,right] using ht
  simpa only [formula,AffineMap.lineMap_apply_module',add_sub_cancel_left,add_comm _ c.1] using hc hit

/-- A simple polygonal interval can be straightened as a set by a global PL
homeomorphism taking its endpoints to the corresponding ends of its first edge. -/
theorem straighten_free_polygonal_arc {f : ℝ → R3} {a b : ℝ} (hab : a < b)
    (cf : Continuous f) (F : Formulas f) (inj : InjOn f (Icc a b)) :
    ∃ (q : R3) (G : R3 ≃ₜ R3), f a ≠ q ∧ AffineCharts G ∧ G (f a) = f a ∧
      G (f b) = q ∧ G '' (f '' Icc a b) = segment ℝ (f a) q := by
  classical
  obtain ⟨n,hn,k,first,last,mono,parts⟩ := arc_subdivision hab cf F
  let K (m : ℕ) := f '' Icc a (k m)
  have lower (m : ℕ) : a ≤ k m := first ▸ mono (Nat.zero_le m)
  have upper {m : ℕ} (hm : m ≤ n) : k m ≤ b := last ▸ mono hm
  have step {m : ℕ} (hm : m < n) :
      f (k m) ≠ f (k (m+1)) ∧
      K (m+1) = K m ∪ segment ℝ (f (k m)) (f (k (m+1))) ∧
      ClearEdge (K m) (f (k m)) (f (k (m+1))-f (k m)) := by
    obtain ⟨lt,A,hA⟩ := parts m hm
    have s := hA (left_mem_Icc.mpr lt.le)
    have z := hA (right_mem_Icc.mpr lt.le)
    have img : f '' Icc (k m) (k (m+1)) = segment ℝ (f (k m)) (f (k (m+1))) := by
      rw [hA.image_eq,← segment_eq_Icc lt.le,image_segment,← s,← z]
    refine ⟨fun e => lt.ne (inj ⟨lower _,upper hm.le⟩ ⟨lower _,upper hm⟩ e),?_,?_⟩
    · change f '' Icc a (k (m+1)) = f '' Icc a (k m) ∪ _
      rw [← img,← image_union,Icc_union_Icc_eq_Icc (lower m) lt.le]
    · rintro u hu ⟨x,hx,hit⟩
      let y := AffineMap.lineMap (k m) (k (m+1)) u
      have ym : y ∈ Icc (k m) (k (m+1)) := (segment_eq_Icc lt.le) ▸
        lineMap_mem_segment ℝ _ _ ⟨hu.1.le,hu.2⟩
      have strict : k m < y := by
        dsimp [y,AffineMap.lineMap_apply_module']
        simpa only [smul_eq_mul,lt_add_iff_pos_left] using
          (show 0 < u*(k (m+1)-k m) from mul_pos hu.1 (sub_pos.mpr lt))
      have he : f y = f (k m) + u • (f (k (m+1))-f (k m)) := by
        rw [hA ym,s,z,AffineMap.apply_lineMap,AffineMap.lineMap_apply_module',add_comm]
      have xy : x = y := inj ⟨hx.1,hx.2.trans (upper hm.le)⟩
        ⟨(lower _).trans ym.1,ym.2.trans (upper hm)⟩ (hit.trans he.symm)
      exact strict.not_ge (xy ▸ hx.2)
  have base : K 0 = {f a} := by simp [K,first]
  have cut (m : ℕ) (hm : m ≤ n) : HasCutPlanes (K m) := by
    induction m with
    | zero => simpa [base] using segment_cut_planes (f a) (f a)
    | succ m ih =>
      rw [(step (show m < n by omega)).2.1]
      exact (ih (by omega)).union (segment_cut_planes _ _)
  let q := f (k 1)
  have one := step hn
  have oneEdge : K 1 = segment ℝ (f a) q := by
    rw [one.2.1,base,first]
    exact union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ..))
  have shorten (m : ℕ) (hm : m+1 ≤ n) :
      ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ G (f a) = f a ∧ G (f (k (m+1))) = q ∧
        G '' K (m+1) = segment ℝ (f a) q := by
    induction m with
    | zero =>
      exact ⟨Homeomorph.refl _,AffineCharts.refl, rfl,rfl,(image_id _).trans oneEdge⟩
    | succ m ih =>
      obtain ⟨H,cH,sH,eH,iH⟩ := ih (by omega)
      have e₁ := step (show m < n by omega)
      have e₂ := step (show m+1 < n by omega)
      obtain ⟨G,cG,sG,_,eG,iG⟩ := shorten_polygonal_tip (isCompact_Icc.image cf) (cut m (by omega))
        (f (k m)) (f (k (m+1))) (f (k (m+1+1))) e₁.1 e₂.1 e₁.2.2 (e₁.2.1 ▸ e₂.2.2)
      refine ⟨G.trans H,cG.trans cH,(congrArg H (sG (mem_image_of_mem f (left_mem_Icc.mpr (lower m))))).trans sH,
        (congrArg H eG).trans eH,?_⟩
      calc
        (H ∘ G) '' K (m+1+1) = H '' (G '' K (m+1+1)) := (image_image (fun x => H x) (fun x => G x) (K (m+1+1))).symm
        _ = _ := by rw [e₂.2.1,e₁.2.1,iG,← e₁.2.1,iH]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨G,cG,sG,eG,iG⟩ := shorten m le_rfl
  exact ⟨q,G,by simpa only [first] using one.1,cG,sG,by simpa only [last] using eG,
    by simpa only [K,last] using iG⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
