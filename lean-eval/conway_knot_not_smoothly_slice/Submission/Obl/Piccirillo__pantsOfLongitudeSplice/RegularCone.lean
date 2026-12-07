import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Generic
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Geometry

/-! Every intersection of a generic polygonal cone with a disjoint edge is a proper piercing. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (disk_weights disk bary)

private theorem apex_mem_flat {D : AffineSubspace ℚ Point} {o a b x : Point}
    {g u v : ℚ} (hg : g ≠ 0) (hs : g+u+v = 1) (hx : x = g • o + u • a + v • b)
    (hm : x ∈ D) (ha : a ∈ D ∨ u = 0) (hb : b ∈ D ∨ v = 0) : o ∈ D := by
  have term (z : Point) (s : ℚ) (h : z ∈ D ∨ s = 0) : s • (z-x) ∈ D.direction := by
    rcases h with hz | rfl
    · exact D.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hz hm)
    · simp
  have hvec := D.direction.smul_mem (-g⁻¹) (D.direction.add_mem (term a u ha) (term b v hb))
  have hident : (-g⁻¹) • (u • (a-x) + v • (b-x)) = o-x := by
    apply smul_right_injective _ hg
    dsimp only
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hg, neg_one_smul]
    linear_combination (norm := module) hx + congrArg (fun t : ℚ => t • x) hs
  rw [hident] at hvec
  simpa using (AffineSubspace.vadd_mem_of_mem_direction hvec hm)

/-- The determinant in the piercing formula is nonzero if the four endpoints span
three-space and the line meets the plane at the specified barycentric coordinates. -/
private theorem transverse_det {o a b c d : Point} {u v t : ℚ}
    (H : affineSpan ℚ ({a,b,c,d} : Set Point) = ⊤)
    (h : c-o = u • (a-o) + v • (b-o) + t • (c-d)) :
    triple (a-o) (b-o) (c-d) ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℚ := ![a-o,b-o,c-d]
  let W := Submodule.span ℚ (range M.row)
  have hrow (i : Fin 3) : M.row i ∈ W := Submodule.subset_span (mem_range_self i)
  have ha : a-o ∈ W := hrow 0
  have hb : b-o ∈ W := hrow 1
  have hcd : c-d ∈ W := hrow 2
  have hc : c-o ∈ W := h ▸ W.add_mem (W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)) (W.smul_mem _ hcd)
  have hd : d-o ∈ W := by simpa using W.sub_mem hc hcd
  have inc : affineSpan ℚ ({a,b,c,d} : Set Point) ≤ AffineSubspace.mk' o W := by
    rw [affineSpan_le]
    exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  rw [H] at inc
  have full : W = ⊤ := by
    simpa [AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction (eq_top_iff.mpr inc)
  have sur : M.vecMul.Surjective := LinearMap.range_eq_top.mp ((range_vecMulLinear M).trans full)
  have hdet := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp (Matrix.vecMul_surjective_iff_isUnit.mp sur))
  convert hdet using 1
  rw [Matrix.det_fin_three]
  simp [M,triple]
  ring

/-- Cramer's rule reads the three parameters of a given transverse intersection. -/
theorem piercing_of_parameters {o a b c d : Point} {u v t : ℚ}
    (hD : triple (a-o) (b-o) (c-d) ≠ 0)
    (h : c-o = u • (a-o) + v • (b-o) + t • (c-d))
    (hu : 0 < u) (hv : 0 < v) (hs : u + v < 1) (ht : t ∈ Ioo 0 1) :
    piercing o (a,b) (c,d) = if triple (a-o) (b-o) (c-d) < 0 then 1 else -1 := by
  let A := a-o
  let B := b-o
  let C := c-d
  have hy : c-o = u • A + v • B + t • C := h
  have n₁ : triple (c-o) B C = u * triple A B C := by rw [hy]; simp [triple]; ring
  have n₂ : triple A (c-o) C = v * triple A B C := by rw [hy]; simp [triple]; ring
  have n₃ : triple A B (c-o) = t * triple A B C := by rw [hy]; simp [triple]; ring
  have hn : triple A B C ≠ 0 := hD
  dsimp [A,B,C] at n₁ n₂ n₃
  simp [piercing,n₁,n₂,n₃,hD,hu,hv,hs,ht.1,ht.2]

theorem Generic.piercing_or_disjoint {V : Finset Point} {o a b c d : Point}
    (ho : Generic V o) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hdis : Disjoint (segment ℚ a b) (segment ℚ c d)) :
    piercing o (a,b) (c,d) ≠ 0 ∨ Disjoint (disk o a b) (segment ℚ c d) := by
  classical
  rw [or_iff_not_imp_right]
  intro hn
  obtain ⟨x,hx,hseg⟩ := not_disjoint_iff.mp hn
  obtain ⟨g,u,v,hg,hu,hv,hs,he⟩ := disk_weights.mp hx
  change x = g • o + u • a + v • b at he
  have hg' : 0 < g := by
    apply lt_of_le_of_ne hg
    rintro rfl
    exact disjoint_left.mp hdis ⟨u,v,hu,hv,by linarith,by simpa using he.symm⟩ hseg
  have seg (D : AffineSubspace ℚ Point) (h₁ : c ∈ D) (h₂ : d ∈ D) : x ∈ D :=
    D.convex.segment_subset h₁ h₂ hseg
  have hu' : 0 < u := by
    apply lt_of_le_of_ne hu
    rintro rfl
    apply ho.avoid_three hb hc hd
    apply apex_mem_flat hg'.ne' hs he (seg _ (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))
      (Or.inr rfl) (Or.inl (mem_affineSpan _ (by simp)))
  have hv' : 0 < v := by
    apply lt_of_le_of_ne hv
    rintro rfl
    apply ho.avoid_three ha hc hd
    apply apex_mem_flat hg'.ne' hs he (seg _ (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))
      (Or.inl (mem_affineSpan _ (by simp))) (Or.inr rfl)
  have hxc (z : Point) (hz : z ∈ V) (hh : x = z) : False := by
    apply ho.avoid_three ha hb hz
    apply apex_mem_flat hg'.ne' hs he (hh ▸ mem_affineSpan _ (by simp))
      (Or.inl (mem_affineSpan _ (by simp))) (Or.inl (mem_affineSpan _ (by simp)))
  let F : Finset Point := {a,b,c,d}
  have hF : F ⊆ V := by simp [F,Finset.insert_subset_iff,ha,hb,hc,hd]
  have full : affineSpan ℚ ({a,b,c,d} : Set Point) = ⊤ := by
    have heq : (F : Set Point) = {a,b,c,d} := by simp [F]
    rw [← heq]
    apply ho F hF
    rw [heq]
    exact apex_mem_flat hg'.ne' hs he (seg _ (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))
      (Or.inl (mem_affineSpan _ (by simp))) (Or.inl (mem_affineSpan _ (by simp)))
  obtain ⟨t,ht,htx⟩ := segment_eq_image (𝕜 := ℚ) c d ▸ hseg
  have hti : t ∈ Ioo 0 1 := by
    constructor
    · apply lt_of_le_of_ne ht.1
      rintro rfl
      exact hxc c hc (by simpa using htx.symm)
    · apply lt_of_le_of_ne ht.2
      rintro rfl
      exact hxc d hd (by simpa using htx.symm)
  have eqn : c-o = u • (a-o) + v • (b-o) + t • (c-d) := by
    rw [show g = 1-u-v by linarith] at he
    linear_combination (norm := module) htx + he
  rw [piercing_of_parameters (transverse_det full eqn) eqn hu' hv' (by linarith) hti]
  split <;> decide

/-- The radial sides of neighboring cone triangles meet a filling triangle transversely.
The input vertex is outside the closed triangle. -/
theorem Generic.radial_piercing {V : Finset Point} {o a b c p : Point}
    (ho : Generic V o) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hp : p ∈ V)
    (hclear : p ∉ disk a b c) :
    piercing a (b,c) (o,p) ≠ 0 ∨ Disjoint (disk a b c) (segment ℚ o p) := by
  rw [or_iff_not_imp_right]
  intro hn
  obtain ⟨x,hx,hseg⟩ := not_disjoint_iff.mp hn
  obtain ⟨g,u,v,hg,hu,hv,hs,he⟩ := disk_weights.mp hx
  change x = g • a + u • b + v • c at he
  obtain ⟨t,ht,htx⟩ := segment_eq_image (𝕜 := ℚ) o p ▸ hseg
  change (1-t) • o + t • p = x at htx
  have ht' : t < 1 := by
    apply lt_of_le_of_ne ht.2
    rintro rfl
    exact hclear ((by simpa using htx : p = x) ▸ hx)
  have take_apex (D : AffineSubspace ℚ Point) (h₁ : x ∈ D) (h₂ : p ∈ D) : o ∈ D :=
    apex_mem_flat (b := p) (sub_pos.mpr ht').ne' (show (1-t)+t+0 = 1 by ring)
      (by simpa only [zero_smul,add_zero] using htx.symm) h₁ (Or.inl h₂) (Or.inr rfl)
  have whole (D : AffineSubspace ℚ Point) (h₁ : a ∈ D) (h₂ : b ∈ D) (h₃ : c ∈ D) : x ∈ D :=
    convexHull_min (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃))) D.convex hx
  have hti : 0 < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    exact ho.avoid_three ha hb hc ((by simpa using htx : o = x) ▸
      whole _ (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))
  have away (y z : Point) (hy : y ∈ V) (hz : z ∈ V) : x ∉ segment ℚ y z := by
    intro h
    apply ho.avoid_three hy hz hp
    exact take_apex _ ((AffineSubspace.convex _).segment_subset (mem_affineSpan _ (by simp))
      (mem_affineSpan _ (by simp)) h) (mem_affineSpan _ (by simp))
  have hg' : 0 < g := by
    apply lt_of_le_of_ne hg
    rintro rfl
    exact away b c hb hc ⟨u,v,hu,hv,by linarith,by simpa using he.symm⟩
  have hu' : 0 < u := by
    apply lt_of_le_of_ne hu
    rintro rfl
    exact away a c ha hc ⟨g,v,hg,hv,by linarith,by simpa using he.symm⟩
  have hv' : 0 < v := by
    apply lt_of_le_of_ne hv
    rintro rfl
    exact away a b ha hb ⟨g,u,hg,hu,by linarith,by simpa using he.symm⟩
  have H : affineSpan ℚ ({a,b,c,p} : Set Point) = ⊤ := by
    let F : Finset Point := {a,b,c,p}
    have heq : (F : Set Point) = {a,b,c,p} := by simp [F]
    rw [← heq]
    apply ho F (by simp [F,Finset.insert_subset_iff,ha,hb,hc,hp])
    rw [heq]
    exact take_apex _ (whole _ (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))
      (mem_affineSpan _ (by simp))) (mem_affineSpan _ (by simp))
  have full : affineSpan ℚ ({b,c,o,p} : Set Point) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← H,affineSpan_le]
    have ha' : a ∈ affineSpan ℚ ({b,c,o,p} : Set Point) :=
      apex_mem_flat hg'.ne' hs he
        ((AffineSubspace.convex _).segment_subset (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)) hseg)
        (Or.inl (mem_affineSpan _ (by simp))) (Or.inl (mem_affineSpan _ (by simp)))
    exact insert_subset ha' (insert_subset (mem_affineSpan _ (by simp))
      (insert_subset (mem_affineSpan _ (by simp)) (singleton_subset_iff.mpr (mem_affineSpan _ (by simp)))))
  have eqn : o-a = u • (b-a) + v • (c-a) + t • (o-p) := by
    rw [show g = 1-u-v by linarith] at he
    linear_combination (norm := module) htx + he
  rw [piercing_of_parameters (transverse_det full eqn) eqn hu' hv' (by linarith) ⟨hti,ht'⟩]
  split <;> decide

theorem edge_endpoints {p : Loop} {e : Edge} (he : e ∈ edges p) : e.1 ∈ p ∧ e.2 ∈ p := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ha,hb⟩ := List.of_mem_zip he
  exact ⟨ha,List.mem_rotate.mp hb⟩

theorem edge_nondegenerate {p : Loop} (hp : Simple p) {e : Edge} (he : e ∈ edges p) :
    e.1 ≠ e.2 := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
  intro h
  let j : Fin (edges p).length := ⟨i,hi⟩
  have heq := hp.2 j j 0 (1/2) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have eq := heq (by dsimp [j]; rw [h]; module)
  norm_num at eq

/-- The integer attached to a particular cone and to the two oriented vertex lists. -/
def coneCount (o : Point) (p q : Loop) : ℤ :=
  ((edges p).map fun e => ((edges q).map (piercing o e)).sum).sum

theorem Generic.balancedCone {V : Finset Point} {o : Point} {p q : Loop}
    (ho : Generic V o) (hpV : ∀ x ∈ p, x ∈ V) (hqV : ∀ x ∈ q, x ∈ V)
    (hp : Simple p) (hq : Simple q) (hdis : Disjoint (locus p) (locus q))
    (hn : coneCount o p q = 0) : BalancedCone p q := by
  refine ⟨hp,hq,hdis,o,?_,?_,hn⟩
  · intro e he
    obtain ⟨ha,hb⟩ := edge_endpoints he
    exact ho.face_independent (hpV _ ha) (hpV _ hb) (edge_nondegenerate hp he)
  · intro e he f hf
    obtain ⟨ha,hb⟩ := edge_endpoints he
    obtain ⟨hc,hd⟩ := edge_endpoints hf
    apply ho.piercing_or_disjoint (hpV _ ha) (hpV _ hb) (hqV _ hc) (hqV _ hd)
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp hdis ⟨e,he,hx⟩ ⟨f,hf,hy⟩

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
