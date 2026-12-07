import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapSweep

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function AffineMap Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc side)

noncomputable section

def axis (t : ℝ) : R3 := point 0 t 0
def innerMark (δ : ℝ) : ℝ := 1-δ/10
def outerMark (δ : ℝ) : ℝ := 1+δ/10
def cutBall (s : ℝ) : Set R3 := ball 0 1 ∩ {x | x 0 < s}
def cutClosed (s : ℝ) : Set R3 := closedBall 0 1 ∩ {x | x 0 ≤ s}

theorem cutBall_convex (s : ℝ) : Convex ℝ (cutBall s) :=
  (convex_ball ..).inter (convex_halfSpace_lt (EuclideanSpace.proj (0:Fin 3)).toLinearMap.isLinear s)

theorem norm_axis (t : ℝ) : ‖axis t‖ = |t| := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  change √(‖(0:ℝ)‖^2 + ‖t‖^2 + ‖(0:ℝ)‖^2) = |t|
  simp [Real.sqrt_sq_eq_abs]

theorem marks_order {δ : ℝ} (dp : 0 < δ) (small : δ ≤ 1/8) :
    0 < innerMark δ ∧ innerMark δ < 1 ∧ 1 < outerMark δ := by
  dsimp [innerMark,outerMark]
  exact ⟨by linarith,by linarith,by linarith⟩

namespace EndCap
variable {δ : ℝ} (E : EndCap δ)

def markTime (q : ℝ) : ℝ := (E.pole*q-E.far)/(E.level-E.far)
def ray (a b z : R3) (t : ℝ) : R3 := E.bend a b (lineMap (capTip b E.far) z t)
def head (a b : R3) : Set R3 := E.ray a b a '' Icc (E.markTime (innerMark δ)) 1
def tail (a b : R3) : Set R3 := E.ray a b a '' Icc 0 (E.markTime (outerMark δ))

theorem height_mark (dp : 0 < δ) (q : ℝ) : E.height (E.markTime q) = E.pole*q := by
  rw [markTime,height]; field_simp [sub_ne_zero.mpr (E.different dp)]; ring

theorem radial_mark (dp : 0 < δ) (q : ℝ) : E.pole*E.height (E.markTime q) = q := by
  rw [E.height_mark dp,← mul_assoc,E.sign_sq,one_mul]

theorem mark_times (dp : 0 < δ) :
    1/2 < E.markTime (outerMark δ) ∧ E.markTime (outerMark δ) < E.markTime (innerMark δ) ∧
      E.markTime (innerMark δ) < 4/5 := by
  have lt (s t : ℝ) (eq : E.pole*E.height t < E.pole*E.height s) : s < t :=
    lt_of_not_ge (fun le => eq.not_ge ((E.height_decreases dp).antitone le))
  refine ⟨lt _ _ ?_,lt _ _ ?_,lt _ _ ?_⟩
  · rw [E.radial_mark dp,E.height_radial]
    dsimp [outerMark]; linarith [E.near.1]
  · rw [E.radial_mark dp,E.radial_mark dp]
    dsimp [innerMark,outerMark]; linarith
  · rw [E.radial_mark dp,E.height_radial]
    dsimp [innerMark]; linarith [E.near.2]

theorem ray_height (a b z : R3) (zl : z 1 = E.level) (t : ℝ) : E.ray a b z t 1 = E.height t :=
  (ray_coord b z E.far t 1).trans (by rw [zl]; rfl)

theorem ray_one (dp : 0 < δ) (a b z : R3) (zl : z 1 = E.level) : E.ray a b z 1 = z := by
  rw [ray,lineMap_apply_one]; exact capShear_base a b (E.different dp) zl

theorem ray_zero (a b z : R3) : E.ray a b z 0 = E.bend a b (capTip b E.far) := by rw [ray,lineMap_apply_zero]

theorem ray_on_axis (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (order : a 0 < b 0) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) (4/5)) :
    E.ray a b a t = axis (E.height t) := by
  have eq := bent_inner_ray (E.different dp) al order (fun i hi => ⟨thin_transverse small aa i hi,thin_transverse small bb i hi⟩)
    (t := t) ⟨ht.1,by linarith [ht.2]⟩
  have zero : travel t = 0 := max_eq_left (by linarith [ht.2])
  simp only [ray,bend,eq,zero,zero_mul,axis,height]

theorem middle_parameters (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (order : a 0 < b 0) :
    E.ray a b a '' Icc (E.markTime (outerMark δ)) (E.markTime (innerMark δ)) =
      (fun t => axis (E.pole*t)) '' Icc (innerMark δ) (outerMark δ) := by
  obtain ⟨half,_,last⟩ := E.mark_times dp
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨E.pole*E.height t,⟨?_,?_⟩,?_⟩
    · rw [← E.radial_mark dp (innerMark δ)]
      exact (E.height_decreases dp).antitone ht.2
    · rw [← E.radial_mark dp (outerMark δ)]
      exact (E.height_decreases dp).antitone ht.1
    · change axis (E.pole*(E.pole*E.height t)) = _
      rw [← mul_assoc,E.sign_sq,one_mul]
      exact (E.ray_on_axis dp small aa bb al order ⟨half.le.trans ht.1,ht.2.trans last.le⟩).symm
  · rintro ⟨t,ht,rfl⟩
    have rev {q r : ℝ} (le : q ≤ r) : E.markTime r ≤ E.markTime q := by
      by_contra! lt
      have v := E.height_decreases dp lt
      change E.pole*E.height _ < E.pole*E.height _ at v
      rw [E.radial_mark dp,E.radial_mark dp] at v
      exact v.not_ge le
    have bounds : E.markTime t ∈ Icc (E.markTime (outerMark δ)) (E.markTime (innerMark δ)) := ⟨rev ht.2,rev ht.1⟩
    exact ⟨_,bounds,(E.ray_on_axis dp small aa bb al order ⟨half.le.trans bounds.1,bounds.2.trans last.le⟩).trans
      (congrArg axis (E.height_mark dp t))⟩

theorem subarc (h : R3 ≃ₜ R3) (dp : 0 < δ) {a b z : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (zz : z ∈ thinBox δ) (zl : z 1 = E.level) (order : a 0 < b 0)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ ball (axis E.pole) (4*δ), ∃ L ∈ F, h x = L x)
    {u v : ℝ} (uz : 0 ≤ u) (uv : u < v) (vo : v ≤ 1) :
    PolyArc (h (E.ray a b z u)) (h (E.ray a b z v)) (h '' (E.ray a b z '' Icc u v)) := by
  classical
  let tip := capTip b E.far
  let L := lineMap tip z (k := ℝ)
  let S := side tip z
  let f := h ∘ E.bend a b
  have sub : L '' Icc u v ⊆ S := by
    rw [show S = L '' Icc 0 1 from segment_eq_image_lineMap ..]
    exact image_mono (Icc_subset_Icc uz vo)
  have seg : L '' Icc u v = side (L u) (L v) := by
    rw [← segment_eq_Icc uv.le,← convexHull_pair,L.image_convexHull,image_pair,convexHull_pair]
  have neq : tip ≠ z := fun eq => E.different dp (zl.symm.trans (congrArg (fun x : R3 => x 1) eq.symm))
  have dif := (lineMap_injective ℝ neq).ne uv.ne
  obtain ⟨G,sg⟩ := capShear_formulas a b E.far E.level (capSlope a b)
  have cf : ContinuousOn f S := (h.continuous.comp (capShear_continuous ..)).continuousOn
  have ij : Injective f := h.injective.comp (capShear_injective _ _ _ _ (capSlope_pos order).le)
  have poly := DiskSweep.arc_of_formula_selection cf ij.injOn (Finset.image₂ AffineMap.comp F G)
    (fun x hx => by
      change x ∈ segment ℝ tip z at hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t,ht,rfl⟩ := hx
      obtain ⟨A,hA,eq⟩ := sel _ (E.bent_in_ball dp aa bb zz zl ht)
      obtain ⟨B,hB,m⟩ := sg (lineMap tip z t)
      exact ⟨_,Finset.mem_image₂.mpr ⟨A,hA,B,hB,rfl⟩,eq.trans (congrArg A m)⟩)
    dif (seg ▸ sub)
  rw [← seg,image_image] at poly
  simpa only [ray,f,L,image_image,comp_apply] using poly

end EndCap
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
