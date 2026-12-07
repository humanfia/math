-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TriangleUnfolding.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

/-! Finite affine coordinates for unfolding two planar triangles glued on
their boundary. The marked point, in the interior of one sheet, is omitted.
All formulas below are finite even as functions on ambient space. -/

noncomputable section
open Set Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Barycentric coordinates of the puncture in the selected facet. -/
structure FaceMark where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  sum_eq : a + b + c = 1

namespace FaceMark

def depth (p : FaceMark) (u v w : ℝ) := min (u / p.a) (min (v / p.b) (w / p.c))

theorem depth_eq_iff (p : FaceMark) (u v w d : ℝ) :
    p.depth u v w = d ↔ d*p.a ≤ u ∧ d*p.b ≤ v ∧ d*p.c ≤ w ∧
      (u = d*p.a ∨ v = d*p.b ∨ w = d*p.c) := by
  rw [le_antisymm_iff]
  simp only [depth, min_le_iff, le_min_iff, le_div_iff₀ p.ha,
    le_div_iff₀ p.hb, le_div_iff₀ p.hc, div_le_iff₀ p.ha, div_le_iff₀ p.hb, div_le_iff₀ p.hc]
  constructor
  · rintro ⟨h,ha,hb,hc⟩
    exact ⟨ha,hb,hc,h.imp (fun h => h.antisymm ha) (Or.imp (fun h => h.antisymm hb) (fun h => h.antisymm hc))⟩
  · rintro ⟨ha,hb,hc,h⟩
    exact ⟨h.imp Eq.le (Or.imp Eq.le Eq.le),ha,hb,hc⟩

private def inflate (k t x : ℝ) := min (k*x) (x+2*t)
private def deflate (k t x : ℝ) := max (x/k) (x-2*t)

private theorem deflate_inflate {k : ℝ} (hk : 0 < k) (t x : ℝ) :
    deflate k t (inflate k t x) = x := by
  by_cases h : k*x ≤ x+2*t
  · rw [inflate,min_eq_left h,deflate,mul_div_cancel_left₀ _ hk.ne',max_eq_left]
    linarith
  · rw [inflate,min_eq_right (le_of_not_ge h),deflate,add_sub_cancel_right,max_eq_right]
    exact (div_le_iff₀ hk).mpr (by linarith)

private theorem inflate_deflate {k : ℝ} (hk : 0 < k) (t x : ℝ) :
    inflate k t (deflate k t x) = x := by
  by_cases h : x-2*t ≤ x/k
  · rw [deflate,max_eq_left h,inflate,mul_div_cancel₀ _ hk.ne',min_eq_left]
    linarith
  · rw [deflate,max_eq_right (le_of_not_ge h),inflate,sub_add_cancel,min_eq_right]
    exact (div_le_iff₀ hk).mp (by linarith : x/k ≤ x-2*t) |>.trans_eq (mul_comm ..)

private theorem inflate_mono {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : Monotone (inflate k t) :=
  (monotone_id.const_mul hk).min (monotone_id.add_const _)

private theorem deflate_mono {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : Monotone (deflate k t) :=
  (monotone_id.div_const hk).max (fun _ _ h => sub_le_sub_right h _)

/-- From tetrahedral barycentric coordinates to ordered plane coordinates. The
three unmarked facets cover the central triangle; the marked facet opens outward. -/
def unfold (p : FaceMark) (k h a b c : ℝ) : ℝ × ℝ :=
  let t := p.depth a b c
  ((h-t)*p.a + inflate k t (a-t*p.a),
   (h-t)*(p.a+p.b) + inflate k t (a+b-t*(p.a+p.b)))

def planeDepth (p : FaceMark) (z : ℝ × ℝ) := p.depth z.1 (z.2-z.1) (1-z.2)

/-- Inverse unfolding, expressed in the four tetrahedral barycentric coordinates. -/
def fold (p : FaceMark) (k : ℝ) (z : ℝ × ℝ) : Fin 4 → ℝ :=
  let m := p.planeDepth z
  let h := max 0 m
  let t := max 0 (-m)
  let u := deflate k t (z.1-m*p.a) + t*p.a
  let v := deflate k t (z.2-m*(p.a+p.b)) + t*(p.a+p.b)
  ![h, u, v-u, 1-h-v]

private theorem planeDepth_eq (p : FaceMark) (m u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1-m) (hside : u = 0 ∨ u = v ∨ v = 1-m) :
    p.planeDepth (m*p.a+u,m*(p.a+p.b)+v) = m := by
  apply (p.depth_eq_iff _ _ _ _).mpr
  dsimp only [Prod.fst,Prod.snd]
  have hsum := congrArg (m * ·) p.sum_eq
  refine ⟨by linarith,by linarith,by nlinarith,?_⟩
  rcases hside with h|h|h
  · left; linarith
  · right; left; linarith
  · right; right; nlinarith

private theorem depth_facet (p : FaceMark) {h a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : h+a+b+c = 1)
    (hf : h = 0 ∨ a = 0 ∨ b = 0 ∨ c = 0) :
    let t := p.depth a b c
    0 ≤ t ∧ 0 ≤ 1-h-t ∧ (h = 0 ∨ t = 0) := by
  have ht : 0 ≤ p.depth a b c := le_min (div_nonneg ha p.ha.le)
    (le_min (div_nonneg hb p.hb.le) (div_nonneg hc p.hc.le))
  obtain ⟨hu,hv,hw,-⟩ := (p.depth_eq_iff _ _ _ _).mp rfl
  have he := congrArg (p.depth a b c * ·) p.sum_eq
  refine ⟨ht,by nlinarith,?_⟩
  rcases hf with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (by nlinarith [p.ha])
  · exact Or.inr (by nlinarith [p.hb])
  · exact Or.inr (by nlinarith [p.hc])

theorem planeDepth_unfold (p : FaceMark) {k h a b c : ℝ} (hk : 0 < k) (_hh : 0 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : h+a+b+c = 1)
    (hf : h = 0 ∨ a = 0 ∨ b = 0 ∨ c = 0)
    (hroom : 2 * p.depth a b c ≤ (k-1)*(1-h-p.depth a b c)) :
    p.planeDepth (p.unfold k h a b c) = h-p.depth a b c := by
  let t := p.depth a b c
  let u := a-t*p.a
  let v := a+b-t*(p.a+p.b)
  let l := 1-h-t
  change 2*t ≤ (k-1)*l at hroom
  obtain ⟨ht,-,-⟩ := p.depth_facet ha hb hc hs hf
  obtain ⟨h₁,h₂,h₃,hedge⟩ := (p.depth_eq_iff a b c t).mp rfl
  have he := congrArg (t * ·) p.sum_eq
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hv : v ≤ l := by dsimp [v,l]; nlinarith
  have side : u = 0 ∨ u = v ∨ v = l := by
    dsimp [u,v,l]
    rcases hedge with h|h|h
    · left; linarith
    · right; left; linarith
    · right; right; nlinarith
  have ez : inflate k t 0 = 0 := by simp [inflate,show 0 ≤ 2*t by linarith]
  have el : inflate k t l = 1-(h-t) := by
    rw [inflate,min_eq_right (by nlinarith : l+2*t ≤ k*l)]
    dsimp [l]; ring
  have him := inflate_mono hk.le t
  exact p.planeDepth_eq (h-t) _ _ (ez ▸ him hu) (him huv) ((him hv).trans_eq el)
      (side.imp (fun e => (congrArg _ e).trans ez)
        (Or.imp (congrArg _) (fun e => (congrArg _ e).trans el)))

theorem fold_unfold (p : FaceMark) {k h a b c : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : h+a+b+c = 1)
    (hf : h = 0 ∨ a = 0 ∨ b = 0 ∨ c = 0)
    (hroom : 2 * p.depth a b c ≤ (k-1)*(1-h-p.depth a b c)) :
    p.fold k (p.unfold k h a b c) = ![h,a,b,c] := by
  let t := p.depth a b c
  let u := a-t*p.a
  let v := a+b-t*(p.a+p.b)
  obtain ⟨ht,-,hzero⟩ := p.depth_facet ha hb hc hs hf
  have hm := p.planeDepth_unfold hk hh ha hb hc hs hf hroom
  change p.planeDepth (p.unfold k h a b c) = h-t at hm
  have hh' : max 0 (h-t) = h := by
    rcases hzero with e|e
    · rw [e,zero_sub,max_eq_left (neg_nonpos.mpr ht)]
    · change t = 0 at e; rw [e,sub_zero,max_eq_right hh]
  have ht' : max 0 (-(h-t)) = t := by
    rcases hzero with e|e
    · rw [e,zero_sub,neg_neg,max_eq_right ht]
    · change t = 0 at e; rw [e,sub_zero,max_eq_left (neg_nonpos.mpr hh)]
  dsimp only [fold]
  rw [hm,hh',ht']
  change ![h, deflate k t (((h-t)*p.a+inflate k t u) - (h-t)*p.a) + t*p.a,
    deflate k t (((h-t)*(p.a+p.b)+inflate k t v) - (h-t)*(p.a+p.b)) + t*(p.a+p.b) -
      (deflate k t (((h-t)*p.a+inflate k t u) - (h-t)*p.a) + t*p.a),
    1-h-(deflate k t (((h-t)*(p.a+p.b)+inflate k t v) - (h-t)*(p.a+p.b)) + t*(p.a+p.b))] = _
  simp only [add_sub_cancel_left,deflate_inflate hk]
  dsimp only [u,v]
  funext i
  fin_cases i <;> simp
  linarith


/-- The inverse lands on the tetrahedral surface and recovers all points of
the expanded plane triangle for which the chosen slope bound is valid. -/
theorem fold_spec (p : FaceMark) {k : ℝ} (hk : 0 < k) (z : ℝ × ℝ)
    (hroom : let m := p.planeDepth z
             2*max 0 (-m) ≤ (k-1)*(1-max 0 m-max 0 (-m))) :
    let f := p.fold k z
    (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧ (∃ i, f i = 0) ∧
      p.depth (f 1) (f 2) (f 3) = max 0 (-p.planeDepth z) ∧
      p.unfold k (f 0) (f 1) (f 2) (f 3) = z := by
  let m := p.planeDepth z
  let h := max 0 m
  let t := max 0 (-m)
  let l := 1-h-t
  let U := z.1-m*p.a
  let V := z.2-m*(p.a+p.b)
  let u := deflate k t U
  let v := deflate k t V
  have hm : h-t = m := by dsimp [h,t]; rcases le_total 0 m with e|e <;> simp [e]
  have ht : 0 ≤ t := le_max_left ..
  have hh : 0 ≤ h := le_max_left ..
  have hzero : h = 0 ∨ t = 0 := by
    rcases le_total m 0 with e|e
    · exact Or.inl (max_eq_left e)
    · exact Or.inr (max_eq_left (neg_nonpos.mpr e))
  obtain ⟨h₁,h₂,h₃,he⟩ := (p.depth_eq_iff z.1 (z.2-z.1) (1-z.2) m).mp rfl
  have hsum := congrArg (m * ·) p.sum_eq
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hUV : U ≤ V := by dsimp [U,V]; linarith
  have hV : V ≤ 1-m := by dsimp [V]; nlinarith
  have hside : U = 0 ∨ U = V ∨ V = 1-m := by
    dsimp [U,V]
    rcases he with e|e|e
    · left; linarith
    · right; left; linarith
    · right; right; nlinarith
  have ez : deflate k t 0 = 0 := by simp [deflate,show 0 ≤ 2*t by linarith]
  have el : deflate k t (1-m) = l := by
    have e : inflate k t l = 1-m := by
      change 2*t ≤ (k-1)*l at hroom
      rw [inflate,min_eq_right (by nlinarith : l+2*t ≤ k*l)]
      dsimp [l]; linarith
    rw [← e,deflate_inflate hk]
  have hm' := deflate_mono hk.le t
  have hu : 0 ≤ u := ez ▸ hm' hU
  have huv : u ≤ v := hm' hUV
  have hv : v ≤ l := (hm' hV).trans_eq el
  have side : u = 0 ∨ u = v ∨ v = l :=
    hside.imp (fun e => (congrArg (deflate k t) e).trans ez)
      (Or.imp (congrArg (deflate k t)) (fun e => (congrArg (deflate k t) e).trans el))
  let a := u+t*p.a
  let b := v+t*(p.a+p.b)-a
  let c := 1-h-(v+t*(p.a+p.b))
  have hts := congrArg (t * ·) p.sum_eq
  have hlow : t*p.a ≤ a ∧ t*p.b ≤ b ∧ t*p.c ≤ c := by
    dsimp [a,b,c]
    dsimp [l] at hv
    exact ⟨by linarith,by linarith,by nlinarith⟩
  have htight : a = t*p.a ∨ b = t*p.b ∨ c = t*p.c := by
    dsimp [a,b,c]
    dsimp [l] at side
    rcases side with e|e|e
    · left; linarith
    · right; left; linarith
    · right; right; nlinarith
  have hd := (p.depth_eq_iff a b c t).mpr ⟨hlow.1,hlow.2.1,hlow.2.2,htight⟩
  change (∀ i, 0 ≤ ![h,a,b,c] i) ∧ _ ∧ _ ∧ p.depth a b c = t ∧ p.unfold k h a b c = z
  refine ⟨?_,?_,?_,hd,?_⟩
  · intro i
    fin_cases i
    · exact hh
    · exact (mul_nonneg ht p.ha.le).trans hlow.1
    · exact (mul_nonneg ht p.hb.le).trans hlow.2.1
    · exact (mul_nonneg ht p.hc.le).trans hlow.2.2
  · change ∑ i, ![h,a,b,c] i = 1
    simp [Fin.sum_univ_four,a,b,c]
  · change ∃ i, ![h,a,b,c] i = 0
    rcases hzero with e|e
    · exact ⟨0,e⟩
    · rw [e,zero_mul,zero_mul,zero_mul] at htight
      rcases htight with e|e|e
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
      · exact ⟨3,e⟩
  · rw [unfold,hd,hm,show a-t*p.a = u by dsimp [a]; ring,
        show a+b-t*(p.a+p.b) = v by dsimp [b]; ring]
    change (m*p.a + inflate k t (deflate k t U), m*(p.a+p.b) + inflate k t (deflate k t V)) = z
    rw [inflate_deflate hk,inflate_deflate hk]
    exact Prod.ext (by dsimp [U]; ring) (by dsimp [V]; ring)

section Formulas

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private theorem scaleForm (c : ℝ) {f : X → ℝ} (hf : Formulas f) :
    Formulas (fun x => f x * c) := by simpa [smul_eq_mul,mul_comm] using hf.smul c

private theorem divForm (c : ℝ) {f : X → ℝ} (hf : Formulas f) :
    Formulas (fun x => f x / c) := by simpa only [div_eq_mul_inv] using scaleForm c⁻¹ hf

theorem depth_formulas (p : FaceMark) {a b c : X → ℝ}
    (ha : Formulas a) (hb : Formulas b) (hc : Formulas c) :
    Formulas (fun x => p.depth (a x) (b x) (c x)) :=
  (divForm p.a ha).min ((divForm p.b hb).min (divForm p.c hc))

private theorem inflateForm (k : ℝ) {t f : X → ℝ} (ht : Formulas t) (hf : Formulas f) :
    Formulas (fun x => inflate k (t x) (f x)) :=
  (hf.smul k).min (hf.add (ht.smul 2))

private theorem deflateForm (k : ℝ) {t f : X → ℝ} (ht : Formulas t) (hf : Formulas f) :
    Formulas (fun x => deflate k (t x) (f x)) :=
  (divForm k hf).max (hf.sub (ht.smul 2))

theorem unfold_formulas (p : FaceMark) (k : ℝ) {h a b c : X → ℝ}
    (hh : Formulas h) (ha : Formulas a) (hb : Formulas b) (hc : Formulas c) :
    Formulas (fun x => p.unfold k (h x) (a x) (b x) (c x)) := by
  have ht := p.depth_formulas ha hb hc
  have hm := hh.sub ht
  exact ((scaleForm p.a hm).add (inflateForm k ht (ha.sub (scaleForm p.a ht)))).pair
    ((scaleForm _ hm).add (inflateForm k ht ((ha.add hb).sub (scaleForm (p.a+p.b) ht))))

theorem fold_formulas (p : FaceMark) (k : ℝ) (i : Fin 4) :
    Formulas (fun z : ℝ × ℝ => p.fold k z i) := by
  have h₁ := (Formulas.id (X := ℝ × ℝ)).fst
  have h₂ := (Formulas.id (X := ℝ × ℝ)).snd
  have hm : Formulas p.planeDepth := p.depth_formulas h₁ (h₂.sub h₁) ((Formulas.const 1).sub h₂)
  have hh := (Formulas.const 0).max hm
  have ht : Formulas (fun z => max 0 (-p.planeDepth z)) := by
    simpa only [zero_sub] using (Formulas.const (X := ℝ × ℝ) (0:ℝ)).max ((Formulas.const 0).sub hm)
  have hu := (deflateForm k ht (h₁.sub (scaleForm p.a hm))).add (scaleForm p.a ht)
  have hv := (deflateForm k ht (h₂.sub (scaleForm (p.a+p.b) hm))).add (scaleForm (p.a+p.b) ht)
  fin_cases i
  · exact hh
  · exact hu
  · exact hv.sub hu
  · exact ((Formulas.const 1).sub hh).sub hv

theorem continuous_unfold (p : FaceMark) (k : ℝ) {Y : Type*} [TopologicalSpace Y]
    {h a b c : Y → ℝ} (hh : Continuous h) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => p.unfold k (h x) (a x) (b x) (c x)) := by
  dsimp [unfold,depth,inflate]
  fun_prop

theorem continuous_fold (p : FaceMark) (k : ℝ) (i : Fin 4) : Continuous (fun z => p.fold k z i) := by
  fin_cases i <;> dsimp [fold,planeDepth,depth,deflate] <;> fun_prop

end Formulas
end FaceMark
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
