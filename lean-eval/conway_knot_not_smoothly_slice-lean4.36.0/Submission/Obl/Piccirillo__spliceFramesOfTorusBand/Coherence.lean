-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Coherence.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Degree

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Function Set Filter AffineMap Static
open Submission.Lib.KirbyBands (Plane)
open scoped Topology

namespace Degree

set_option maxHeartbeats 1000000

/-- Nested affine interpolation in a triangle. Moving both parameters into the
open unit interval gives positive weight to each of its three vertices. -/
def mix {E : Type*} [AddCommGroup E] [Module ℚ E] (f : Face)
    (p : ℕ → E) (u v : ℚ) : E := lineMap (p f.a) (lineMap (p f.b) (p f.c) v) u

private theorem parameters {p : ℕ → Plane} {x : Plane} {f : Face} (h : x ∈ f.region p) :
    ∃ u ∈ Icc (0:ℚ) 1, ∃ v ∈ Icc (0:ℚ) 1, mix f p u v = x := by
  rw [Face.region,Face.corners,convexHull_insert (insert_nonempty ..),convexHull_pair,mem_convexJoin] at h
  obtain ⟨_,rfl,y,hy,hxy⟩ := h
  rw [segment_eq_image_lineMap] at hy hxy
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨u,hu,rfl⟩ := hxy
  exact ⟨u,hu,v,hv,rfl⟩

private theorem smul_fst (t : ℚ) (a : Plane) : (t • a).1 = t * a.1 := rfl
private theorem smul_snd (t : ℚ) (a : Plane) : (t • a).2 = t * a.2 := rfl

private theorem strict_mix {p : ℕ → Plane} (f : Face) {u v : ℚ} (hu : u ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) (pos : 0 < area (p f.a) (p f.b) (p f.c)) :
    Strict (mix f p u v) (p f.a) (p f.b) (p f.c) := by
  let a := p f.a
  let b := p f.b
  let c := p f.c
  let z := mix f p u v
  change 0 < area a b c at pos
  have forms : area a b z = (u*v)*area a b c ∧ area b c z = (1-u)*area a b c ∧
      area c a z = (u*(1-v))*area a b c := by
    simp only [area,z,mix,a,b,c,lineMap_apply_module,Prod.fst_add,Prod.snd_add,smul_fst,smul_snd]
    exact ⟨by ring,by ring,by ring⟩
  have wa : 0 < 1-u := sub_pos.mpr hu.2
  have wb : 0 < u*(1-v) := mul_pos hu.1 (sub_pos.mpr hv.2)
  have wc : 0 < u*v := mul_pos hu.1 hv.1
  have center : (1-u)*(z.1-a.1)+(u*(1-v))*(z.1-b.1)+(u*v)*(z.1-c.1) = 0 := by
    simp only [z,mix,a,b,c,lineMap_apply_module,Prod.fst_add,smul_fst]; ring
  refine ⟨forms.1 ▸ mul_pos wc pos,forms.2.1 ▸ mul_pos wa pos,forms.2.2 ▸ mul_pos wb pos,?_,?_⟩
  · by_contra! h
    change z.1 < a.1 ∧ z.1 < b.1 ∧ z.1 < c.1 at h
    linarith only [center,mul_neg_of_pos_of_neg wa (sub_neg.mpr h.1),
      mul_neg_of_pos_of_neg wb (sub_neg.mpr h.2.1), mul_neg_of_pos_of_neg wc (sub_neg.mpr h.2.2)]
  · by_contra! h
    change a.1 ≤ z.1 ∧ b.1 ≤ z.1 ∧ c.1 ≤ z.1 at h
    have nn := mul_nonneg wa.le (sub_nonneg.mpr h.1)
    have nn' := mul_nonneg wb.le (sub_nonneg.mpr h.2.1)
    have nn'' := mul_nonneg wc.le (sub_nonneg.mpr h.2.2)
    have ea : z.1-a.1 = 0 := (mul_eq_zero.mp (show (1-u)*(z.1-a.1) = 0 by linarith only [nn,nn',nn'',center])).resolve_left wa.ne'
    have eb : z.1-b.1 = 0 := (mul_eq_zero.mp (show (u*(1-v))*(z.1-b.1) = 0 by linarith only [nn,nn',nn'',center])).resolve_left wb.ne'
    have ec : z.1-c.1 = 0 := (mul_eq_zero.mp (show (u*v)*(z.1-c.1) = 0 by linarith only [nn,nn',nn'',center])).resolve_left wc.ne'
    rw [area,show b.1-a.1 = 0 by linarith,show c.1-a.1 = 0 by linarith] at pos
    linarith

private theorem displaced (f : Face) (p : ℕ → Plane) (d : ℕ → ℚ) (w : Plane) (u v : ℚ) :
    mix f (fun i => p i + d i • w) u v = mix f p u v + mix f d u v • w := by
  simp only [mix,lineMap_apply_module,smul_eq_mul]
  module

private def inset (u t : ℚ) : ℚ := (1-t)*u+t/2

private theorem inset_zero (u : ℚ) : inset u 0 = u := by simp [inset]

private theorem inset_open {u t : ℚ} (h : u ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) :
    inset u t ∈ Ioo 0 1 := by
  have a := mul_nonneg (sub_nonneg.mpr ht.2.le) h.1
  have b := mul_le_of_le_one_right (sub_nonneg.mpr ht.2.le) h.2
  constructor <;> unfold inset <;> linarith [ht.1]

private theorem mix_chart {p q : ℕ → Plane} {fs : List Face} {f} (hf : f ∈ fs)
    (reg : RegularFaces p fs) (u v : ℚ) :
    f.chart p q (mix f p u v) = mix f q u v := by
  simp only [mix,apply_lineMap]
  rw [Face.chart_at reg q hf (by simp [Face.ids] : f.a ∈ f.ids),
    Face.chart_at reg q hf (by simp [Face.ids] : f.b ∈ f.ids),
    Face.chart_at reg q hf (by simp [Face.ids] : f.c ∈ f.ids)]

/-- Positive faces and a boundary of degree at most one force the affine
charts to agree, even at a point on several closed edges. If two affine
values differed there, a small displacement of the vertices, fixing the
boundary, would put two distinct face interiors through the same point. -/
theorem coherent {fs : List Face} {p q : ℕ → Plane} {rim : List (ℕ × ℕ)}
    (hb : BalancedBoundary fs rim) (pos : ∀ f ∈ fs, 0 < area (p f.a) (p f.b) (p f.c))
    (fixed : ∀ e ∈ rim, p e.1 = q e.1 ∧ p e.2 = q e.2)
    (bound : ∀ z, score p z rim ≤ 1) : Coherent fs p q := by
  have reg : RegularFaces p fs := fun f hf => (pos f hf).ne'
  intro f hf g hg x hx
  obtain ⟨u,hu,v,hv,ex⟩ := parameters hx.1
  obtain ⟨s,hs,r,hr,ex'⟩ := parameters hx.2
  have X := ex.trans ex'.symm
  rw [← ex, mix_chart hf reg, ex, ← ex', mix_chart hg reg]
  by_contra h
  have proj : ∃ L : Plane →ₗ[ℚ] ℚ, L (mix f q u v) ≠ L (mix g q s r) := by
    by_cases h₁ : (mix f q u v).1 = (mix g q s r).1
    · exact ⟨LinearMap.snd ..,fun h₂ => h (Prod.ext h₁ h₂)⟩
    · exact ⟨LinearMap.fst ..,h₁⟩
  obtain ⟨L,hL⟩ := proj
  let d (i : ℕ) := L (q i) - L (p i)
  have offset (t : Face) (a b : ℚ) :
      mix t d a b = L (mix t q a b) - L (mix t p a b) := by
    simp only [mix,d,lineMap_apply_module,map_add,map_smul,smul_eq_mul]
    ring
  let den (t : ℚ) := mix f d (inset u t) (inset v t) - mix g d (inset s t) (inset r t)
  let diff (t : ℚ) := mix g p (inset s t) (inset r t) - mix f p (inset u t) (inset v t)
  let shift (t : ℚ) := (den t)⁻¹ • diff t
  have den0 : den 0 ≠ 0 := by
    simp only [den,inset_zero,offset,X]; intro e; apply hL; linarith
  have shift0 : shift 0 = 0 := by simp [shift,diff,inset_zero,X]
  have cd : ContinuousAt den 0 := by simp only [den,mix,inset,lineMap_apply_module,smul_eq_mul]; fun_prop
  have cs : ContinuousAt shift 0 := by
    apply (cd.inv₀ den0).smul
    simp only [diff,mix,inset,lineMap_apply_module]; fun_prop
  let P (t : ℚ) (i : ℕ) := p i + d i • shift t
  have P0 (i : ℕ) : P 0 i = p i := by simp [P,shift0]
  have cP (i : ℕ) : ContinuousAt (fun t => P t i) 0 := by
    change ContinuousAt (fun t => p i + (d i : ℚ) • shift t) 0
    fun_prop
  have valid : ∀ᶠ t in 𝓝 (0:ℚ), ∀ h ∈ fs, 0 < area (P t h.a) (P t h.b) (P t h.c) := by
    apply fs.finite_toSet.eventually_all.mpr
    intro a ha
    have ct : ContinuousAt (fun t => area (P t a.a) (P t a.b) (P t a.c)) 0 := by
      unfold area; fun_prop
    apply ct.eventually_const_lt
    simpa only [P0] using pos a ha
  have ev : ∀ᶠ t in 𝓝[>] (0:ℚ), (0 < t ∧ t < 1) ∧ den t ≠ 0 ∧
      ∀ h ∈ fs, 0 < area (P t h.a) (P t h.b) (P t h.c) := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℚ) < 1)).filter_mono nhdsWithin_le_nhds,
      (cd.eventually_ne den0).filter_mono nhdsWithin_le_nhds, valid.filter_mono nhdsWithin_le_nhds]
      with t ht h1 h2 h3 using ⟨⟨ht,h1⟩,h2,h3⟩
  obtain ⟨t,ht,hn,ok⟩ := ev.exists
  have meet : mix f (P t) (inset u t) (inset v t) = mix g (P t) (inset s t) (inset r t) := by
    unfold P
    rw [displaced,displaced,← sub_eq_zero]
    have eq : den t • shift t = diff t := by simp only [shift,smul_smul,mul_inv_cancel₀ hn,one_smul]
    unfold den diff at eq
    linear_combination (norm := module) eq
  have bounded (z : Plane) : score (P t) z rim ≤ 1 := by
    apply le_trans (le_of_eq ?_) (bound z)
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    obtain ⟨l,r'⟩ := fixed e he
    simp [P,d,l,r']
  have one := strict_mix (p := P t) f (inset_open hu ht) (inset_open hv ht) (ok f hf)
  have two := strict_mix (p := P t) g (inset_open hs ht) (inset_open hr ht) (ok g hg)
  obtain rfl := unique hb ok (bounded _) hf hg one (meet.symm ▸ two)
  apply h
  exact (mix_chart (q := q) hf reg u v).symm.trans ((congrArg (f.chart p q) X).trans (mix_chart hf reg s r))

end Degree
end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
