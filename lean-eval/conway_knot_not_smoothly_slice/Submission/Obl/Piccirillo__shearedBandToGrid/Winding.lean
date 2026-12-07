import Submission.Obl.Piccirillo__shearedBandToGrid.Weights

/-! A positively oriented mesh of winding number at most one has disjoint
triangle interiors. All crossings of the ray are counted over the rationals. -/
namespace Submission.Obl.Piccirillo__shearedBandToGrid

open Set Submission.Lib.KirbyBands

def Positive (fs : List Face) (p : ℕ → Plane) := ∀ f ∈ fs, 0 < area (p f.a) (p f.b) (p f.c)

theorem Positive.regular {fs p} (h : Positive fs p) : RegularFaces p fs :=
  fun f hf => (h f hf).ne'

private theorem area_swap (a b z : Plane) : area b a z = -area a b z := by unfold area; ring

private theorem hit_below {a b z : Plane} (h : a.1 < b.1) :
    hitY a b z.1 ≤ z.2 ↔ 0 ≤ area a b z := by
  have hd := sub_pos.mpr h
  have e : (b.1-a.1)*(z.2-hitY a b z.1) = area a b z := by
    unfold area hitY; field_simp [hd.ne']; ring
  rw [← e,mul_nonneg_iff_of_pos_left hd,sub_nonneg]

private def cursor (z a : Plane) : ℤ := if a.1 ≤ z.1 then 1 else 0

private theorem ray_lower {a b z : Plane} (h : 0 ≤ area a b z) :
    cursor z a - cursor z b ≤ ray z a b := by
  by_cases ha : a.1 ≤ z.1 <;> by_cases hb : b.1 ≤ z.1
  · simp [cursor,ray,ha,hb,not_lt.mpr ha,not_lt.mpr hb]
  · have lt := lt_of_not_ge hb
    simp [cursor,ray,ha,hb,lt,(hit_below (ha.trans_lt lt)).mpr h]
  · simp [cursor,ray,ha,hb,lt_of_not_ge ha]
    split <;> omega
  · simp [cursor,ray,ha,hb]

private theorem ray_strict {a b z : Plane} (h : 0 < area a b z) :
    ray z a b = if a.1 ≤ z.1 ∧ z.1 < b.1 then 1 else 0 := by
  have no : ¬(b.1 ≤ z.1 ∧ z.1 < a.1 ∧ hitY b a z.1 ≤ z.2) := by
    rintro ⟨hb,ha,hc⟩
    have e := (hit_below (hb.trans_lt ha)).mp hc
    rw [area_swap] at e
    linarith
  by_cases yes : a.1 ≤ z.1 ∧ z.1 < b.1
  · simp [ray,yes.1,yes.2,no,(hit_below (yes.1.trans_lt yes.2)).mpr h.le]
  · simp [ray,no,yes,show ¬(a.1 ≤ z.1 ∧ z.1 < b.1 ∧ hitY a b z.1 ≤ z.2) from fun k => yes ⟨k.1,k.2.1⟩]

private theorem area_blend {w : Weights} (hw : w.total = 1) (a b c : Plane) :
    let z := w.blend a b c
    area a b z = w.c * area a b c ∧ area b c z = w.a * area a b c ∧ area c a z = w.b * area a b c := by
  obtain h : w.c = 1-w.a-w.b := by unfold Weights.total at hw; linarith
  dsimp [Weights.blend,area]
  simp only [h]
  refine ⟨?_,?_,?_⟩ <;> ring

def winding (p : ℕ → Plane) (z : Plane) (f : Face) : ℤ :=
  ray z (p f.a) (p f.b) + ray z (p f.b) (p f.c) + ray z (p f.c) (p f.a)

theorem winding_nonneg {p f} (hp : 0 < area (p f.a) (p f.b) (p f.c)) (z : Plane) :
    0 ≤ winding p z f := by
  by_cases hz : z ∈ f.region p
  · obtain ⟨w,ha,hb,hc,ht,rfl⟩ := Weights.exists_onFace hz
    obtain ⟨ea,eb,ec⟩ := area_blend ht (p f.a) (p f.b) (p f.c)
    have l := ray_lower (ea.symm ▸ mul_nonneg hc hp.le)
    have m := ray_lower (eb.symm ▸ mul_nonneg ha hp.le)
    have n := ray_lower (ec.symm ▸ mul_nonneg hb hp.le)
    unfold winding Weights.onFace
    omega
  · obtain ⟨d,h⟩ := outsideRay (convex_convexHull ℚ _) hz
    have ma := f.mem_region p (show f.a ∈ f.ids by simp [Face.ids])
    have mb := f.mem_region p (show f.b ∈ f.ids by simp [Face.ids])
    have mc := f.mem_region p (show f.c ∈ f.ids by simp [Face.ids])
    rw [winding,h _ ma _ mb,h _ mb _ mc,h _ mc _ ma]
    omega

private theorem abscissas {w : Weights} (hw : w.total = 1) (ha : 0 < w.a) (hb : 0 < w.b) (hc : 0 < w.c)
    {a b c : Plane} (hp : 0 < area a b c) :
    let x := (w.blend a b c).1
    (a.1 ≤ x ∨ b.1 ≤ x ∨ c.1 ≤ x) ∧ (x < a.1 ∨ x < b.1 ∨ x < c.1) := by
  let x := (w.blend a b c).1
  have eq : w.a*(x-a.1) + w.b*(x-b.1) + w.c*(x-c.1) = 0 := by
    have h : w.a*a.1+w.b*b.1+w.c*c.1=x := rfl
    unfold Weights.total at hw
    linear_combination x*hw - h
  change (_ ≤ x ∨ _ ≤ x ∨ _ ≤ x) ∧ (x < _ ∨ x < _ ∨ x < _)
  constructor
  · by_contra! hn
    linarith [mul_neg_of_pos_of_neg ha (sub_neg.mpr hn.1),
      mul_neg_of_pos_of_neg hb (sub_neg.mpr hn.2.1),mul_neg_of_pos_of_neg hc (sub_neg.mpr hn.2.2)]
  · by_contra! hn
    have an := mul_nonneg ha.le (sub_nonneg.mpr hn.1)
    have bn := mul_nonneg hb.le (sub_nonneg.mpr hn.2.1)
    have cn := mul_nonneg hc.le (sub_nonneg.mpr hn.2.2)
    have za := (mul_eq_zero.mp (le_antisymm (by linarith : w.a*(x-a.1) ≤ 0) an)).resolve_left ha.ne'
    have zb := (mul_eq_zero.mp (le_antisymm (by linarith : w.b*(x-b.1) ≤ 0) bn)).resolve_left hb.ne'
    have zc := (mul_eq_zero.mp (le_antisymm (by linarith : w.c*(x-c.1) ≤ 0) cn)).resolve_left hc.ne'
    simp [area,← sub_eq_zero.mp za,← sub_eq_zero.mp zb,← sub_eq_zero.mp zc] at hp

theorem winding_core {p f} (hp : 0 < area (p f.a) (p f.b) (p f.c))
    {w : Weights} (hw : w.total = 1) (ha : 0 < w.a) (hb : 0 < w.b) (hc : 0 < w.c) :
    winding p (w.onFace f p) f = 1 := by
  obtain ⟨ea,eb,ec⟩ := area_blend hw (p f.a) (p f.b) (p f.c)
  have r := abscissas hw ha hb hc hp
  dsimp only at r ea eb ec
  let z := w.blend (p f.a) (p f.b) (p f.c)
  unfold winding Weights.onFace
  rw [ray_strict (ea.symm ▸ mul_pos hc hp),ray_strict (eb.symm ▸ mul_pos ha hp),
    ray_strict (ec.symm ▸ mul_pos hb hp)]
  change ((if _ ≤ z.1 ∧ z.1 < _ then 1 else 0) + (if _ ≤ z.1 ∧ z.1 < _ then 1 else 0) +
    (if _ ≤ z.1 ∧ z.1 < _ then 1 else 0) : ℤ) = 1
  change (_ ≤ z.1 ∨ _ ≤ z.1 ∨ _ ≤ z.1) ∧ (z.1 < _ ∨ z.1 < _ ∨ z.1 < _) at r
  simp only [← not_le] at *
  by_cases aa : (p f.a).1 ≤ z.1 <;> by_cases bb : (p f.b).1 ≤ z.1 <;>
    by_cases cc : (p f.c).1 ≤ z.1 <;> simp_all

theorem meshScore (p : ℕ → Plane) (z : Plane) (fs : List Face) :
    score p z (fs.flatMap Face.edges) = (fs.map (winding p z)).sum := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    change _+(_+(_+score p z (fs.flatMap Face.edges))) = winding p z a + (fs.map (winding p z)).sum
    rw [ih,winding]; abel

theorem square_capacity {p : ℕ → Plane} {a b c d : ℕ} {l r s t : ℚ}
    (pa : p a = (l,s)) (pb : p b = (r,s)) (pc : p c = (r,t)) (pd : p d = (l,t)) (hl : l < r)
    (z : Plane) : score p z (squareRim a b c d) ≤ 1 := by
  simp [score,squareRim,ray,hitY,pa,pb,pc,pd]
  split_ifs <;> first | omega | grind

theorem interiors_disjoint {fs p rim} (bal : BalancedBoundary fs rim) (pos : Positive fs p)
    (cap : ∀ z, score p z rim ≤ 1) {f g} (hf : f ∈ fs) (hg : g ∈ fs) (ne : f ≠ g)
    {z : Plane} (one : winding p z f = 1) (two : winding p z g = 1) : False := by
  have inrest : g ∈ fs.erase f := (List.mem_erase_of_ne ne.symm).mpr hg
  have e := ((List.perm_cons_erase hf).map (winding p z)).sum_eq
  have k := ((List.perm_cons_erase inrest).map (winding p z)).sum_eq
  have low : 0 ≤ (((fs.erase f).erase g).map (winding p z)).sum :=
    List.sum_nonneg (fun _ h => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact winding_nonneg (pos a (List.mem_of_mem_erase (List.mem_of_mem_erase ha))) _)
  have high := cap z
  rw [← score_balance bal p z,meshScore] at high
  simp only [List.map_cons,List.sum_cons,one,two] at e k
  omega

end Submission.Obl.Piccirillo__shearedBandToGrid
