-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/VariableHeight.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Attach

open LeanEval.KnotTheory Set Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

private abbrev W := R3 × ℝ

private def up (b t : ℝ) := t + min b (max 0 t)
private noncomputable def down (b s : ℝ) := s - min b (max 0 (s/2))

private theorem up_down {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    down b (up b t) = t ∧ up b (down b t) = t := by
  unfold up down
  simp only [min_def,max_def]
  constructor <;> split_ifs <;> linarith

/-- Stretch the unit collar to the interval of length 1+h. The formula at height zero
is independent of the roof function, which need only be continuous on the frontier. -/
private theorem stretch_collar {E : Set R3} (hc : IsCompact E) (h : R3 → ℝ)
    (hf : Formulas h) (hcont : ContinuousOn h (frontier E)) (hb : ∀ x, h x ∈ Icc 0 1) :
    ∃ (g : raised E (fun _ => 1) ≃ₜ raised E (fun x => 1 + h x)) (w : W → W),
      Formulas w ∧ (∀ p : raised E (fun _ => 1), (g p).val = w p.val) ∧
      ∀ x ∈ frontier E, w (x,1) = (x,1+h x) := by
  let w (p : W) : W := (p.1,up (h p.1) p.2)
  let v (p : W) : W := (p.1,down (h p.1) p.2)
  have li : Function.LeftInverse v w := fun p => Prod.ext rfl (up_down (hb p.1).1 _).1
  have ri : Function.RightInverse v w := fun p => Prod.ext rfl (up_down (hb p.1).1 _).2
  have hmono (x : R3) : StrictMono (up (h x)) := by
    intro a b hab
    exact add_lt_add_of_lt_of_le hab (min_le_min_left _ (max_le_max_left _ hab.le))
  have hzero (x : R3) : up (h x) 0 = 0 := by simp [up, (hb x).1]
  have hone (x : R3) : up (h x) 1 = 1+h x := by simp [up, min_eq_left (hb x).2]
  have iff (p : W) : w p ∈ raised E (fun x => 1+h x) ↔ p ∈ raised E (fun _ => 1) := by
    change (_ ∧ up (h p.1) p.2 = 0 ∨ _ ∧ 0 ≤ up (h p.1) p.2 ∧ up (h p.1) p.2 ≤ 1+h p.1) ↔ _
    have hz : up (h p.1) p.2 = 0 ↔ p.2 = 0 := by
      simpa only [hzero] using ((hmono p.1).injective.eq_iff : up _ p.2 = up _ 0 ↔ _)
    have hz' : 0 ≤ up (h p.1) p.2 ↔ 0 ≤ p.2 := by
      simpa only [hzero] using ((hmono p.1).le_iff_le : up _ 0 ≤ up _ p.2 ↔ _)
    have ho' : up (h p.1) p.2 ≤ 1+h p.1 ↔ p.2 ≤ 1 := by
      simpa only [hone] using ((hmono p.1).le_iff_le : up _ p.2 ≤ up _ 1 ↔ _)
    rw [hz,hz',ho']
    rfl
  have hbij : BijOn w (raised E (fun _ => 1)) (raised E (fun x => 1+h x)) :=
    ⟨fun x hx => (iff x).mpr hx, li.injective.injOn, fun y hy =>
      ⟨v y, (iff _).mp ((ri y).symm ▸ hy), ri y⟩⟩
  let B := E ×ˢ ({0} : Set ℝ)
  let S := frontier E ×ˢ Icc (0:ℝ) 1
  have hcs : IsClosed S := isClosed_frontier.prod isClosed_Icc
  have hcb : IsClosed B := hc.isClosed.prod isClosed_singleton
  have hcB : ContinuousOn w B := continuous_id.continuousOn.congr fun p hp => Prod.ext rfl
    (show up (h p.1) p.2 = p.2 by rw [show p.2 = 0 from hp.2, hzero])
  have hcS : ContinuousOn w S := by
    have hh : ContinuousOn (fun p : W => h p.1) S :=
      hcont.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hmax : ContinuousOn (fun p : W => max (0 : ℝ) p.2) S :=
      (continuous_const.sup continuous_snd).continuousOn
    change ContinuousOn (fun p : W => (p.1, p.2 + min (h p.1) (max 0 p.2))) S
    exact continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add (hh.inf hmax))
  have hcompact : IsCompact (raised E (fun _ => 1)) := (hc.prod isCompact_singleton).union
    ((hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset).prod isCompact_Icc)
  let _ : CompactSpace (raised E (fun _ => 1)) := isCompact_iff_compactSpace.mp hcompact
  have hcon : ContinuousOn w (raised E (fun _ => 1)) := hcB.union_of_isClosed hcS hcb hcs
  let e : raised E (fun _ => 1) ≃ raised E (fun x => 1+h x) := Equiv.ofBijective _ hbij.bijective
  let g := Continuous.homeoOfEquivCompactToT2 (f := e) (hcon.mapsToRestrict hbij.mapsTo)
  let D := @Formulas.id W _ _
  exact ⟨g, w, D.fst.pair (D.snd.add ((hf.comp D.fst).min ((Formulas.const 0).max D.snd))),
    fun _ => rfl, fun x _ => Prod.ext rfl (hone x)⟩

/-- Fold the bottom unit of an extended collar back into E. The rest of each
vertical interval becomes the new variable-height collar. -/
private theorem fold_collar {E : Set R3} (c : Unfolding E) (h : R3 → ℝ)
    (hb : ∀ x, 0 ≤ h x) (hc : IsCompact (raised E (fun x => 1 + h x))) :
    ∃ (g : raised E (fun x => 1 + h x) ≃ₜ raised E h) (w : W → W), Formulas w ∧
      (∀ p : raised E (fun x => 1+h x), (g p).val = w p.val) ∧
      ∀ x ∈ frontier E, w (x,1+h x) = (x,h x) := by
  let D := raised E (fun x => 1+h x)
  let S := raised E (fun _ => 1)
  let w (p : W) : W := if p.2 ≤ 1 then c.chart.symm p else (p.1,p.2-1)
  let v (p : W) : W := if p.2 = 0 then c.chart p else (p.1,p.2+1)
  have hbase {p : W} (hp : p ∈ S) : c.chart.symm p ∈ E ×ˢ ({0} : Set ℝ) := by
    change p ∈ raised E _ at hp
    rw [← c.image_base] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    simpa only [c.chart.symm_apply_apply] using hx
  have hext {p : W} (hp : p ∈ S) : p ∈ D := hp.elim Or.inl
    fun hq => Or.inr ⟨hq.1, hq.2.1, hq.2.2.trans (le_add_of_nonneg_right (hb _))⟩
  have hlo {p : W} (hp : p ∈ D) (ht : p.2 ≤ 1) : p ∈ S :=
    hp.elim Or.inl (fun hy => Or.inr ⟨hy.1,hy.2.1,ht⟩)
  have hle {p : W} (hp : p ∈ S) : p.2 ≤ 1 := hp.elim
    (fun hy => (show p.2 = 0 from hy.2) ▸ zero_le_one) (fun hy => hy.2.2)
  have hhigh {p : W} (hp : p ∈ D) (ht : ¬p.2 ≤ 1) :
      p.1 ∈ frontier E ∧ p.2-1 ∈ Ioc 0 (h p.1) := by
    obtain ⟨hz,_,hh⟩ := hp.resolve_left fun hq => ht ((show p.2 = 0 from hq.2) ▸ zero_le_one)
    exact ⟨hz,sub_pos.mpr (lt_of_not_ge ht), by linarith⟩
  have hm : MapsTo w D (raised E h) := by
    intro p hp
    by_cases ht : p.2 ≤ 1
    · rw [show w p = c.chart.symm p from ite_eq_left ht]
      exact Or.inl (hbase (hlo hp ht))
    · obtain ⟨hz,ht',hh⟩ := hhigh hp ht
      rw [show w p = _ from ite_eq_right ht]
      exact Or.inr ⟨hz, ht'.le, hh⟩
  have hback {p : W} (hp : p ∈ raised E h) (ht : p.2 = 0) : p ∈ E ×ˢ ({0} : Set ℝ) := by
    rcases hp with h | h
    · exact h
    · have hx : c.chart (p.1,0) ∈ S := c.top_edge p.1 h.1 ▸
        (show (p.1,1) ∈ S from Or.inr ⟨h.1, zero_le_one, le_rfl⟩)
      have hy := hbase hx
      rw [c.chart.symm_apply_apply] at hy
      exact ⟨hy.1, ht⟩
  have hstat {p : W} (hp : p ∈ E ×ˢ ({0} : Set ℝ)) : c.chart p ∈ S := by
    change c.chart p ∈ raised E (fun _ => 1)
    rw [← c.image_base]
    exact mem_image_of_mem _ hp
  have hn {p : W} (hp : p ∈ raised E h) (ht : p.2 ≠ 0) :
      p.1 ∈ frontier E ∧ p.2 ∈ Ioc 0 (h p.1) := by
    obtain ⟨hz,hs,hh⟩ := hp.resolve_left (fun hq => ht hq.2)
    exact ⟨hz, lt_of_le_of_ne hs ht.symm, hh⟩
  have hvm : MapsTo v (raised E h) D := by
    intro p hp
    by_cases ht : p.2 = 0
    · rw [show v p = c.chart p from ite_eq_left ht]
      exact hext (hstat (hback hp ht))
    · obtain ⟨hz,hp',hh⟩ := hn hp ht
      rw [show v p = _ from ite_eq_right ht]
      exact Or.inr ⟨hz, by dsimp; linarith, by dsimp; linarith⟩
  have hleft : LeftInvOn v w D := by
    intro p hp
    by_cases ht : p.2 ≤ 1
    · rw [show w p = c.chart.symm p from ite_eq_left ht]
      have hh := hbase (hlo hp ht)
      exact (ite_eq_left hh.2).trans (c.chart.apply_symm_apply _)
    · obtain ⟨_,hp',_⟩ := hhigh hp ht
      simp [w,v,ht,hp'.ne']
  have hright : RightInvOn v w (raised E h) := by
    intro p hp
    by_cases ht : p.2 = 0
    · rw [show v p = c.chart p from ite_eq_left ht]
      exact (ite_eq_left (hle (hstat (hback hp ht)))).trans (c.chart.symm_apply_apply _)
    · obtain ⟨_,hp',_⟩ := hn hp ht
      simp [w,v,ht,not_le.mpr (show 1 < p.2+1 by linarith)]
  have hbij := (show InvOn v w D (raised E h) from ⟨hleft,hright⟩).bijOn hm hvm
  have hcon : ContinuousOn w D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Continuous.if_le (c.chart.symm.continuous.comp continuous_subtype_val)
      (continuous_fst.prodMk (continuous_snd.sub continuous_const) |>.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val) continuous_const
    intro p hp
    have hfr : p.val.1 ∈ frontier E :=
      (p.2.resolve_left fun hh => (show (0:ℝ) ≠ 1 by norm_num) (hh.2.symm.trans hp)).1
    apply c.chart.symm_apply_eq.mpr
    change p.val.2 = 1 at hp
    change p.val = c.chart (p.val.1, p.val.2 - 1)
    rw [hp, sub_self, c.top_edge _ hfr]
    exact Prod.ext rfl hp
  let _ := isCompact_iff_compactSpace.mp hc
  let e := Equiv.ofBijective _ hbij.bijective
  let g := Continuous.homeoOfEquivCompactToT2 (f := e) (hcon.mapsToRestrict hbij.mapsTo)
  let F := @Formulas.id W _ _
  have fw : Formulas w := c.formulas.backward.select (F.fst.pair (F.snd.sub (Formulas.const 1)))
    (fun p => by by_cases h : p.2 ≤ 1 <;> simp [w,h])
  refine ⟨g,w,fw,fun _ => rfl,fun x hx => ?_⟩
  rcases (hb x).eq_or_lt with hz | hz
  · simp only [← hz,add_zero,w,le_refl,ite_true]
    exact c.chart.symm_apply_eq.mpr (c.top_edge x hx).symm
  · simp [w, show ¬1+h x ≤ 1 by linarith]

/-- Attach a collar whose nonnegative piecewise affine height may vanish on
any part of the boundary. The compact region retains its PL parametrization. -/
theorem attach_variable_height {E : Set R3} (hc : IsCompact E) (c : Unfolding E) (h : R3 → ℝ)
    (hf : Formulas h) (hcont : ContinuousOn h (frontier E)) (hb : ∀ x, h x ∈ Icc 0 1) :
    ∃ (g : E ≃ₜ raised E h) (w : R3 → W), Formulas w ∧
      (∀ x : E, (g x).val = w x.val) ∧
      ∀ x ∈ frontier E, w x = (x,h x) := by
  let base := E ×ˢ ({0} : Set ℝ)
  let i : E ≃ₜ base := {
    toFun := fun x => ⟨(x.val,0), x.2, rfl⟩
    invFun := fun p => ⟨p.val.1,p.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
    continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }
  let e := i.trans ((c.chart.image base).trans (Homeomorph.setCongr c.image_base))
  obtain ⟨r,r',hr,her,hrt⟩ := stretch_collar hc h hf hcont hb
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp hc
  have hcmp : IsCompact (raised E (fun x => 1+h x)) := isCompact_iff_compactSpace.mpr (e.trans r).compactSpace
  obtain ⟨u,u',hu,heu,hut⟩ := fold_collar c h (fun x => (hb x).1) hcmp
  let w (x : R3) := u' (r' (c.chart (x,0)))
  have fw : Formulas w := hu.comp (hr.comp (c.formulas.forward.comp (Formulas.id.pair (Formulas.const 0))))
  refine ⟨(e.trans r).trans u, w, fw, fun x => ?_, fun x hx => ?_⟩
  · exact (heu (r (e x))).trans (congrArg u' (her (e x)))
  · dsimp only [w]
    rw [c.top_edge x hx, hrt x hx, hut x hx]

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
