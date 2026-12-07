import Submission.Lib.TorusRegions

/-! Products between successive closed regions can be joined along their common face. -/

noncomputable section

namespace Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

open Set Filter Topology Submission.Lib.TorusRegions

variable {X S T : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace T]

def strip (S : Type*) (a b : ℝ) : Set (ℝ × S) := Icc a b ×ˢ univ

structure Band (S X : Type*) [TopologicalSpace S] [TopologicalSpace X]
    (a b : ℝ) (A B : Set X) where
  f : ℝ × S → X
  cont : Continuous f
  bij : BijOn f (strip S a b) (B \ interior A)
  lo : range (fun x => f (a,x)) = frontier A
  hi : range (fun x => f (b,x)) = frontier B

namespace Band

variable {A B C : Set X} {a b c : ℝ}

theorem ofProduct (h : HasBoundaryProduct A B) (hab : a < b) :
    Nonempty (Band (frontier A) X a b A B) := by
  obtain ⟨H, h₀, h₁⟩ := h
  let j := iccHomeoI a b hab
  let t (x : ℝ) := j (projIcc a b hab.le x)
  have ht {x : ℝ} (hx : x ∈ Icc a b) : t x = j ⟨x,hx⟩ := by
    simp only [t, projIcc_of_mem hab.le hx]
  let f (p : ℝ × frontier A) : X := (H (t p.1,p.2)).val
  refine ⟨⟨f, continuous_subtype_val.comp (H.continuous.comp
    ((j.continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)),
    ⟨fun p _ => (H _).property, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨x,s⟩ hx ⟨y,u⟩ hy he
    have hh : (t x,s) = (t y,u) := H.injective (Subtype.ext he)
    have he' : t x = t y := congrArg Prod.fst hh
    rw [ht hx.1, ht hy.1] at he'
    exact Prod.ext (congrArg Subtype.val (j.injective he')) (congrArg (Prod.snd : unitInterval × frontier A → frontier A) hh)
  · intro x hx
    obtain ⟨⟨u,s⟩, hu⟩ := H.surjective ⟨x,hx⟩
    let v := j.symm u
    refine ⟨(v.val,s), ⟨v.2,trivial⟩, ?_⟩
    change (H (t v.val,s)).val = x
    rw [ht v.2, j.apply_symm_apply]
    exact congrArg Subtype.val hu
  · have ha : t a = 0 := by
      apply Subtype.ext
      rw [ht (left_mem_Icc.mpr hab.le)]
      simp [j, iccHomeoI_apply_coe]
    simpa [f,ha] using h₀
  · have hb : t b = 1 := by
      apply Subtype.ext
      rw [ht (right_mem_Icc.mpr hab.le)]
      simp [j, iccHomeoI_apply_coe, (sub_pos.mpr hab).ne']
    simpa [f,hb] using h₁

private def faceParam [T2Space X] [CompactSpace S] (u : Band S X a b A B)
    {t : ℝ} (ht : t ∈ Icc a b) (Z : Set X) (he : range (fun x => u.f (t,x)) = Z) : S ≃ₜ Z :=
  let v (x : S) := u.f (t,x)
  have hi : Function.Injective v := fun x y h =>
    congrArg Prod.snd (u.bij.injOn (x₁ := (t,x)) (x₂ := (t,y)) ⟨ht,trivial⟩ ⟨ht,trivial⟩ h)
  let e := Equiv.ofInjective v hi
  (Continuous.homeoOfEquivCompactToT2 (f := e)
    ((u.cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _)).trans (Homeomorph.setCongr he)

private theorem initial_iff (v : Band T X b c B C) (hbc : b ≤ c) (hB : IsClosed B) {q : ℝ × T}
    (hq : q ∈ strip T b c) : v.f q ∈ B ↔ q.1 = b := by
  constructor
  · intro hm
    have hf : v.f q ∈ frontier B := ⟨subset_closure hm, (v.bij.mapsTo hq).2⟩
    obtain ⟨t,ht⟩ := v.lo ▸ hf
    exact congrArg Prod.fst (v.bij.injOn hq ⟨left_mem_Icc.mpr hbc,trivial⟩ ht.symm)
  · intro h
    obtain ⟨r,s⟩ := q
    change r = b at h
    subst r
    have hf : v.f (b,s) ∈ frontier B := v.lo ▸ mem_range_self s
    exact hB.frontier_subset hf

/-- Concatenate two closed products. The real coordinate of the common
frontier remains available after concatenation. -/
theorem paste [CompactSpace S] [CompactSpace T] [T2Space X]
    (u : Band S X a b A B) (v : Band T X b c B C)
    (hab : a < b) (hbc : b < c) (hAB : A ⊆ interior B) (hBC : B ⊆ C) (hB : IsClosed B) :
    ∃ w : Band S X a c A C, (∀ q, q.1 ≤ b → w.f q = u.f q) ∧
      ∀ q ∈ strip S a c, w.f q ∈ B ↔ q.1 ≤ b := by
  classical
  let left := u.faceParam (right_mem_Icc.mpr hab.le) _ u.hi
  let right := v.faceParam (left_mem_Icc.mpr hbc.le) _ v.lo
  let d := left.trans right.symm
  have seam (s : S) : u.f (b,s) = v.f (b,d s) :=
    congrArg Subtype.val (right.apply_symm_apply (left s)).symm
  let w (p : ℝ × S) := if p.1 ≤ b then u.f p else v.f (p.1,d p.2)
  have hc : Continuous w := u.cont.if_le
    (v.cont.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd)))
    continuous_fst continuous_const (by rintro ⟨t,s⟩ rfl; exact seam s)
  have hleft {p : ℝ × S} (hp : p.1 ≤ b) : w p = u.f p := ite_eq_left hp
  have hright {p : ℝ × S} (hp : b ≤ p.1) : w p = v.f (p.1,d p.2) := by
    rcases hp.eq_or_lt with he | he
    · obtain ⟨t,s⟩ := p
      change b = t at he
      subst t
      exact (hleft le_rfl).trans (seam s)
    · exact ite_eq_right he.not_ge
  have ql {q : ℝ × S} (hq : q ∈ strip S a c) (hl : q.1 ≤ b) : q ∈ strip S a b :=
    ⟨⟨hq.1.1,hl⟩,trivial⟩
  have qr {q : ℝ × S} (hq : q ∈ strip S a c) (hr : b ≤ q.1) :
      (q.1,d q.2) ∈ strip T b c := ⟨⟨hr,hq.1.2⟩,trivial⟩
  have mark (q : ℝ × S) (hq : q ∈ strip S a c) : w q ∈ B ↔ q.1 ≤ b := by
    by_cases h : q.1 ≤ b
    · exact iff_of_true ((hleft h).symm ▸ (u.bij.mapsTo (ql hq h)).1) h
    · rw [hright (le_of_not_ge h), v.initial_iff hbc.le hB (qr hq (le_of_not_ge h))]
      exact ⟨fun he => le_of_eq he, fun hh => (h hh).elim⟩
  refine ⟨⟨w, hc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ h => hleft h, mark⟩
  · intro q hq
    rcases le_total q.1 b with h | h
    · rw [hleft h]
      have hh := u.bij.mapsTo (ql hq h)
      exact ⟨hBC hh.1,hh.2⟩
    · rw [hright h]
      have hh := v.bij.mapsTo (qr hq h)
      exact ⟨hh.1, fun ha => hh.2 (hAB (interior_subset ha))⟩
  · intro x hx y hy he
    have hh : x.1 ≤ b ↔ y.1 ≤ b := (mark _ hx).symm.trans (he ▸ mark _ hy)
    by_cases h : x.1 ≤ b
    · rw [hleft h, hleft (hh.mp h)] at he
      exact u.bij.injOn (ql hx h) (ql hy (hh.mp h)) he
    · have h' := mt hh.mpr h
      rw [hright (le_of_not_ge h), hright (le_of_not_ge h')] at he
      have he' := v.bij.injOn (qr hx (le_of_not_ge h)) (qr hy (le_of_not_ge h')) he
      exact Prod.ext (congrArg (Prod.fst : ℝ × T → ℝ) he') (d.injective (congrArg Prod.snd he'))
  · intro x hx
    by_cases h : x ∈ B
    · obtain ⟨q,hq,hxq⟩ := u.bij.surjOn (show x ∈ B \ interior A from ⟨h,hx.2⟩)
      exact ⟨q, ⟨⟨hq.1.1,hq.1.2.trans hbc.le⟩,trivial⟩, (hleft hq.1.2).trans hxq⟩
    · obtain ⟨⟨t,s⟩,hq,hxq⟩ := v.bij.surjOn
        (show x ∈ C \ interior B from ⟨hx.1, fun hi => h (interior_subset hi)⟩)
      refine ⟨(t,d.symm s), ⟨⟨hab.le.trans hq.1.1,hq.1.2⟩,trivial⟩,
        (hright hq.1.1).trans ?_⟩
      simpa using hxq
  · simpa only [w, ite_eq_left hab.le] using u.lo
  · calc
      range (fun x => w (c,x)) = range (fun x => v.f (c, d x)) := by
        congr 1
        funext x
        exact hright hbc.le
      _ = _ := (d.surjective.range_comp (fun x => v.f (c,x))).trans v.hi

end Band

end Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct
