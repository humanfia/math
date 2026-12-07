import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.FiberChange

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff Manifold

noncomputable section

abbrev slabSet (K : Set Plane) (a b : ℝ) := {p ∈ K | p.1 ∈ Icc a b}

def segAt (a b t : ℝ) := a + (b-a)*t

theorem segAt_zero (a b : ℝ) : segAt a b 0 = a := by simp [segAt]

theorem segAt_one (a b : ℝ) : segAt a b 1 = b := by simp [segAt]

theorem segAt_mono {a b : ℝ} (ab : a < b) : StrictMono (segAt a b) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr ab)) _

theorem segAt_mem {a b t : ℝ} (ab : a < b) : segAt a b t ∈ Icc a b ↔ t ∈ Icc 0 1 := by
  change _ ≤ _ ∧ _ ≤ _ ↔ 0 ≤ t ∧ t ≤ 1
  simpa only [segAt_zero,segAt_one] using (and_congr
    ((segAt_mono ab).le_iff_le (a := 0) (b := t)) ((segAt_mono ab).le_iff_le (a := t) (b := 1)))

theorem segAt_open {a b t : ℝ} (ab : a < b) : segAt a b t ∈ Ioo a b ↔ t ∈ Ioo 0 1 := by
  change _ < _ ∧ _ < _ ↔ 0 < t ∧ t < 1
  simpa only [segAt_zero,segAt_one] using (and_congr
    ((segAt_mono ab).lt_iff_lt (a := 0) (b := t)) ((segAt_mono ab).lt_iff_lt (a := t) (b := 1)))

theorem segAt_image {a b : ℝ} (ab : a < b) : segAt a b '' Icc 0 1 = Icc a b := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (segAt_mem ab).mpr ht
  · intro hx
    have v : segAt a b ((x-a)/(b-a)) = x := by dsimp [segAt]; field_simp [sub_ne_zero.mpr ab.ne']; ring
    exact ⟨_,(segAt_mem ab).mp (by rwa [v]),v⟩

theorem BandSlab.width_image {K R : Set Plane} {a b : ℝ} (B : BandSlab K R a b) (ab : a < b) :
    bandsImage B.band width = {p ∈ K | p.1 ∈ Ioo a b} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hx
    have hs := width_subset_strip hu
    have mem : B.band i u ∈ bandsImage B.band strip := mem_iUnion_of_mem i (mem_image_of_mem _ hs)
    rw [B.cover] at mem
    refine ⟨mem.1,?_⟩
    rw [B.fst i u hs]
    exact (segAt_open ab).mpr hu.1
  · rintro ⟨hx,hx'⟩
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (show x ∈ bandsImage B.band strip from B.cover ▸ ⟨hx,Ioo_subset_Icc_self hx'⟩)
    rw [B.fst i u hu] at hx'
    exact mem_iUnion_of_mem i ⟨u,⟨(segAt_open ab).mp hx',hu.2⟩,rfl⟩

theorem BandSlab.disks {K R : Set Plane} {a b : ℝ} (B : BandSlab K R a b) :
    DiskFamily (slabSet K a b) := by
  unfold slabSet
  rw [← B.cover]
  have sd : DiskFamily strip := by
    apply diskFamily_convex (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    change (interior (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).Nonempty
    simp only [interior_prod_eq,interior_Icc]
    exact (nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)
  apply DiskFamily.of_union
  · intro i
    exact sd.image (B.smooth i).continuous.continuousOn fun u hu v hv eq =>
      congrArg (fun p : Fin B.count × ↥strip => p.2.val)
        (B.inj (a₁ := (i,⟨u,hu⟩)) (a₂ := (i,⟨v,hv⟩)) eq)
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
    exact ne (congrArg Prod.fst (B.inj (a₁ := (i,⟨u,hu⟩)) (a₂ := (j,⟨v,hv⟩)) h.symm))

private def rectangle (a b l h : ℝ) (p : Plane) : Plane := (segAt a b p.1,segAt l h p.2)

private theorem rectangle_smooth (a b l h : ℝ) : ContDiff ℝ ∞ (rectangle a b l h) := by
  unfold rectangle segAt; fun_prop

private theorem rectangle_reg {a b l h : ℝ} (ab : a < b) (lh : l < h) (p : Plane) :
    Injective (fderiv ℝ (rectangle a b l h) p) := by
  let F (v : Plane) := ((v.1-a)/(b-a),(v.2-l)/(h-l))
  have sf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have eq : F ∘ rectangle a b l h = id := by
    ext v <;> dsimp [F,rectangle,segAt] <;> field_simp [sub_ne_zero.mpr ab.ne',sub_ne_zero.mpr lh.ne'] <;> ring
  have d := fderiv_comp p (sf.differentiable (by decide) _) ((rectangle_smooth a b l h).differentiable (by decide) _)
  rw [eq,fderiv_id] at d
  exact Injective.of_comp (show Injective ((fderiv ℝ F _).comp (fderiv ℝ (rectangle a b l h) p)) from by rw [← d]; exact injective_id)

theorem FiberChange.injOn {c : ℝ} (D : FiberChange c) {A : Set ℝ}
    (good : ∀ x ∈ A, Injective (fun v : ℝ => D.y (x,v))) :
    InjOn D.plane (Prod.fst ⁻¹' A) := by
  rintro ⟨x,y⟩ hx ⟨z,v⟩ hz eq
  obtain ⟨rfl,ey⟩ := Prod.mk.inj eq
  exact Prod.ext rfl (good x hx ey)

theorem FiberChange.image_slice {c : ℝ} (D : FiberChange c) (K : Set Plane) {a b : ℝ}
    (onto : ∀ x ∈ Icc a b, Surjective (fun v : ℝ => D.y (x,v))) :
    D.plane '' slabSet (D.plane ⁻¹' K) a b = slabSet K a b := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · rintro ⟨hp,hx⟩
    obtain ⟨v,hv⟩ := onto _ hx p.2
    have eq : D.plane (p.1,v) = p := Prod.ext rfl hv
    exact ⟨(p.1,v),⟨eq ▸ hp,hx⟩,eq⟩

theorem band_of_product {K R : Set Plane} {a b c : ℝ} (ab : a < b) (D : FiberChange c)
    (agree : ∀ x ∈ Icc a b, ∀ y, D.agrees K R (x,y))
    (iso : ∀ x ∈ Icc a b, Bijective (fun v : ℝ => D.y (x,v)))
    (reg : ∀ x ∈ Icc a b, ∀ y, Injective (fderiv ℝ D.plane (x,y)))
    (J : Intervals (fiber K c)) (edge : fiber R c = frontier (fiber K c)) :
    Nonempty (BandSlab K R a b) := by
  let F (i : Fin J.count) := rectangle a b (J.lo i) (J.hi i)
  have xm (i) {u : Plane} (hu : u ∈ strip) : (F i u).1 ∈ Icc a b := (segAt_mem ab).mpr hu.1
  have ym (i) {u : Plane} (hu : u ∈ strip) : (F i u).2 ∈ Icc (J.lo i) (J.hi i) := (segAt_mem (J.lt i)).mpr hu.2
  have dinj := D.injOn (fun x hx => (iso x hx).1)
  refine ⟨⟨J.count,fun i => D.plane ∘ F i,fun i => D.smooth_plane.comp (rectangle_smooth ..),?_,?_,?_,fun _ _ _ => rfl,?_⟩⟩
  · intro i u hu
    rw [fderiv_comp u (D.smooth_plane.differentiable (by decide) _) ((rectangle_smooth ..).differentiable (by decide) _)]
    exact (reg _ (xm i hu) _).comp (rectangle_reg ab (J.lt i) u)
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have eqf := dinj (x₁ := F i u) (x₂ := F j v) (xm _ u.2) (xm _ v.2) eq
    have ij : i = j := by
      by_contra ne
      exact disjoint_left.mp (J.disj ne) (ym _ u.2) (eqf ▸ ym _ v.2)
    subst j
    exact Prod.ext rfl (Subtype.ext (Prod.ext ((segAt_mono ab).injective (congrArg Prod.fst eqf))
      ((segAt_mono (J.lt i)).injective (congrArg Prod.snd eqf))))
  · intro i u hu
    change D.plane (F i u) ∈ R ↔ _
    rw [(agree _ (xm i hu) _).2,edge,J.ends _ _ (ym i hu)]
    have m := (segAt_mono (J.lt i)).injective
    change segAt _ _ u.2 = _ ∨ segAt _ _ u.2 = _ ↔ _
    simpa only [segAt_zero,segAt_one] using or_congr
      (m.eq_iff (a := u.2) (b := 0)) (m.eq_iff (a := u.2) (b := 1))
  · ext p
    constructor
    · rintro hp
      obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hp
      exact ⟨(agree _ (xm i hu) _).1.mpr (J.cover.subset (mem_iUnion_of_mem i (ym _ hu))),xm i hu⟩
    · rintro ⟨hp,hx⟩
      obtain ⟨v,hv⟩ := (iso _ hx).2 p.2
      have eq : D.plane (p.1,v) = p := Prod.ext rfl hv
      have mem := (agree _ hx v).1.mp (eq ▸ hp)
      rw [← J.cover] at mem
      obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      obtain ⟨u,hu,e1⟩ := (segAt_image ab) ▸ hx
      obtain ⟨t,ht,e2⟩ := (segAt_image (J.lt i)) ▸ hi
      exact mem_iUnion_of_mem i ⟨(u,t),⟨hu,ht⟩,(congrArg D.plane (Prod.ext e1 e2)).trans eq⟩

theorem regular_slabs {K R : Set Plane} (P : SweepRegion K R) {c : ℝ}
    (clear : c ∉ Prod.fst '' P.turns) :
    ∃ U ∈ 𝓝 c, ∀ a b, a < b → Icc a b ⊆ U → Nonempty (BandSlab K R a b) := by
  have nc (y : ℝ) : (c,y) ∉ P.turns := fun h => clear (mem_image_of_mem Prod.fst h)
  obtain ⟨D,agree,_⟩ := normalize_fiber P c
  have ag : ∀ᶠ x in 𝓝 c, ∀ y, D.agrees K R (x,y) := by
    simpa using D.uniform P isClosed_univ (fun y _ => agree y (nc y))
  obtain ⟨J⟩ := intervals_of_compact (compact_fiber P.compact c)
    ((P.finite_fiber c).subset (P.fiber_frontier c)) (fun y hy => P.thick_regular hy (nc y))
  have eq : fiber R c = frontier (fiber K c) := by
    refine Subset.antisymm (fun y hy => ?_) (P.fiber_frontier c)
    obtain ⟨G⟩ := P.regular _ hy (nc y)
    exact (halfline_section (G.section_germ.mono fun _ h => h.1)).1
  refine ⟨_,ag.and (D.diffeo.and D.regular),fun a b ab sub => ?_⟩
  apply band_of_product ab D (fun x hx => (sub hx).1) _ (fun x hx => (sub hx).2.2) J eq
  intro x hx
  obtain ⟨e,he⟩ := (sub hx).2.1
  rw [← funext he]
  exact e.bijective

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
