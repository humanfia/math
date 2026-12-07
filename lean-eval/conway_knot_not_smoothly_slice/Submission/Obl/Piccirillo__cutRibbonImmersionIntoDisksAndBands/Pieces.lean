import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Assembly

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Set Function Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff

noncomputable section

theorem DiskFamily.of_charts {ι : Type*} [Finite ι] (f : ι → C(↥disk2, Plane))
    (inj : Injective (fun p : ι × ↥disk2 => f p.1 p.2)) :
    DiskFamily (range (fun p : ι × ↥disk2 => f p.1 p.2)) := by
  let e := Finite.equivFin ι
  let E := e.symm.prodCongr (Equiv.refl (↥disk2))
  exact ⟨_,fun i => f (e.symm i),inj.comp E.injective,E.surjective.range_comp (fun p : ι × ↥disk2 => f p.1 p.2)⟩

theorem DiskFamily.of_union {ι : Type*} [Finite ι] (S : ι → Set Plane)
    (h : ∀ i, DiskFamily (S i)) (sep : Pairwise (Disjoint on S)) : DiskFamily (⋃ i, S i) := by
  classical
  choose k f fi fc using h
  let F (i : Σ i, Fin (k i)) := f i.1 i.2
  have mem (i : ι) (j : Fin (k i)) (t : ↥disk2) : f i j t ∈ S i :=
    fc i ▸ mem_range_self (j,t)
  have eq : range (fun p : (Σ i, Fin (k i)) × ↥disk2 => F p.1 p.2) = ⋃ i, S i := by
    ext x
    constructor
    · rintro ⟨⟨⟨i,j⟩,t⟩,rfl⟩
      exact mem_iUnion_of_mem i (mem i j t)
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [← fc i] at hi
      obtain ⟨⟨j,t⟩,rfl⟩ := hi
      exact ⟨(⟨i,j⟩,t),rfl⟩
  rw [← eq]
  apply DiskFamily.of_charts F
  rintro ⟨⟨i,j⟩,t⟩ ⟨⟨l,m⟩,v⟩ he
  change f i j t = f l m v at he
  by_cases il : i = l
  · subst l
    have h' := fi i (a₁ := (j,t)) (a₂ := (m,v)) he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    rfl
  · exact (Set.disjoint_left.mp (sep il) (mem i j t) (he ▸ mem l m v)).elim

theorem DiskFamily.image {S : Set Plane} (h : DiskFamily S) {f : Plane → Plane}
    (hf : ContinuousOn f S) (hi : InjOn f S) : DiskFamily (f '' S) := by
  obtain ⟨k,g,gi,gc⟩ := h
  have inside (i : Fin k) (t : ↥disk2) : g i t ∈ S := gc ▸ mem_range_self (i,t)
  let F (i : Fin k) : C(↥disk2,Plane) := ⟨f ∘ g i,hf.comp_continuous (g i).continuous (inside i)⟩
  refine ⟨k,F,fun p q e => gi (hi (inside _ _) (inside _ _) e),?_⟩
  rw [← gc,← range_comp]
  rfl

private theorem one_disk {f : C(↥disk2,Plane)} (hi : Injective f) : DiskFamily (range f) := by
  refine ⟨1,fun _ => f,fun p q eq => Prod.ext (Subsingleton.elim _ _) (hi eq),?_⟩
  exact (Prod.snd_surjective (α := Fin 1)).range_comp f

theorem diskFamily_convex {S : Set Plane} (hc : IsCompact S) (cv : Convex ℝ S)
    (hne : (interior S).Nonempty) : DiskFamily S := by
  let e := Complex.equivRealProdCLM
  have ball : e '' closedBall 0 1 = disk2 := by
    ext p
    change p ∈ e.toEquiv '' _ ↔ _
    rw [e.toEquiv.image_eq_preimage_symm,mem_preimage,mem_closedBall_zero_iff]
    have eq : ‖e.symm p‖^2 = p.1^2+p.2^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; change p.1*p.1+p.2*p.2 = _; ring
    change ‖e.symm p‖ ≤ 1 ↔ p.1^2+p.2^2 ≤ 1
    constructor <;> intro hp <;> nlinarith [norm_nonneg (e.symm p)]
  obtain ⟨a,_,ha,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv hne hc.isBounded
  rw [hc.isClosed.closure_eq] at ha
  have v : Convex ℝ disk2 := ball ▸ (convex_closedBall (0 : ℂ) 1).linear_image e.toLinearMap
  have ne : (interior disk2).Nonempty := ⟨0,by
    apply interior_maximal (t := {p : Plane | p.1^2+p.2^2 < 1}) (fun x hx => show x.1^2+x.2^2 ≤ 1 from le_of_lt hx)
      (isOpen_lt (by fun_prop) continuous_const)
    norm_num⟩
  obtain ⟨b,_,hb,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall v ne
    Lib.SliceHandle.disk2_compact.isBounded
  rw [Lib.SliceHandle.disk2_compact.isClosed.closure_eq] at hb
  let g := b.trans a.symm
  have im : g '' disk2 = S := by
    change (a.symm ∘ b) '' disk2 = S
    rw [image_comp,hb,← ha]
    exact a.toEquiv.symm_image_image _
  let f : C(↥disk2,Plane) := ⟨fun t => g t,g.continuous.comp continuous_subtype_val⟩
  have hf : range f = S := (range_comp (g := g) (f := Subtype.val)).trans (by rwa [Subtype.range_coe])
  exact hf ▸ one_disk (f := f) (g.injective.comp Subtype.val_injective)

structure BandSlab (K R : Set Plane) (a b : ℝ) where
  count : ℕ
  band : Fin count → Plane → Plane
  smooth : ∀ i, ContDiff ℝ ∞ (band i)
  reg : ∀ i, ∀ u ∈ strip, Injective (fderiv ℝ (band i) u)
  inj : Injective (fun p : Fin count × ↥strip => band p.1 p.2)
  rim : ∀ i, ∀ u ∈ strip, band i u ∈ R ↔ u.2 = 0 ∨ u.2 = 1
  fst : ∀ i, ∀ u ∈ strip, (band i u).1 = a + (b-a)*u.1
  cover : bandsImage band strip = {p ∈ K | p.1 ∈ Icc a b}

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
