-- Adapted from o046/x0235, commit 23a0a58, Submission/Obl/Piccirillo__braidRibbonSurface/AttachRibbonBand.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.SmallRibbonCharts
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.BandRectangles
import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory Set Function Filter Topology
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink Submission.Lib.RibbonImmersion
open scoped ContDiff Topology

/-- Smoothly join two maps defined on neighborhoods of compact pieces
on which their germs agree along the attaching region. -/
theorem join_compact_germs {K N : Set Plane} (hk : IsClosed K) (hn : IsCompact N)
    {f g : Plane → R3} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (glue : ∀ x ∈ K ∩ N, f =ᶠ[𝓝 x] g) :
    ∃ G : Plane → R3, ContDiff ℝ ∞ G ∧ (∀ x ∈ K, G =ᶠ[𝓝 x] f) ∧
      ∀ x ∈ N, G =ᶠ[𝓝 x] g := by
  let V := interior {x | f x = g x}
  have sub : N \ V ⊆ Kᶜ := fun x hx hk => hx.2 (mem_interior_iff_mem_nhds.mpr (glue x ⟨hk,hx.1⟩))
  obtain ⟨β,sβ,_,supp,agrees⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (f := fun _ : Plane => (1:ℝ)) (hn.diff isOpen_interior) hk.isOpen_compl sub contDiffOn_const
  let G (x : Plane) := f x + β x • (g x-f x)
  refine ⟨G,sf.add (sβ.smul (sg.sub sf)),?_,?_⟩
  · intro x hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport β from fun h => supp h hx)]
      with y hy
    simp [G,hy]
  · intro x hx
    by_cases h : x ∈ V
    · filter_upwards [mem_interior_iff_mem_nhds.mp h] with y (hy : f y = g y)
      simp [G,hy]
    · filter_upwards [agrees x ⟨hx,h⟩] with y hy
      simp [G,hy]

/-- After matching the two maps at the feet and confining the new crossings
to the narrow middle strip, the larger immersed surface is again ribbon. -/
theorem ribbon_after_band {K N : Set Plane} (compactN : IsCompact N)
    {g : Plane → R3} (old : IsRibbon K g) (embN : InjOn g N)
    (regN : ∀ x ∈ N, Injective (fderiv ℝ g x)) (clear : Disjoint (doubleLocus K g) N)
    {J : Set ℝ} {ε : ℝ} (pos : 0 < ε) {φ : Plane → Plane} (sφ : ContDiff ℝ ∞ φ)
    (embed : InjOn φ (J ×ˢ Icc (-ε) ε))
    (reg : ∀ p ∈ J ×ˢ Icc (-ε) ε, Injective (fderiv ℝ φ p))
    (place : MapsTo φ (J ×ˢ Icc (-ε) ε) (N \ K))
    (edge : ∀ t ∈ interior J, ∀ s ∈ Icc (-ε) ε,
      φ (t,s) ∈ frontier (K ∪ N) ↔ s = -ε ∨ s = ε)
    (mixed : ∀ x ∈ K, ∀ y ∈ N, x ≠ y → g x = g y → y ∈ φ '' (J ×ˢ Icc (-ε) ε))
    (R : BandRectangles K (doubleLocus K g)ᶜ J g (g ∘ φ) ε) :
    IsRibbon (K ∪ N) g := by
  let S := ⋃ i, R.chart false i '' strip
  have cS : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (R.smooth false i).continuous
  have safe : Disjoint (doubleLocus K g) (N ∪ S) := by
    refine Set.disjoint_left.mpr (fun x hx h => h.elim (Set.disjoint_left.mp clear hx) ?_)
    intro hs
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hs
    exact (R.old_region i hp).2 hx
  obtain ⟨n,A,avoids⟩ := shrink_ribbon_charts old (compactN.isClosed.union cS.isClosed) safe
  let newQ (b : Bool) (i : Fin R.count) : Plane → Plane :=
    if b then φ ∘ R.chart true i else R.chart false i
  have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ε*(2*t-1) ∈ Icc (-ε) ε := by
    constructor <;> nlinarith [mul_nonneg pos.le ht.1,mul_le_mul_of_nonneg_left ht.2 pos.le]
  have onBand (i) {p : Plane} (hp : p ∈ strip) :
      R.chart true i p ∈ J ×ˢ Icc (-ε) ε :=
    ⟨interior_subset (R.band_region i p hp).1, (R.band_region i p hp).2 ▸ bound p.2 hp.2⟩
  have newEmb : Injective (fun u : (Bool × Fin R.count) × ↥strip => newQ u.1.1 u.1.2 u.2) := by
    rintro ⟨⟨b,i⟩,p⟩ ⟨⟨c,j⟩,q⟩ eq
    cases b <;> cases c
    · exact congrArg (fun z : Fin R.count × ↥strip => ((false,z.1),z.2)) (R.embedded false (a₁ := (i,p)) (a₂ := (j,q)) eq)
    · change R.chart false i p = φ (R.chart true j q) at eq
      exact False.elim ((place (onBand j q.2)).2 (eq ▸ interior_subset (R.old_region i p.2).1))
    · change φ (R.chart true i p) = R.chart false j q at eq
      exact False.elim ((place (onBand i p.2)).2 (eq ▸ interior_subset (R.old_region j q.2).1))
    · exact congrArg (fun z : Fin R.count × ↥strip => ((true,z.1),z.2))
        (R.embedded true (a₁ := (i,p)) (a₂ := (j,q)) (embed (onBand i p.2) (onBand j q.2) eq))
  have newLoc (b) (i) (p : Plane) (hp : p ∈ strip) : newQ b i p ∈ N ∪ S := by
    cases b
    · exact Or.inr (mem_iUnion.mpr ⟨i,p,hp,rfl⟩)
    · exact Or.inl (place (onBand i hp)).1
  let Q (b : Bool) : Fin n ⊕ Fin R.count → Plane → Plane := Sum.elim (A.chart b) (newQ b)
  have emb : Injective (fun u : (Bool × (Fin n ⊕ Fin R.count)) × ↥strip => Q u.1.1 u.1.2 u.2) := by
    rintro ⟨⟨b,i|i⟩,p⟩ ⟨⟨c,j|j⟩,q⟩ eq
    · exact congrArg (fun z : (Bool × Fin n) × ↥strip => ((z.1.1,Sum.inl z.1.2),z.2)) (A.embedded (a₁ := ((b,i),p)) (a₂ := ((c,j),q)) eq)
    · change A.chart b i p = newQ c j q at eq
      exact False.elim ((avoids b i p.2) (eq ▸ newLoc c j q q.2))
    · change newQ b i p = A.chart c j q at eq
      exact False.elim ((avoids c j q.2) (eq ▸ newLoc b i p p.2))
    · exact congrArg (fun z : (Bool × Fin R.count) × ↥strip => ((z.1.1,Sum.inr z.1.2),z.2)) (newEmb (a₁ := ((b,i),p)) (a₂ := ((c,j),q)) eq)
  have mid (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ((1/2,u) : Plane) ∈ strip :=
    ⟨⟨by norm_num,by norm_num⟩,hu⟩
  have hit {x y : Plane} (hx : x ∈ K) (hy : y ∈ N) (ne : x ≠ y) (eq : g x = g y) :
      ∃ i u, u ∈ Icc (0:ℝ) 1 ∧ x = newQ false i (1/2,u) ∧ y = newQ true i (1/2,u) := by
    obtain ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩ := mixed x hx y hy ne eq
    obtain ⟨i,u,hu,ha,hb⟩ := (R.collisions x hx t ht s hs).mp eq
    exact ⟨i,u,hu,ha.symm,congrArg φ hb.symm⟩
  have double (i : Fin R.count) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      g (newQ false i (1/2,u)) = g (newQ true i (1/2,u)) := by
    have hp := mid u hu
    have hband := onBand i hp
    apply (R.collisions _ (interior_subset (R.old_region i hp).1) _ hband.1 _ hband.2).mpr
    exact ⟨i,u,hu,rfl,rfl⟩
  apply RibbonMarking.isRibbon (K := K ∪ N) (g := g) (ι := Fin n ⊕ Fin R.count) _ old.1 (fun x hx => hx.elim (old.2.1 x) (regN x))
  refine ⟨Q,?_,?_,emb,?_,?_⟩
  · rintro b (i|j)
    · exact A.smooth b i
    · cases b
      · exact R.smooth false j
      · exact sφ.comp (R.smooth true j)
  · rintro b (i|j) p hp
    · exact A.regular b i p hp
    · cases b
      · exact R.regular false j p hp
      · change Injective (fderiv ℝ (φ ∘ R.chart true j) p)
        rw [fderiv_comp p (sφ.differentiable (by decide) _) ((R.smooth true j).differentiable (by decide) _)]
        exact (reg _ (onBand j hp)).comp (R.regular true j p hp)
  · rintro b (i|j) p hp
    · obtain ⟨hk,front⟩ := A.location b i p hp
      have hn : A.chart b i p ∉ N := fun h => avoids b i hp (Or.inl h)
      have same : K ∪ N =ᶠ[𝓝 (A.chart b i p)] K := by
        filter_upwards [compactN.isClosed.isOpen_compl.mem_nhds hn] with x hx
        exact or_iff_left hx
      refine ⟨Or.inl hk,?_⟩
      change (A.chart b i p ∈ closure (K ∪ N) ∧ A.chart b i p ∉ interior (K ∪ N)) ↔ _
      rw [and_iff_right (subset_closure (Or.inl hk)),same.mem_interior_iff]
      simpa only [frontier,Set.mem_sdiff,and_iff_right (subset_closure hk)] using front
    · cases b
      · have inside := interior_mono (subset_union_left (t := N)) (R.old_region j hp).1
        exact ⟨interior_subset inside,by simp [Q,newQ,frontier,inside]⟩
      · obtain ⟨ht,hs⟩ := R.band_region j p hp
        refine ⟨Or.inr (place (onBand j hp)).1,?_⟩
        change φ (R.chart true j p) ∈ frontier (K ∪ N) ↔ true = true ∧ _
        simp only [true_and, eq_self]
        have h := edge _ ht _ (onBand j hp).2
        rw [Prod.mk.eta,hs] at h
        refine h.trans (or_congr ?_ ?_)
        · constructor
          · intro e
            have := mul_left_cancel₀ pos.ne' (show ε*(2*p.2-1)=ε*(-1) by simpa using e)
            linarith
          · intro e
            rw [e]
            ring
        · constructor
          · intro e
            have := mul_left_cancel₀ pos.ne' (show ε*(2*p.2-1)=ε*1 by simpa using e)
            linarith
          · intro e
            rw [e]
            ring
  · intro x hx y hy ne
    constructor
    · intro eq
      by_cases hox : x ∈ K
      · by_cases hoy : y ∈ K
        · obtain ⟨b,i,t,h⟩ := (A.collisions x hox y hoy ne).mp eq
          exact ⟨b,.inl i,t,h⟩
        · obtain ⟨i,t,h⟩ := hit hox (hy.resolve_left hoy) ne eq
          exact ⟨false,.inr i,t,h⟩
      · have hnx := hx.resolve_left hox
        by_cases hoy : y ∈ K
        · obtain ⟨i,t,ht,hy',hx'⟩ := hit hoy hnx ne.symm eq.symm
          exact ⟨true,.inr i,t,ht,hx',hy'⟩
        · exact (ne (embN hnx (hy.resolve_left hoy) eq)).elim
    · rintro ⟨b,(i|j),t,ht,rfl,rfl⟩
      · exact (A.collisions _ (A.location b i _ (mid t ht)).1 _ (A.location (!b) i _ (mid t ht)).1 ne).mpr
          ⟨b,i,t,ht,rfl,rfl⟩
      · cases b
        · exact double j ht
        · exact (double j ht).symm

/-- Glue the old and new spatial parametrizations, preserving their prescribed
germs on both compact pieces. -/
theorem attach_ribbon_band {K N : Set Plane} (closedK : IsClosed K) (compactN : IsCompact N)
    {f Y : Plane → R3} (old : IsRibbon K f) (smoothY : ContDiff ℝ ∞ Y) (embN : InjOn Y N)
    (regN : ∀ x ∈ N, Injective (fderiv ℝ Y x)) (clear : Disjoint (doubleLocus K f) N)
    (glue : ∀ x ∈ K ∩ N, f =ᶠ[𝓝 x] Y)
    {J : Set ℝ} {ε : ℝ} (pos : 0 < ε) {φ : Plane → Plane} (sφ : ContDiff ℝ ∞ φ)
    (embed : InjOn φ (J ×ˢ Icc (-ε) ε))
    (reg : ∀ p ∈ J ×ˢ Icc (-ε) ε, Injective (fderiv ℝ φ p))
    (place : MapsTo φ (J ×ˢ Icc (-ε) ε) (N \ K))
    (edge : ∀ t ∈ interior J, ∀ s ∈ Icc (-ε) ε,
      φ (t,s) ∈ frontier (K ∪ N) ↔ s = -ε ∨ s = ε)
    (mixed : ∀ x ∈ K, ∀ y ∈ N, x ≠ y → f x = Y y → y ∈ φ '' (J ×ˢ Icc (-ε) ε))
    (R : BandRectangles K (doubleLocus K f)ᶜ J f (Y ∘ φ) ε) :
    ∃ G, IsRibbon (K ∪ N) G ∧ (∀ x ∈ K, G =ᶠ[𝓝 x] f) ∧ ∀ x ∈ N, G =ᶠ[𝓝 x] Y := by
  obtain ⟨G,sG,hK,hN⟩ := join_compact_germs closedK compactN old.1 smoothY glue
  have onK : EqOn G f K := fun x hx => (hK x hx).self_of_nhds
  have onN : EqOn G Y N := fun x hx => (hN x hx).self_of_nhds
  have D : doubleLocus K G = doubleLocus K f := by
    ext x
    apply and_congr_right
    intro hx
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    rw [onK hx,onK hy]
  have ribG : IsRibbon K G := by
    obtain ⟨_,df,n,q,sq,dq,inj,loc,hit⟩ := old
    exact ⟨sG,fun x hx => by rw [(hK x hx).fderiv_eq]; exact df x hx,n,q,sq,dq,inj,loc,
      fun x hx y hy ne => by rw [onK hx,onK hy]; exact hit x hx y hy ne⟩
  refine ⟨G,?_,hK,hN⟩
  apply ribbon_after_band compactN ribG (embN.congr onN.symm)
    (fun x hx => by rw [(hN x hx).fderiv_eq]; exact regN x hx) (D ▸ clear) pos sφ embed reg place edge
  · intro x hx y hy ne eq
    rw [onK hx,onN hy] at eq
    exact mixed x hx y hy ne eq
  · rw [D]
    refine { R with collisions := ?_ }
    intro x hx t ht s hs
    change (G x = G (φ (t,s))) ↔ _
    rw [onK hx,onN (place (show (t,s) ∈ J ×ˢ Icc (-ε) ε from ⟨ht,hs⟩)).1]
    exact R.collisions x hx t ht s hs

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
