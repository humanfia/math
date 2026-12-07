-- Adapted from o046/x0235, commit 23a0a58, Submission/Obl/Piccirillo__braidRibbonSurface/SmallRibbonCharts.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.DoubleLocus

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory Set Function Filter Topology
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion Submission.Lib.BandedUnlink
open scoped ContDiff Topology

/-- Marked rectangles, with an arbitrary index type so that old and new
rectangles may be joined by a disjoint sum. -/
structure RibbonMarking (K : Set Plane) (g : Plane → R3) (ι : Type*) where
  chart : Bool → ι → Plane → Plane
  smooth : ∀ b i, ContDiff ℝ ∞ (chart b i)
  regular : ∀ b i, ∀ u ∈ strip, Injective (fderiv ℝ (chart b i) u)
  embedded : Injective (fun p : (Bool × ι) × ↥strip => chart p.1.1 p.1.2 p.2)
  location : ∀ b i, ∀ u ∈ strip, chart b i u ∈ K ∧
    (chart b i u ∈ frontier K ↔ b = true ∧ (u.2 = 0 ∨ u.2 = 1))
  collisions : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (g x = g y ↔
    ∃ b i t, t ∈ Icc (0 : ℝ) 1 ∧ x = chart b i (1/2,t) ∧ y = chart (!b) i (1/2,t))

theorem RibbonMarking.isRibbon {K : Set Plane} {g : Plane → R3} {ι : Type*} [Fintype ι]
    (A : RibbonMarking K g ι) (sg : ContDiff ℝ ∞ g) (dg : ∀ x ∈ K, Injective (fderiv ℝ g x)) :
    IsRibbon K g := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨sg,dg,_,fun b i => A.chart b (e i),fun b i => A.smooth b (e i),
    fun b i => A.regular b (e i),?_,fun b i => A.location b (e i),?_⟩
  · rintro ⟨⟨b,i⟩,x⟩ ⟨⟨c,j⟩,y⟩ h
    have eq := A.embedded (a₁ := ((b,e i),x)) (a₂ := ((c,e j),y)) h
    obtain ⟨⟨rfl,ij⟩,rfl⟩ := Prod.mk.inj eq |>.imp_left Prod.mk.inj
    exact congrArg (fun k => ((b,k),x)) (e.injective ij)
  · intro x hx y hy ne
    rw [A.collisions x hx y hy ne]
    constructor
    · rintro ⟨b,i,t,h⟩
      exact ⟨b,e.symm i,t,by simpa using h⟩
    · rintro ⟨b,i,t,h⟩
      exact ⟨b,e i,t,h⟩

/-- Marked double rectangles can be narrowed to miss any closed set disjoint
from the double locus itself. Their central lines and endpoints stay fixed. -/
theorem shrink_ribbon_charts {K : Set Plane} {g : Plane → R3} (ribbon : IsRibbon K g)
    {S : Set Plane} (closed : IsClosed S) (clear : Disjoint (doubleLocus K g) S) :
    ∃ (n : ℕ) (A : RibbonMarking K g (Fin n)), ∀ b i, MapsTo (A.chart b i) strip Sᶜ := by
  obtain ⟨_,_,n,q,sq,dq,inj,loc,dbl⟩ := ribbon
  let slim (a : ℝ) (x : Plane) : Plane := (a * (x.1-1/2)+1/2,x.2)
  have axis (a t : ℝ) : slim a (1/2,t) = (1/2,t) := by simp [slim]
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ((1/2,t) : Plane) ∈ strip :=
    ⟨⟨by norm_num,by norm_num⟩,ht⟩
  have miss (i : Bool × Fin n) : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ strip, q i.1 i.2 (slim a x) ∉ S := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro x hx
    have hmid := pos x.2 hx.2
    have hleft := (loc i.1 i.2 _ hmid).1
    have hright := (loc (!i.1) i.2 _ hmid).1
    have ne : q i.1 i.2 (1/2,x.2) ≠ q (!i.1) i.2 (1/2,x.2) := by
      intro h
      have e := inj (a₁ := (i,⟨_,hmid⟩)) (a₂ := ((!i.1,i.2),⟨_,hmid⟩)) h
      have eq : i.1 = !i.1 := congrArg (fun z : (Bool × Fin n) × ↥strip => z.1.1) e
      cases h : i.1 <;> simp [h] at eq
    have inD : q i.1 i.2 (1/2,x.2) ∈ doubleLocus K g :=
      ⟨hleft,_,hright,ne,(dbl _ hleft _ hright ne).mpr ⟨i.1,i.2,_,hx.2,rfl,rfl⟩⟩
    have cont : Continuous (fun z : ℝ × Plane => q i.1 i.2 (slim z.1 z.2)) :=
      (sq ..).continuous.comp (by dsimp [slim]; fun_prop)
    apply (closed.isOpen_compl.preimage cont).mem_nhds
    simpa [slim] using Set.disjoint_left.mp clear inD
  obtain ⟨a,ha,small,ok⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ i : Bool × Fin n, ∀ x ∈ strip, q i.1 i.2 (slim a x) ∉ S := by
    have near := (eventually_all.mpr miss).and (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
    obtain ⟨a,⟨h,hs⟩,ha⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    exact ⟨a,ha,hs,h⟩
  have into : MapsTo (slim a) strip strip := by
    intro x hx
    obtain ⟨⟨l,r⟩,y⟩ := hx
    refine ⟨⟨?_,?_⟩,y⟩ <;> dsimp [slim] <;> nlinarith [mul_nonneg ha.le l,mul_le_mul_of_nonneg_left r ha.le]
  have ss : ContDiff ℝ ∞ (slim a) := by dsimp [slim]; fun_prop
  let inv (x : Plane) : Plane := ((x.1-1/2)/a+1/2,x.2)
  have left : LeftInverse inv (slim a) := by
    rintro ⟨x,y⟩
    simp [inv,slim,ha.ne']
  have iSlim := left.injective
  have ds (u : Plane) : Injective (fderiv ℝ (slim a) u) := by
    have dg : Differentiable ℝ inv := by dsimp [inv]; fun_prop
    have e := ((dg _).hasFDerivAt.comp u (ss.differentiable (by decide) u).hasFDerivAt).fderiv
    rw [show inv ∘ slim a = id from funext left,fderiv_id] at e
    intro v w h
    change ContinuousLinearMap.id ℝ Plane v = ContinuousLinearMap.id ℝ Plane w
    rw [e]
    exact congrArg (fderiv ℝ inv (slim a u)) h
  refine ⟨n,⟨fun b i => q b i ∘ slim a,fun b i => (sq b i).comp ss,?_,?_,?_,?_⟩,
    fun b i x hx => ok (b,i) x hx⟩
  · intro b i u hu
    rw [fderiv_comp u ((sq b i).differentiable (by decide) _) (ss.differentiable (by decide) _)]
    exact (dq b i _ (into hu)).comp (ds u)
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have e := inj (a₁ := (i,⟨_,into u.2⟩)) (a₂ := (j,⟨_,into v.2⟩)) h
    obtain ⟨ij,uv⟩ := Prod.mk.inj e
    exact Prod.ext ij (Subtype.ext (iSlim (congrArg Subtype.val uv)))
  · exact fun b i u hu => loc b i _ (into hu)
  · intro x hx y hy ne
    simpa only [comp_apply,axis] using dbl x hx y hy ne

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
