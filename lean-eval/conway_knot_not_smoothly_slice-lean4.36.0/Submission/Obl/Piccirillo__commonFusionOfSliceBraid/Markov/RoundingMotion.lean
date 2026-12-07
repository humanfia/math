import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.OrientedMotion
import Submission.Lib.ProjectedCurveSmoothing

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Lib.ProjectedCurveSmoothing Lib.KnotMotion Lib.OrientedPolygonMoves
open Piccirillo__inscribedPolygonRoundings (period_pos parameter_continuous parameter_periodic)
open scoped Topology unitInterval
noncomputable section

/-- Move a family with period 2π to the unit clock used by oriented polygon lists. -/
def unitClock (f : ℝ → R3) (s : ℝ) : R3 := f (s*period)

theorem unitClock_parameter (P : PLKnot) : unitClock (parameter P) = loop P := by
  funext t
  simp only [unitClock,parameter,loop,mul_div_cancel_right₀ _ period_pos.ne']

theorem unitClock_periodic {f : ℝ → R3} (hp : Periodic f period) : Periodic (unitClock f) 1 :=
  fun t => by simpa only [unitClock,add_mul,one_mul] using hp (t*period)

theorem unitClock_inj {f : ℝ → R3} (inj : InjOn f (Ico 0 period)) : InjOn (unitClock f) (Ico 0 1) := by
  have mem {z : ℝ} (hz : z ∈ Ico 0 1) : z*period ∈ Ico 0 period :=
    ⟨mul_nonneg hz.1 period_pos.le,by simpa using mul_lt_mul_of_pos_right hz.2 period_pos⟩
  exact fun _ hs _ ht eq => mul_right_cancel₀ period_pos.ne' (inj (mem hs) (mem ht) eq)

theorem range_unitClock (f : ℝ → R3) : range (unitClock f) = range f :=
  (OrderIso.mulRight₀ _ period_pos).surjective.range_comp f

theorem LocallyOrdered.unitClock {A : Type*} [TopologicalSpace A] {f : A → ℝ → R3}
    (ho : LocallyOrdered f) : LocallyOrdered (fun a => PolygonClocks.unitClock (f a)) :=
  ho.reparam (fun _ s => s*period) (continuous_snd.mul_const _) (fun _ => strictMono_mul_right_of_pos period_pos)

theorem sample_related_of_period_family {A : Type*} [TopologicalSpace A] [CompactSpace A] [PreconnectedSpace A]
    {ι : Type} [Fintype ι] (f : A → ι → ℝ → R3) (hc : ∀ i, Continuous (fun z : A × ℝ => f z.1 i z.2))
    (hp : ∀ a i, Periodic (f a i) period) (hj : ∀ a i, InjOn (f a i) (Ico 0 period))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) (a b : A) :
    SampleRelated (fun i => unitClock (f a i)) (fun i => unitClock (f b i)) :=
  sample_related_of_family (fun v i => unitClock (f v i))
    (fun i => (hc i).comp (continuous_fst.prodMk (continuous_snd.mul_const _)))
    (fun v i => unitClock_periodic (hp v i)) (fun v i => unitClock_inj (hj v i))
    (fun v i j ne => by simpa only [range_unitClock] using hd v i j ne) (fun i => (ho i).unitClock) a b

theorem smooth_family_ordered {A : Type*} [TopologicalSpace A] (J : A → Knot)
    (vel : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2)) :
    LocallyOrdered (fun a => (J a).curve) := by
  intro a s
  let v := deriv (J a).curve s
  let L := innerSL ℝ v
  have pos : 0 < L v := real_inner_self_pos.mpr ((J a).immersion s)
  have near : ∀ᶠ z : A × ℝ in 𝓝 (a,s), 0 < L (deriv (J z.1).curve z.2) :=
    (L.continuous.comp vel).continuousAt.eventually_const_lt pos
  obtain ⟨U,hU,W,hW,go⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨U,hU,r,hr,L,fun b hb => ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_ball s r) (L.continuous.comp (J b).smooth.continuous).continuousOn
  intro t ht
  have der := L.hasFDerivAt.comp_hasDerivAt t (((J b).smooth.differentiable (by decide) t).hasDerivAt)
  rw [der.deriv]
  exact @go (b,t) ⟨hb,sub (interior_subset ht)⟩

theorem sample_related_of_smooth_family {A : Type*} [TopologicalSpace A] [CompactSpace A] [PreconnectedSpace A]
    {ι : Type} [Fintype ι] (J : A → ι → Knot) (hc : ∀ i, Continuous (fun p : A × ℝ => (J p.1 i).curve p.2))
    (hv : ∀ i, Continuous (fun p : A × ℝ => deriv (J p.1 i).curve p.2))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (J a i).curve) (range (J a j).curve)) (a b : A) :
    SampleRelated (fun i => unitClock (J a i).curve) (fun i => unitClock (J b i).curve) :=
  sample_related_of_period_family (fun t i => (J t i).curve) hc (fun t i => (J t i).periodic)
    (fun t i => (J t i).injOn) hd (fun i => smooth_family_ordered (fun t => J t i) (hv i)) a b

theorem sample_related_of_smooth_motion_clocks {ι : Type} [Fintype ι] (J : I → ι → Knot)
    (hc : ∀ i, Continuous (fun p : I × ℝ => (J p.1 i).curve p.2))
    (hv : ∀ i, Continuous (fun p : I × ℝ => deriv (J p.1 i).curve p.2))
    (hd : ∀ a, Pairwise fun i j => Disjoint (range (J a i).curve) (range (J a j).curve))
    (f g : ι → ℝ → R3)
    (first : ∀ i, Lib.OrientedBraidClosure.Carries id (unitClock (J 0 i).curve) (f i))
    (last : ∀ i, Lib.OrientedBraidClosure.Carries id (unitClock (J 1 i).curve) (g i)) : SampleRelated f g :=
  sample_related_of_oriented_motion (fun a i => unitClock (J a i).curve)
    (fun i => (hc i).comp (continuous_fst.prodMk (continuous_snd.mul_const _)))
    (fun a i => unitClock_periodic (J a i).periodic) (fun a i => unitClock_inj (J a i).injOn)
    (fun a i j ne => by simpa only [range_unitClock] using hd a ne)
    (fun i => (smooth_family_ordered (fun a => J a i) (hv i)).unitClock) f g first last

/-- The fixed polygon itself supplies positive projected secants in its 2π clock. -/
theorem projected_parameter (P : PLKnot) (hs : P.IsSimple) :
    InjOn (parameter P) (Ico 0 period) ∧ LocallyProjected (fun _ : Unit => parameter P) := by
  obtain ⟨H,first,_,_,reg,proj⟩ := Lib.PolygonMotion.projectedMotion_of_fixed_vertices
    (P := P) (Q := P) (fun _ => P) rfl rfl (fun _ => ⟨hs,rfl⟩) (fun _ => continuous_const)
  refine ⟨first ▸ (reg 0).2,fun _ s => ?_⟩
  obtain ⟨L,r,m,hr,hm,near⟩ := proj 0 s
  exact ⟨univ,univ_mem,r,hr,m,hm,L,fun _ _ => first ▸ mem_of_mem_nhds near⟩

private theorem radius_everywhere (P : PLKnot) (hs : P.IsSimple) :
    ∃ R > 0, ∀ s : ℝ, ∃ m > 0, ∃ L, ProjectionBound (parameter P) (ball s R) L m := by
  obtain ⟨R,hR,proj⟩ := uniform_projection_radius (projected_parameter P hs).2
  refine ⟨R,hR,fun s => ?_⟩
  let k := ⌊s/period⌋
  let d := k • period
  have mem : s-d ∈ periodInterval := by
    simpa [d,k,zsmul_eq_mul] using And.intro (Int.sub_floor_div_mul_nonneg s period_pos) (Int.sub_floor_div_mul_lt s period_pos).le
  obtain ⟨m,hm,L,range⟩ := proj () (s-d) mem
  refine ⟨m,hm,L,fun u hu v hv uv => ?_⟩
  have sub {t : ℝ} (ht : t ∈ ball s R) : t-d ∈ ball (s-d) R := by simpa only [mem_ball,dist_sub_right] using ht
  have per (t : ℝ) : parameter P (t-d) = parameter P t := (parameter_periodic P).sub_zsmul_eq k
  simpa only [sub_sub_sub_cancel_right,per] using range (u-d) (sub hu) (v-d) (sub hv) (sub_le_sub_right uv _)

/-- Sufficiently narrow convolution preserves ordered projections and embedding
throughout the straight interpolation from a polygon to its smooth rounding. -/
theorem rounding_motion (P : PLKnot) (hs : P.IsSimple) :
    ∃ R > (0:ℝ), ∀ φ : ContDiffBump (0:ℝ), φ.rOut ≤ R →
      (∀ c : I, InjOn (blend c (parameter P) (mollify φ (parameter P))) (Ico 0 period)) ∧
      LocallyOrdered (fun c : I => blend c (parameter P) (mollify φ (parameter P))) := by
  obtain ⟨inj,proj⟩ := projected_parameter P hs
  obtain ⟨R,hR,all⟩ := radius_everywhere P hs
  obtain ⟨d,dp,reg⟩ := regular_mollifier_radius (q := fun _ : Unit => parameter P)
    ((parameter_continuous P).comp continuous_snd) (fun _ => parameter_periodic P) (fun _ => inj) proj
  refine ⟨min d (R/2),lt_min dp (half_pos hR),fun φ sm => ⟨fun c => (reg φ (sm.trans (min_le_left ..)) () c).1,?_⟩⟩
  intro c s
  obtain ⟨m,hm,L,pos⟩ := all s
  refine ⟨univ,univ_mem,R/2,half_pos hR,L,fun a _ u hu v hv uv => ?_⟩
  have bounds := blend_projection (pos.mono (ball_subset_ball (half_le_self hR.le)))
    (pos.mollify (parameter_continuous P) φ (by linarith [sm.trans (min_le_right d (R/2))])) a
  have e := bounds u hu v hv uv.le
  rw [map_sub] at e
  exact sub_pos.mp ((mul_pos hm (sub_pos.mpr uv)).trans_le e)

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
