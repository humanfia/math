import Submission.Obl.Piccirillo__existsZeroFraming.Disk

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Set Filter Function
open scoped Topology ContDiff Real

noncomputable section

abbrev Params := Plane × Plane

/-- A smooth local branch of polar coordinates away from the origin. -/
theorem polar_inverse (p : Plane) (hp : 0 < radius p) :
    ∃ A : Plane → Plane, RegularAt A p ∧ A p = (radius p,angleOf p) ∧
      ∀ᶠ y in 𝓝 p, polar (A y) = y ∧ 0 < (A y).1 := by
  let x := (radius p,angleOf p)
  have h := polar_reg (z := x) hp.ne'
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ polar x) (LinearMap.ker_eq_bot.mpr h.inj)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := (fderiv ℝ polar x).toLinearMap) h.inj))
  have d : HasFDerivAt polar (e : Plane →L[ℝ] Plane) x := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  let A := h.smooth.localInverse d (by simp)
  have sm : ContDiffAt ℝ ∞ A (polar x) := h.smooth.to_localInverse d (by simp)
  have ds := h.smooth.hasStrictFDerivAt d (by simp)
  have ea : A (polar x) = x := ds.eventually_left_inverse.self_of_nhds
  have er : polar ∘ A =ᶠ[𝓝 (polar x)] id := ds.eventually_right_inverse
  have hh : polar x = p := polar_angle p
  rw [hh] at ea sm er
  refine ⟨A,regularAt_of_leftInverse sm (g := polar) (polar_smooth.differentiable (by simp) _) er,
    ea,er.and ?_⟩
  exact (continuousAt_fst.comp sm.continuousAt).eventually_const_lt (by rw [comp_apply,ea]; exact hp)

/-- Enlarge a change of coordinates by an untouched normal plane. -/
theorem prod_chart {A : Plane → Plane} {p : Plane} (ha : RegularAt A p) (v : Plane) :
    RegularAt (Prod.map A id : Params → Params) (p,v) := by
  refine ⟨(ha.smooth.comp (p,v) contDiffAt_fst).prodMk contDiffAt_snd,?_⟩
  have d := (ha.smooth.differentiableAt (by simp)).hasFDerivAt.prodMap
    (p := (p,v)) (hasFDerivAt_id (𝕜 := ℝ) v)
  rw [d.fderiv]
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  change (fderiv ℝ A p a,b) = (fderiv ℝ A p a',b') at eq
  exact Prod.ext (ha.inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

def rawTube (J : Knot) (N M : ℝ → R3) (p : Params) : R3 :=
  J.curve (angleOf p.1) + p.2.1 • N (angleOf p.1) + p.2.2 • M (angleOf p.1)

def liftedAttach (J : Knot) (N M : ℝ → R3) (z : Params) : FourSpace :=
  (J.curve z.1.2 + z.2.1 • N z.1.2 + z.2.2 • M z.1.2, 1-z.1.1)

theorem tube_unit (J : Knot) {N M : ℝ → R3} (np : Periodic N period) (mp : Periodic M period)
    (t : ℝ) (v : Plane) : rawTube J N M (unitVec t,v) = J.curve t + v.1 • N t + v.2 • M t := by
  have eu := unit_of_mem (p := unitVec t) (mem_circle.mpr (radius_unit _))
  simp only [rawTube,periodic_eq J.periodic eu,periodic_eq np eu,periodic_eq mp eu]

theorem attach_polar (J : Knot) {N M : ℝ → R3} (np : Periodic N period) (mp : Periodic M period)
    {r : ℝ} (hr : 0 < r) (t : ℝ) (v : Plane) :
    attach (rawTube J N M) (polar (r,t),v) = liftedAttach J N M ((r,t),v) := by
  change (rawTube J N M (direction (polar (r,t)),v),1-radius (polar (r,t))) = _
  rw [direction_polar hr,radius_polar hr.le,tube_unit J np mp]
  rfl

theorem lifted_smooth (J : Knot) {N M : ℝ → R3} (ns : ContDiff ℝ ∞ N) (ms : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (liftedAttach J N M) := by
  have js := J.smooth
  unfold liftedAttach
  fun_prop

theorem lifted_regular (J : Knot) {N M : ℝ → R3} (ns : ContDiff ℝ ∞ N) (ms : ContDiff ℝ ∞ M)
    (hi : ∀ t u v w : ℝ, u • deriv J.curve t + v • N t + w • M t = 0 → u=0 ∧ v=0 ∧ w=0)
    (p : Plane) : RegularAt (liftedAttach J N M) (p,0) := by
  let z : Params := (p,0)
  let R := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let T := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have dJ := (J.smooth.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp z T.hasFDerivAt
  have dN := (ns.differentiable (by simp) p.2).hasFDerivAt.comp z T.hasFDerivAt
  have dM := (ms.differentiable (by simp) p.2).hasFDerivAt.comp z T.hasFDerivAt
  have d := ((dJ.add ((X.hasFDerivAt (x := z)).smul dN)).add
    ((Y.hasFDerivAt (x := z)).smul dM)).prodMk ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).sub R.hasFDerivAt)
  refine ⟨(lifted_smooth J ns ms).contDiffAt,?_⟩
  change Injective (fderiv ℝ (liftedAttach J N M) z)
  rw [show fderiv ℝ (liftedAttach J N M) z = _ from d.fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨⟨r,t⟩,⟨x,y⟩⟩ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  simp [z,T,X,Y] at h₁
  have hh := hi p.2 t x y h₁
  change 0-r = 0 at h₂
  simp [hh.1,hh.2.1,hh.2.2,show r=0 by linarith]

theorem raw_local (J : Knot) {N M : ℝ → R3} (np : Periodic N period) (mp : Periodic M period)
    {p : Plane} (hp : 0 < radius p) (v : Plane) : ∃ C : Params → Params,
    RegularAt C (p,v) ∧ C (p,v) = ((radius p,angleOf p),v) ∧
      attach (rawTube J N M) =ᶠ[𝓝 (p,v)] liftedAttach J N M ∘ C := by
  obtain ⟨A,hA,eA,ev⟩ := polar_inverse p hp
  refine ⟨Prod.map A id,prod_chart hA v,Prod.ext eA rfl,?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (p,v)) ev] with q hq
  have eq := attach_polar J np mp hq.2 (A q.1).2 q.2
  change attach (rawTube J N M) (polar (A q.1),q.2) = liftedAttach J N M (A q.1,q.2) at eq
  rw [hq.1] at eq
  exact eq

theorem curve_eq_unit (J : Knot) {s t : ℝ} (he : J.curve s = J.curve t) : unitVec s = unitVec t := by
  have hpair : Periodic (fun u => (J.curve u,unitVec u)) period :=
    fun u => Prod.ext (J.periodic u) (unit_periodic u)
  obtain ⟨a,ha,ea⟩ := hpair.exists_mem_Ico₀ period_pos s
  obtain ⟨b,hb,eb⟩ := hpair.exists_mem_Ico₀ period_pos t
  obtain ⟨ca,ua⟩ := Prod.mk.inj ea
  obtain ⟨cb,ub⟩ := Prod.mk.inj eb
  rw [ua,ub,J.injOn ha hb (ca.symm.trans (he.trans cb))]

def annulus : Set Plane := radius ⁻¹' Icc (1/2) 2

theorem annulus_compact : IsCompact annulus := by
  let K := Icc ((1:ℝ)/2) 2 ×ˢ circle1
  have hc : IsCompact ((fun p : ℝ × Plane => p.1 • p.2) '' K) :=
    (isCompact_Icc.prod circle_compact).image (by fun_prop)
  apply hc.of_isClosed_subset (isClosed_Icc.preimage radius_cont)
  intro p hp
  have h : 0 < radius p := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp.1
  exact ⟨(radius p,direction p),⟨hp,direction_mem h⟩,smul_direction _⟩

/-- On a uniform fiber neighborhood the entire closed annulus embeds
regularly. This includes both radial endpoints of the attaching collar. -/
theorem uniform_collar (J : Knot) {N M : ℝ → R3} (ns : ContDiff ℝ ∞ N) (ms : ContDiff ℝ ∞ M)
    (np : Periodic N period) (mp : Periodic M period)
    (hi : ∀ t u v w : ℝ, u • deriv J.curve t + v • N t + w • M t = 0 → u=0 ∧ v=0 ∧ w=0) :
    ∃ η : ℝ, 0 < η ∧ InjOn (attach (rawTube J N M)) (annulus ×ˢ Metric.ball 0 η) ∧
      ∀ z ∈ annulus ×ˢ Metric.ball 0 η, RegularAt (attach (rawTube J N M)) z := by
  let A := attach (rawTube J N M)
  let K := annulus ×ˢ {(0 : Plane)}
  have pos {p : Plane} (hp : p ∈ annulus) : 0 < radius p :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp.1
  have smooth {p : Plane} (hp : 0 < radius p) (v : Plane) : ContDiffAt ℝ ∞ A (p,v) := by
    obtain ⟨C,hC,_,eq⟩ := raw_local J np mp hp v
    exact (((lifted_smooth J ns ms).contDiffAt).comp (p,v) hC.smooth).congr_of_eventuallyEq eq
  have reg {p : Plane} (hp : p ∈ annulus) : RegularAt A (p,0) := by
    obtain ⟨C,hC,ec,eq⟩ := raw_local J np mp (pos hp) 0
    have hL : RegularAt (liftedAttach J N M) (C (p,0)) := ec ▸ lifted_regular J ns ms hi _
    exact (hL.comp hC).congr eq
  have incl : InjOn A K := by
    rintro ⟨p,v⟩ ⟨hp,rfl⟩ ⟨q,w⟩ ⟨hq,rfl⟩ eq
    obtain ⟨e,h⟩ := Prod.mk.inj eq
    change 1-radius p = 1-radius q at h
    have hr : radius p = radius q := by linarith
    change rawTube J N M (direction p,0) = rawTube J N M (direction q,0) at e
    simp only [rawTube,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] at e
    have eu := curve_eq_unit J e
    rw [unit_of_mem (direction_mem (pos hp)),unit_of_mem (direction_mem (pos hq))] at eu
    exact Prod.ext (by rw [← smul_direction p, ← smul_direction q,hr,eu]) rfl
  obtain ⟨W,hW,hKW,hWi⟩ := incl.exists_isOpen_superset (annulus_compact.prod isCompact_singleton)
    (by rintro ⟨p,v⟩ ⟨hp,rfl⟩; exact (reg hp).smooth.continuousAt)
    (by
      rintro ⟨p,v⟩ ⟨hp,rfl⟩
      obtain ⟨L,_,e⟩ := Submission.Lib.TraceGluing.local_left_inverse (reg hp).smooth (reg hp).inj
      exact ⟨{z | L (A z) = z}, e, fun _ ha _ hb eq => ha.symm.trans ((congrArg L eq).trans hb)⟩)
  have good : {z | Injective (fderiv ℝ A z)} ∈ 𝓝ˢ K := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨p,v⟩ ⟨hp,rfl⟩
    exact (reg hp).smooth.continuousAt_fderiv (by decide)
      (ContinuousLinearMap.isOpen_injective.mem_nhds (reg hp).inj)
  obtain ⟨O,hO,hKO,hOg⟩ := mem_nhdsSet_iff_exists.mp good
  obtain ⟨_,V,_,hV,hK,h0,hprod⟩ := generalized_tube_lemma annulus_compact isCompact_singleton
    (hW.inter hO) (subset_inter hKW hKO)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 rfl))
  have sub : annulus ×ˢ Metric.ball (0 : Plane) η ⊆ W ∩ O := fun z hz => hprod ⟨hK hz.1,hball hz.2⟩
  exact ⟨η,hη,hWi.mono (sub.trans inter_subset_left),fun z hz =>
    ⟨smooth (pos hz.1) z.2,hOg (sub hz).2⟩⟩

private theorem norm_le_radius (v : Plane) : ‖v‖ ≤ radius v := by
  rw [Prod.norm_def, max_le_iff]
  have h := radius_sq v
  have hn := radius_nonneg v
  constructor <;> rw [Real.norm_eq_abs,abs_le] <;> constructor <;>
    nlinarith [sq_nonneg v.1,sq_nonneg v.2]

/-- Rescale both normal directions to fit the prescribed collar, keeping the
parallel at half the new scale. -/
theorem zero_framing (J : Knot) : ∃ tube : Params → R3, IsZeroFraming J tube := by
  obtain ⟨N,M,ns,ms,np,mp,hi,δ,hδ,hf⟩ := exists_framed_parallel J
  obtain ⟨η,hη,hinj,hreg⟩ := uniform_collar J ns ms np mp hi
  let k := min δ (η/2)
  have hk : 0 < k := lt_min hδ (half_pos hη)
  have hkδ : k ≤ δ := min_le_left .. 
  have hkη : k ≤ η/2 := min_le_right ..
  obtain ⟨G,hG,hGne,hGb⟩ := hf (k/2) ⟨half_pos hk,(half_lt_self hk).trans_le hkδ⟩
  let C (z : Params) : Params := (z.1,k • z.2)
  let tube := rawTube J N M ∘ C
  have eqA : attach tube = attach (rawTube J N M) ∘ C := rfl
  let U : Set Params := {p | 1/2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  have hm : MapsTo C U (annulus ×ˢ Metric.ball 0 η) := by
    intro z hz
    refine ⟨⟨hz.1.le,hz.2.1.le⟩,?_⟩
    change k • z.2 ∈ Metric.ball (0:Plane) η
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    linarith [mul_lt_mul_of_pos_left ((norm_le_radius _).trans_lt hz.2.2) hk]
  let inv (z : Params) : Params := (z.1,k⁻¹ • z.2)
  have eC : LeftInverse inv C := fun z => Prod.ext rfl (inv_smul_smul₀ hk.ne' z.2)
  have rc (z : Params) : RegularAt C z := regularAt_of_leftInverse
    (g := inv) (by dsimp [C]; fun_prop) (by dsimp [inv]; fun_prop) (Eventually.of_forall eC)
  have reg (z) (hz : z ∈ U) : RegularAt (attach tube) z := eqA ▸ (hreg _ (hm hz)).comp (rc z)
  have tf (t : ℝ) (v : Plane) : tube (unitVec t,v) =
      J.curve t + (k • v).1 • N t + (k • v).2 • M t := tube_unit J np mp _ _
  refine ⟨tube,fun z hz => (reg z hz).smooth.contDiffWithinAt,eqA ▸ hinj.comp eC.injective.injOn hm,
    fun z hz => (reg z hz).inj,?_,G,hG,hGne,?_⟩
  · apply Subset.antisymm
    · rintro y ⟨u,hu,rfl⟩
      refine ⟨angleOf u,?_⟩
      conv_rhs => rw [← unit_of_mem hu]
      simp [tf]
    · rintro y ⟨t,rfl⟩
      exact ⟨unitVec t,mem_circle.mpr (radius_unit t),by simp [tf]⟩
  · intro u hu v hv
    obtain ⟨s,es⟩ : ∃ s, unitVec s = u := ⟨angleOf u,unit_of_mem hu⟩
    obtain ⟨t,et⟩ : ∃ t, unitVec t = v := ⟨angleOf v,unit_of_mem hv⟩
    subst u; subst v
    rw [hGb,tf,tf]
    simp [smul_eq_mul,div_eq_mul_inv]

end
end Submission.Obl.Piccirillo__existsZeroFraming
