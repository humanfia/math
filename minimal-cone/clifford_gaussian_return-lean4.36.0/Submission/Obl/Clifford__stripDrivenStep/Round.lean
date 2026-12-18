import Submission.Obl.Clifford__localGraphStep.Sphere

/-! The fixed-dimensional round equation with a bound linear in the parameter.
We exclude singular directions on a fixed larger ball, and exclude boundary
solutions on a shrinking ball by compactness after division by its radius. -/
open Set Filter CliffordGaussianReturn
open Submission.Lib.CliffordRound Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev
open Submission.Obl.Clifford__localGraphStep Submission.Obl.Clifford__roundCompactness
open Submission.Obl.Clifford__roundProjection
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep.Round

variable {k : ℕ} {Q : Operator k} {P : Patch Q} {u : Fn k} {a b : ℝ}

def InjectiveAtZero (Q : Operator k) :=
  ∀ v : Fn k, Edge v → ¬ ∀ p ∈ shell k, linear Q 0 0 v p = 0

structure Sample (P : Patch Q) where
  a : ℝ
  b : ℝ
  u : Fn k
  pos : 0 < a
  small : a ≤ P.radius
  param : |b| ≤ 1
  sol : ∃ n, Projected Q a b n u

namespace Sample
variable (x : Sample P)

theorem unit : UnitBall x.u := x.sol.choose_spec.1

theorem inc (P : Patch Q) :
    Increment P.K (@Sample.a k Q P) (fun x => input x.a x.b x.u)
      (fun _ => center) (fun x => variation x.b x.u) := by
  refine ⟨P.compact,pos,fun _ _ => rfl,
    ⟨1,fun x _ hp => variation_bound x.param x.unit hp⟩,?_⟩
  intro y p hp z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [input,add_sub_cancel_left]
  apply P.mem p hp
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,Real.norm_eq_abs,abs_of_pos y.pos]
  exact (mul_le_of_le_one_left (mul_nonneg y.pos.le (norm_nonneg _)) ht.2).trans
    ((mul_le_of_le_one_right y.pos.le (variation_bound y.param y.unit hp)).trans y.small)

theorem inside : InPatch P x.a x.b x.u := (inc P).end_mem x

theorem estimate (P : Patch Q) (hQ : Regular Q) :
    ∃ M : ℕ → ℝ, ∀ y : Sample P, Energy M y.u := by
  let mat := fun y : Sample P => matrix Q y.a y.b y.u
  have ell (y : Sample P) : Elliptic P.radius (mat y) :=
    fun p hp z => (P.safe _ (y.inside p hp)).lower z
  refine energy_quasi (G := fun y : Sample P => lower Q y.a y.b y.u)
    P.pos ell unit (fun y => ?_) ?_
  · obtain ⟨n,h⟩ := y.sol
    exact ⟨n,h.2.1,orthogonal_scale h.2.2 (normalized hQ y.pos y.b y.u)⟩
  intro S hs
  have h₀ := components_center S
  have h₁ := components_variation param hs
  have hv : Components S 1 (fun y : Sample P => input y.a y.b y.u) := by
    refine ⟨fun y p hp => (h₀.sm y p hp).add
      ((contDiffAt_const (c := y.a)).fun_smul (h₁.sm y p hp)),fun L => ?_⟩
    have ha (y : Sample P) : |y.a| ≤ 1 := by rw [abs_of_pos y.pos]; exact y.small.trans P.small
    have hl := (h₀.lin L).add ((Tame.param ha).mul (h₁.lin L)
      (a := 0) (Nat.zero_le _) le_rfl (by decide))
    simp only [Function.comp_def,input,map_add,map_smul,smul_eq_mul]
    exact hl
  exact ⟨fun i j => hv.comp P.compact (A_entry P i j) (inc P).end_mem,
    (inc P).tame hv h₀ h₁ (fun y hy => (P.safe y hy).2.1)⟩
end Sample

theorem no_edge (P : Patch Q) (hQ : Regular Q) (hi : InjectiveAtZero Q) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ∀ b : ℝ, |b| ≤ d → ∀ u : Fn k, Projected Q a b n u → ¬ Edge u := by
  obtain ⟨M,hM⟩ := Sample.estimate P hQ
  by_contra! h
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have sel (i : ℕ) : ∃ x : Sample P, x.a < d i ∧ |x.b| ≤ d i ∧
      ∃ n ≥ i, Projected Q x.a x.b n x.u ∧ Edge x.u := by
    have hd₀ : 0 < d i := hd i
    have ht := h (min (d i) 1) ⟨lt_min hd₀ zero_lt_one,min_le_right _ _⟩
    obtain ⟨a,ha,ha₀,ha',ha''⟩ := (ht.and_eventually (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds hd₀).and (eventually_lt_nhds P.pos) |>.filter_mono
        nhdsWithin_le_nhds))).exists
    obtain ⟨n,hn,b,hb,u,hu,he⟩ := frequently_atTop.mp ha i
    exact ⟨⟨a,b,u,ha₀,ha''.le,(le_min_iff.mp hb).2,n,hu⟩,ha',(le_min_iff.mp hb).1,n,hn,hu,he⟩
  choose x hx hb n hn hu he using sel
  have ha : Tendsto (fun i => (x i).a) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (x i).pos.le) (fun i => (hx i).le) hd',
      Eventually.of_forall fun i => (x i).pos⟩
  have hb' : Tendsto (fun i => (x i).b) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun _ => abs_nonneg _) hb hd')
  obtain ⟨s,v,hs,hv,hl⟩ := extractWords (u := fun i => (x i).u)
    (fun i => (x i).unit.1) (fun i => hM (x i))
  apply hi v (hl.edge hv (fun i => he _))
  have hm := scaledZeroLimit P hl (ha.comp hs.tendsto_atTop) (hb'.comp hs.tendsto_atTop)
  have hz := hm.vanish ((zeroPatch P v).tangent hv hv)
    (Eventually.of_forall fun i => (x (s i)).inside.scaled (x _).unit.1)
    ((tendsto_atTop_mono hn tendsto_id).comp hs.tendsto_atTop)
    (Eventually.of_forall fun i => orthogonal_scale ((hu (s i)).2.2)
      (normalized hQ (x _).pos _ _))
  exact fun p hp => (atOrigin P hv hv p hp).trans (hz p hp)

theorem limit_energy {U : ℕ → Fn k} {M : ℕ → ℝ}
    (hs : ∀ i, Smooth (U i)) (hl : WordLimit U u)
    (he : ∀ i, Energy M (U i)) : Energy M u := by
  intro I
  have hm : Moving (fun i => word I (U i) * word I (U i)) (word I u * word I u) :=
    fun s ht p hp x hx h => (hl I s ht p hp x hx h).mul (hl I s ht p hp x hx h)
  have hc (i) : ContinuousOn (word I (U i)) (shell k) :=
    fun p hp => (smooth_word (hs i) I p hp).continuousAt.continuousWithinAt
  rw [← mean_square]
  exact le_of_tendsto (hm.tendstoAvg (Eventually.of_forall fun i => (hc i).mul (hc i)))
    (Eventually.of_forall fun i => by simpa only [avg,← mean_square, mean] using he i I)

theorem exact_solution (P : Patch Q) (hQ : Regular Q) (ha : 0 < a) (ha' : a ≤ P.radius)
    (hb : |b| ≤ 1) {M : ℕ → ℝ} (hM : ∀ y : Sample P, Energy M y.u)
    (h : ∀ᶠ n in atTop, ∃ u : Fn k, Projected Q a b n u) :
    ∃ u : Fn k, UnitBall u ∧ Energy M u ∧ ∀ p ∈ shell k, applyOp Q (a*b) (a • u) p = 0 := by
  obtain ⟨n,hn,ht⟩ := extraction_of_frequently_atTop h.frequently
  choose U hU using ht
  let y (i : ℕ) : Sample P := ⟨a,b,U i,ha,ha',hb,n i,hU i⟩
  obtain ⟨s,u,hs,hu,hl⟩ := extractWords (u := U) (fun i => (hU i).1.1) (fun i => hM (y i))
  have hub := hl.unit hu (fun i => (hU _).1)
  have hin : InPatch P a b u := by
    intro p hp
    apply P.mem p hp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le (variation_bound hb hub hp)).trans ha'
  have hv := (scaledFixedLimit hin hl).vanish (hin.scaled hu)
    (Eventually.of_forall fun i => (y (s i)).inside.scaled (hU _).1.1)
    (hn.comp hs).tendsto_atTop
    (Eventually.of_forall fun i => orthogonal_scale (hU (s i)).2.2 (normalized hQ ha b _))
  refine ⟨u,hub,limit_energy (fun i => (hU _).1.1) hl (fun i => hM (y _)),fun p hp => ?_⟩
  exact (mul_eq_zero_iff_left (inv_ne_zero ha.ne')).mp ((normalized hQ ha b u p hp).symm.trans (hv p hp))


theorem finite_solve (P : Patch Q) {c d : ℝ} {n : ℕ} (hQ : Regular Q)
    (hc : 0 < c) (hc' : c ≤ P.radius)
    (hs : ∀ b : ℝ, |b| ≤ c → ∀ u : Fn k, UnitBall u → Signed (applyOp Q (c*b) (c • u)))
    (hker : ∀ b : ℝ, |b| ≤ c → ∀ u v, Projected Q c b n u → Test Q c b n u v → False)
    (hd : d ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (ha' : a ≤ c*c)
    (he : ∀ b : ℝ, |b| ≤ d → ∀ u, Projected Q a b n u → ¬Edge u) :
    ∃ u, Projected Q a (-d) n u := by
  obtain ⟨D,inst,space,fd,⟨S⟩⟩ := scheme_exists k n
  let r := a / c
  have hr : 0 < r := div_pos ha hc
  have hrc : r ≤ c := (div_le_iff₀ hc).mpr ha'
  have hr1 := hrc.trans (hc'.trans P.small)
  have hbr (b : ℝ) (hb : |b| ≤ d) : |r*b| ≤ c := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (hb.trans hd.2)).trans hrc
  have hxr (x : D) (hx : ‖x‖ ≤ 1) : ‖r • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hx).trans hr1
  have eq (b : ℝ) (x : D) : S.residual Q c (r*b,r • x) = S.residual Q a (b,x) := by
    simp only [Scheme.residual,map_smul,smul_smul,← mul_assoc,
      show c*r = a from mul_div_cancel₀ _ hc.ne']
  have hj (b : ℝ) (hb : |b| ≤ d) (x : D) (hx : ‖x‖ ≤ 1) :
      Joint (S.residual Q a) (b,x) := by
    intro p hp
    let g := fun z : (ℝ × D) × Pt k => ((r*z.1.1,r • z.1.2),z.2)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hm : Function.uncurry (S.residual Q c) ∘ g = Function.uncurry (S.residual Q a) :=
      funext fun z => congrFun (eq _ _) z.2
    rw [← hm]
    exact (S.residual_joint P hc hc' (hbr b hb) (hxr x hx) p hp).comp (f := g) ((b,x),p) hg.contDiffAt
  have hm (b : ℝ) (hb : |b| ≤ d) (x : D) (hx : ‖x‖ ≤ 1) :
      S.read (S.system Q a (b,x)) = moments n (S.residual Q a (b,x)) := by
    apply S.recover _ (hj b hb x hx).smooth
    rw [← eq]
    exact hs _ (hbr b hb) _ (S.ball _ (hxr x hx))
  have hp (b : ℝ) (hb : |b| ≤ d) (x : D) (hx : ‖x‖ ≤ 1) (hz : S.system Q a (b,x) = 0) :
      Projected Q a b n (S.field x) := by
    have h₀ := hm b hb x hx
    rw [hz,map_zero] at h₀
    exact ⟨S.ball _ hx,realize_trace _,orthogonal_of_moments (hj b hb x hx).smooth h₀.symm⟩
  have hg (b : ℝ) (hb : |b| ≤ d) (x : D) (hx : ‖x‖ ≤ 1) (hz : S.system Q a (b,x) = 0) :
      ¬Obstruction (S.system Q a) b x := by
    have hp' := hp b hb x hx hz
    have hne : ‖x‖ ≠ 1 := fun h => he _ hb _ hp' (S.edge x h)
    rintro (h|⟨y,hy,hy'⟩)
    · exact hne h
    refine hker _ (hbr b hb) (S.field (r • x)) (S.field y)
      ⟨S.ball _ (hxr x hx),realize_trace _,?_⟩ ⟨S.edge _ hy,realize_trace _,Or.inr ?_⟩
    · simpa only [Scheme.residual,map_smul,smul_smul,← mul_assoc,
        show c*r = a from mul_div_cancel₀ _ hc.ne'] using
        (show Orthogonal n (S.residual Q c (r*b,r • x)) by rw [eq]; exact hp'.2.2)
    · rw [map_smul,smul_smul,← mul_assoc,show c*r = a from mul_div_cancel₀ _ hc.ne']
      exact S.kernel ha (hx.lt_of_ne hne) (hj _ hb _ hx) (hm b hb) hy'
  have hab : |-d| ≤ d := by rw [abs_neg,abs_of_pos hd.1]
  obtain ⟨x,hx,hz⟩ := finite_continuation hd.1.le (fun b hb x hx => S.system_diff (hj b hb x hx))
    (S.system_zero hQ a) hg _ hab
  exact ⟨_,hp _ hab _ hx hz⟩

theorem solutions (hk : 2 ≤ k) (hQ : Regular Q) (hi : InjectiveAtZero Q) :
    ∃ (d : ℝ) (M : ℕ → ℝ), 0 < d ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ u : Fn k, UnitBall u ∧ Energy M u ∧
        ∀ p ∈ shell k, applyOp Q (a * -d) (a • u) p = 0 := by
  obtain ⟨P⟩ := patch_exists hQ
  obtain ⟨d,hd,hedge⟩ := no_edge P hQ hi
  obtain ⟨M,hM⟩ := Sample.estimate P hQ
  obtain ⟨B,hB⟩ := Submission.Clifford.roundEnergy k hk Q hQ
  obtain ⟨c,hc,hc',hs,hb,hn⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds P.pos).filter_mono nhdsWithin_le_nhds).and
      (hQ.signed.and (hB.and (exclude_tests hk hQ hi B))))).exists
  change 0 < c at hc
  refine ⟨d,M,hd.1,?_⟩
  filter_upwards [self_mem_nhdsWithin,hedge,(eventually_lt_nhds (mul_pos hc hc)).filter_mono
    nhdsWithin_le_nhds] with a ha he ha'
  apply exact_solution P hQ ha (ha'.le.trans ((mul_le_of_le_one_right hc.le
    (hc'.le.trans P.small)).trans hc'.le)) (by rw [abs_neg,abs_of_pos hd.1]; exact hd.2) hM
  filter_upwards [he,hn] with n he' hn'
  apply finite_solve P hQ hc hc'.le hs _ hd ha ha'.le he'
  intro b hb' u v hu hv
  obtain ⟨h₁,h₂⟩ := hb b hb' n u hu
  exact hn' ⟨b,hb',u,v,hu,hv,h₁,h₂ v hv⟩

end Submission.Obl.Clifford__stripDrivenStep.Round

