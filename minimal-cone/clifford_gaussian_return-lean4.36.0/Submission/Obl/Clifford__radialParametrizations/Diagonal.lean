import Submission.Obl.Clifford__radialParametrizations.Lift

/-! Approximate on each compact set, then choose a single converging family. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

variable {G : X → X} {H : Profile} {P : ℕ → Profile} {J : Param}

theorem rawDeriv (he : ∀ v s, 0 ≤ s → J (v,s) = raw G (v,s)) (v : Y) :
    fderiv ℝ J (v,1) = fderiv ℝ (raw G) (v,1) := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [continuous_snd.continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < (v,(1:ℝ)).2 from zero_lt_one))] with p hp
  exact he p.1 p.2 hp.le

theorem nearRaw {B : ℕ → X → X} {v : Y}
    (h : Near atTop B G (point (inc v,1))) :
    Near atTop (fun i => raw (B i)) (raw G) (v,1) := by
  have hn := rhoSmooth zero_le_one (one_ne (inc v))
  have h1 := Near.const (atTop : Filter ℕ) (hn.mono fun _ he => he.1)
  have h2 := Near.const (atTop : Filter ℕ) (hn.mono fun _ he => he.2)
  have h3 := h1.prod (h.comp (f := point) h2)
  have h4 : ContDiff ℝ ∞ (fun p : ℝ × X => p.1 • p.2) := by fun_prop
  have h5 : Near atTop (fun k => liftMap (B k)) (liftMap G) (inc v,1) :=
    Near.comp (Near.fixed _ h4 _) h3
  exact h5.comp (f := incl) (Near.fixed _ inclSmooth (v,1))

theorem compactInside {C : Set Y} (hC : IsCompact C) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ v ∈ C, dot (point (inc v,1)) (point (inc v,1)) < s := by
  let q := fun v : Y => dot (point (inc v,1)) (point (inc v,1))
  have ht : ∀ᶠ s in 𝓝 (1:ℝ), ∀ v ∈ C, q v < s := by
    apply tube hC
    intro v _
    have hd : ContDiffAt ℝ ∞ (fun y => point (inc y,1)) v :=
      (rhoSmooth zero_le_one (one_ne (inc v))).self_of_nhds.2.comp
        (f := fun y => (inc y,1)) v (incSmooth.contDiffAt.prodMk contDiffAt_const)
    have hc : ContinuousAt q v := (cdDot hd hd).continuousAt
    exact (tendsto_fst.sub (hc.tendsto.comp tendsto_snd)).eventually
      (lt_mem_nhds (sub_pos.mpr (pointInt (inc v)))) |>.mono fun _ e => sub_pos.mp e
  obtain ⟨s,hp,hs,h⟩ := (((show ∀ᶠ s in 𝓝[<] (1:ℝ), 0 < s from
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))).and
      ((show ∀ᶠ s in 𝓝[<] (1:ℝ), s < 1 from self_mem_nhdsWithin).and
        (ht.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨s,hp,hs,h⟩

def Close (J A : Param) (C : Set Y) (ε : ℝ) :=
  ∀ v ∈ C, ‖fderiv ℝ A (v,1) - fderiv ℝ J (v,1)‖ < ε

theorem approximate {F : X → X} (h : Flat 1 (sec H) F G)
    (he : ∀ v s, 0 ≤ s → J (v,s) = raw G (v,s))
    (hs : Admissible H) (ht : Transverse H)
    (hp : ∀ᶠ k in atTop, Admissible (P k) ∧ Transverse (P k))
    (hc : SliceConvergence P H) (C : Set Y) (hC : IsCompact C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ A, Parametrizes (P k) A ∧ Close J A C ε := by
  obtain ⟨s,hs0,hs1,hi⟩ := compactInside hC
  obtain ⟨B,hB,hn⟩ := nearFlat hp hc hs ht h hs0 hs1
  have hd : ∀ᶠ k in atTop, ∀ v ∈ C,
      ‖fderiv ℝ (raw (B k)) (v,1) - fderiv ℝ (raw G) (v,1)‖ < ε := by
    apply tube hC
    intro v hv
    have h' := nearRaw (v := v) (hn _ (hi v hv))
    have hu : Tendsto (fun p : ℕ × Y => (p.1,p.2,(1:ℝ))) (atTop ×ˢ 𝓝 v)
        (atTop ×ˢ 𝓝 (v,1)) := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
    have hd := (deriv_smooth h'.base).continuousAt.tendsto
    have hz := ((h'.der.comp hu).sub (hd.comp (tendsto_snd.comp hu))).norm
    exact hz.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hd,hB,hp] with k hk hk' hp'
  obtain ⟨A,hA⟩ := hk'
  obtain ⟨J',hJ',he'⟩ := realize hA hp'.1
  refine ⟨J',hJ',fun v hv => ?_⟩
  rw [rawDeriv he',rawDeriv he]
  exact hk v hv

theorem diagonal {N : ℕ}
    (hp : ∀ k ≥ N, Admissible (P k) ∧ Transverse (P k))
    (ha : ∀ C : Set Y, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∃ A, Parametrizes (P k) A ∧ Close J A C ε) :
    ∃ A, (∀ k ≥ N, Parametrizes (P k) (A k)) ∧ ParamConvergence A J := by
  classical
  let test := fun (n : ℕ) (B : Param) =>
    n = 0 ∨ Close J B (Metric.closedBall 0 n) (1 / ((n:ℝ) + 1))
  let good := fun (k n : ℕ) => ∃ B, Parametrizes (P k) B ∧ test n B
  let m := fun k => Nat.findGreatest (good k) k
  have hm : ∀ k ≥ N, good k (m k) := by
    intro k hk
    obtain ⟨h,t⟩ := hp k hk
    obtain ⟨F,G,hf⟩ := wholeFlat h t
    obtain ⟨B,hB,_⟩ := realize hf h
    exact Nat.findGreatest_spec (Nat.zero_le k) ⟨B,hB,Or.inl rfl⟩
  have hu : Tendsto m atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [eventually_ge_atTop n,ha _ (isCompact_closedBall 0 (n:ℝ))
      (1 / ((n:ℝ) + 1)) (by positivity)] with k hk h
    obtain ⟨B,hB,he⟩ := h
    exact Nat.le_findGreatest hk ⟨B,hB,Or.inr he⟩
  unfold good at hm
  choose! A hA using hm
  refine ⟨A,fun k hk => (hA k hk).1,?_⟩
  intro C hC ε hε
  obtain ⟨R,hR⟩ := hC.isBounded.subset_closedBall 0
  have hr : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  have ht : Tendsto (fun k => 1 / ((m k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hu
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop N, hu.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop R),ht.eventually_lt_const hε] with k hk hk' hr' he v hv
  have hw := (hA k hk).2.resolve_left hk'.ne'
  exact (hw v (Metric.closedBall_subset_closedBall hr' (hR hv))).trans he

end Submission.Obl.Clifford__radialParametrizations
