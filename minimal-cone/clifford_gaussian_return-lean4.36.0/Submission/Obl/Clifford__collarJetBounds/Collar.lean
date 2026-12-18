import Submission.Obl.Clifford__collarJetBounds.Collar.Support

/-!
# From local contact estimates at rim zeros to all jet bounds

Use `small_of_test` with `raw` for the identity chart or `Small.pull` for other
representations. The jets of a given order can first be bounded by an arbitrary
small multiple of their global size plus an absolute constant. The theorem
`extend` deals with all remaining points, including the support boundary, and
absorbs this multiple. The tube width is chosen before the derivative order.
-/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordJets Submission.Lib.CliffordReturn

variable {H V : Profile} {p : Point} {δ r a : ℝ}

variable {n : ℕ} {S : Set Profile}

def Moves (H : Profile) (δ : ℝ) (q : Point) : Prop :=
  ∀ S : Set Profile, (∀ V ∈ S, InBall H δ V) → ∀ n : ℕ,
    (∀ p ∈ rim, H p = 0 → Small S n id p) → Small S n id q

theorem small_zero (hs : ∀ V ∈ S, Variation V) (hp : p ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, ∀ V ∈ S, q ∈ half → V q = 0) : Small S n id p := by
  intro ε he'
  refine ⟨1,?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_ne_nhds hp).filter_mono nhdsWithin_le_nhds,
    he.eventually_nhds.filter_mono nhdsWithin_le_nhds] with q hq hne heq
  intro V hv M hm
  have ht : V =ᶠ[𝓝[half] q] 0 :=
    eventually_nhdsWithin_iff.mpr (heq.mono fun _ h h' => h _ hv h')
  have hd := (CliffordJacobi.regular_near (hs V hv).1 hne).self_of_nhds
  have hb : 1 ≤ 1 + M*ε :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (budget_one hm)) he'.le)
  refine ⟨hb,fun j _ => ?_⟩
  rw [id_eq,half_deriv (W := (0:Profile)) hd contDiffAt_const hq ht j,iteratedFDeriv_zero]
  simpa using zero_le_one.trans hb

theorem represent (hh : Admissible H) (hp : p ∈ rim) (hz : H p = 0) :
    ∃ f : Point → Point, ∃ R : Profile, ∀ᶠ z in 𝓝 ((0:ℝ),p),
      z.2 ≠ 0 ∧ 0 < radius (f z.2) ∧ (f z.2).2 = z.2.2 ∧ H (f z.2) = 0 ∧
      ContDiffAt ℝ ∞ f z.2 ∧ ContDiffAt ℝ ∞ R z.2 ∧
      (0 < z.1 → z.2 ∈ half → ∀ V : Profile, InBall H z.1 V →
        V z.2 = cut z.1 (R z.2) * V (f z.2)) := by
  obtain ⟨g,hl,hr⟩ := inverse_near (straight_smooth hh hp.1) (straight_inj hh hp hz)
  have hp' : 0 < radius p := by rw [section_radius hp.1]; exact one_pos
  have he : straight H (p,0) = (p,0) := Prod.ext (flow_zero H hp') hz
  rw [he] at hr
  have hg := hl.self_of_nhds
  rw [he] at hg
  let f : Point → Point := fun q => (g (q,0)).1
  let R : Profile := fun q => (g (q,0)).2
  have ht : Tendsto (fun z : ℝ × Point => (z.2,(0:ℝ))) (𝓝 (0,p)) (𝓝 (p,0)) :=
    (continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds
  have hpos : ∀ᶠ w in 𝓝 (p,(0:ℝ)), 0 < radius (g w).1 :=
    (cont_radius.continuousAt.comp hr.self_of_nhds.2.continuousAt.fst).eventually
      (lt_mem_nhds (by simpa [hg] using hp'))
  refine ⟨f,R,?_⟩
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds (section_ne hp.1)),
    ht.eventually hr,ht.eventually hpos, support hh hp.1 hl] with z hne h₁ h₂ h₃
  have hflow : flow H (f z.2) (R z.2) = z.2 := congrArg Prod.fst h₁.1
  have hs : (f z.2).2 = z.2.2 := (congrArg Prod.snd hflow : (flow H (f z.2) (R z.2)).2 = z.2.2)
  have hzero : H (f z.2) = 0 := congrArg Prod.snd h₁.1
  have hd := h₁.2.comp z.2 (contDiffAt_id.prodMk (contDiffAt_const (c := (0:ℝ))))
  refine ⟨hne,h₂,hs,hzero,hd.fst,hd.snd,?_⟩
  intro hd' hq V hv
  have hf : f z.2 ∈ half := show 0 ≤ (f z.2).2 by rw [hs]; exact hq
  rcases lt_or_ge |R z.2| z.1 with hlt|hle
  · exact (congrArg V hflow.symm).trans (flow_value hh hv hf h₂ hzero hlt)
  rw [cut_outer hd' hle,zero_mul]
  by_contra hno
  obtain ⟨w,hw,hw',hw''⟩ := h₃ V hv hq hno
  change g (straight H w) = w at hw
  rw [hw'] at hw
  exact hle.not_gt (by change |(g (z.2,0)).2| < z.1; rw [hw]; exact hw'')

theorem moves_near (hh : Admissible H) (hp : p ∈ rim) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), 0 < z.1 → z.2 ∈ rim → Moves H z.1 z.2 := by
  by_cases hz : H p = 0
  · obtain ⟨f,R,h⟩ := represent hh hp hz
    filter_upwards [h,h.eventually_nhds] with z hz' he hd hq S hs n hn
    rcases z with ⟨δ,q⟩
    have ht : Tendsto (fun y : Point => (δ,y)) (𝓝 q) (𝓝 (δ,q)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hv : ∀ V ∈ S, Variation V := fun V hV => (hs V hV).1
    have hr : 0 < radius (f q) := hz'.2.1
    have hfh : f q ∈ half := show 0 ≤ (f q).2 by rw [hz'.2.2.1]; exact hq.1.1
    have hfh' : (f q).2 = 0 := hz'.2.2.1.trans hq.2
    have hsm : Small S n id (project (f q)) := by
      apply hn _ ⟨project_mem hfh hr,show (radius (f q))⁻¹ ^ 2 * (f q).2 = 0 by rw [hfh',mul_zero]⟩
      exact (mul_eq_zero.mp ((project_value hh.homog hfh hr).trans
        hz'.2.2.2.1)).resolve_left hr.ne'
    have hsm' := hsm.pull (project_pull hv hr)
    refine hsm'.pull (a := cut δ ∘ R) ⟨?_,?_⟩
    · filter_upwards [ht.eventually he] with y hy
      exact ⟨(cut_smooth δ).contDiffAt.comp y hy.2.2.2.2.2.1,hy.2.2.2.2.1⟩
    · filter_upwards [self_mem_nhdsWithin,(ht.eventually he).filter_mono nhdsWithin_le_nhds]
        with y hy hy'
      have hf : f y ∈ half := show 0 ≤ (f y).2 by rw [hy'.2.2.1]; exact hy
      have hne : f y ≠ 0 := by
        have hpos : 0 < radius (f y) := hy'.2.1
        intro hc
        delta radius at hpos; simp [hc,dot_def] at hpos
      exact ⟨hf,fun V hV => ⟨(CliffordJacobi.regular_near (hv V hV).1 hy'.1).self_of_nhds,
        (CliffordJacobi.regular_near (hv V hV).1 hne).self_of_nhds,
        hy'.2.2.2.2.2.2 hd hy V (hs V hV)⟩⟩
  · have hu : {w : Point × ℝ | H w.1 ≠ 0} ∈ 𝓝 ((p,0) : Point × ℝ) :=
      (continuous_fst.tendsto (p,(0:ℝ))).eventually
        ((CliffordJacobi.regular_near hh.smooth (section_ne hp.1)).self_of_nhds.continuousAt.eventually_ne hz)
    filter_upwards [(support hh hp.1 hu).eventually_nhds] with z hz' _ hq S hs n _
    apply small_zero (fun V hV => (hs V hV).1) (section_ne hq.1)
    have ht : Tendsto (fun y : Point => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hz'] with y hy V hv hy'
    by_contra hn
    obtain ⟨w,hw,hw',_⟩ := hy V (hs V hv) hy' hn
    exact hw (congrArg Prod.snd hw')

theorem moves (hh : Admissible H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ q ∈ rim, Moves H δ q := by
  have ht : ∀ᶠ z in 𝓝ˢ ({(0:ℝ)} ×ˢ rim), 0 < z.1 → z.2 ∈ rim → Moves H z.1 z.2 := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨δ,p⟩ ⟨hδ,hp⟩
    obtain rfl : δ = 0 := hδ
    exact moves_near hh hp
  rw [isCompact_singleton.nhdsSet_prod_eq compact_rim,nhdsSet_singleton] at ht
  obtain ⟨u,hu,w,hw,huw⟩ := mem_prod_iff.mp ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with δ hd hd' q hq
  exact huw (a := (δ,q)) ⟨hd',subset_of_mem_nhdsSet hw hq⟩ hd hq

theorem extend (hh : Admissible H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ S : Set Profile, (∀ V ∈ S, InBall H δ V) →
    (∀ t : ℝ, 0 < t → JetBounds S t) →
    (∀ n : ℕ, 4 ≤ n → Bounded S (n-1) → ∀ p ∈ rim, H p = 0 → Small S n id p) →
    JetBounds S 0 := by
  filter_upwards [moves hh] with δ h S hs hi ht
  have hb (n : ℕ) : Bounded S n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ 3
      · refine ⟨1,fun V hv p hp => ⟨le_rfl,fun j hj => ?_⟩⟩
        simpa using pow_le_pow_left₀ (norm_nonneg _)
          ((hs V hv).2.2.2 j (hj.trans hn) p hp) 2
      · apply absorb (fun V hv => (hs V hv).1) hi
        intro p hp he
        exact h _ ⟨hp,he⟩ S hs n (ht n (by omega) (ih (n-1) (by omega)))
  intro n
  obtain ⟨M,hm⟩ := hb n
  exact ⟨Real.sqrt M,fun V hv p hp _ =>
    Real.le_sqrt_of_sq_le ((hm V hv p hp).2 n le_rfl)⟩

end Submission.Obl.Clifford__collarJetBounds.Collar
