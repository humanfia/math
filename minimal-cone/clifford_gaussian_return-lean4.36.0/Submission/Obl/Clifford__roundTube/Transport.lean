import Submission.Obl.Clifford__roundTube.Symmetry

/-! Transport through a small signed perturbation. We choose one inverse
of changeCoord near the entire zero section. Uniqueness on a smaller,
invariant neighborhood ensures that every symmetry is respected. -/

open CliffordGaussianReturn Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordLift Submission.Lib.CliffordChart
open Submission.Obl.Clifford__radialParametrizations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

variable {f : X → ℝ} {x : X}

def Equivariant (U : X → X) : Prop :=
  ∀ (S : Motion) (x : X), x ∈ ball 1 → U (S.L x) = S.L (U x)

theorem inverse_equivariant {U W : X → X} (hp : Pair 1 U W) (he : Equivariant U) :
    Equivariant W := by
  intro S x hx
  have e := hp.1.left (motion_mem S (hp.2.mem hx))
  rwa [he S _ (hp.2.mem hx),hp.2.left hx] at e

/-- All transforms of a sufficiently small error stay in the domain
of uniqueness, even in the coordinate sup norm. -/
theorem invariant_neighborhood {P : X × X → Prop}
    (h : ∀ᶠ p in 𝓝ˢ (ball 1 ×ˢ ({0} : Set X)), P p) :
    ∀ᶠ w in 𝓝 (0:X), ∀ x ∈ ball 1, ∀ S : Motion, P (S.L x, twist S w) := by
  rw [(ballGeom zero_le_one).1.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton] at h
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  have hu : ∀ᶠ z in 𝓝ˢ (ball 1), z ∈ U := hU
  have ht : Tendsto (fun w : X => dot w w) (𝓝 0) (𝓝 0) := by
    simpa [dot_def] using dotSmooth.continuous.tendsto (0:X)
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hr))] with w hw y hy S
  refine hUV (a := (S.L y, twist S w)) ⟨hu.self_of_nhdsSet _ (motion_mem S hy),hb ?_⟩
  rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hr.le]
  exact (Submission.Lib.CliffordJacobi.norm_sq_le _).trans_lt (by rwa [twist_iso])

structure Corrects (f : X → ℝ) (C : X × X → X) (p : X × X) : Prop where
  smooth : ContDiffAt ℝ ∞ C p
  rad : dot (C p) (C p) = dot p.1 p.1
  level : f (C p) = 0 ↔ f p.1 + dot p.1 p.2 = 0
  symm : p.1 ∈ ball 1 → ∀ S : Motion, C (S.L p.1,twist S p.2) = S.L (C p)

theorem signed_correction (hf : Regular f (ball 1)) (he : Respects f) :
    ∃ C : X × X → X, ∀ x ∈ ball 1, (∀ᶠ y in 𝓝 x, C (y,0) = y) ∧
      ∀ᶠ p in 𝓝 (x,0), Corrects f C p := by
  let K := ball 1 ×ˢ ({0} : Set X)
  have hk : IsCompact K := (ballGeom zero_le_one).1.prod isCompact_singleton
  have hid : EqOn (changeCoord f) id K := by
    rintro ⟨y,w⟩ ⟨_,hw⟩
    change w = 0 at hw
    subst w
    exact changeZero _ _
  have hi : InjOn (changeCoord f) K := hid.injOn_iff.mpr (injOn_id _)
  have hd : ∀ p ∈ K, (fderiv ℝ (changeCoord f) p).IsInvertible := by
    rintro ⟨y,w⟩ ⟨hy,hw⟩
    change w = 0 at hw
    subst w
    exact changeInv hf hy
  obtain ⟨g,hl,hr⟩ := inverseCompact hk hi
    (Eventually.of_forall fun _ => (changeSmooth hf.smooth).contDiffAt) hd
  have hu := invariant_neighborhood hl
  rw [hid.image_eq,image_id] at hr
  refine ⟨moved f ∘ g,fun y hy => ?_⟩
  have hy₀ : (y,(0:X)) ∈ K := ⟨hy,rfl⟩
  have h₀ : g (y,0) = (y,0) := by
    simpa only [changeZero] using hl.self_of_nhdsSet _ hy₀
  constructor
  · have ht : Tendsto (fun v : X => (v,(0:X))) (𝓝 y) (𝓝ˢ K) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_right (nhds_le_nhdsSet hy₀)
    filter_upwards [ht.eventually hl] with v hv
    rw [changeZero] at hv
    simp only [Function.comp_apply,hv,moved,rotZero]
  have hg := (hr.self_of_nhdsSet _ hy₀).2.continuousAt.tendsto
  rw [h₀] at hg
  have hc : coeff f (y,0) ≠ 0 := by rw [coeffZero]; exact one_ne_zero
  filter_upwards [hr.filter_mono (nhds_le_nhdsSet hy₀), hg.snd_nhds.eventually hu,
    hg.eventually ((coeffSmooth hf.smooth).continuous.continuousAt.eventually_ne hc)]
    with p hp hw hn
  have e : (g p).1 = p.1 := by have h := congrArg Prod.fst hp.1; exact h
  refine ⟨(movedSmooth hf.smooth).comp_contDiffAt p hp.2,
    (rotRadius _ _ _).trans (by rw [e]),?_,?_⟩
  · have eq := changeEq hf.smooth hf.zero (g p).1 (g p).2
    rw [Prod.mk.eta,hp.1,e] at eq
    rw [eq,mul_eq_zero,or_iff_right hn]
    rfl
  intro hm S
  have hm' : (g p).1 ∈ ball 1 := e.symm ▸ hm
  have h := hw _ hm' S
  rw [change_motion S hf.smooth he hm',Prod.mk.eta,hp.1] at h
  change g (S.L (g p).1,twist S p.2) = _ at h
  change moved f (g (S.L p.1,twist S p.2)) = S.L (moved f (g p))
  rw [← e,h,moved_motion S hf.smooth he hm']

def HasChart (f : X → ℝ) : Prop := ∃ F G, Flat 1 f F G ∧ Equivariant F

theorem pull_chart {g : X → ℝ} {U W : X → X} (hp : Pair 1 U W) (he : Equivariant U)
    (hz : ∀ x ∈ ball 1, f (U x) = 0 ↔ g x = 0) (h : HasChart f) : HasChart g := by
  obtain ⟨F,G,hf,hs⟩ := h
  refine ⟨_,_,hf.pull hp hz,?_⟩
  intro S y hy
  simp only [Function.comp_apply,he S y hy,hs S _ (hp.1.mem hy)]

theorem chart_iff {g : X → ℝ} {U W : X → X} (hp : Pair 1 U W) (he : Equivariant U)
    (hz : ∀ x ∈ ball 1, f (U x) = 0 ↔ g x = 0) : HasChart g ↔ HasChart f := by
  refine ⟨pull_chart ⟨hp.2,hp.1⟩ (inverse_equivariant hp he) ?_,pull_chart hp he hz⟩
  intro x hx
  rw [← hz _ (hp.2.mem hx),hp.2.left hx]

def Twisted (b : X → X) : Prop :=
  ∀ S : Motion, ∀ x ∈ ball 1, b (S.L x) = twist S (b x)

theorem form_respects {b : X → X} (h : Twisted b) : Respects (form b) := by
  intro S y hy
  rw [form,h S y hy,twist_pair]
  rfl

/-- Continue an equivariant flattening in either direction along a family
of weighted linear forms with smooth coefficients. -/
theorem transport_chart {b : ℝ → X → X}
    (hb : ContDiff ℝ ∞ (fun z : ℝ × X => b z.1 z.2))
    (ht : ∀ t ∈ Icc (0:ℝ) 1, Twisted (b t))
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Regular (form (b t)) (ball 1))
    (h₀ : HasChart (form (b 0))) : HasChart (form (b 1)) := by
  refine along (P := fun t => HasChart (form (b t))) isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) h₀ ?_ 1 (right_mem_Icc.mpr zero_le_one)
  intro t h
  obtain ⟨C,hC⟩ := signed_correction (hr t h) (form_respects (ht t h))
  let w (u : ℝ) (y : X) := b u y - b t y
  let U (u : ℝ) (y : X) := C (y,w u y)
  have hw : ContDiff ℝ ∞ (fun z : ℝ × X => w z.1 z.2) :=
    hb.sub (hb.comp (f := fun z : ℝ × X => (t,z.2)) (by fun_prop))
  have hn (y : X) : Near (𝓝 t) w (fun _ => 0) y :=
    (Near.section (P := w) (t := t) hw y).congr (by simp [w])
  have hc (y : X) (hy : y ∈ ball 1) :
      ∀ᶠ p : ℝ × X in 𝓝 t ×ˢ 𝓝 y, Corrects (form (b t)) C (p.2,w p.1 p.2) :=
    (tendsto_snd.prodMk_nhds (hn y).val).eventually (hC y hy).2
  have hu (y : X) (hy : y ∈ ball 1) : Near (𝓝 t) U id y := by
    have hm := (Near.fixed (𝓝 t) contDiff_id y).prod (hn y)
    have hs := Near.const (𝓝 t) ((hC y hy).2.mono fun _ hz => hz.smooth)
    exact (hs.comp (f := fun v : X => (v,(0:X))) hm).congr
      ((hC y hy).1.mono fun _ e => e.symm)
  have hp := pairEventually zero_le_one hu (fun y hy => (hc y hy).mono fun _ h' => h'.rad)
  have hg : ∀ᶠ u in 𝓝 t, ∀ y ∈ ball 1, Corrects (form (b t)) C (y,w u y) :=
    tube (ballGeom zero_le_one).1 hc
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hp' hu' hut
  obtain ⟨W,hW⟩ := hp'
  apply chart_iff hW
  · intro S y hy
    have e : w u (S.L y) = twist S (w u y) := by
      simp only [w,ht u hut S y hy,ht t h S y hy,map_sub]
    unfold U
    rw [e]
    exact (hu' y hy).symm hy S
  · intro y hy
    unfold U
    rw [(hu' y hy).level]
    simp [form,w,dsub]

theorem flatten {H : Profile} (hh : Admissible H) (ht : Transverse H) :
    HasChart (sec H) := by
  have hf := secRegular hh ht
  have hs : Respects (sec H) := by
    have hv : Variation H := ⟨hh.smooth,hh.homog,hh.blocks,hh.odd⟩
    intro S y hy
    rw [sec,S.iso]
    exact S.action H hv y _ (sub_nonneg.mpr hy)
  let b (t : ℝ) := shrink (sec H) (fun _ => t)
  have h₁ : form (b 1) = sec H := by
    funext y
    simpa only [b,form,shrink,one_smul] using factorEq hf.smooth hf.zero y
  rw [← h₁]
  apply transport_chart (b := b)
  · exact (factorSmooth hf.smooth).comp (f := fun z : ℝ × X => z.1 • z.2) (by fun_prop)
  · intro t h S y hy
    have hm : t • y ∈ ball 1 := by
      change dot _ _ ≤ _
      rw [sqscale]
      exact (mul_le_of_le_one_left (dot_nonneg y)
        (pow_le_one₀ h.1 h.2)).trans hy
    change factor (sec H) (t • S.L y) = _
    rw [← map_smul,factor_motion S hf.smooth hs hm]
    rfl
  · intro t h
    rcases h.1.eq_or_lt with e|e
    · rw [← e]; exact linearReg hf
    · exact shrinkReg hf contDiff_const (fun _ _ => ⟨e,h.2⟩)
  · refine ⟨id,id,⟨Pair.refl _,?_⟩,fun _ _ _ => rfl⟩
    intro y _
    simpa [form,b,shrink,factor,avgSelf,grad_dot] using secCenter hh ht y

end Submission.Obl.Clifford__roundTube
