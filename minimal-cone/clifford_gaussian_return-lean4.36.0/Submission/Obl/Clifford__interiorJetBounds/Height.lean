import Submission.Obl.Clifford__interiorJetBounds.Coordinates

/-! Uniform inversion of the transverse height. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordInterior
  Submission.Obl.Clifford__interiorJetBounds.Frame
open Submission.Obl.Clifford__radialParametrizations (inverseCompact invertible)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds.Coordinates

variable {H : Profile} {p : Point}

def Hmap (H : Profile) (z : Point × ℝ) : Point × ℝ :=
  (z.1,H (tube H z.1 z.2))

def base0 (H : Profile) := base H ×ˢ {(0:ℝ)}

theorem smooth_Hmap (h : Admissible H) : ∀ᶠ z in 𝓝ˢ (base0 H), ContDiffAt ℝ ∞ (Hmap H) z := by
  rw [eventually_nhdsSet_iff_forall]
  rintro ⟨p,r⟩ ⟨hp,hr⟩
  change r = 0 at hr
  subst r
  have hn := section_ne hp.1
  have ht := smooth_tube (r := 0) h hn (den_pos hp.1)
  have hd : Continuous den := by
    delta den dot tau
    have := Real.smoothTransition.continuous
    fun_prop
  have ha : tube H p 0 ≠ 0 := by rw [tube_zero]; exact hn
  filter_upwards [continuousAt_fst.eventually (isOpen_compl_singleton.mem_nhds hn),
    (hd.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (den_pos hp.1)),
    ht.continuousAt.eventually (isOpen_compl_singleton.mem_nhds ha)] with z hz hden he
  exact contDiffAt_fst.prodMk ((h.smooth.contDiffAt
    (isOpen_compl_singleton.mem_nhds he)).comp z (smooth_tube h hz hden))

theorem invert_Hmap (h : Admissible H) (ht : Transverse H)
    (z : Point × ℝ) (hz : z ∈ base0 H) :
    (fderiv ℝ (Hmap H) z).IsInvertible := by
  obtain ⟨p,r⟩ := z
  have hr : r = 0 := hz.2
  subst r
  let L := fderiv ℝ (Hmap H) (p,0)
  have hL : HasFDerivAt (Hmap H) L (p,0) :=
    (((smooth_Hmap h).self_of_nhdsSet _ hz).differentiableAt (by simp)).hasFDerivAt
  have hfst (v : Point × ℝ) : (L v).1 = v.1 :=
    DFunLike.congr_fun (hL.fst.unique (hasFDerivAt_fst)) v
  have hs : 0 < (L (0,1)).2 := by
    have he := (hL.snd.comp_hasDerivAt (f := fun a => (p,a)) 0
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
    change deriv (fun r => H (tube H p r)) 0 = (L (0,1)).2 at he
    exact he ▸ deriv_pos h ht hz.1
  apply invertible
  intro v w e
  have hfst' : v.1 = w.1 := (hfst v).symm.trans ((congrArg Prod.fst e).trans (hfst w))
  have hv : v-w = (v.2-w.2) • ((0,1) : Point × ℝ) := by
    ext <;> simp [Prod.smul_mk, hfst']
  have he : L (v-w) = 0 := by rw [map_sub, e, sub_self]
  rw [hv, map_smul] at he
  exact Prod.ext hfst' (sub_eq_zero.mp ((mul_eq_zero.mp
    (show (v.2-w.2) * (L (0,1)).2 = 0 from congrArg Prod.snd he)).resolve_right hs.ne'))

theorem Hmap_id {z : Point × ℝ} (hz : z ∈ base0 H) : Hmap H z = z := by
  obtain ⟨p,r⟩ := z
  have hr : r = 0 := hz.2
  subst r
  exact Prod.ext rfl ((congrArg H (tube_zero H p)).trans hz.1.2)

theorem exists_height (h : Admissible H) (ht : Transverse H) :
    ∃ g : Point × ℝ → ℝ, (∀ p ∈ base H, g (p,0) = 0) ∧
      ∀ᶠ z in 𝓝ˢ (base0 H), ContDiffAt ℝ ∞ g z ∧ H (tube H z.1 (g z)) = z.2 := by
  have hc : IsCompact (base0 H) := (compact_base h).prod isCompact_singleton
  have hi : InjOn (Hmap H) (base0 H) := fun _ hp _ hq e =>
    (Hmap_id hp).symm.trans (e.trans (Hmap_id hq))
  obtain ⟨g,hl,hr⟩ := inverseCompact hc hi (smooth_Hmap h) (invert_Hmap h ht)
  refine ⟨fun z => (g z).2,fun p hp => ?_,?_⟩
  · have hz : (p,0) ∈ base0 H := ⟨hp,rfl⟩
    have he := hl.self_of_nhdsSet _ hz
    rw [Hmap_id hz] at he
    exact congrArg Prod.snd he
  · have he : Hmap H '' (base0 H) = base0 H := by
      ext p
      exact ⟨by rintro ⟨z,hz,rfl⟩; rwa [Hmap_id hz], fun hp => ⟨p,hp,Hmap_id hp⟩⟩
    rw [he] at hr
    filter_upwards [hr] with z hz
    refine ⟨hz.2.snd, ?_⟩
    have hfst : (g z).1 = z.1 := by
      have h0 := congrArg Prod.fst hz.1
      exact h0
    rw [← hfst]
    exact congrArg Prod.snd hz.1

/-- A uniform interval in a parameter for a property around a compact section. -/
theorem uniform {P : Point → ℝ → Prop} (h : Admissible H)
    (hf : ∀ p ∈ base H, ∀ᶠ z in 𝓝 (p, (0:ℝ)), P z.1 z.2) :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ base H, ∀ r : ℝ, |r| < b → P p r := by
  have hs : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ base H, P p r := by
    apply Submission.Obl.Clifford__radialParametrizations.tube (compact_base h)
    intro p hp
    rw [← nhds_prod_eq]
    exact (continuous_swap.tendsto ((0:ℝ),p)).eventually (hf _ hp)
  obtain ⟨b,hb,h⟩ := Metric.eventually_nhds_iff.mp hs
  exact ⟨b,hb,fun p hp r hr => h (y := r) (by simpa [Real.dist_eq] using hr) p hp⟩


def lift (H : Profile) (g : Point × ℝ → ℝ) (z : Point × ℝ) := tube H z.1 (g z)
def inv (f : Domain → Domain) (p : Point) := f (p,0,1)

/-- Data on the whole reference zero set, with the trace formula restricted
to the part of positive height. -/
structure Strip (H : Profile) (δ b : ℝ) where
  G : Point × ℝ → Point
  P : Point → Point
  R : Profile
  zero : ∀ q ∈ base H, G (q,0) = q
  value : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → H (G (q,s)) = s
  height : ∀ q s, (G (q,s)).2 = q.2
  sm : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → ContDiffAt ℝ ∞ G (q,s)
  smP : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → ContDiffAt ℝ ∞ P (G (q,s))
  smR : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → ContDiffAt ℝ ∞ R (G (q,s))
  proj : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → P (G (q,s)) = q
  scale : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → R (G (q,s)) = 1
  ray : ∀ q ∈ base H, ∀ s : ℝ, |s| < b → ∀ᶠ a in 𝓝 (1:ℝ), P (dilate a (G (q,s))) = q
  germ : ∀ q ∈ base H, 0 < q.2 → ∀ s : ℝ, |s| < b → ∀ᶠ p in 𝓝 (G (q,s)),
    P p ∈ base H ∧ ∀ V : Profile, InBall H δ V → V p = R p * V (P p)

variable {δ b : ℝ} {f : Domain → Domain}

theorem germ (hd : 0 < δ) (hp : 0 < p.2)
    (hs : ContDiffAt ℝ ∞ (inv f) p)
    (hr : ∀ᶠ x in 𝓝 p, frame H (inv f x) = (x,0,1))
    (hu : |(inv f p).2.1| < δ/2) (ha : (inv f p).2.2 = 1) :
    ∀ᶠ z in 𝓝 p, (inv f z).1 ∈ base H ∧
      ∀ V : Profile, InBall H δ V → V z = (inv f z).2.2 * V (inv f z).1 := by
  have ha' : 0 < (inv f p).2.2 := ha.symm ▸ zero_lt_one
  filter_upwards [hr, continuousAt_snd.eventually (lt_mem_nhds hp),
    hs.continuousAt.snd.fst.abs.eventually (gt_mem_nhds hu),
    hs.continuousAt.snd.snd.eventually (lt_mem_nhds ha')] with z hz hpos hsmall hscale
  let q := (inv f z).1
  let r := (inv f z).2.1
  let a := (inv f z).2.2
  change |r| < δ/2 at hsmall
  change 0 < a at hscale
  have h₁ : dilate a (tube H q r) = z := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  have hq : 0 ≤ q.2 := by
    have he : a^2 * q.2 = z.2 := congrArg Prod.snd h₁
    exact (pos_of_mul_pos_right (he.symm ▸ hpos : 0 < a^2 * q.2) (sq_nonneg _)).le
  have hx : q ∈ unitSection := ⟨hq,congrArg Prod.snd h₂⟩
  have hy : H q = 0 := congrArg Prod.fst h₂
  refine ⟨⟨hx,hy⟩,fun V hv => ?_⟩
  have hsmall' : |r/δ| < 1/2 := by
    rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    linarith
  have hzero : Real.smoothTransition (4*(r/δ)^2-1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (r/δ), abs_nonneg (r/δ)])
  have he := hv.2.1 _ hx hy r (by linarith)
  rw [hzero, sub_zero,one_mul] at he
  change V z = a * V q
  rw [← h₁]
  exact (hv.1.2.1 _ _ hq a hscale).trans (congrArg (a * ·) he)

def Good (H : Profile) (δ : ℝ) (f : Domain → Domain) (g : Point × ℝ → ℝ)
    (z : Point × ℝ) : Prop :=
  ContDiffAt ℝ ∞ (lift H g) z ∧ H (lift H g z) = z.2 ∧
  ContDiffAt ℝ ∞ (inv f) (lift H g z) ∧
  (∀ᶠ x in 𝓝 (lift H g z), frame H (inv f x) = (x,0,1)) ∧
  |g z| < δ/2 ∧
  (∀ᶠ a in 𝓝 (1:ℝ), f (frame H (z.1,g z,a)) = (z.1,g z,a))

theorem good_around (hh : Admissible H) (hd : 0 < δ)
    {g : Point × ℝ → ℝ} (hg : ∀ p ∈ base H, g (p,0) = 0)
    (hg' : ∀ᶠ z in 𝓝ˢ (base0 H), ContDiffAt ℝ ∞ g z ∧ H (tube H z.1 (g z)) = z.2)
    (hl : ∀ᶠ z in 𝓝ˢ (core H), f (frame H z) = z)
    (hr : ∀ᶠ z in 𝓝ˢ (frame H '' core H), frame H (f z) = z ∧ ContDiffAt ℝ ∞ f z)
    (p : Point) (hp : p ∈ base H) : ∀ᶠ z in 𝓝 (p,(0:ℝ)), Good H δ f g z := by
  have hc : (p,0,1) ∈ core H := ⟨hp,rfl⟩
  have hmem : (p,0,1) ∈ frame H '' core H := ⟨(p,0,1),hc,frame_core hc⟩
  have hga := eventually_nhdsSet_iff_forall.mp hg' (p,0) ⟨hp,rfl⟩
  have hcg := hga.self_of_nhds.1.continuousAt
  have hd' : Continuous den := by
    delta den dot tau
    have := Real.smoothTransition.continuous
    fun_prop
  have ht : ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ (lift H g) z := by
    filter_upwards [hga,continuousAt_fst.eventually
      (isOpen_compl_singleton.mem_nhds (section_ne hp.1)),
      (hd'.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (den_pos hp.1))]
      with z hz hn hden
    exact (smooth_tube (r := g z) hh hn hden).comp
      (f := fun z : Point × ℝ => (z.1,g z)) _ (contDiffAt_fst.prodMk hz.1)
  have hi : ∀ᶠ x in 𝓝 p, frame H (inv f x) = (x,0,1) ∧ ContDiffAt ℝ ∞ (inv f) x := by
    have h : ContDiff ℝ ∞ (fun x : Point => (x,(0:ℝ),(1:ℝ))) := by fun_prop
    filter_upwards [(h.continuous.tendsto p).eventually
      (eventually_nhdsSet_iff_forall.mp hr _ hmem)] with x hx
    exact ⟨hx.1,hx.2.comp x h.contDiffAt⟩
  have ht0 : Tendsto (lift H g) (𝓝 (p,0)) (𝓝 p) := by
    have he : lift H g (p,0) = p := by delta lift; rw [hg p hp,tube_zero]
    simpa only [he] using ht.self_of_nhds.continuousAt.tendsto
  have ha : Tendsto (fun z : Point × ℝ => (z.1,g z,(1:ℝ))) (𝓝 (p,0)) (𝓝 (p,0,1)) := by
    simpa only [hg p hp] using (continuousAt_fst.prodMk (hcg.prodMk
      (continuousAt_const (y := (1:ℝ))))).tendsto
  have hu : |g (p,0)| < δ/2 := by rw [hg p hp,abs_zero]; linarith
  filter_upwards [ht,hga,ht0.eventually hi.eventually_nhds,hcg.abs.eventually (gt_mem_nhds hu),
    ha.eventually (eventually_nhdsSet_iff_forall.mp hl _ hc).eventually_nhds] with z hz hg₁ hi₁ hu₁ ha₁
  refine ⟨hz,hg₁.2, hi₁.self_of_nhds.2,hi₁.mono (fun _ h => h.1),hu₁,?_⟩
  exact ((show Continuous (fun a : ℝ => (z.1,g z,a)) by fun_prop).tendsto 1).eventually ha₁

theorem left_on_base {g : Point × ℝ → ℝ} (hp : p ∈ base H) {s a : ℝ}
    (hl : f (frame H (p,g (p,s),a)) = (p,g (p,s),a)) :
    inv f (dilate a (lift H g (p,s))) = (p,g (p,s),a) := by
  change f (dilate a (tube H p (g (p,s))),H p,level p) = _ at hl
  have he : level p = 1 := hp.1.2
  rw [hp.2, he] at hl
  exact hl

theorem exists_strip (hh : Admissible H) (ht : Transverse H) (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ Nonempty (Strip H δ b) := by
  obtain ⟨f,hl,hr⟩ := inverseCompact (compact_core hh) (inj_core H)
    (smooth_frame hh) (frame_invertible hh ht)
  obtain ⟨g,hg,hg'⟩ := exists_height hh ht
  obtain ⟨b,hb,h⟩ := uniform (P := fun p s => Good H δ f g (p,s)) hh
    (good_around hh hd hg hg' hl hr)
  have hray (p) (hp : p ∈ base H) (s) (hs : |s| < b) :
      ∀ᶠ a in 𝓝 (1:ℝ), inv f (dilate a (lift H g (p,s))) = (p,g (p,s),a) :=
    (h p hp s hs).2.2.2.2.2.mono fun _ h₁ => left_on_base hp h₁
  have hpj (p) (hp : p ∈ base H) (s) (hs : |s| < b) :
      inv f (lift H g (p,s)) = (p,g (p,s),1) := by
    simpa only [dilate_one] using (hray p hp s hs).self_of_nhds
  refine ⟨b,hb,⟨⟨lift H g,fun z => (inv f z).1,fun z => (inv f z).2.2,?_,
    fun p hp s hs => (h p hp s hs).2.1,fun _ _ => rfl,fun p hp s hs => (h p hp s hs).1,
    fun p hp s hs => (h p hp s hs).2.2.1.fst,fun p hp s hs => (h p hp s hs).2.2.1.snd.snd,
    fun p hp s hs => congrArg Prod.fst (hpj p hp s hs),?_,?_,?_⟩⟩⟩
  · intro p hp
    delta lift
    rw [hg p hp,tube_zero]
  · intro p hp s hs
    simp only [hpj p hp s hs]
  · intro p hp s hs
    filter_upwards [hray p hp s hs] with a ha
    rw [ha]
  · intro p hp hp0 s hs
    have h₁ := h p hp s hs
    exact germ hd (p := lift H g (p,s)) hp0 h₁.2.2.1 h₁.2.2.2.1
      (by rw [hpj p hp s hs]; exact h₁.2.2.2.2.1) (by rw [hpj p hp s hs])

end Submission.Obl.Clifford__interiorJetBounds.Coordinates
