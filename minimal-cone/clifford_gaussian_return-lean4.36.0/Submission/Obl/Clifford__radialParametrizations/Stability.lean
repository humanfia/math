import Submission.Obl.Clifford__radialParametrizations.Gradient

/-!
# Stability under small perturbations fixing the origin

For a defining function f and an error x ↦ x·z(x), construct a smooth correction
depending just on (x,z), applicable even at x = 0.
-/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

structure Regular (f : X → ℝ) (K : Set X) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : f 0 = 0
  trans : ∀ x ∈ K, f x = 0 → ∃ v : X, dot x v = 0 ∧ fderiv ℝ f x v ≠ 0

variable {f : X → ℝ} {K : Set X}

def moved (f : X → ℝ) (p : X × X) := rot (grad f p.1) p.2 p.1

def coeff (f : X → ℝ) (p : X × X) := 1 + dot p.2 (factor f p.1)

def covec (f : X → ℝ) (p : X × X) :=
  coeff f p • adj (grad f p.1) p.2 (avg f p.1 (moved f p))

def lin (x g h p w : X) :=
  (2:ℝ) • (dot g p • w - dot w p • g) + dot w h • h +
    (dot x x • w - dot w x • x)

def changeCoord (f : X → ℝ) (p : X × X) :=
  (p.1, lin p.1 (grad f p.1) (factor f p.1) (covec f p) p.2)

theorem cdLin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x g h p w : V → X}
    (hx : ContDiff ℝ ∞ x) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => lin (x t) (g t) (h t) (p t) (w t)) := by
  unfold lin dot
  fun_prop

theorem movedSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (moved f) :=
  (rotSmooth ((gradSmooth hf).comp contDiff_fst) contDiff_snd contDiff_fst).1

theorem coeffSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coeff f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact contDiffAt_const.add (cdDot contDiffAt_snd
    ((factorSmooth hf).comp_contDiffAt p contDiffAt_fst))

theorem covecSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (covec f) := by
  have h : ContDiff ℝ ∞ (fun p : X × X => avg f p.1 (moved f p)) :=
    (avgSmooth hf).comp (f := fun p : X × X => (p.1,moved f p))
      (contDiff_fst.prodMk (movedSmooth hf))
  exact (coeffSmooth hf).smul
    (rotSmooth ((gradSmooth hf).comp contDiff_fst) contDiff_snd h).2

theorem changeSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (changeCoord f) := by
  exact contDiff_fst.prodMk (cdLin contDiff_fst ((gradSmooth hf).comp contDiff_fst)
    ((factorSmooth hf).comp contDiff_fst) (covecSmooth hf) contDiff_snd)

theorem coeffZero (f : X → ℝ) (x : X) : coeff f (x,0) = 1 := by simp [coeff,dot_def]

theorem covecZero (f : X → ℝ) (x : X) : covec f (x,0) = grad f x := by
  simp [covec,coeffZero,moved,rotZero,avgSelf,adjZero]

theorem changeZero (f : X → ℝ) (x : X) : changeCoord f (x,0) = (x,0) := by
  simp [changeCoord,lin,show ∀ v : X, dot 0 v = 0 by simp [dot_def]]

theorem changeEq (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (x u : X) :
    f x + dot x (changeCoord f (x,u)).2 = coeff f (x,u) * f (moved f (x,u)) := by
  have he : f (moved f (x,u)) - f x =
      2 * dot (skew (grad f x) u x) (adj (grad f x) u (avg f x (moved f (x,u)))) :=
    (avgEq hf x _).symm.trans (rotDelta _ _ _ _)
  have h : coeff f (x,u) * (f (moved f (x,u)) - f x) =
      2 * dot (skew (grad f x) u x) (covec f (x,u)) := by
    rw [he]
    unfold covec
    rw [dot_right]
    ring
  rw [skewApply,dsub',dot_left,dot_left,comm u x,comm (grad f x) x] at h
  dsimp only [changeCoord,lin]
  simp only [dot_add_right,dsub,dot_right,factorEq hf hz,comm u x]
  unfold coeff at h ⊢
  dsimp only at h ⊢
  linear_combination -h

theorem gram (x w : X) :
    0 ≤ dot x x * dot w w - dot w x ^ 2 ∧
    (dot x x * dot w w - dot w x ^ 2 = 0 → dot w w • x = dot w x • w) := by
  by_cases hw : w = 0
  · simp [hw,dot_def]
  have hp : 0 < dot w w := lt_of_le_of_ne (dot_nonneg w) (Ne.symm (mt (dot_eq_zero w).mp hw))
  let y := dot w w • x - dot w x • w
  have he : dot y y = dot w w * (dot x x * dot w w - dot w x ^ 2) := by
    unfold y
    simp only [dsub',dsub,dot_left,dot_right,comm x w]
    ring
  constructor
  · exact nonneg_of_mul_nonneg_right (he ▸ dot_nonneg y) hp
  · intro e
    exact sub_eq_zero.mp ((dot_eq_zero y).mp (by rw [he,e,mul_zero]))

theorem linInj (hf : Regular f K) {x : X} (hx : x ∈ K) (w : X)
    (hw : lin x (grad f x) (factor f x) (grad f x) w = 0) : w = 0 := by
  have he := congrArg (dot w) hw
  simp only [lin,dot_add_right,dot_right,dsub,show dot w 0 = 0 by simp [dot_def]] at he
  have hg := gram (grad f x) w
  have hr := gram x w
  have hwg := hg.2 (by nlinarith [hg.1,hr.1,sq_nonneg (dot w (factor f x))])
  have hwx := hr.2 (by nlinarith [hg.1,hr.1,sq_nonneg (dot w (factor f x))])
  have hwh : dot w (factor f x) = 0 := by nlinarith [hg.1,hr.1]
  by_contra hn
  have hp := mt (dot_eq_zero w).mp hn
  have hz : f x = 0 := by
    apply (mul_eq_zero.mp (show dot w w * f x = 0 by
      rw [← factorEq hf.smooth hf.zero,← dot_left,hwx,dot_left,hwh,mul_zero])).resolve_left hp
  obtain ⟨v,hv,hnv⟩ := hf.trans x hx hz
  rw [grad_dot,comm v] at hnv
  apply hnv
  by_cases h : x = 0
  · rw [h] at hwh hwg ⊢
    rw [factor,avgSelf] at hwh
    rw [hwh,zero_smul] at hwg
    rw [(smul_eq_zero.mp hwg).resolve_left hp]
    simp [dot_def]
  have hne : dot w x ≠ 0 := by
    intro e
    rw [e, zero_smul] at hwx
    exact h ((smul_eq_zero.mp hwx).resolve_left hp)
  have hvw : dot w v = 0 := by
    exact (mul_eq_zero.mp (show dot w x * dot w v = 0 by
      rw [← dot_left,← hwx,dot_left,hv,mul_zero])).resolve_left hne
  exact (mul_eq_zero.mp (show dot w w * dot (grad f x) v = 0 by
    rw [← dot_left,hwg,dot_left,hvw,mul_zero])).resolve_left hp


theorem changeDeriv (hf : ContDiff ℝ ∞ f) (x w : X) :
    fderiv ℝ (changeCoord f) (x,0) (0,w) =
    (0,lin x (grad f x) (factor f x) (grad f x) w) := by
  let c (t : ℝ) := (x, t • w)
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  have hd : HasDerivAt c (0,w) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) x).prodMk
      ((hasDerivAt_id' (0:ℝ)).smul_const w)
  let b (t : ℝ) := lin x (grad f x) (factor f x) (covec f (c t)) w
  have hb : ContDiff ℝ ∞ b := cdLin contDiff_const contDiff_const contDiff_const
    ((covecSmooth hf).comp hc) contDiff_const
  have eq : changeCoord f ∘ c = fun t => (x, t • b t) := by
    funext t
    dsimp only [Function.comp_apply,changeCoord,c,b,lin]
    simp only [dot_left,smul_add,smul_sub,mul_smul]
    rw [smul_comm (2:ℝ) t,smul_comm (dot (grad f x) _) t, smul_comm (dot x x) t]
    rw [smul_comm (2:ℝ) t]
  have he := (((changeSmooth hf).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
  rw [eq,show c 0 = (x,0) by simp [c]] at he
  have ht := (hasDerivAt_const (0:ℝ) x).prodMk
    ((hasDerivAt_id' (0:ℝ)).smul (hb.differentiable (by simp) 0).hasDerivAt)
  simpa [b,c,covecZero] using he.unique ht

theorem changeInv (hf : Regular f K) {x : X} (hx : x ∈ K) :
    (fderiv ℝ (changeCoord f) (x,0)).IsInvertible := by
  apply invertible
  rw [injective_iff_map_eq_zero]
  rintro ⟨v,w⟩ he
  have h := ((changeSmooth hf.smooth).differentiable (by simp) (x,0)).hasFDerivAt.fst.fderiv
  change fderiv ℝ (Prod.fst : X × X → X) (x,0) = _ at h
  rw [hasFDerivAt_fst.fderiv] at h
  have hv : v = 0 := by
    have hv' := DFunLike.congr_fun h (v,w)
    simpa [he] using hv'
  subst v
  rw [changeDeriv hf.smooth] at he
  exact Prod.ext rfl (linInj hf hx _ (congrArg Prod.snd he))

/-- A single smooth family of changes of variables near K × {0}. -/
theorem correction (hf : Regular f K) (hk : IsCompact K) :
    ∃ S : X × X → X, ∀ x ∈ K,
      (∀ᶠ y in 𝓝 x, S (y,0) = y) ∧
      ∀ᶠ p in 𝓝 (x,0), ContDiffAt ℝ ∞ S p ∧ dot (S p) (S p) = dot p.1 p.1 ∧
        (f (S p) = 0 ↔ f p.1 + dot p.1 p.2 = 0) := by
  let C := K ×ˢ ({0} : Set X)
  have he : EqOn (changeCoord f) id C := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    exact changeZero f x
  obtain ⟨g,hl,hr⟩ := inverseCompact (hk.prod (isCompact_singleton (x := (0:X))))
    (show InjOn (changeCoord f) C from fun _ hx _ hy h => (he hx).symm.trans (h.trans (he hy))) (Eventually.of_forall (fun _ => (changeSmooth hf.smooth).contDiffAt))
    (by rintro ⟨x,y⟩ ⟨hx,hy⟩; change y = 0 at hy; subst y; exact changeInv hf hx)
  rw [he.image_eq,image_id] at hr
  refine ⟨moved f ∘ g, fun x hx => ?_⟩
  have hmem : (x,(0:X)) ∈ C := ⟨hx,rfl⟩
  have hl' := hl.filter_mono (nhds_le_nhdsSet hmem)
  have hr' := hr.filter_mono (nhds_le_nhdsSet hmem)
  have h0 := hl'.self_of_nhds
  rw [changeZero] at h0
  have hc : ContinuousAt (coeff f ∘ g) (x,0) :=
    (coeffSmooth hf.smooth).continuous.continuousAt.comp hr'.self_of_nhds.2.continuousAt
  constructor
  · have ht : Tendsto (fun y => (y,(0:X))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hl'] with y hy
    rw [changeZero] at hy
    simp [hy,moved,rotZero]
  · filter_upwards [hr',hc.eventually_ne (show (coeff f ∘ g) (x,0) ≠ 0 by
      simp [h0,coeffZero])] with p hp hn
    have e := hp.1
    have e₁ : (g p).1 = p.1 := by have h := congrArg Prod.fst e; exact h
    have h := changeEq hf.smooth hf.zero (g p).1 (g p).2
    rw [Prod.mk.eta, e,e₁] at h
    exact ⟨(movedSmooth hf.smooth).comp_contDiffAt _ hp.2,
      (rotRadius _ _ _).trans (by rw [e₁]), by
        change coeff f (g p) ≠ 0 at hn
        rw [h, mul_eq_zero, or_iff_right hn]; rfl⟩

end Submission.Obl.Clifford__radialParametrizations
