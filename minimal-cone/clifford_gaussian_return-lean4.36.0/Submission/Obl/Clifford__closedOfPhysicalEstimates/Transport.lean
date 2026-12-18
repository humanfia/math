import Submission.Lib.CliffordTransport

/-! # Physical distances along a linear change of graph

For a graph g and a velocity k, compare the physical third jets of g with
those of g − s k. At a point of the moving domain, perturb a tangent
velocity slightly to point strictly inside all active constraints. Strict
differentiability makes this work for nearby starting points as well.
Compactness gives a common step size for both directions of comparison.
-/

open Filter Set Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Transport

abbrev State := ℝ × Base

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g k : Scalar} {z : Base} {α β d : ℝ}

/-- Start with a nearby point, then adjust it using a fixed velocity. -/
def start (α : ℝ) (p : State) : State := (α*p.1,p.2)
def finish (β : ℝ) (X : Base) (p : State) : State := (β*p.1,p.2 + p.1 • X)

theorem increment_estimate {F : State → E} (hF : ContDiff ℝ ∞ F)
    (α β : ℝ) (X z : Base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : State in 𝓝 (0,z), 0 < p.1 →
      ‖F (finish β X p) - F (start α p) -
        p.1 • fderiv ℝ F (0,z) (β-α,X)‖ ≤ p.1 * ε := by
  let v : State := (β-α,X)
  have hf := hF.contDiffAt.hasStrictFDerivAt
    (hF.differentiable (by simp) ((0,z) : State)).hasFDerivAt (by simp)
  have ht : Tendsto (fun p : State => (finish β X p,start α p)) (𝓝 (0,z))
      (𝓝 (((0,z),(0,z)) : State × State)) := by
    have h : Continuous (fun p : State => (finish β X p,start α p)) := by
      delta finish start
      fun_prop
    simpa [finish,start] using h.tendsto ((0,z) : State)
  have he : 0 < ε / (‖v‖ + 1) := by positivity
  filter_upwards [ht.eventually (hf.isLittleO.def he)] with p hp h
  have hv : finish β X p - start α p = p.1 • v := by
    ext <;> simp [finish,start,v]; ring
  rw [hv,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos h] at hp
  apply hp.trans
  calc
    _ ≤ ε / (‖v‖ + 1) * (p.1 * (‖v‖ + 1)) := by gcongr; linarith
    _ = p.1 * ε := by field_simp

theorem increment_norm {F : State → E} (hF : ContDiff ℝ ∞ F)
    {X : Base} (hd : ‖fderiv ℝ F (0,z) (β-α,X)‖ < d) :
    ∀ᶠ p : State in 𝓝 (0,z), 0 < p.1 →
      ‖F (start α p) - F (finish β X p)‖ ≤ p.1 * d := by
  filter_upwards [increment_estimate hF α β X z (sub_pos.mpr hd)] with p hp h
  rw [norm_sub_rev]
  let w := fderiv ℝ F (0,z) (β-α,X)
  have hh := norm_le_norm_sub_add (F (finish β X p) - F (start α p)) (p.1 • w)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h] at hh
  exact hh.trans ((add_le_add_left (hp h) _).trans_eq (by dsimp [w]; ring))

/-- A short step takes feasible points to feasible points if the derivative
points strictly inside whenever the constraint is active. -/
theorem face_le {F : State → ℝ} (hF : ContDiff ℝ ∞ F)
    {X : Base} (hf : F (0,z) = 0 → fderiv ℝ F (0,z) (β-α,X) < 0) :
    ∀ᶠ p : State in 𝓝 (0,z), 0 < p.1 → F (start α p) ≤ 0 → F (finish β X p) ≤ 0 := by
  rcases lt_trichotomy (F (0,z)) 0 with h|h|h
  · have ht : Continuous (fun p : State => F (finish β X p)) :=
      hF.continuous.comp (by delta finish; fun_prop)
    filter_upwards [ht.continuousAt (x := (0,z)) (Iio_mem_nhds
      (show F (finish β X (0,z)) < 0 by simpa [finish] using h))] with p hp _ _
    exact le_of_lt hp
  · filter_upwards [increment_estimate hF α β X z (neg_pos.mpr (hf h))] with p hp hpos hs
    have hb := hp hpos
    rw [Real.norm_eq_abs,smul_eq_mul] at hb
    linarith [(abs_le.mp hb).2]
  · have ht : Continuous (fun p : State => F (start α p)) :=
      hF.continuous.comp (by delta start; fun_prop)
    filter_upwards [ht.continuousAt (x := (0,z)) (Ioi_mem_nhds
      (show 0 < F (start α (0,z)) by simpa [start] using h))] with p hp _ hs
    exact False.elim ((not_lt.mpr hs) hp)

def pert (g k : Scalar) (u : ℝ) := g + u • k
def sideFun (g k : Scalar) (σ : ℝ) (p : State) := σ * pert g k p.1 p.2 - p.2.1
def rimFun (p : State) := p.2.1 + p.2.2^2 - 1
def liftJet (g k : Scalar) (j : ℕ) (p : State) :=
  iteratedFDeriv ℝ j (pert g k p.1) p.2

theorem domain_iff {p : State} :
    p.2 ∈ domain (pert g k p.1) ↔
      sideFun g k 1 p ≤ 0 ∧ sideFun g k (-1) p ≤ 0 ∧ rimFun p ≤ 0 := by
  delta domain
  simp only [Set.mem_ofPred_eq, sideFun, rimFun, sub_nonpos, one_mul, neg_one_mul,
    abs_le, neg_le]
  tauto

theorem side_smooth (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (σ : ℝ) :
    ContDiff ℝ ∞ (sideFun g k σ) := by
  change ContDiff ℝ ∞ (fun p : State => σ * (g p.2 + p.1 * k p.2) - p.2.1)
  exact (contDiff_const.mul ((hg.comp contDiff_snd).add
    (contDiff_fst.mul (hk.comp contDiff_snd)))).sub (contDiff_fst.comp contDiff_snd)

theorem jet_eq (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (j : ℕ) :
    liftJet g k j = fun p : State => iteratedFDeriv ℝ j g p.2 +
      p.1 • iteratedFDeriv ℝ j k p.2 := by
  ext1 p
  delta liftJet pert
  have h1 : ContDiff ℝ j g := hg.of_le (by simp)
  have h2 : ContDiff ℝ j k := hk.of_le (by simp)
  rw [iteratedFDeriv_add (g := p.1 • k) h1 (h2.const_smul p.1),Pi.add_apply,
    iteratedFDeriv_const_smul_apply h2.contDiffAt]

theorem jet_smooth (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (j : ℕ) :
    ContDiff ℝ ∞ (liftJet g k j) := by
  rw [jet_eq hg hk]
  exact ((hg.iteratedFDeriv_right (by simp)).comp contDiff_snd).add
    (contDiff_fst.smul ((hk.iteratedFDeriv_right (by simp)).comp contDiff_snd))

theorem jet_D (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (j : ℕ) (b : ℝ) (X : Base) :
    fderiv ℝ (liftJet g k j) (0,z) (b,X) =
      b • iteratedFDeriv ℝ j k z + fderiv ℝ (iteratedFDeriv ℝ j g) z X := by
  have hd {f : Scalar} (hf : ContDiff ℝ ∞ f) :=
    (((hf.iteratedFDeriv_right (i := j) (m := ∞) (by simp)).differentiable
      (by simp) z).hasFDerivAt.comp ((0,z) : State) (hasFDerivAt_snd (𝕜 := ℝ)))
  have hf := ((hd hg).fun_add ((hasFDerivAt_fst (𝕜 := ℝ)).fun_smul (hd hk))).fderiv
  simp only [Function.comp_apply] at hf
  rw [jet_eq hg hk,hf]
  simp [add_comm]

theorem side_D (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (σ b : ℝ) (X : Base) :
    fderiv ℝ (sideFun g k σ) (0,z) (b,X) =
      σ * (fderiv ℝ g z X + b * k z) - X.1 := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,z) : State))
  have hd {f : Scalar} (hf : ContDiff ℝ ∞ f) :=
    (hf.differentiable (by simp) z).hasFDerivAt.comp ((0,z) : State) hs
  have hx := (hasFDerivAt_fst (𝕜 := ℝ)).comp ((0,z) : State) hs
  have h := ((hd hg).fun_add ((hasFDerivAt_fst (𝕜 := ℝ)).fun_mul (hd hk))).const_mul σ
  rw [show fderiv ℝ (sideFun g k σ) (0,z) = _ from (h.sub hx).fderiv]
  simp [mul_comm,mul_add]

theorem rim_D (b : ℝ) (X : Base) :
    fderiv ℝ rimFun (0,z) (b,X) = X.1 + 2*z.2*X.2 := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,z) : State))
  have h := (hasFDerivAt_fst.comp _ hs).add ((hasFDerivAt_snd.comp _ hs).pow 2)
  rw [show fderiv ℝ rimFun (0,z) = _ from (h.sub_const 1).fderiv]
  simp

def tangent (g k : Scalar) (z : Base) (b d : ℝ) (X : Base) :=
  ‖X‖ ≤ d ∧ (∀ j : ℕ, j ≤ 3 → ‖fderiv ℝ (liftJet g k j) (0,z) (b,X)‖ ≤ d) ∧
  fderiv ℝ rimFun (0,z) (b,X) = 0 ∧
  ∀ σ : ℝ, |σ| = 1 → sideFun g k σ (0,z) = 0 →
    fderiv ℝ (sideFun g k σ) (0,z) (b,X) = 0

theorem at_side (hz : z ∈ domain g) {σ : ℝ} (hs : |σ| = 1)
    (he : sideFun g k σ (0,z) = 0) :
    g z = σ*z.1 ∧ |g z| = z.1 := by
  have h : σ * g z = z.1 := by simpa [sideFun,pert,sub_eq_zero] using he
  have hs2 : σ^2 = 1 := by rw [← sq_abs, hs,one_pow]
  have hh : g z = σ * z.1 := by rw [← h,← mul_assoc,← sq,hs2,one_mul]
  exact ⟨hh,by rw [hh,abs_mul,hs,one_mul,abs_of_nonneg ((abs_nonneg _).trans hz.1)]⟩

theorem slope_ne (hg : Shape g) (hz : z ∈ domain g) (hq : 0 < z.1)
    {σ : ℝ} (hσ : |σ| = 1) (he : g z = σ*z.1) : slope g z σ ≠ 0 := by
  have hp := hg.side z hz hq (by rw [he,abs_mul,hσ,one_mul,abs_of_pos hq])
  have hX : (-2*z.2*z.1,z.1) = z.1 • ((-2*z.2,1) : Base) := by
    ext <;> simp [mul_comm]
  rw [hX,map_smul,smul_eq_mul,he] at hp
  intro h
  apply hp
  delta Submission.Lib.CliffordTransport.slope at h
  linear_combination z.1*h

/-- At a side move at constant radius with the velocity in the test.
At the tip both side equations are stationary by oddness. -/
theorem tangent_exists (hg : Shape g) (hk : SmoothOdd k) (hs : Speed g k d)
    (hz : z ∈ domain g) {b : ℝ} (hb : |b| = 1) : ∃ X, tangent g k z b d X := by
  rcases eq_or_ne |g z| z.1 with hside|hside
  · rcases ((abs_nonneg (g z)).trans hz.1).eq_or_lt with hq|hq
    · have ht : z.2 = 0 := by
        by_contra hn
        apply hg.pole z.2 (by linarith [hz.2]) hn
        rw [hq,show (z.1,z.2) = z by rfl,← hq]
        exact abs_eq_zero.mp (hside.trans hq.symm)
      have hk0 : k z = 0 := by
        have h := hk.2 z
        rw [show turn z = z by ext <;> simp [turn,ht]] at h
        linarith
      have h0d := (norm_nonneg _).trans ((hs z hz).1 0 (by decide))
      refine ⟨0,by simpa using h0d,?_,by simp [rim_D],?_⟩
      · intro j hj
        rw [jet_D hg.smooth hk.1,map_zero,add_zero,norm_smul,Real.norm_eq_abs,hb,one_mul]
        exact (hs z hz).1 j hj
      · intro σ _ _
        simp [side_D hg.smooth hk.1,hk0]
    let σ := g z / z.1
    have hσ : |σ| = 1 := by
      rw [show σ = _ from rfl, abs_div,hside,abs_of_pos hq,div_self hq.ne']
    have he : g z = σ*z.1 := (div_mul_cancel₀ _ hq.ne').symm
    let c := -k z / slope g z σ
    have hc : k z + c*slope g z σ = 0 := by
      rw [show c = _ from rfl,div_mul_cancel₀ _ (slope_ne hg hz hq hσ he),add_neg_cancel]
    let X : Base := c • (-2*z.2,1)
    obtain ⟨hX,hJ⟩ := (hs z hz).2 σ hσ he c hc
    refine ⟨b • X,?_,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,hb,one_mul]
      exact hX
    · intro j hj
      rw [jet_D hg.smooth hk.1,map_smul,← smul_add,norm_smul,Real.norm_eq_abs,hb,one_mul]
      exact hJ j hj
    · rw [rim_D]
      simp [X]
      ring
    · intro u hu h
      have hu' := (at_side hz hu h).1
      have heu : u = σ := mul_right_cancel₀ hq.ne' (hu'.symm.trans he)
      have hσ2 : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
      rw [heu,side_D hg.smooth hk.1]
      simp only [X, map_smul, Prod.smul_fst, smul_eq_mul]
      delta Submission.Lib.CliffordTransport.slope at hc
      linear_combination b*σ*hc - 2*b*c*z.2*hσ2
  have h0d := (norm_nonneg _).trans ((hs z hz).1 0 (by decide))
  refine ⟨0,by simpa using h0d,?_,by simp [rim_D],?_⟩
  · intro j hj
    rw [jet_D hg.smooth hk.1,map_zero,add_zero,norm_smul,Real.norm_eq_abs,hb,one_mul]
    exact (hs z hz).1 j hj
  · intro σ hσ he
    exact (hside (at_side hz hσ he).2).elim

/-- An infinitesimal correction which enters all active faces. -/
theorem inward_exists (hg : Shape g) (hk : ContDiff ℝ ∞ k) (hz : z ∈ domain g) :
    ∃ Y : Base, (rimFun (0,z) = 0 → fderiv ℝ rimFun (0,z) (0,Y) < 0) ∧
      ∀ σ : ℝ, |σ| = 1 → sideFun g k σ (0,z) = 0 →
        fderiv ℝ (sideFun g k σ) (0,z) (0,Y) < 0 := by
  let D := fderiv ℝ g z
  rcases ((abs_nonneg (g z)).trans hz.1).eq_or_lt with hq|hq
  · have h0 : z = (0,0) := by
      refine Prod.ext hq.symm ?_
      by_contra ht
      apply hg.pole z.2 (by linarith [hz.2]) ht
      have he : g z = 0 := abs_nonpos_iff.mp (hz.1.trans_eq hq.symm)
      simpa only [hq] using (show g (z.1,z.2) = 0 from he)
    subst z
    let u := fderiv ℝ g (0,0)
    let c := -u (1,0) / u (0,1)
    refine ⟨(1,0) + c • (0,1),by simp [rimFun],?_⟩
    intro σ _ _
    rw [side_D hg.smooth hk]
    have hu : u (0,1) ≠ 0 := hg.center
    have hc : u ((1,0) + c • (0,1)) = 0 := by
      rw [map_add,map_smul,smul_eq_mul,show c = _ from rfl,div_mul_cancel₀ _ hu,add_neg_cancel]
    change σ * (u _ + 0 * _) - _ < 0
    rw [hc]; simp
  by_cases he : |g z| = z.1
  · let σ := g z / z.1
    have hσ : |σ| = 1 := by
      rw [show σ = _ from rfl, abs_div,he,abs_of_pos hq,div_self hq.ne']
    have he' : g z = σ*z.1 := (div_mul_cancel₀ _ hq.ne').symm
    have hσ2 : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    let c := (D (1,0) - 2*σ) / slope g z σ
    have hc : c * slope g z σ = D (1,0) - 2*σ := div_mul_cancel₀ _ (slope_ne hg hz hq hσ he')
    refine ⟨c • (-2*z.2,1) - (1,0), ?_, ?_⟩
    · intro _
      rw [rim_D]
      simp
      linarith
    intro u hu h
    have heu : u = σ := mul_right_cancel₀ hq.ne' ((at_side hz hu h).1.symm.trans he')
    rw [heu,side_D hg.smooth hk]
    simp only [map_sub,map_smul,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    dsimp only [Submission.Lib.CliffordTransport.slope, D] at hc
    nlinarith [congrArg (σ * ·) hc,
      congrArg (fun w => c*2*z.2*w) hσ2]
  refine ⟨(-1,0),by simp [rim_D],?_⟩
  exact fun σ hσ hh => (he (at_side hz hσ hh).2).elim

def acceptable (g k : Scalar) (z : Base) (b d : ℝ) (X : Base) :=
  ‖X‖ < d ∧ (∀ j : ℕ, j ≤ 3 → ‖fderiv ℝ (liftJet g k j) (0,z) (b,X)‖ < d) ∧
  (rimFun (0,z) = 0 → fderiv ℝ rimFun (0,z) (b,X) < 0) ∧
  ∀ σ : ℝ, |σ| = 1 → sideFun g k σ (0,z) = 0 →
    fderiv ℝ (sideFun g k σ) (0,z) (b,X) < 0

/-- Perturb the tangent velocity a little to enter the active constraints.
The slack in the speed budget absorbs this perturbation. -/
theorem strict_velocity (hg : Shape g) (hk : SmoothOdd k) (hs : Speed g k d)
    (hz : z ∈ domain g) {b : ℝ} (hb : |b| = 1) {D : ℝ} (hd : d < D) :
    ∃ X, acceptable g k z b D X := by
  obtain ⟨X,hx,hj,hr,hside⟩ := tangent_exists hg hk hs hz hb
  obtain ⟨Y,hY,hY'⟩ := inward_exists hg hk.1 hz
  have hv : ∀ᶠ c : ℝ in 𝓝[>] 0, ‖X + c • Y‖ < D :=
    ((show Continuous (fun c : ℝ => ‖X + c • Y‖) by fun_prop).continuousWithinAt
      (x := 0)).eventually (gt_mem_nhds (by simpa using hx.trans_lt hd))
  have hw : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ j : ℕ, j ≤ 3 →
      ‖fderiv ℝ (liftJet g k j) (0,z) (b,X + c • Y)‖ < D := by
    apply (eventually_all_finite (finite_Iic (3 : ℕ))).2
    intro j hj'
    exact ((show Continuous (fun c : ℝ =>
      ‖fderiv ℝ (liftJet g k j) (0,z) (b,X + c • Y)‖) by fun_prop).continuousWithinAt
        (x := 0)).eventually (gt_mem_nhds (by simpa using (hj j hj').trans_lt hd))
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,h₁,h₂⟩ := (hp.and (hv.and hw)).exists
  refine ⟨X + c • Y,h₁,h₂,?_,?_⟩
  · intro h
    rw [show ((b,X + c • Y) : State) = (b,X) + c • (0,Y) by ext <;> simp,
        map_add,map_smul,hr,zero_add,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (hY h)
  intro σ hσ he
  rw [show ((b,X + c • Y) : State) = (b,X) + c • (0,Y) by ext <;> simp,
      map_add,map_smul,hside σ hσ he,zero_add,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (hY' σ hσ he)

def partner (g k : Scalar) (α β D : ℝ) (s : ℝ) (y : Base) : Prop :=
  0 < s → y ∈ domain (pert g k (α*s)) →
    ∃ w ∈ domain (pert g k (β*s)), ‖y - w‖ ≤ s*D ∧
      ∀ j : ℕ, j ≤ 3 →
        ‖iteratedFDeriv ℝ j (pert g k (α*s)) y -
          iteratedFDeriv ℝ j (pert g k (β*s)) w‖ ≤ s*D

theorem local_partner (hg : Shape g) (hk : SmoothOdd k) (hs : Speed g k d)
    (hb : |β-α| = 1) {D : ℝ} (hd : d < D) (z : Base) :
    ∀ᶠ p : State in 𝓝 (0,z), partner g k α β D p.1 p.2 := by
  have hrim : ContDiff ℝ ∞ rimFun := by delta rimFun; fun_prop
  by_cases hz : z ∈ domain g
  · obtain ⟨X,hX,hJ,hr,he⟩ := strict_velocity hg hk hs hz hb hd
    have hj : ∀ᶠ p : State in 𝓝 (0,z), ∀ j : ℕ, j ≤ 3 → 0 < p.1 →
        ‖liftJet g k j (start α p) - liftJet g k j (finish β X p)‖ ≤ p.1*D :=
      (eventually_all_finite (finite_Iic (3 : ℕ))).mpr
        fun j h => increment_norm (jet_smooth hg.smooth hk.1 j) (hJ j h)
    filter_upwards [hj,face_le hrim hr,
      face_le (side_smooth hg.smooth hk.1 1) (he 1 (by norm_num)),
      face_le (side_smooth hg.smooth hk.1 (-1)) (he (-1) (by norm_num))] with p hj hr h₁ h₂ ht hp
    refine ⟨(finish β X p).2,?_,?_,fun j hj' => hj j hj' ht⟩
    · obtain ⟨ha,hb',hc⟩ := (domain_iff (p := start α p) (g := g) (k := k)).mp hp
      exact (domain_iff (p := finish β X p)).mpr ⟨h₁ ht ha,h₂ ht hb',hr ht hc⟩
    · simp only [finish,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hX.le ht.le
  have hc : IsClosed {p : State | p.2 ∈ domain (pert g k (α*p.1))} := by
    have he : {p : State | p.2 ∈ domain (pert g k (α*p.1))} =
        start α ⁻¹' ({u | sideFun g k 1 u ≤ 0} ∩
          ({u | sideFun g k (-1) u ≤ 0} ∩ {u | rimFun u ≤ 0})) :=
      Set.ext fun p => domain_iff (p := start α p)
    rw [he]
    exact ((isClosed_le (side_smooth hg.smooth hk.1 _).continuous continuous_const).inter
      ((isClosed_le (side_smooth hg.smooth hk.1 _).continuous continuous_const).inter
        (isClosed_le hrim.continuous continuous_const))).preimage (by delta start; fun_prop)
  filter_upwards [hc.isOpen_compl.mem_nhds
    (show ((0,z) : State) ∈ {p : State | p.2 ∈ domain (pert g k (α*p.1))}ᶜ by
      simpa [pert] using hz)] with p hp _ hm
  exact (hp hm).elim

/-- Compactness makes the permitted step size independent of the source. -/
theorem covers_eventually (hg : Shape g) (hk : SmoothOdd k) (hs : Speed g k d)
    (hb : |β-α| = 1) {D : ℝ} (hd : d < D) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Covers (pert g k (α*s)) (pert g k (β*s)) (s*D) := by
  have h : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), ∀ y ∈ Icc ((0,-1) : Base) (1,1), partner g k α β D s y :=
    isCompact_Icc.eventually_forall_of_forall_eventually (P := partner g k α β D)
      (fun z _ => local_partner hg hk hs hb hd z)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hall hpos y hy
  have hq := (abs_nonneg _).trans hy.1
  have hy' := hy.2
  have hm : y ∈ Icc ((0,-1) : Base) (1,1) := by
    exact ⟨⟨hq,show -1 ≤ y.2 by nlinarith⟩,
      ⟨show y.1 ≤ 1 by nlinarith [sq_nonneg y.2], show y.2 ≤ 1 by nlinarith⟩⟩
  exact hall y hm hpos hy

/-- The material speed tests bound both directed distances, including
jets entering the physical domain as the parameter decreases. -/
theorem predictor_band (hg : Shape g) (hk : SmoothOdd k) (hs : Speed g k d)
    {D : ℝ} (hd : d < D) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Band g (s*D) (g + (-s) • k) := by
  filter_upwards [covers_eventually hg hk hs (α := 0) (β := -1) (by norm_num) hd,
    covers_eventually hg hk hs (α := -1) (β := 0) (by norm_num) hd] with s h₁ h₂
  refine ⟨⟨hg.smooth.add (contDiff_const.smul hk.1),?_⟩,?_,?_⟩
  · intro z
    simp only [Pi.add_apply,Pi.smul_apply,hg.odd,hk.2,smul_neg,neg_add]
  · simpa only [pert, zero_mul,zero_smul, add_zero,neg_one_mul] using h₁
  · simpa only [pert, zero_mul,zero_smul, add_zero,neg_one_mul] using h₂

variable {a : Scalar} {δ e : ℝ}

theorem self_band (ha : SmoothOdd a) : Band a 0 a := by
  have h : Covers a a 0 := fun z hz => ⟨z,hz,by simp,fun _ _ => by simp⟩
  exact ⟨ha,h,h⟩

theorem band_mono (ha : Band a d g) (he : d ≤ e) : Band a e g := by
  have h {a g : Scalar} (h : Covers a g d) : Covers a g e := by
    intro z hz
    obtain ⟨w,hw,hw',hj⟩ := h z hz
    exact ⟨w,hw,hw'.trans he,fun j h => (hj j h).trans he⟩
  exact ⟨ha.1,h ha.2.1,h ha.2.2⟩

theorem covers_trans (h : Covers a g d) (h' : Covers g k e) : Covers a k (d+e) := by
  intro z hz
  obtain ⟨w,hw,hw',hj⟩ := h z hz
  obtain ⟨u,hu,hu',hl⟩ := h' w hw
  refine ⟨u,hu,(norm_sub_le_norm_sub_add_norm_sub z w u).trans (add_le_add hw' hu'),?_⟩
  intro j hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ j g w) _).trans
    (add_le_add (hj j hi) (hl j hi))

theorem band_triangle (h : Band a d g) (h' : Band g e k) : Band a (d+e) k := by
  exact ⟨h'.1,covers_trans h.2.1 h'.2.1,add_comm e d ▸ covers_trans h'.2.2 h.2.2⟩

theorem guard_shape (h : Guard g δ) (hd : 0 < δ) (hg : SmoothOdd g) : Shape g := by
  refine ⟨hg.1,hg.2,?_,?_,?_⟩
  · have h0 := hg.2 (0,0)
    have h₀ : g (0,0) = 0 := by simp [turn] at h0; linarith
    have hz : ((0,0) : Base) ∈ domain g := by delta domain; simp [h₀]
    have hh := hd.trans_le ((h _ hz).2 1 (by norm_num))
    simpa [Submission.Lib.CliffordTransport.slope,h₀,abs_pos] using hh
  · intro y hy hy' hn
    have hz : ((0,y) : Base) ∈ domain g := by delta domain; simp [hn,hy]
    exact (mul_pos hd (abs_pos.mpr hy')).not_ge (h _ hz).1
  intro z hz hq he
  let σ := g z / z.1
  have hσ : |σ| = 1 := by
    rw [show σ = _ from rfl,abs_div,he,abs_of_pos hq,div_self hq.ne']
  have hs : g z = σ * z.1 := (div_mul_cancel₀ _ hq.ne').symm
  have hp := hd.trans_le ((h z hz).2 σ hσ)
  rw [hs,sub_self,abs_zero,zero_add,abs_pos] at hp
  have hX : (-2*z.2*z.1,z.1) = z.1 • ((-2*z.2,1) : Base) := by
    ext <;> simp [mul_comm]
  rw [hX,map_smul,smul_eq_mul,hs]
  convert mul_ne_zero hq.ne' hp using 1
  dsimp only [Submission.Lib.CliffordTransport.slope]
  ring

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Transport
