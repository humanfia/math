import Submission.Obl.Clifford__collarJetBounds.RimWeight.Symbol

/-! # Values of the drift and first commutator coefficients on a two-jet -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordCollarForm Submission.Lib.CliffordSamples
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimWeight
open Submission.Lib

variable {L : Law} {p o : Point} {V W u : Profile} {n : ℕ}
  {l t B r d K R : ℝ} {w : Word}

abbrev Hess := Point →L[ℝ] Point →L[ℝ] ℝ
def dd (u : Profile) := fderiv ℝ (fderiv ℝ u)
def atJet (l t : ℝ) (u : Profile) (p : Point) : Args := (p,l,t,u p,fderiv ℝ u p)

def direction (a : Args) (h : Hess) (k : I) : Args :=
  (basis k,0,0,a.2.2.2.2 (basis k),h (basis k))

def slopeDir (i : I) : Args := (0,0,0,0,component i)

def field (L : Law) (i j : I) (a : Args) := L.entry a i j

def beta (L : Law) (a : Args) (h : Hess) (i : I) : ℝ :=
  (∑ j, ∑ k, fderiv ℝ (field L j k) a (slopeDir i) * h (basis j) (basis k)) +
    fderiv ℝ L.lower a (slopeDir i)

def lead (L : Law) (a : Args) := 4 * a.2.1 * L.normal a

structure Smooth (L : Law) (a : Args) : Prop where
  entry : ∀ i j, ContDiffAt ℝ ∞ (field L i j) a
  normal : ContDiffAt ℝ ∞ L.normal a
  lower : ContDiffAt ℝ ∞ L.lower a
  symm : ∀ i j, L.spatial i j a = L.spatial j i a

theorem smooth_near (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ a in 𝓝 ((o,0,t,0) : Args), Smooth L a := by
  filter_upwards [h.coeff t ht] with a ha
  obtain ⟨hs,hm,hn,hl⟩ := ha
  refine ⟨?_,hn,hl,fun i j => (hs i j).2⟩
  have hf : ContDiffAt ℝ ∞ factor a := by delta factor; fun_prop
  intro i j
  cases i <;> cases j
  · exact hf.mul hn
  · exact hf.mul (hm _)
  · exact hf.mul (hm _)
  · exact (hs _ _).1

theorem drift_eq (hs : Smooth L (atJet l t u p)) (hu : ContDiffAt ℝ ∞ u p) (i : I) :
    drift L l t u p i = beta L (atJet l t u p) (dd u p) i := by
  let z (r : ℝ) : Args := (p,l,t,u p,fderiv ℝ u p + r • component i)
  have hz : z 0 = atJet l t u p := by simp [z,atJet]
  have hd : HasDerivAt z (slopeDir i) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)))
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (component i)).const_add (fderiv ℝ u p))
  have h {g : Args → ℝ} (hg : ContDiffAt ℝ ∞ g (atJet l t u p)) :
      HasDerivAt (fun r => g (z r)) (fderiv ℝ g (atJet l t u p) (slopeDir i)) 0 := by
    rw [← hz] at hg ⊢
    exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he (j k : I) : partials u [j,k] p = dd u p (basis j) (basis k) :=
    CliffordJacobi.dir_dir hu _ _
  have hr (j k : I) : HasDerivAt (fun r => field L j k (z r) * partials u [j,k] p)
      (fderiv ℝ (field L j k) (atJet l t u p) (slopeDir i) * dd u p (basis j) (basis k)) 0 := by
    rw [he]
    exact (h (hs.entry j k)).mul_const _
  exact ((HasDerivAt.fun_sum (fun j _ => HasDerivAt.fun_sum
    (fun k _ => hr j k))).fun_add (h hs.lower)).deriv

theorem beta_base (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < beta L (o,0,t,0) 0 none := by
  have hx := (smooth_near h ht).self_of_nhds.lower
  let z (r : ℝ) : Args := (o,0,t,0,r • component none)
  have hz : z 0 = (o,0,t,0) := by simp [z]
  have hd : HasDerivAt z (slopeDir none) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)))
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (component none)
  rw [← hz] at hx
  have he := ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  rw [hz] at he
  simp only [beta,zero_apply,mul_zero,Finset.sum_const_zero,zero_add]
  rw [← he]
  exact h.drift t ht

theorem coeff_eq (hs : Smooth L (atJet l t u p)) (hu : ContDiffAt ℝ ∞ u p) (k i j : I) :
    coeffDeriv L l t u p k i j =
      fderiv ℝ (field L i j) (atJet l t u p) (direction (atJet l t u p) (dd u p) k) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk ((hasFDerivAt_const l p).prodMk
    ((hasFDerivAt_const t p).prodMk ((hu.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((deriv_smooth hu).differentiableAt (by simp)).hasFDerivAt)))
  have he := (((hs.entry i j).differentiableAt (by simp)).hasFDerivAt.comp p hd).fderiv
  exact DFunLike.congr_fun he (basis k)

theorem time_eq {a : Args} (hs : Smooth L a) (h : Hess) (k : I) :
    fderiv ℝ (field L none none) a (direction a h k) - unitTime k * lead L a =
      factor a * fderiv ℝ L.normal a (direction a h k) := by
  have hf : DifferentiableAt ℝ factor a := by delta factor; fun_prop
  have he : fderiv ℝ factor a (direction a h k) = 4 * a.2.1 * unitTime k := by
    have hid := hasFDerivAt_id (𝕜 := ℝ) a
    have ha := (hid.snd.fst.const_mul (4:ℝ)).fun_mul hid.fst.snd
    change fderiv ℝ (fun z : Args => 4 * z.2.1 * z.1.2) a (direction a h k) = _
    erw [ha.fderiv]
    simp [direction,unitTime]
  change fderiv ℝ (fun z => factor z * L.normal z) a (direction a h k) - _ = _
  rw [fderiv_fun_mul hf (hs.normal.differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,he,lead]
  ring


structure Uniform (L : Law) (a : Args) (h : Hess) (B : ℝ) : Prop where
  smooth : Smooth L a
  big : 1 ≤ B
  normal_pos : 0 < L.normal a
  drift_pos : 1 ≤ B * beta L a h none
  drift_bdd : ∀ i, |beta L a h (some i)| ≤ B
  lead_bdd : |lead L a| ≤ B
  diag : |∑ i, field L i i a| ≤ B
  elliptic : ∀ x, ‖x‖^2 ≤ B * quad (model L a) x
  diff : ∀ k i j, |fderiv ℝ (field L i j) a (direction a h k)| ≤ B
  time : ∀ k, |rad a * fderiv ℝ L.normal a (direction a h k)| ≤ B

theorem Uniform.coercive {a : Args} {h : Hess} (hu : Uniform L a h B)
    (ha : 0 ≤ factor a) (x : I → ℝ) :
    ‖scaled (rad a) x‖ ^ 2 ≤ B * quad (symbol L a) x := by
  rw [← model_eq L a ha]
  exact hu.elliptic _

theorem Uniform.psd {a : Args} {h : Hess} (hu : Uniform L a h B) (ha : 0 ≤ factor a) :
    (symbol L a).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact hu.smooth.symm _ _
  intro x
  have he : star x ⬝ᵥ (symbol L a).mulVec x = quad (symbol L a) x := by
    delta quad
    simp only [Matrix.mulVec,dotProduct,star_trivial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hu.coercive ha x))
    (zero_lt_one.trans_le hu.big)

theorem Uniform.bounds (hu : Uniform L (atJet l t u p) (dd u p) B)
    (hs : ContDiffAt ℝ ∞ u p) (hl : 0 ≤ l) (hp : 0 ≤ p.2) :
    Bounds L l t u p B (rad (atJet l t u p)) (lead L (atJet l t u p)) := by
  let a := atJet l t u p
  have ha : 0 ≤ factor a := mul_nonneg (mul_nonneg (by norm_num) hl) hp
  have hr : 0 ≤ rad a := Real.sqrt_nonneg _
  refine ⟨hu.big,hr,?_,?_,?_,(le_abs_self _).trans hu.lead_bdd,
    (le_abs_self _).trans hu.diag,hu.psd ha,?_,hu.coercive ha,?_,?_⟩
  · rw [drift_eq hu.smooth hs]
    exact hu.drift_pos
  · intro i
    rw [drift_eq hu.smooth hs]
    exact hu.drift_bdd i
  · exact mul_nonneg (mul_nonneg (by norm_num) hl) hu.normal_pos.le
  · intro he i
    change L.entry a none i = 0
    have hz : factor a = 0 := by delta factor; simp [a,atJet,he]
    delta Law.entry
    cases i <;> simp [hz]
  · intro k i j
    rw [coeff_eq hu.smooth hs]
    exact hu.diff k i j
  · intro k
    rw [coeff_eq hu.smooth hs,time_eq hu.smooth]
    rw [show factor (atJet l t u p) = rad a * rad a from (Real.mul_self_sqrt ha).symm,
      mul_assoc, abs_mul,abs_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu.time k) hr

end Submission.Obl.Clifford__collarJetBounds.RimWeight
