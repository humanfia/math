-- Adapted from: here:o074
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordTrialChart
import Submission.Lib.CliffordStripTrial.Bounds

/-! # Physical jets of the Gaussian trial height from majorants in the chart

Adapted from the work of x0200 on o074 (50ca0d7: Order.lean and Height.lean),
with the parts of FixedSmooth, Lift and Matrix of x0222 and x0223 that it uses.
Keep the bound for each derivative order separate while iterating the inverse
differential `Lift.Y` of `CliffordTrialChart.X`. `Order.Budget` asks at a point
of the band for majorants of the jets of √K, of `CliffordFixed.G` and of `Y`
that pass two scalar tests. `Order.physical` turns budgets at all interior points
into the bounds for T = q a of orders two through nine on the thin collar and
for a through order three on the triangle. `Order.ChartBudget g` is the part of
a budget that concerns only the chart, for a given majorant `g` of the jets of G.
-/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordFixed
open Submission.Lib.CliffordTrialChart (pull K w X Model range_band K_pos cover X_smooth)
open Submission.Lib.CliffordAngular.Spectral (cheb_smooth)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordStripTrial (local_bilinear)
open Submission.Lib.CliffordThinTrial (inside collar)
open Submission.Lib.CliffordStripDrive (Bound)
open Submission.Lib.CliffordTriangle.Triangle (time)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordHeightOrder

theorem homogeneous_smooth (n : ℕ) : ContDiff ℝ ∞ (homogeneous n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact contDiff_const
    · exact (contDiff_const.mul contDiff_snd).sub (contDiff_fst.pow 2)
    · have he : homogeneous (n+2) = fun p => 2*(2*p.2-p.1^2) * homogeneous (n+1) p -
          p.1^4 * homogeneous n p := by
        funext p
        rw [homogeneous]
      rw [he]
      exact ((contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub
        (contDiff_fst.pow 2))).mul (ih (n+1) (by omega))).sub
        ((contDiff_fst.pow 4).mul (ih n (by omega)))

theorem rest_smooth (i : ℕ) (l : List ℝ) : ContDiff ℝ ∞ (rest i l) := by
  induction l generalizing i with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : rest i (a::l) = fun t => 2 * Submission.Lib.CliffordAngular.Spectral.cheb
        (i+1) (2*t-1) * a + rest (i+1) l t := by funext t; rw [rest]
    rw [h]
    exact ((contDiff_const.mul ((cheb_smooth _).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul contDiff_const).add (ih _)

theorem radial_smooth (l : List ℤ) : ContDiff ℝ ∞ (radial l) :=
  contDiff_const.add (rest_smooth _ _)

theorem assemble_smooth (n : ℕ) (l : List (List ℤ)) : ContDiff ℝ ∞ (assemble n l) := by
  induction l generalizing n with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : assemble n (a::l) = fun p =>
        (if n = 0 then 1 else 2) * 4^(2*n) * homogeneous n p * radial a p.1 +
          assemble (n+1) l p := by funext p; rw [assemble]
    rw [h]
    exact ((contDiff_const.mul (homogeneous_smooth n)).mul
      ((radial_smooth a).comp contDiff_fst)).add (ih _)

theorem trial_smooth : ContDiff ℝ ∞ U :=
  (assemble_smooth 0 quotients).div_const _

theorem pull_smooth : ContDiff ℝ ∞ (pull U) :=
  trial_smooth.comp (contDiff_fst.prodMk ((contDiff_fst.pow 2).mul contDiff_snd))

namespace Lift

def wide := Ioo (-(1:ℝ)/1000) (1+1/1000)
def core := Icc (-((13:ℝ)/100000)) (1+6/100000)
def v (s : ℝ) := 1 + 3*s/2
def k' (s : ℝ) := 1 - 32*(4-3*s/2)/(5*v s^3)
def J (s : ℝ) := K s - s*k' s
def R (s : ℝ) := s / K s
def S := Function.invFunOn R wide

variable {s : ℝ}

theorem narrow : core ⊆ wide := by
  intro t ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem v_pos (hs : s ∈ wide) : 0 < v s := by
  delta v
  linarith [hs.1]

theorem K_wide (hs : s ∈ wide) : 0 < K s := by
  have h := v_pos hs
  have h₀ := hs.1
  have h₁ := hs.2
  change 0 < s + 32*(1-s)/(5*v s^2)
  rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
  rcases le_total 0 s with he|he
  · have hu : 1 ≤ v s := by delta v; linarith
    have hc : 1 ≤ v s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hc he]
  · have hu : v s ≤ 1 := by delta v; linarith
    have hc : v s ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_left hc he]

theorem J_eq (hs : s ∈ wide) : J s = 32 * w s / (5 * v s^3) := by
  have h := v_pos hs
  change s + 32*(1-s)/(5*v s^2) - s*(1 - 32*(4-3*s/2)/(5*v s^3)) = _
  field_simp
  delta w v
  ring

theorem J_pos (hs : s ∈ wide) : 0 < J s := by
  have h : 0 < w s := by
    delta w
    nlinarith [hs.1,hs.2]
  have hv := v_pos hs
  rw [J_eq hs]
  positivity

theorem K_smooth (hs : s ∈ wide) : ContDiffAt ℝ ∞ K s := by
  have h : 0 < 1 + 3*s/2 := v_pos hs
  delta K
  fun_prop (disch := positivity)

theorem K_deriv (hs : s ∈ wide) : HasDerivAt K (k' s) s := by
  have hv : 0 < 1 + 3*s/2 := v_pos hs
  have ht := hasDerivAt_id' s
  have h₁ := (ht.const_sub 1).const_mul 32
  have h₂ := ((((ht.const_mul 3).div_const 2).const_add 1).fun_pow 2).const_mul 5
  have hn : 5 * (1 + 3*s/2)^2 ≠ 0 := by positivity
  convert ht.fun_add (h₁.div h₂ hn) using 1
  · rfl
  · delta k' v
    generalize hx : 1+3*s/2 = x at hv ⊢
    field_simp
    subst x
    ring

theorem R_smooth (hs : s ∈ wide) : ContDiffAt ℝ ∞ R s :=
  contDiffAt_id.div (K_smooth hs) (K_wide hs).ne'

theorem R_deriv (hs : s ∈ wide) : HasDerivAt R (J s / (K s)^2) s := by
  have h := (hasDerivAt_id' s).div (K_deriv hs) (K_wide hs).ne'
  rw [one_mul] at h
  exact h

abbrev EndPlane := Plane →L[ℝ] Plane
def E11 : EndPlane :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
def E21 : EndPlane :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
def E22 : EndPlane :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

def A (p : Plane) := K p.1 ^ 2 / J p.1
def B (p : Plane) := p.2 * k' p.1 * K p.1 / J p.1
def D (p : Plane) := K p.1
def Y (p : Plane) : EndPlane := A p • E11 + B p • E21 + D p • E22

theorem Y_apply (p u : Plane) : Y p u = (A p*u.1,B p*u.1 + D p*u.2) := by
  change (A p • (u.1,(0:ℝ)) + B p • ((0:ℝ),u.1) + D p • ((0:ℝ),u.2)) = _
  ext <;> simp

variable {p : Plane}

theorem Y_smooth (hp : p ∈ band) : ContDiffAt ℝ ∞ Y p := by
  have hs := narrow (range_band hp)
  have hv := v_pos hs
  have hk : ContDiffAt ℝ ∞ D p := (K_smooth hs).comp p contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ (fun x : Plane => k' x.1) p := by
    have h : 0 < 1 + 3*p.1/2 := hv
    delta k' v
    fun_prop (disch := positivity)
  have hj : ContDiffAt ℝ ∞ (fun x : Plane => J x.1) p :=
    hk.sub (contDiffAt_fst.mul hd)
  have ha : ContDiffAt ℝ ∞ A p := (hk.pow 2).div hj (J_pos hs).ne'
  have hb : ContDiffAt ℝ ∞ B p := ((contDiffAt_snd.mul hd).mul hk).div hj (J_pos hs).ne'
  exact ((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add
    (hk.smul contDiffAt_const)

theorem X_deriv (hp : p ∈ band) (u : Plane) : fderiv ℝ X p u =
    (J p.1/K p.1^2*u.1, p.2*(-k' p.1/K p.1^2*u.1)+(K p.1)⁻¹*u.2) := by
  have hs := narrow (range_band hp)
  have hr := (R_deriv hs).comp_hasFDerivAt (𝕜 := ℝ) (f := fun q : Plane => q.1) p hasFDerivAt_fst
  have hd := ((K_deriv hs).inv (K_pos hp).ne').comp_hasFDerivAt (𝕜 := ℝ) (f := fun q : Plane => q.1)
    p hasFDerivAt_fst
  have h := hr.prodMk (hasFDerivAt_snd.fun_mul hd)
  have e : X = fun z : Plane => ((R ∘ Prod.fst) z,z.2 * (K⁻¹ ∘ Prod.fst) z) := by
    funext z
    exact Prod.ext rfl (div_eq_mul_inv _ _)
  rw [e,h.fderiv]
  rfl

theorem Y_right (hp : p ∈ band) :
    (fderiv ℝ X p).comp (Y p) = ContinuousLinearMap.id ℝ Plane := by
  have hk := K_pos hp
  have hj := J_pos (narrow (range_band hp))
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply, X_deriv hp,Y_apply,ContinuousLinearMap.id_apply]
  dsimp only [A,B,D]
  apply Prod.ext <;> dsimp <;> field_simp
  ring

end Lift

namespace Order
open Lift

abbrev Seq := ℕ → ℝ

def prod (a b : Seq) : Seq := fun n =>
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * a i * b (n-i)

def step (a b : Seq) : Seq := prod (fun i => a (i+1)) b

def transfer (a b : Seq) : ℕ → ℝ
  | 0 => a 0
  | j+1 => transfer (step a b) b j

section Generic
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E} {n : ℕ} {f : E → F} {g : E → G} {a b : Seq}

def Major (n : ℕ) (a : Seq) (f : E → F) (x : E) : Prop :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a i

theorem Major.bilin (P : F →L[ℝ] G →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ha : Major n a f x) (hb : Major n b g x) :
    Major n (prod a b) (fun y => P (f y) (g y)) x := by
  intro j hj
  refine (local_bilinear P hP hf hg j).trans (Finset.sum_le_sum fun i hi => ?_)
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hai := ha i (hij.trans hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hai (Nat.cast_nonneg _))
    (hb _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hai))

theorem Major.mul {f g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ha : Major n a f x) (hb : Major n b g x) :
    Major n (prod a b) (fun y => f y * g y) x := by
  apply Major.bilin (ContinuousLinearMap.mul ℝ ℝ) _ hf hg ha hb
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  change ‖s*t‖ ≤ _
  rw [one_mul,norm_mul]

theorem Major.transport {X : E → E} {Y : E → E →L[ℝ] E}
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x)
    (hXY : ∀ᶠ y in 𝓝 x, (fderiv ℝ X y).comp (Y y) = ContinuousLinearMap.id ℝ E)
    (hXs : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hf : ContDiff ℝ ∞ f)
    (ha : Major n a (f ∘ X) x) (hb : Major (n-1) b Y x) :
    Major n (transfer a b) f (X x) := by
  intro i hi
  induction i generalizing F n a with
  | zero => simpa only [transfer, norm_iteratedFDeriv_zero, Function.comp_apply] using ha 0 hi
  | succ i ih =>
    have hd : Major i (fun j => a (j+1)) (fderiv ℝ (f ∘ X)) x := by
      intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      exact ha _ ((Nat.succ_le_succ hj).trans hi)
    have he : (fun p => (fderiv ℝ (f ∘ X) p).comp (Y p)) =ᶠ[𝓝 x] fderiv ℝ f ∘ X := by
      filter_upwards [hXY,hXs] with y e d
      rw [fderiv_comp y (hf.differentiable (by simp) _) d, ContinuousLinearMap.comp_assoc,e]
      rfl
    have hfx : ContDiffAt ℝ ∞ (f ∘ X) x := hf.contDiffAt.comp _ hX
    have hc : Major i (step a b) (fderiv ℝ f ∘ X) x := by
      intro j hj
      rw [← (he.iteratedFDeriv ℝ j).self_of_nhds]
      exact Major.bilin (ContinuousLinearMap.compL ℝ E E F)
        (ContinuousLinearMap.norm_compL_le ..) (hfx.fderiv_right (by simp)) hY hd
        (fun k hk => hb k (by omega)) j hj
    rw [← norm_iteratedFDeriv_fderiv,transfer]
    exact ih (hf.fderiv_right (by simp)) hc (fun k hk => hb k (by omega)) le_rfl

end Generic

def factor (p : Plane) := √(K p.1)

def linear (v : ℝ) : Seq
  | 0 => v
  | 1 => 1
  | _ + 2 => 0

theorem snd_major {x : Plane} {v : ℝ} (hv : |x.2| ≤ v) :
    Major 9 (linear v) Prod.snd x := by
  intro j _
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  change ‖iteratedFDeriv ℝ j L x‖ ≤ _
  rcases j with _|_|j
  · rw [norm_iteratedFDeriv_zero]
    exact hv
  · rw [norm_iteratedFDeriv_one,L.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change ‖x.2‖ ≤ (1:ℝ)*‖x‖
      rw [one_mul]
      exact norm_snd_le x
  · rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [he, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    exact le_rfl

theorem linear_prod (v : ℝ) (a : Seq) (n : ℕ) :
    prod (linear v) a (n+1) = v * a (n+1) + (n+1:ℝ) * a n := by
  rw [prod, Finset.sum_range_succ',Finset.sum_range_succ']
  simp [linear,add_comm]

/-- Each bound is local in s. Compute the three majorants in a single radial
interval, then evaluate the two remaining numerical tests there. -/
def Budget (p : Plane) : Prop :=
  ∃ k g y : Seq, ∃ q : ℝ, Major 9 k factor p ∧ Major 9 g G p ∧ Major 8 y Y p ∧
    |(X p).2| ≤ q ∧
    (∀ j ≤ 3, transfer (prod k g) y j ≤ 10^9-100) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
      q * transfer (prod k g) y (j+1) + (j+1:ℝ)*transfer (prod k g) y j ≤ 1000^j

variable {a : Plane → ℝ} {p : Plane}

theorem Budget.at_chart (h : Budget p) (hp : p ∈ interior band) (ha : Model U a) :
    (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a (X p)‖ ≤ 10^9-100) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ (j+1) (time a) (X p)‖ ≤ 1000^j := by
  obtain ⟨k,g,y,q,hk,hg,hy,hq,ha₀,hT⟩ := h
  have hb := interior_subset hp
  have hs : ContDiffAt ℝ ∞ factor p :=
    ((K_smooth (narrow (range_band hb))).comp (f := Prod.fst) p contDiffAt_fst).sqrt
      (K_pos hb).ne'
  have hu : ContDiff ℝ ∞ G := trial_smooth.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  have hex : a ∘ X =ᶠ[𝓝 p] fun z => factor z * G z := by
    filter_upwards [isOpen_interior.mem_nhds hp] with z hz
    exact ha.value _ (interior_subset hz)
  have hac : Major 9 (prod k g) (a ∘ X) p := by
    intro j hj
    rw [(hex.iteratedFDeriv ℝ j).self_of_nhds]
    exact Major.mul hs hu.contDiffAt hk hg j hj
  have hs' : Major 9 (transfer (prod k g) y) a (X p) := by
    refine Major.transport (X_smooth hb) (Y_smooth hb) ?_ ?_ ha.amplitude.1 hac hy
    · filter_upwards [isOpen_interior.mem_nhds hp] with z hz
      exact Y_right (interior_subset hz)
    · filter_upwards [isOpen_interior.mem_nhds hp] with z hz
      exact (X_smooth (interior_subset hz)).differentiableAt (by simp)
  refine ⟨fun j hj => (hs' j (by omega)).trans (ha₀ j hj),?_⟩
  intro j hj hj'
  exact (Major.mul contDiffAt_snd ha.amplitude.1.contDiffAt
    (snd_major hq) hs' (j+1) (by omega)).trans
    ((linear_prod _ _ _).le.trans (hT j hj hj'))

theorem physical (h : ∀ z ∈ interior band, Budget z) (ha : Model U a) :
    (∀ x ∈ collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
        ‖iteratedFDeriv ℝ (j+1) (time a) x‖ ≤ 1000^j) ∧ Bound a (10^9-100) := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := cover hx
    exact ((h p hp).at_chart hp ha).2
  · intro j hj x hx
    obtain ⟨p,hp,rfl⟩ := cover (inside hx)
    exact ((h p hp).at_chart hp ha).1 j hj

/-- The part of a budget that concerns only the chart: majorants of the jets of √K
and of the inverse differential, and the two scalar tests, for a given majorant
`g` of the jets of G. -/
def ChartBudget (g : Seq) (p : Plane) : Prop :=
  ∃ k y : Seq, ∃ q : ℝ, Major 9 k factor p ∧ Major 8 y Y p ∧
    |(X p).2| ≤ q ∧
    (∀ j ≤ 3, transfer (prod k g) y j ≤ 10^9-100) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
      q * transfer (prod k g) y (j+1) + (j+1:ℝ)*transfer (prod k g) y j ≤ 1000^j

theorem ChartBudget.budget {g : Seq} (h : ChartBudget g p) (hg : Major 9 g G p) :
    Budget p := by
  obtain ⟨k,y,q,hk,hy,hq,h₁,h₂⟩ := h
  exact ⟨k,g,y,q,hk,hg,hy,hq,h₁,h₂⟩

end Order
end Submission.Lib.CliffordHeightOrder
