import Submission.Lib.CliffordAngular.Cheb

/-! # Polynomial arrays from coefficient bounds -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
  Submission.Lib.CliffordCollocation Polynomial.Chebyshev
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.Spectral
open BlockGraph Mode Angular

abbrev Coeff := Index → ℝ

def series (S : Finset Index) (a : Coeff) (z : ℝ × ℝ) :=
  ∑ i ∈ S, a i * (cheb i.1 (z.1 / 2 - 1) * cheb (2*i.2+1) (z.2 / 2))

theorem series_smooth (S : Finset Index) (a : Coeff) : ContDiff ℝ ∞ (series S a) :=
  ContDiff.sum fun i _ => contDiff_const.mul
    (((cheb_smooth i.1).comp ((contDiff_fst.div_const 2).sub contDiff_const)).mul
      ((cheb_smooth (2*i.2+1)).comp (contDiff_snd.div_const 2)))

theorem series_odd (S : Finset Index) (a : Coeff) (r t : ℝ) :
    series S a (r,-t) = -series S a (r,t) := by
  simp only [series,neg_div,cheb_odd,mul_neg,Finset.sum_neg_distrib]

theorem series_surface (S : Finset Index) (a : Coeff) :
    surface (series S a) = (∑ i ∈ S, a i • mode i) - bX := by
  funext y
  rw [Pi.sub_apply,Finset.sum_apply]
  rfl

abbrev MV := MvPolynomial (Fin 5) ℝ
def Represented (f : X → ℝ) := ∃ p : MV, ∀ y, f y = MvPolynomial.eval y p

theorem poly_eval {f : X → ℝ} (hf : Represented f) (q : Polynomial ℝ) :
    Represented (fun y => q.eval (f y)) := by
  obtain ⟨p,hp⟩ := hf
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    exact ⟨u+v,fun y => by simp only [Polynomial.eval_add,map_add]; exact congrArg₂ (· + ·) (hu _) (hv _)⟩
  | monomial n a =>
    exact ⟨MvPolynomial.C a * p^n,fun y => by
      simp only [Polynomial.eval_monomial,hp,map_mul,MvPolynomial.eval_C,map_pow]⟩

theorem poly_a : Represented aCoord := by
  refine ⟨(∑ i, MvPolynomial.X i * MvPolynomial.X i) * MvPolynomial.C (2⁻¹ : ℝ) - 1,?_⟩
  intro y
  simp [aCoord,radius,dot_def,div_eq_mul_inv]

theorem poly_b : Represented bCoord := by
  exact ⟨MvPolynomial.X 4 * MvPolynomial.C (2⁻¹ : ℝ),
    fun y => by simp [bCoord,div_eq_mul_inv]⟩

theorem poly_mode (i : Index) : Represented (mode i) := by
  obtain ⟨p,hp⟩ := poly_eval poly_a (T ℝ i.1)
  obtain ⟨q,hq⟩ := poly_eval poly_b (T ℝ (↑(2*i.2+1 : ℕ)))
  exact ⟨p*q,fun y => by rw [map_mul]; exact congrArg₂ (· * ·) (hp _) (hq _)⟩

theorem poly_surface (S : Finset Index) (a : Coeff) :
    Represented (surface (series S a)) := by
  choose p hp using poly_mode
  let w : Fin 5 → MV := MvPolynomial.X
  refine ⟨(∑ i ∈ S, MvPolynomial.C (a i) * p i) -
    (w 0^2 + w 1^2 - (w 2^2 + w 3^2)),?_⟩
  intro x
  rw [series_surface,Pi.sub_apply,Finset.sum_apply]
  simp [hp,w,bX]

theorem signed (S : Finset Index) (a : Coeff) :
    ∃ d, SignedPoly d (surface (series S a)) := by
  obtain ⟨p,hp⟩ := poly_surface S a
  refine ⟨p.totalDegree,⟨p,le_rfl,hp⟩,?_,?_⟩
  · intro x y h
    rw [surface,surface,coordinates,coordinates,radius,radius,normX,normX,bX,bX,h.1,h.2.1,h.2.2]
  · intro x
    have hr : radius (swap x) = radius x := by delta swap; simp [radius,normX]; ring
    have hh : bX (swap x) = -bX x := by delta swap; simp [bX]
    rw [surface,surface,coordinates,coordinates,hr,hh,show swap x 4 = -x 4 from rfl,series_odd]
    ring


def moment (j : ℕ) (S : Finset Index) (a : Coeff) :=
  ∑ i ∈ S, |a i| * weight i ^ (2*j)

theorem surface_bound (j : ℕ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ S a x, x ∈ outer →
      ‖iteratedFDeriv ℝ j (surface (series S a)) x‖ ≤ B * moment j S a + D := by
  obtain ⟨B,hB,h⟩ := mode_bound j
  obtain ⟨D,hD,g⟩ := derivative_bound bX_smooth j
  refine ⟨B,D,hB,hD,?_⟩
  intro S a x hx
  have hm (i : Index) : ContDiffAt ℝ j (mode i) x :=
    ((mode_smooth i).of_le (by simp)).contDiffAt
  have ha (i : Index) : ContDiffAt ℝ j (a i • mode i) x := (hm i).const_smul (a i)
  have hs : ContDiffAt ℝ j (∑ i ∈ S, a i • mode i) x := by
    rw [show (∑ i ∈ S, a i • mode i) = fun y => ∑ i ∈ S, (a i • mode i) y from
      funext (fun _ => Finset.sum_apply ..)]
    exact ContDiffAt.sum (fun i _ => ha i)
  rw [series_surface,iteratedFDeriv_sub_apply hs ((bX_smooth.of_le (by simp)).contDiffAt),
    iteratedFDeriv_sum_apply (fun i _ => ha i)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (g x hx))
  rw [moment,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [iteratedFDeriv_const_smul_apply (hm i),norm_smul,Real.norm_eq_abs,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h i x hx) (abs_nonneg _)

theorem surface_difference (S : Finset Index) (a b : Coeff) (x : X) (hx : x ∈ outer) :
    |surface (series S a) x - surface (series S b) x| ≤ ∑ i ∈ S, |a i - b i| := by
  rw [series_surface,series_surface,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right,
    Finset.sum_apply,Finset.sum_apply,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mode_abs _ x hx)

structure Budget where
  bound : ℕ → ℝ
  width : ℕ → ℝ
  tends : Tendsto width atTop (𝓝 0)

structure Table (A : Budget) (N n : ℕ) where
  support : Finset Index
  a : ℕ → Coeff
  bounded : ∀ k, N ≤ k → k ≤ n → ∀ j, j ≤ max n 3 → moment j support (a k) ≤ A.bound j
  close : ∀ k, N ≤ k → k ≤ n → (∑ i ∈ support, |a k i - a n i|) ≤ A.width k

def Table.func {A : Budget} {N n : ℕ} (T : Table A N n) (k : ℕ) :=
  series T.support (T.a k)


theorem controls (A : Budget) :
    ∃ b : Estimates, ∀ N n, N ≤ n → ∀ T : Table A N n,
      Control b N n (fun k => surface (T.func k)) := by
  choose B D hB hD hbound using surface_bound
  let F := fun j => B j * A.bound j + D j
  let b : Estimates := ⟨F, fun _ => F, fun _ => F, A.width, A.tends⟩
  refine ⟨b,?_⟩
  intro N n hn T
  have hl (k : ℕ) (h : N ≤ k) (h' : k ≤ n) (j : ℕ) (hj : j ≤ max n 3)
      (x : X) (hx : dot x x ≤ 4) :
      ‖iteratedFDeriv ℝ j (surface (T.func k)) x‖ ≤ F j :=
    (hbound j T.support (T.a k) x hx).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (T.bounded k h h' j hj) (hB j)) _)
  refine ⟨fun k _ _ => signed _ _,fun k h h' j hj => hl k h h' j (by omega),
    fun k h h' j hj => hl k h h' j (by omega),fun j hj => hl _ hn le_rfl j (by omega),?_,?_⟩
  · intro k h h' r hr j hj x hx
    have : 0 < error r := by delta error; positivity
    exact hl k h h' j (by omega) x (by linarith)
  · intro k h h' x hx
    have hx' : dot x x ≤ 4 := by linarith
    exact (surface_difference _ _ _ x hx').trans (T.close k h h')

end Submission.Lib.CliffordAngular.Spectral
