import Submission.Lib.CliffordSignedSystem.Transfer
import Submission.Lib.CliffordSignedSystem.Symbol
import Submission.Lib.CliffordSideJets

/-! # Estimates for q times two gradient components

Differentiate once before using Leibniz. The factor q can then travel
with the second derivative in *both* terms. In particular, bounding
Dⁿ(q Aᵢ Aⱼ) costs only DⁿA and Dⁿ⁺¹(qA), including when q = 0.
-/

open Set
open scoped ContDiff
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair T)
open Submission.Lib.CliffordSideJets (smooth_dir norm_step diag diag_norm)
open Submission.Lib.CliffordJacobi (dir)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordSignedSystem

variable {A U F G : Shape} {i j v p : Pair} {n : ℕ}

def pairGrad (i j : Pair) (A U : Shape) : Shape :=
  T (dir i A * dir j U)

theorem dir_T (ha : ContDiff ℝ ∞ A) (v : Pair) :
    dir v (T A) = v.2 • A + T (dir v A) := by
  funext x
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).mul
    (ha.differentiable (by simp) x).hasFDerivAt
  simp only [Pi.mul_def] at h
  delta dir T
  rw [h.fderiv]
  change x.2 * fderiv ℝ A x v + A x * v.2 = v.2 * A x + x.2 * fderiv ℝ A x v
  ring

theorem dir_prod (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (v : Pair) :
    dir v (T (F * G)) = dir v (T F) * G + dir v (T G) * F - v.2 • (F * G) := by
  rw [dir_T (A := F * G) (hf.mul hg),dir_T hf,dir_T hg]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,T,dir]
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

def size (F : Shape) (p : Pair) (n : ℕ) := ‖iteratedFDeriv ℝ n F p‖

def conv (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * f i * g (n-i)

theorem prod_size (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (n : ℕ) (p : Pair) {a b : ℕ → ℝ} (h₁ : ∀ i ≤ n, size F p i ≤ a i)
    (h₂ : ∀ i ≤ n, size G p i ≤ b i) :
    size (F * G) p n ≤ conv n a b := by
  refine (norm_iteratedFDeriv_mul_le hf hg p (n := n) (by simp)).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have ha : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : 0 ≤ a i := (norm_nonneg _).trans (h₁ i ha)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i ha) (Nat.cast_nonneg _))
    (h₂ _ (Nat.sub_le ..)) (norm_nonneg _) (by positivity)

theorem sub_size (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (n : ℕ) (p : Pair) : size (F - G) p n ≤ size F p n + size G p n := by
  dsimp only [size]
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact norm_sub_le ..

theorem add_size (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (n : ℕ) (p : Pair) : size (F + G) p n ≤ size F p n + size G p n := by
  dsimp only [size]
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact norm_add_le ..

theorem scale_size (hf : ContDiff ℝ ∞ F) (hv : ‖v‖ ≤ 1) (n : ℕ) (p : Pair) :
    size (v.2 • F) p n ≤ size F p n := by
  dsimp only [size]
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)),norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_snd_le _).trans hv)

set_option maxHeartbeats 160000 in
theorem T_grad (ha : ContDiff ℝ ∞ A) (hi : ‖i‖ ≤ 1) (n : ℕ) (p : Pair) :
    size (T (dir i A)) p n ≤ size (T A) p (n+1) + size A p n := by
  have hb : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
  rw [show T (dir i A) = dir i (T A) - i.2 • A by rw [dir_T ha,add_sub_cancel_left]]
  exact (sub_size (smooth_dir hb i) (G := i.2 • A) (ha.const_smul i.2) n p).trans
    (add_le_add (component hb hi n p) (scale_size (v := i) ha hi n p))

def next (a : ℕ → ℝ) (n : ℕ) := a (n+1)
def flux (a b : ℕ → ℝ) (n : ℕ) := b (n+2) + a (n+1)

def pairCost (n : ℕ) (a b u y : ℕ → ℝ) :=
  conv n (flux a b) (next u) + conv n (flux u y) (next a) + conv n (next a) (next u)

structure Controls (n : ℕ) (p : Pair) (A : Shape) (a b : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ A
  amp : ∀ k ≤ n, size A p (k+1) ≤ a (k+1)
  height : ∀ k ≤ n, size (T A) p (k+2) ≤ b (k+2)

variable {a b u y : ℕ → ℝ}

theorem Controls.first (h : Controls n p A a b) (hi : ‖i‖ ≤ 1) :
    ∀ k ≤ n, size (dir i A) p k ≤ next a k :=
  fun k hk => (component h.smooth hi k p).trans (h.amp k hk)

theorem Controls.second (h : Controls n p A a b) (hi : ‖i‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k ≤ n, size (dir v (T (dir i A))) p k ≤ flux a b k := by
  intro k hk
  have ht : ContDiff ℝ ∞ (T (dir i A)) := contDiff_snd.mul (smooth_dir h.smooth _)
  exact (component ht hv k p).trans ((T_grad h.smooth hi _ _).trans
    (add_le_add (h.height k hk) (h.amp k hk)))

set_option maxHeartbeats 160000 in
theorem pair_size (h : Controls n p A a b) (g : Controls n p U u y)
    (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    size (pairGrad i j A U) p (n+1) ≤ pairCost n a b u y := by
  have hf := smooth_dir h.smooth i
  have hg := smooth_dir g.smooth j
  have ht : ContDiff ℝ ∞ (pairGrad i j A U) := contDiff_snd.mul (hf.mul hg)
  have step (v : Pair) (hv : ‖v‖ ≤ 1) :
      size (dir v (pairGrad i j A U)) p n ≤ pairCost n a b u y := by
    have h₁ := smooth_dir (show ContDiff ℝ ∞ (T (dir i A)) from contDiff_snd.mul hf) v
    have h₂ := smooth_dir (show ContDiff ℝ ∞ (T (dir j U)) from contDiff_snd.mul hg) v
    rw [pairGrad,dir_prod hf hg]
    exact (sub_size (G := v.2 • (dir i A * dir j U)) ((h₁.mul hg).add (h₂.mul hf)) ((hf.mul hg).const_smul v.2) n p).trans
      (add_le_add ((add_size (h₁.mul hg) (h₂.mul hf) n p).trans
        (add_le_add (prod_size h₁ hg n p (h.second hi hv) (g.first hj))
          (prod_size h₂ hf n p (g.second hj hv) (h.first hi))))
        ((scale_size (F := dir i A * dir j U) (v := v) (hf.mul hg) hv n p).trans
          (prod_size hf hg n p (h.first hi) (g.first hj))))
  exact (norm_step ht (s := 1) (.inl rfl) n p).trans
    (max_le (step _ (diag_norm (.inl rfl)).le) (step _ (diag_norm (.inr rfl)).le))

theorem weighted_size (h : Controls n p A a b) (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    size (weighted i j A) p (n+1) ≤ pairCost n a b a b := by
  have e : weighted i j A = pairGrad i j A A := funext fun x => mul_assoc _ _ _
  rw [e]
  exact pair_size h h hi hj


theorem of_segment (ha : ContDiff ℝ ∞ A)
    (h : ∀ k ≤ n, ∀ q : ℝ, |q| ≤ |p.2| → size (T A) (p.1,q) (k+2) ≤ b (k+2)) :
    Controls n p A (next b) b := by
  refine ⟨ha,?_,fun k hk => h k hk _ le_rfl⟩
  intro k hk
  obtain ⟨q,hq,he⟩ := transfer ha (k+1) p
  exact he.trans (h k hk q hq)

theorem weighted_of_segment (ha : ContDiff ℝ ∞ A)
    (h : ∀ k ≤ n, ∀ q : ℝ, |q| ≤ |p.2| → size (T A) (p.1,q) (k+2) ≤ b (k+2))
    (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    size (weighted i j A) p (n+1) ≤
      5 * conv n (fun k => b (k+2)) (fun k => b (k+2)) := by
  refine (weighted_size (of_segment ha h) hi hj).trans ?_
  have e : conv n (flux (next b) b) (next (next b)) =
      2 * conv n (fun k => b (k+2)) (fun k => b (k+2)) := by
    rw [conv,conv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [flux,next]
    ring
  rw [pairCost,e,show next (next b) = fun k => b (k+2) from rfl]
  exact le_of_eq (by ring)

def vary (i j : Pair) (A U : Shape) : Shape := pairGrad i j A U + pairGrad j i A U

theorem weighted_vary (ha : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ U) (p i j : Pair) :
    HasDerivAt (fun s : ℝ => weighted i j (A+s • U) p) (vary i j A U p) 0 := by
  have hd (v : Pair) : HasDerivAt (fun s : ℝ => fderiv ℝ (A+s • U) p v) (dir v U p) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (dir v U p)).const_add (dir v A p)
    rw [one_mul] at hh
    refine hh.congr_of_eventuallyEq (.of_forall fun s => ?_)
    dsimp only
    rw [fderiv_add (ha.differentiable (by simp) p)
      (show DifferentiableAt ℝ (s • U) p from (hu.const_smul s).differentiable (by simp) p),
      fderiv_const_smul (hu.differentiable (by simp) p)]
    rfl
  have h := ((hd i).const_mul p.2).fun_mul (hd j)
  simp only [zero_smul,add_zero] at h
  delta weighted
  convert h using 1
  simp only [vary,pairGrad,T,dir,Pi.add_apply,Pi.mul_apply]
  ring

theorem vary_size (h : Controls n p A a b) (g : Controls n p U u y)
    (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    size (vary i j A U) p (n+1) ≤ 2 * pairCost n a b u y := by
  have hm (i j : Pair) : ContDiff ℝ ∞ (pairGrad i j A U) :=
    contDiff_snd.mul ((smooth_dir h.smooth i).mul (smooth_dir g.smooth j))
  rw [two_mul]
  exact (add_size (hm i j) (hm j i) _ _).trans
    (add_le_add (pair_size h g hi hj) (pair_size h g hj hi))

end Submission.Lib.CliffordSignedSystem
