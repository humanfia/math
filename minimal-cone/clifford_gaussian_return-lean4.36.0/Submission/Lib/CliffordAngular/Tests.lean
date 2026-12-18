import Submission.Lib.CliffordAngular.Angular
import Submission.Lib.CliffordStencil

/-! # Two-dimensional sufficient inequalities

Only evaluate the polynomial expressions at Q=G(r,t). If the corresponding
zero is not in the orbit domain, allow slack proportional to its distance from
that interval. Bounded jets give a simultaneous Lipschitz constant in Q.
-/

open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
  Submission.Lib.CliffordCollocation
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.Angular
open BlockGraph Mode

abbrev Data := Fin 9 → ℝ
abbrev Samples := ℝ × Data

def record (l : ℝ) (J : Jet) (r t : ℝ) : Data := ![l,r,t,J.y,J.a,J.b,J.c,J.d,J.e]

def read (z : Data) : Jet := ⟨z 3,z 4,z 5,z 6,z 7,z 8⟩

def eval (v : Samples) : Fin 3 → ℝ :=
  let J := read v.2
  let r := v.2 1
  let t := v.2 2
  ![square r t v.1 (speed J r t v.1) J.b,gram J.b r t v.1,value (v.2 0) J r t v.1]

set_option maxHeartbeats 900000 in
theorem eval_smooth : ContDiff ℝ 1 eval := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> dsimp [eval,read,value,laplace,quadratic,speed,drift,axial,
    square,difference,gram] <;> fun_prop

theorem bound_on_ball {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} (hf : ContDiff ℝ 1 f) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖f x - f y‖ ≤ B*‖x-y‖ := by
  have hc := isCompact_closedBall (0 : U) M
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x y hx hy => ?_⟩
  apply (convex_closedBall (0 : U) M).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z _ => hf.differentiable one_ne_zero z)
    (fun z hz => (hB z hz).trans (le_max_left _ _))
  · simpa using hy
  · simpa using hx

def sq (J : Jet) (r t q : ℝ) := square r t q (speed J r t q) J.b

theorem jet_comparison (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l r t q p : ℝ) (J : Jet), ‖record l J r t‖ ≤ M →
      |q| ≤ M → |p| ≤ M →
      |sq J r t p - sq J r t q| ≤ B * |p-q| ∧
      |gram J.b r t p - gram J.b r t q| ≤ B * |p-q| ∧
      |value l J r t p - value l J r t q| ≤ B * |p-q| := by
  obtain ⟨B,hB,h⟩ := bound_on_ball eval_smooth M
  refine ⟨B,hB,?_⟩
  intro l r t q p J hJ hq hp
  let x := record l J r t
  have ha : ‖(q,x)‖ ≤ M := max_le (show ‖q‖ ≤ M from hq) hJ
  have hb : ‖(p,x)‖ ≤ M := max_le (show ‖p‖ ≤ M from hp) hJ
  have hc := h _ _ hb ha
  rw [show (p,x)-(q,x) = (p-q,(0 : Data)) by simp,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _),Real.norm_eq_abs] at hc
  have hd (i : Fin 3) := (norm_le_pi_norm _ i).trans hc
  exact ⟨hd 0,hd 1,hd 2⟩


def region : Set (ℝ × ℝ) := {z | z.1 < 1 ∧ z.2^2 ≤ z.1}

/-- Tests for a height polynomial, all involving just the six entries of the jet. -/
def check (δ M ε l : ℝ) (G : Function2) (z : ℝ × ℝ) : Prop :=
  let r := z.1
  let t := z.2
  let J := jet G z
  let gap := max (|J.y| - (r-t^2)) 0
  ‖record l J r t‖ ≤ M ∧
  δ ≤ sq J r t J.y + M * gap + ε ∧
  δ*r ≤ gram J.b r t J.y + M * gap + ε ∧
  |value l J r t J.y| ≤ M * gap + ε

def witness (δ : ℝ) (G : Function2) : Prop :=
  ∃ r t : ℝ, δ ≤ 1-r ∧ δ ≤ |t| ∧ |G (r,t)| ≤ r-t^2

theorem pin_of_scalar {δ : ℝ} {G : Function2} (hδ : 0 < δ) (hw : witness δ G) (n : ℕ) :
    Pin δ n (surface G) := by
  obtain ⟨r,t,hr,ht,hq⟩ := hw
  obtain ⟨x,hx,hx',hxq⟩ := point hq
  refine ⟨x,show radius x ≤ 1 from by linarith,?_,hx'.symm ▸ ht,?_⟩
  · rw [surface,coordinates,hx,hx',hxq,sub_self,abs_zero]
    delta error
    positivity
  · exact hr.trans_eq (congrArg (fun a => 1-a) hx.symm)

theorem tests_sufficient {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ε l G, ContDiff ℝ ∞ G → ∀ x : X,
      radius x < 1 → check δ M ε l G (coordinates x) →
        Submission.Lib.CliffordStencil.good δ C ε l (surface G) x := by
  obtain ⟨B,hB,h⟩ := jet_comparison M
  have hM' : 0 ≤ M := zero_le_one.trans hM
  refine ⟨M+B,by positivity,?_⟩
  intro δ ε l G hG x hr ht
  let r := radius x
  let t := x 4
  let q := bX x
  let J := jet G (coordinates x)
  let gap := max (|J.y| - (r-t^2)) 0
  have hq : |q| ≤ r-t^2 := abs_difference x
  change r < 1 at hr
  obtain ⟨hb,hs,hg,hv⟩ := ht
  have hy : |J.y| ≤ M := (norm_le_pi_norm (record l J r t) 3).trans hb
  have hq' : |q| ≤ M := by linarith [sq_nonneg t]
  obtain ⟨hs',hg',hv'⟩ := h l r t q J.y J hb hq' hy
  have hgap : gap ≤ |J.y-q| :=
    max_le (by linarith only [hq,abs_sub_abs_le_abs_sub J.y q]) (abs_nonneg _)
  have hcost := mul_le_mul_of_nonneg_left hgap hM'
  change δ ≤ sq J r t J.y + M*gap + ε at hs
  change δ*r ≤ gram J.b r t J.y + M*gap + ε at hg
  change |value l J r t J.y| ≤ M*gap + ε at hv
  obtain ⟨h₁,h₂⟩ := fields hG x
  delta radius at h₂
  delta Submission.Lib.CliffordStencil.good
  dsimp only
  rw [formula hG, h₂, h₁]
  change δ ≤ sq J r t q + ((M+B)*|J.y-q| + ε) ∧
    δ*r ≤ gram J.b r t q + ((M+B)*|J.y-q| + ε) ∧
    |value l J r t q| ≤ (M+B)*|J.y-q| + ε
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,hcost,(abs_le.mp hs').2]
  · linarith only [hg,hcost,(abs_le.mp hg').2]
  · rw [abs_sub_comm] at hv'
    have hu := abs_sub_abs_le_abs_sub (value l J r t q) (value l J r t J.y)
    linarith only [hv,hcost,hv',hu]

theorem region_coords {x : X} (hx : radius x < 1) :
    coordinates x ∈ region := by
  refine ⟨hx,?_⟩
  change x 4 ^ 2 ≤ radius x
  linarith [abs_difference x,abs_nonneg (bX x)]

theorem boxes_of_tests {M δ : ℝ} {N : ℕ} {b : Estimates}
    (hδ : 0 < δ) (hM : 1 ≤ M)
    (h : ∀ᶠ n in atTop, ∀ S : Finset (ℝ × ℝ), ↑S ⊆ region →
      ∃ G : ℕ → Function2, Control b N n (fun k => surface (G k)) ∧
        ∀ k, N ≤ k → k ≤ n → ContDiff ℝ ∞ (G k) ∧ witness δ (G k) ∧
          ∀ z ∈ S, check δ M (error n) (scale k) (G k) z) :
    ∃ (N : ℕ) (δ C : ℝ) (b : Estimates), 2 ≤ N ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ n ≥ N, HasBox δ C b N n := by
  classical
  obtain ⟨C,hC,hb⟩ := tests_sufficient hM
  apply Submission.Lib.CliffordStencil.boxes (N := N) (b := b) hδ hC zero_le_one
  filter_upwards [h] with n hn
  intro S hs
  obtain ⟨G,hc,hg⟩ := hn (S.image coordinates) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact region_coords (hs _ hx))
  refine ⟨_,hc,?_⟩
  intro k hk hk'
  obtain ⟨hd,hw,ht⟩ := hg k hk hk'
  refine ⟨pin_of_scalar hδ hw n,?_⟩
  intro x hx
  rw [one_mul]
  exact hb _ _ _ _ hd x (hs _ hx) (ht _ (Finset.mem_image_of_mem _ hx))

end Submission.Lib.CliffordAngular.Angular
