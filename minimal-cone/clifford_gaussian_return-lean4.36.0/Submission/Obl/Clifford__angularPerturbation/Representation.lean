import Mathlib
import Submission.Obl.Clifford__angularPerturbation.Representation.Pack
import Submission.Obl.Clifford__angularPerturbation.Double
import Submission.Lib.CliffordGraph.Basic

/-!
# Uniform smooth representation by the three orbit coordinates

We descend a single Banach-valued map along both squared block lengths.
The compactly supported signed projection is applied before evaluating
on the bounded family of functionals.
-/

open CliffordGaussianReturn Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Lib.CliffordGraph (A B q L dot_q A_nonneg B_nonneg)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Representation

abbrev Triple := ℝ × ℝ × ℝ

def ray (p : Triple) : X := ![p.1,0,p.2.1,0,p.2.2]
def args (x : X) : Triple := (dot x x, x 4, L x)
def flip (p : Triple) : Triple := (p.1,-p.2.1,-p.2.2)
def decode (p : Triple) : Triple :=
  ((p.1 - p.2.1^2 + p.2.2)/2, (p.1 - p.2.1^2 - p.2.2)/2, p.2.1)

theorem ray_smooth : ContDiff ℝ ∞ ray := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [ray] <;> fun_prop

theorem decode_args (x : X) : decode (args x) = (A x, B x, x 4) := by
  simp only [args,decode,dot_q,q,L]
  congr 1
  · ring
  · congr 1
    ring

theorem dot_swap (x : X) : dot (swap x) (swap x) = dot x x := by
  simp [dot_q,q,A,B,swap,add_comm]

theorem flip_args (x : X) : flip (args x) = args (swap x) := by
  simp only [flip,args,dot_swap]
  simp [L,A,B,swap]

theorem args_mem {x : X} (hx : dot x x ≤ 1) : args x ∈ closedBall (0 : Triple) 1 := by
  rw [mem_closedBall_zero_iff,args,Prod.norm_def,Prod.norm_def]
  rw [dot_q,q] at hx
  have ha := A_nonneg x
  have hb := B_nonneg x
  simp only [max_le_iff,Real.norm_eq_abs,abs_le,dot_q,q,L]
  refine ⟨⟨?_,hx⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (x 4)]

theorem same_ray {V : Profile} (hv : Variation V) {x : X} (hx : dot x x ≤ 1)
    {a b : ℝ} (ha : a^2 = A x) (hb : b^2 = B x) :
    dot (ray (a,b,x 4)) (ray (a,b,x 4)) ≤ 1 ∧
    V (embed (ray (a,b,x 4))) = V (embed x) := by
  have hd : dot (ray (a,b,x 4)) (ray (a,b,x 4)) = dot x x := by
    rw [dot_q,dot_q,q,q]
    congr 2
    · simpa [A,ray] using ha
    · simpa [B,ray] using hb
  refine ⟨hd.le.trans hx,?_⟩
  unfold embed
  rw [hd]
  refine hv.2.2.1 _ _ _ (sub_nonneg.mpr hx) ⟨?_,?_,rfl⟩
  · simpa [A,ray] using ha
  · simpa [B,ray] using hb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {V : ℕ → Profile} {F : X → E} {z : ℕ → E →L[ℝ] ℝ}

theorem unsign (hv : ∀ k, Variation (V k)) (hf : ContDiff ℝ ∞ F)
    (hz : ∀ k x, dot x x ≤ 1 → z k (F x) = V k (embed x)) :
    ∃ D : Triple → E, ContDiff ℝ ∞ D ∧
      ∀ k x, dot x x ≤ 1 → z k (D (args x)) = V k (embed x) := by
  obtain ⟨D,hd,he⟩ := Double.descend (F ∘ ray) (hf.comp ray_smooth)
  have hd' : ContDiff ℝ ∞ decode := by unfold decode; fun_prop
  refine ⟨D ∘ decode,hd.comp hd',?_⟩
  intro k x hx
  have hr {a b : ℝ} (ha : a^2 = A x) (hb : b^2 = B x) :
      z k (F (ray (a,b,x 4))) = V k (embed x) := by
    obtain ⟨h,h'⟩ := same_ray (hv k) hx ha hb
    exact (hz k _ h).trans h'
  have ha := Real.sq_sqrt (A_nonneg x)
  have hb := Real.sq_sqrt (B_nonneg x)
  have ha' := (neg_sq (Real.sqrt (A x))).trans ha
  have hb' := (neg_sq (Real.sqrt (B x))).trans hb
  rw [Function.comp_apply,decode_args,← ha,← hb,he]
  simp only [Function.comp_apply,map_smul,map_add,hr ha hb,hr ha' hb,hr ha hb',hr ha' hb',
    smul_eq_mul]
  ring

theorem cutoff :
    ∃ c : Triple → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ p, c (flip p) = c p) ∧ ∀ x, dot x x ≤ 1 → c (args x) = 1 := by
  obtain ⟨f,hf,_,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_ball isClosed_closedBall
    (closedBall_subset_ball (x := (0:Triple)) (show (1:ℝ) < 2 by norm_num))
  have hm : ContDiff ℝ ∞ flip := by unfold flip; fun_prop
  refine ⟨fun p => f p * f (flip p),hf.mul (hf.comp hm),?_,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0:Triple) 2)
    intro p hp
    have e : f p = 0 := by
      rw [← Function.notMem_support,hs]
      exact fun h => hp (ball_subset_closedBall h)
    exact mul_eq_zero_of_left e _
  · intro p
    simp [flip,mul_comm]
  · intro x hx
    change f (args x) * f (flip (args x)) = 1
    rw [flip_args,(ho _).mp (args_mem hx),(ho _).mp (args_mem (x := swap x) (by rwa [dot_swap])),one_mul]

omit [CompleteSpace E] in
theorem project (hv : ∀ k, Variation (V k)) {D : Triple → E} (hd : ContDiff ℝ ∞ D)
    (hz : ∀ k x, dot x x ≤ 1 → z k (D (args x)) = V k (embed x)) :
    ∃ U : Triple → E, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ p, U (flip p) = -U p) ∧ ∀ k x, dot x x ≤ 1 → z k (U (args x)) = V k (embed x) := by
  obtain ⟨c,hc,hK,hs,ho⟩ := cutoff
  have hm : ContDiff ℝ ∞ flip := by unfold flip; fun_prop
  let W := fun p => (2:ℝ)⁻¹ • (D p - D (flip p))
  have hw : ContDiff ℝ ∞ W := (hd.sub (hd.comp hm)).const_smul _
  refine ⟨c • W,hc.smul hw,hK.smul_right,?_,?_⟩
  · intro p
    have h : flip (flip p) = p := by simp [flip]
    change c (flip p) • W (flip p) = -(c p • W p)
    simp only [W,h,hs,← smul_neg,neg_sub]
  · intro k x hx
    have vs : V k (embed (swap x)) = -V k (embed x) := by
      unfold embed
      rw [dot_swap]
      exact (hv k).2.2.2 _ _ (sub_nonneg.mpr hx)
    change z k (c (args x) • W (args x)) = _
    rw [ho x hx,one_smul]
    unfold W
    rw [map_smul,map_sub,flip_args,hz k x hx,hz k (swap x) (by rwa [dot_swap]),vs,smul_eq_mul]
    ring

theorem family (hv : ∀ k, Variation (V k))
    (hb : Submission.Lib.CliffordGauge.JetBounds (range V) 0) :
    ∃ B : ℕ → ℝ × ℝ × ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (B k)) ∧
      (∀ k r t q, B k (r,-t,-q) = -B k (r,t,q)) ∧
      (∀ j : ℕ, ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ j (B k) p‖ ≤ C) ∧
      ∀ k x, dot x x ≤ 1 → V k (embed x) = B k (dot x x, x 4, L x) := by
  obtain ⟨E,i,j,m,F,z,hf,hz,C,hC⟩ := pack_section hv hb
  obtain ⟨D,hd,he⟩ := unsign hv hf hz
  obtain ⟨U,hu,hK,hs,ho⟩ := project hv hd he
  refine ⟨fun k => z k ∘ U,fun k => (z k).contDiff.comp hu,?_,?_,
      fun k x hx => (ho k x hx).symm⟩
  · intro k r t q
    change z k (U (flip (r,t,q))) = - z k (U (r,t,q))
    rw [hs,map_neg]
  · intro n
    obtain ⟨M,hM⟩ := (hK.iteratedFDeriv n).exists_bound_of_continuous
      (hu.continuous_iteratedFDeriv (by simp))
    refine ⟨C * M,fun k p => le_trans ((z k).norm_iteratedFDeriv_comp_left
      hu.contDiffAt (by simp)) ?_⟩
    exact mul_le_mul (hC k) (hM p) (norm_nonneg _) ((norm_nonneg _).trans (hC k))

end Submission.Obl.Clifford__angularPerturbation.Representation
