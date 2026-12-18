import Submission.Lib.CliffordElliptic

/-! # Spatial commutation of a parabolic equation

Extend CliffordElliptic's spatial estimates to include a velocity.
Only the combined expression has controlled derivatives. The velocity
alone may depend on two spatial derivatives of the evolving function. -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E → Symb E} {u v : I → E → ℝ} {K : Set E} {n : ℕ}
    {b w : ℕ → I → E → ℝ}

def heat (a : E → Symb E) (g h : E → ℝ) := op a g + h

def Near (K : Set E) (u : I → E → ℝ) :=
  ∀ i, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u i) y

theorem Near.diff (h : Near K u) (e : E) : Near K (fun i => dir e (u i)) :=
  fun i x hx => (h i x hx).mono fun _ hy => dir_smooth hy e

theorem heat_dir {a : E → Symb E} {g h : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (hh : ContDiffAt ℝ ∞ h x) (e : E) :
    heat a (dir e g) (dir e h) x =
      dir e (heat a g h) x - fderiv ℝ a x e (dd g x) := by
  have hd : DifferentiableAt ℝ (op a g) x :=
    ha.clm_apply ((deriv_smooth (deriv_smooth hg.self_of_nhds)).differentiableAt (by simp))
  rw [heat,Pi.add_apply,op_dir hg ha]
  simp only [heat,dir,fderiv_add hd (hh.differentiableAt (by simp)),add_apply]
  ring

/-- The weights of two lower derivatives are charged to the weight of
their total order in the equation, using the cancellation of its leading term. -/
theorem heat_jets (hu : Near K u) (hv : Near K v)
    (ha : J K n b A) (he : J K n w (fun i => heat (A i) (u i) (v i)))
    (hd : ∀ m, m+1 ≤ n → J K m (fun j => w (j+1)) (fun i => dd (u i)))
    (hm : ∀ j k, j+k+1 ≤ n → ∀ i, ∀ x ∈ K, b (j+1) i x * w (k+1) i x ≤ w (j+k+1) i x)
    (z : Fin n → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K,
      |heat (A i) (compJet z (u i)) (compJet z (v i)) x| ≤ C * w n i x := by
  induction n generalizing u v w with
  | zero =>
    obtain ⟨M,hM,h⟩ := he.bd 0 le_rfl
    have hz (f : E → ℝ) : compJet z f = f := funext fun _ => iteratedFDeriv_zero_apply z
    refine ⟨M,hM,fun i x hx => ?_⟩
    rw [hz,hz]
    simpa [Real.norm_eq_abs] using h i x hx
  | succ n ih =>
    let e := z (Fin.last n)
    have hr : J K n (fun j => w (j+1)) (fun i =>
        heat (A i) (dir e (u i)) (dir e (v i))) := by
      have hB := J.bilin (w := fun j => w (j+1))
        (ContinuousLinearMap.id ℝ (Symb E)) (ha.dir le_rfl e) (hd n le_rfl)
        (fun j k h => hm j k (by omega))
      apply ((he.dir le_rfl e).sub hB).congr
      intro i x hx
      filter_upwards [(hu i x hx).eventually_nhds,hv i x hx,near_diff (ha.sm i x hx)]
        with y hy hy' h using heat_dir h hy hy' e
    have hd' (m) (h : m+1 ≤ n) :
        J K m (fun j => w (j+1+1)) (fun i => dd (dir e (u i))) := by
      apply ((hd (m+1) (by omega)).dir le_rfl e).congr
      intro i x hx
      filter_upwards [(hu i x hx).eventually_nhds] with y hy using (diff_dd hy e).symm
    obtain ⟨M,hM,h⟩ := ih (hu.diff e) (hv.diff e) (ha.mono (Nat.le_succ _)) hr hd'
      (fun j k hjk => hm j (k+1) (by omega)) (Fin.init z)
    refine ⟨M,hM,fun i x hx => ?_⟩
    have hjet : compJet z (u i) =ᶠ[𝓝 x] compJet (Fin.init z) (dir e (u i)) :=
      (hu i x hx).mono fun _ hy => jet_succ hy z
    simp only [heat,Pi.add_apply,jet_succ (hv i x hx).self_of_nhds z,op,dd,
      (hjet.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact h i x hx

theorem commutation (hn : 4 ≤ n) (hu : Near K u) (hv : Near K v)
    (hl : UJ K (n-1) u) (ha : J K n (weight u n) A)
    (he : J K n (weight u n) (fun i => heat (A i) (u i) (v i)))
    {m : ℕ} (hm : n-1 ≤ m) (hm' : m ≤ n) (z : Fin m → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K,
      |heat (A i) (compJet z (u i)) (compJet z (v i)) x| ≤
        C * (1 + size m (u i) x + size (m+1) (u i) x) := by
  have hd (l) (h : l+1 ≤ m) :
      J K l (fun j => weight u n (j+1)) (fun i => dd (u i)) := by
    simpa only [Nat.add_sub_cancel,dd] using
      (((weighted hl hn).diff (m := n) le_rfl).diff (m := l) (by omega))
  obtain ⟨C,hC,h⟩ := heat_jets hu hv (ha.mono hm') (he.mono hm') hd
    (fun j k hjk i x _ => (wt_mul u hn (j+1) (k+1) (by omega) i x).trans
      (wt_mono u n (by omega) i x)) z
  refine ⟨C,hC,fun i x hx => (h i x hx).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rcases Nat.eq_or_lt_of_le hm' with hmn|hmn
  · subst m
    simp [weight]
  · have hmn' : n = m + 1 := by omega
    rw [weight,ite_eq_left hmn'.le,ite_eq_right hmn.not_ge,hmn',add_zero]
    linarith only [show 0 ≤ size m (u i) x from norm_nonneg _]

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
