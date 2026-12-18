import Submission.Lib.CliffordElliptic.Jets

/-! Differentiating a scalar second order equation with variable principal part. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
noncomputable section
namespace Submission.Lib.CliffordElliptic

abbrev Dual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Hess (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Dual E
abbrev Symb (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Dual (Hess E)

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E}

abbrev dd (f : E → ℝ) := fderiv ℝ (fderiv ℝ f)

def op (A : E → Symb E) (f : E → ℝ) (x : E) := A x (dd f x)

def compJet {n : ℕ} (z : Fin n → E) (f : E → ℝ) (x : E) :=
  iteratedFDeriv ℝ n f x z

theorem jet_sm {n : ℕ} (hf : ContDiffAt ℝ ∞ f x) (z : Fin n → E) :
    ContDiffAt ℝ ∞ (compJet z f) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ z).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by simp))

theorem jet_succ {n : ℕ} (hf : ContDiffAt ℝ ∞ f x) (z : Fin (n+1) → E) :
    compJet z f x = compJet (Fin.init z) (dir (z (Fin.last n)) f) x := by
  let L := ContinuousLinearMap.apply ℝ ℝ (z (Fin.last n))
  change iteratedFDeriv ℝ (n+1) f x z =
    iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x (Fin.init z)
  rw [L.iteratedFDeriv_comp_left (deriv_smooth hf) (by simp), iteratedFDeriv_succ_apply_right]
  rfl

theorem diff_dd (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v : E) :
    fderiv ℝ (dd f) x v = dd (dir v f) x := by
  ext a b
  have he : (fun y => dd f y a b) =ᶠ[𝓝 x] dir a (dir b f) :=
    hf.mono fun y hy => (dir_dir hy a b).symm
  have hd := ((deriv_smooth (deriv_smooth hf.self_of_nhds)).differentiableAt
    (by simp)).hasFDerivAt
  have h := ((hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) b x)).fderiv
  rw [he.fderiv_eq] at h
  have h₁ : dir v (dir a (dir b f)) x = fderiv ℝ (dd f) x v a b := by
    have hh := DFunLike.congr_fun h v
    simp at hh
    exact hh
  have h₂ : dir v (dir b f) =ᶠ[𝓝 x] dir b (dir v f) :=
    hf.mono fun _ hy => commute hy v b
  rw [← h₁,commute (dir_smooth hf.self_of_nhds b) v a,
    ← dir_dir (dir_smooth hf.self_of_nhds v) a b]
  exact DFunLike.congr_fun h₂.fderiv_eq a

theorem op_dir {A : E → Symb E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hA : DifferentiableAt ℝ A x) (v : E) :
    op A (dir v f) x = dir v (op A f) x - fderiv ℝ A x v (dd f x) := by
  have h := hA.hasFDerivAt.clm_apply ((deriv_smooth (deriv_smooth
    hf.self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
  unfold dir op
  rw [h.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,add_sub_cancel_right]
  exact congrArg (A x) (diff_dd hf v).symm

variable {K : Set E} {u : I → E → ℝ} {A : I → E → Symb E}
  {n : ℕ} {v w : ℕ → I → E → ℝ}

theorem commute_bound (hu : ∀ i, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u i) y)
    (ha : J K n v A) (hf : J K n w (fun i => op (A i) (u i)))
    (hd : ∀ m, m+1 ≤ n → J K m (fun j => w (j+1)) (fun i => dd (u i)))
    (hw : ∀ a b, a+b+1 ≤ n → ∀ i, ∀ x ∈ K,
      v (a+1) i x * w (b+1) i x ≤ w (a+b+1) i x)
    (z : Fin n → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, |op (A i) (compJet z (u i)) x| ≤ C * w n i x := by
  induction n generalizing u w with
  | zero =>
    obtain ⟨C,hC,h⟩ := hf.bd 0 le_rfl
    refine ⟨C,hC,fun i x hx => ?_⟩
    rw [show compJet z (u i) = u i from funext fun _ => iteratedFDeriv_zero_apply z]
    simpa [Real.norm_eq_abs] using h i x hx
  | succ n ih =>
    let t := z (Fin.last n)
    let g := fun i => dir t (u i)
    have hg (i) (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (g i) y :=
      (hu i x hx).mono fun _ h => dir_smooth h _
    have hf' : J K n (fun j => w (j+1)) (fun i => op (A i) (g i)) := by
      have hprod : J K n (fun j => w (j+1))
          (fun i x => fderiv ℝ (A i) x t (dd (u i) x)) :=
        J.bilin (ContinuousLinearMap.id ℝ (Symb E)) (ha.dir le_rfl t)
          (hd _ le_rfl) (fun a b h => hw a b (by omega))
      apply ((hf.dir le_rfl t).sub hprod).congr
      intro i x hx
      filter_upwards [(hu i x hx).eventually_nhds, near_diff (ha.sm i x hx)]
        with y hy hy' using op_dir hy hy' t
    have hd' (m) (hm : m+1 ≤ n) :
        J K m (fun j => w (j+1+1)) (fun i => dd (g i)) := by
      apply ((hd (m+1) (by omega)).dir le_rfl t).congr
      intro i x hx
      filter_upwards [(hu i x hx).eventually_nhds] with y hy using (diff_dd hy t).symm
    obtain ⟨C,hC,h⟩ := ih hg (ha.mono (Nat.le_succ _)) hf' hd'
      (fun a b h => hw a (b+1) (by omega)) (Fin.init z)
    refine ⟨C,hC,fun i x hx => ?_⟩
    have he : compJet z (u i) =ᶠ[𝓝 x] compJet (Fin.init z) (g i) :=
      (hu i x hx).mono fun _ hy => jet_succ hy z
    unfold op dd
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact h i x hx

def size (n : ℕ) (f : E → ℝ) (x : E) := ‖iteratedFDeriv ℝ n f x‖

def weight (u : I → E → ℝ) (n j : ℕ) (i : I) (x : E) : ℝ :=
  1 + (if n ≤ j+1 then size n (u i) x else 0) +
    (if n ≤ j then size (n+1) (u i) x else 0)

theorem wt_one (u : I → E → ℝ) (n j : ℕ) (i : I) (x : E) : 1 ≤ weight u n j i x := by
  unfold weight size
  split_ifs <;> linarith [norm_nonneg (iteratedFDeriv ℝ n (u i) x), norm_nonneg (iteratedFDeriv ℝ (n+1) (u i) x)]

theorem wt_mono (u : I → E → ℝ) (n : ℕ) {a b : ℕ} (h : a ≤ b) (i : I) (x : E) :
    weight u n a i x ≤ weight u n b i x := by
  unfold weight size
  gcongr <;> split_ifs <;> first | omega | exact le_rfl | exact norm_nonneg _

theorem wt_mul (u : I → E → ℝ) (hn : 4 ≤ n) (a b : ℕ) (h : a+b ≤ n+1) (i : I) (x : E) :
    weight u n a i x * weight u n b i x ≤ weight u n (max a b) i x := by
  rcases le_total a b with h'|h'
  · rw [max_eq_right h',show weight u n a i x = 1 by
      simp [weight,show ¬ n ≤ a+1 by omega,show ¬ n ≤ a by omega],one_mul]
  · rw [max_eq_left h',show weight u n b i x = 1 by
      simp [weight,show ¬ n ≤ b+1 by omega,show ¬ n ≤ b by omega],mul_one]

theorem weighted (h : UJ K (n-1) u) (hn : 4 ≤ n) :
    J K (n+1) (fun j => weight u n (j-1)) u := by
  refine ⟨h.sm,fun j hj => ?_⟩
  by_cases he : j ≤ n-1
  · obtain ⟨C,hC,hb⟩ := UJ.bound h j he
    exact ⟨C,hC,fun i x hx => (hb i x hx).trans (le_mul_of_one_le_right hC (wt_one ..))⟩
  refine ⟨1,zero_le_one,fun i x hx => ?_⟩
  rcases (show j = n ∨ j = n+1 by omega) with hj | hj <;> subst j
  · simp [weight,size,show n ≤ n-1+1 by omega,show ¬ n ≤ n-1 by omega]
  · simp [weight,size,add_nonneg]

theorem differentiated (hn : 4 ≤ n)
    (hu : ∀ i, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u i) y)
    (h : UJ K (n-1) u) (ha : J K n (weight u n) A)
    (hf : J K n (weight u n) (fun i => op (A i) (u i)))
    (m : ℕ) (hm : m ≤ n) (z : Fin m → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, |op (A i) (compJet z (u i)) x| ≤
      C * weight u n m i x := by
  apply commute_bound hu (ha.mono hm) (hf.mono hm)
  · intro l hl
    simpa only [Nat.add_sub_cancel,dd] using
      (((weighted h hn).diff (m := n) le_rfl).diff (m := l) (by omega))
  · intro a b hab i x _
    exact (wt_mul u hn (a+1) (b+1) (by omega) i x).trans (wt_mono u n (by omega) i x)

end Submission.Lib.CliffordElliptic
