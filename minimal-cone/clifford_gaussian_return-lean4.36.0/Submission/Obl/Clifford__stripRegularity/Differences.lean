import Submission.Obl.Clifford__stripRegularity.Maximum

/-! A scale invariant estimate for mixed second differences of the gradient. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def diff (h : E) (f : E → F) (x : E) := f (x+h) - f x

theorem diff_deriv {f : E → F} (hf : Differentiable ℝ f) (h : E) :
    fderiv ℝ (diff h f) = diff h (fderiv ℝ f) := by
  ext x
  unfold diff
  rw [fderiv_fun_sub (by fun_prop) (hf x),fderiv_comp_add_right]

theorem diff_sm {f : E → F} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : E) :
    ContDiff ℝ n (diff h f) := by unfold diff; fun_prop

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem diff_supp {f : E → F} (hk : HasCompactSupport f) (h : E) :
    HasCompactSupport (diff h f) := (hk.comp_homeomorph (Homeomorph.addRight h)).sub hk

theorem mvt {f : E → F} (hf : Differentiable ℝ f) {M : ℝ}
    (h : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (y x : E) : ‖f y - f x‖ ≤ M*‖y-x‖ :=
  (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z)
    (fun z _ => h z) (mem_univ _) (mem_univ _)

theorem diff_bound {f : E → F} (hf : Differentiable ℝ f) {M : ℝ}
    (h : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (v x : E) : ‖diff v f x‖ ≤ M * ‖v‖ := by
  simpa only [add_sub_cancel_left,diff] using mvt hf h (x+v) x

def Osc (n : ℕ) (C : ℝ) (f : E → F) :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∀ x y : E, ‖x-y‖ ≤ s^n → ‖f x - f y‖ ≤ C*s

structure Coeff (A : E → Symb E) (K : ℝ) : Prop where
  pos : 1 ≤ K
  lip : ∀ x y, ‖A x - A y‖ ≤ K * ‖x-y‖
  ell : ∀ x, ∀ B : Hess E, (∀ w, 0 ≤ B w w) → ∀ v : E, ‖v‖ = 1 → B v v ≤ K * A x B

variable {A : E → Symb E} {K C M : ℝ} {u : E → ℝ} {n : ℕ}

theorem diff_dd_eq (hu : ContDiff ℝ 2 u) (h : E) : dd (diff h u) = diff h (dd u) := by
  simp only [dd,diff_deriv (fd hu),diff_deriv (sd hu)]

theorem diff_op (hu : ContDiff ℝ 2 u) (A : E → Symb E) (h x : E) :
    op A (diff h u) x = diff h (op A u) x - (diff h A x) (dd u (x+h)) := by
  unfold op
  rw [diff_dd_eq hu]
  simp only [diff,map_sub,_root_.sub_apply]
  abel

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem diff_bd {f : E → F} (hb : ∀ x, ‖f x‖ ≤ M) (h x : E) :
    ‖diff h f x‖ ≤ M+M := (norm_sub_le ..).trans (add_le_add (hb _) (hb _))

theorem op_bd (hA : Coeff A K) (hu : ContDiff ℝ 2 u) (hm : ∀ x, ‖dd u x‖ ≤ M)
    (hc : Osc n C (op A u)) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) {h : E}
    (hh : ‖h‖ ≤ s^n) (x : E) :
    ‖op A (diff h u) x‖ ≤ C*s + K * ‖h‖ * M := by
  have hk : 0 ≤ K := zero_le_one.trans hA.pos
  rw [diff_op hu]
  refine (norm_sub_le ..).trans (add_le_add (hc s hs _ _ (by simpa))
    (((diff h A x).le_opNorm _).trans (mul_le_mul ?_ (hm _) (by positivity) (by positivity))))
  simpa [diff] using hA.lip (x+h) x

theorem grad_bd (ha : Coeff A K) (hu : ContDiff ℝ 2 u) (hk : HasCompactSupport u)
    (hm : ∀ x, ‖dd u x‖ ≤ M) (hc : Osc n C (op A u))
    (hn : 0 < n) (hM : 1 ≤ M) (hC : 0 ≤ C)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) {h j : E}
    (hh : ‖h‖ ≤ s^(2*n+1)) (hj : ‖j‖ ≤ s^(2*n+1)) (x : E) :
    ‖diff j (diff h (fderiv ℝ u)) x‖ ≤
      (2+K*(4*C+12*K))*M*s^(2*n+1)*s := by
  have hK : 0 < K := one_pos.trans_le ha.pos
  have hm0 : 0 < M := one_pos.trans_le hM
  have hs0 := hs.1
  let R := s^(2*n)
  let t := s^(2*n+1)
  have he : t = R*s := pow_succ s _
  have hr : 0 < R := by unfold R; positivity
  have ht : t ≤ R := he.trans_le (mul_le_of_le_one_right hr.le hs.2)
  have hr' : R ≤ s*s := by
    rw [← sq]
    exact pow_le_pow_of_le_one hs.1.le hs.2 (by omega)
  let g := diff j (diff h u)
  have hg := diff_sm (diff_sm hu h) j
  have hgk := diff_supp (diff_supp hk h) j
  have hd (x) : ‖dd (diff h u) x‖ ≤ M+M := by
    rw [diff_dd_eq hu]
    exact diff_bd hm _ _
  have hgM (x) : ‖dd g x‖ ≤ M+M+(M+M) := by
    unfold g; rw [diff_dd_eq (diff_sm hu h)]
    exact diff_bd hd _ _
  have hg0 (x) : ‖g x‖ ≤ M*t*t := by
    refine (diff_bound (fd (diff_sm hu h)) (M := M*t) ?_ j x).trans
      (mul_le_mul_of_nonneg_left hj (by unfold t; positivity))
    intro y
    rw [diff_deriv (fd hu)]
    exact (diff_bound (sd hu) hm _ _).trans (mul_le_mul_of_nonneg_left hh hm0.le)
  have hu' := op_bd ha hu hm hc
    (show s*s ∈ Ioc (0:ℝ) 1 from ⟨by positivity,(mul_le_of_le_one_right hs.1.le hs.2).trans hs.2⟩)
    (h := h) (by rw [← sq,← pow_mul]; exact hh.trans ht)
  have hg' (x) : ‖op A g x‖ ≤ (2*C+4*K)*M*(s*s) := by
    unfold g
    rw [diff_op (diff_sm hu h)]
    refine (norm_sub_le ..).trans ((add_le_add (diff_bd hu' j x)
      (((diff j A x).le_opNorm _).trans (mul_le_mul (b := K*(s*s)) ?_
        (hd _) (by positivity) (by positivity)))).trans ?_)
    · simpa [diff] using (ha.lip (x+j) x).trans (mul_le_mul_of_nonneg_left
        (show ‖x+j-x‖ ≤ s*s by simpa using hj.trans (ht.trans hr')) hK.le)
    · have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh.trans (ht.trans hr')) hK.le) hm0.le
      linarith only [hh',mul_le_mul_of_nonneg_left hM (show 0 ≤ C*(s*s) by positivity)]
  let H := K*(4*C+12*K)*M*(s*s)
  have hH : 0 < H := by unfold H; positivity
  rw [← diff_deriv (fd hu),← diff_deriv (fd (diff_sm hu h))]
  apply gradient hg hgk hr hH
  · change _ ≤ _ * M * t * s
    rw [he]
    unfold H
    linarith only [show 0 < M * R * (s*s) by positivity]
  · intro y z
    change g z - g y + pen (_ * M * t * s) H R ≤ 0
    have hz := le_abs_self _ |>.trans (show |g z| ≤ M*t*t from hg0 z)
    have hy := neg_le_abs _ |>.trans (show |g y| ≤ M*t*t from hg0 y)
    rw [he] at hz hy ⊢
    unfold pen H
    linarith only [hz,hy]
  · intro y z hyz hneg v hv
    have hB := ha.ell y (dd g y - dd g z) (fun w => sub_nonneg.mpr (hneg w)) v hv
    have h1 := le_abs_self _ |>.trans (show |op A g y| ≤ _ from hg' y)
    have h2 := neg_le_abs _ |>.trans (show |op A g z| ≤ _ from hg' z)
    have h3 := le_abs_self _ |>.trans ((A z - A y).le_opNorm (dd g z) |>.trans
      (mul_le_mul (b := K*(s*s)) ((ha.lip z y).trans
        (mul_le_mul_of_nonneg_left (hyz.trans hr') hK.le)) (hgM z)
          (by positivity) (by positivity)))
    apply hB.trans
    rw [show H = K * ((4*C+12*K)*M*(s*s)) by unfold H; ring]
    apply mul_le_mul_of_nonneg_left _ hK.le
    simp only [op,_root_.sub_apply] at h1 h2 h3 ⊢
    rw [map_sub (A y) (dd g y) (dd g z)]
    linarith only [h1,h2,h3]

end Submission.Obl.Clifford__stripRegularity
