import Submission.Obl.Clifford__stripRegularity.Local
/-! Repeated differentiation and the scalar quasilinear equation. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : E} {u : E → ℝ} {A : E → Symb E} {K : ℝ}

theorem f_dir {f : E → F} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (dir f v) x = fderiv ℝ (fderiv ℝ f) x v := by
  have h := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  ext w
  unfold dir
  rw [(h.clm_apply (hasFDerivAt_const v x)).fderiv]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq w v

theorem op_dir (hu : ContDiffAt ℝ 3 u x) (ha : ContDiffAt ℝ 2 A x) (v : E) :
    op A (dir u v) =ᶠ[𝓝 x] fun y => dir (op A u) v y - dir A v y (dd u y) := by
  filter_upwards [hu.eventually (by decide),ha.eventually (by decide)] with y h h'
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ u) y := h.fderiv_right le_rfl
  have hd : ContDiffAt ℝ 1 (dd u) y := h2.fderiv_right le_rfl
  have he : fderiv ℝ (dir u v) =ᶠ[𝓝 y] dir (fderiv ℝ u) v :=
    (h.eventually (by decide)).mono fun z hz => f_dir (hz.of_le (by decide)) v
  have he' : dd (dir u v) y = fderiv ℝ (dd u) y v :=
    he.fderiv_eq.trans (f_dir h2 v)
  have hop := ((h'.differentiableAt (by decide)).hasFDerivAt.clm_apply
    (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  unfold op dir at he' ⊢
  rw [he',hop]
  simp

variable [FiniteDimensional ℝ E]

theorem iter (n : ℕ) (hu : ContDiffAt ℝ (n+2 : ℕ) u x) (ha : ContDiffAt ℝ 2 A x)
    (he : EllAt A x) (ha' : ContDiffAt ℝ (n+1 : ℕ) A x)
    (hf : ContDiffAt ℝ (n+1 : ℕ) (op A u) x) (Q : Prop)
    (hr : Q → Reg (n+1) (op A u) x) (hd : Q → Reg (n+2) u x)
    (ht : Q → Reg (n+1) A x) :
    Reg (n+2) u x ∧ (Q → ContDiffAt ℝ (n+3 : ℕ) u x) := by
  induction n generalizing u with
  | zero => exact local_gain hu ha he hf Q hr (fun h => (hd h).df)
  | succ n ih =>
    have h3 : ContDiffAt ℝ 3 u x := hu.of_le (by exact_mod_cast (by omega : 3 ≤ n+1+2))
    have h2 : ContDiffAt ℝ (n+1 : ℕ) (dd u) x :=
      (hu.fderiv_right (m := (n+2 : ℕ)) (by rw [← Nat.cast_one (R := WithTop ℕ∞),← Nat.cast_add])).fderiv_right
        (by rw [← Nat.cast_one (R := WithTop ℕ∞),← Nat.cast_add])
    have hv (v : E) : Reg (n+2) (dir u v) x ∧ (Q → ContDiffAt ℝ (n+3 : ℕ) (dir u v) x) := by
      have hq := op_dir h3 ha v
      refine ih (dir_cd (n := n+2) hu v) (ha'.of_le (by simp)) ?_ ?_ ?_ ?_
      · exact ((dir_cd hf v).sub ((dir_cd ha' v).clm_apply h2)).congr_of_eventuallyEq hq
      · intro h
        have hb := hr h
        have hc := ht h
        rw [Reg] at hb hc
        exact ((hb.2 v).sub ((hc.2 v).app (hd h).df.df)).congr hq
      · intro h
        have hb := hd h
        rw [Reg] at hb
        exact hb.2 v
      · exact fun h => reg_of_cd ha'
    constructor
    · rw [Reg]
      exact ⟨hu,fun v => (hv v).1⟩
    · exact fun h => cd_succ (n := n+3) (h3.of_le (by decide)) (clm_cd fun v => (hv v).2 h)

theorem quasilinear {P : Dual E → Symb E} (hp : ContDiff ℝ ∞ P)
    (hu : ContDiffAt ℝ 3 u x) (he : EllAt (P ∘ fderiv ℝ u) x)
    (hf : op (P ∘ fderiv ℝ u) u =ᶠ[𝓝 x] fun _ => 0) : ContDiffAt ℝ ∞ u x := by
  let a := P ∘ fderiv ℝ u
  have h2 : ContDiffAt ℝ 2 a x :=
    (hp.contDiffAt.of_le (by simp)).comp x (hu.fderiv_right le_rfl)
  have step (n : ℕ) (h : ContDiffAt ℝ (n+2 : ℕ) u x) : ContDiffAt ℝ (n+3 : ℕ) u x := by
    have ha : ContDiffAt ℝ (n+1 : ℕ) a x :=
      (hp.contDiffAt.of_le (by simp)).comp x (h.fderiv_right (by rw [← Nat.cast_one (R := WithTop ℕ∞),← Nat.cast_add]))
    have hb : ContDiffAt ℝ (n+1 : ℕ) (op a u) x := contDiffAt_const.congr_of_eventuallyEq hf
    have hh := iter n h h2 he ha hb
    have hd := (hh False (by simp) (by simp) (by simp)).1
    exact (hh True (fun _ => (reg_of_cd contDiffAt_const).congr hf) (fun _ => hd)
      (fun _ => hd.df.comp (hp.contDiffAt.of_le (by simp)))).2 trivial
  have h (n : ℕ) : ContDiffAt ℝ (n+2 : ℕ) u x := by
    induction n with
    | zero => exact hu.of_le (by decide)
    | succ n ih => exact step n ih
  exact contDiffAt_infty.mpr fun n => (h n).of_le (by simp)

end Submission.Obl.Clifford__stripRegularity
