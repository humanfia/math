import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE2

/-!
# Group E3 — differential operators as lists of monomials, the mollifier-type operators `Mop`,
and the commutator estimates

Group E3 of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAE3.lean`.

* Algebra of `DOapp` (lists of monomials `c · ∂^β`), local smoothness, the derivative
  `∂_k (P G) = P (∂_k G) + [∂_k, P] G`, and the bounds `H^(n+m) → H^n`.
* The operators `Mop ε a b F = a · (η_ε * (b · F))`: smoothness, `H^m` bounds uniform in `ε`,
  and their derivative.
* Commutator estimates `comm_L2`, `comm_H1`, uniform in `ε`. The heart is the key claim `e3_key`:
  `‖[c ∂^β, Mop] (∂_k F)‖² ≤ C ‖F‖²_{H^|β|}`, proved by induction on `|β|`, the base case being
  the Friedrichs lemma (`friedrichs`, applied to `g = b F`).

Helpers are prefixed with `e3_`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### Algebra of `DOapp` -/

theorem DOapp_nil (G : Rn d → ℝ) (z : Rn d) : DOapp [] G z = 0 := by
  simp [DOapp]

theorem DOapp_cons (t : Mono d) (P : List (Mono d)) (G : Rn d → ℝ) (z : Rn d) :
    DOapp (t :: P) G z = t.app G z + DOapp P G z := by
  simp [DOapp]

theorem DOapp_append (P Q : List (Mono d)) (G : Rn d → ℝ) (z : Rn d) :
    DOapp (P ++ Q) G z = DOapp P G z + DOapp Q G z := by
  simp [DOapp]

theorem e3_app_eq (t : Mono d) (G : Rn d → ℝ) : t.app G = fun z => t.c z * pd t.β G z := rfl

theorem e3_DOapp_nil_fun (G : Rn d → ℝ) : DOapp [] G = fun _ => 0 := by
  funext z; exact DOapp_nil G z

theorem e3_DOapp_cons_fun (t : Mono d) (P : List (Mono d)) (G : Rn d → ℝ) :
    DOapp (t :: P) G = fun z => t.c z * pd t.β G z + DOapp P G z := by
  funext z; rw [DOapp_cons]; rfl

theorem DOapp_mulP (v : Rn d → ℝ) (P : List (Mono d)) (G : Rn d → ℝ) (z : Rn d) :
    DOapp (mulP v P) G z = v z * DOapp P G z := by
  induction P with
  | nil => simp [mulP, DOapp]
  | cons t P ih =>
    have h1 : mulP v (t :: P) = ⟨t.r, fun y => v y * t.c y, t.β⟩ :: mulP v P := rfl
    rw [h1, DOapp_cons, DOapp_cons, ih]
    simp only [Mono.app]
    ring

theorem DOapp_congr (P : List (Mono d)) {G H : Rn d → ℝ} {z : Rn d} (h : G =ᶠ[𝓝 z] H) :
    DOapp P G z = DOapp P H z := by
  induction P with
  | nil => simp [DOapp_nil]
  | cons t P ih =>
    rw [DOapp_cons, DOapp_cons, ih]
    simp only [Mono.app]
    rw [pd_congr t.β h]

theorem DOapp_eq_zero_of_eventually (P : List (Mono d)) {G : Rn d → ℝ} {z : Rn d}
    (h : G =ᶠ[𝓝 z] 0) : DOapp P G z = 0 := by
  induction P with
  | nil => simp [DOapp_nil]
  | cons t P ih =>
    rw [DOapp_cons, ih]
    simp only [Mono.app]
    rw [pd_eq_zero_of_eventually t.β h]
    ring

theorem DOapp_add_on (P : List (Mono d)) {U : Set (Rn d)} (hU : IsOpen U) {F G : Rn d → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) {z : Rn d} (hz : z ∈ U) :
    DOapp P (fun y => F y + G y) z = DOapp P F z + DOapp P G z := by
  induction P with
  | nil => simp [DOapp_nil]
  | cons t P ih =>
    rw [DOapp_cons, DOapp_cons, DOapp_cons, ih]
    simp only [Mono.app]
    rw [pd_add_on t.β hU hF hG hz]
    ring

theorem DOapp_sub_on (P : List (Mono d)) {U : Set (Rn d)} (hU : IsOpen U) {F G : Rn d → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) {z : Rn d} (hz : z ∈ U) :
    DOapp P (fun y => F y - G y) z = DOapp P F z - DOapp P G z := by
  induction P with
  | nil => simp [DOapp_nil]
  | cons t P ih =>
    rw [DOapp_cons, DOapp_cons, DOapp_cons, ih]
    simp only [Mono.app]
    rw [pd_sub_on t.β hU hF hG hz]
    ring

/-! ### Local smoothness and the derivative of an operator -/

theorem e3_dAt {U : Set (Rn d)} (hU : IsOpen U) {f : Rn d → ℝ} (hf : ContDiffOn ℝ ∞ f U) {z : Rn d}
    (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)

theorem e3_dAt' {f : Rn d → ℝ} (hf : ContDiff ℝ ∞ f) (z : Rn d) : DifferentiableAt ℝ f z :=
  hf.differentiable (by simp) z

theorem e3_dk_add (k : Fin d) {f g : Rn d → ℝ} {z : Rn d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dk k (fun y => f y + g y) z = dk k f z + dk k g z := by
  unfold dk
  rw [fderiv_fun_add hf hg]
  rfl

theorem e3_dk_sub (k : Fin d) {f g : Rn d → ℝ} {z : Rn d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dk k (fun y => f y - g y) z = dk k f z - dk k g z := by
  unfold dk
  rw [fderiv_fun_sub hf hg]
  rfl

theorem e3_dk_mul (k : Fin d) {f g : Rn d → ℝ} {z : Rn d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dk k (fun y => f y * g y) z = dk k f z * g z + f z * dk k g z := by
  unfold dk
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem e3_dk_const (k : Fin d) (z : Rn d) : dk k (fun _ => (0 : ℝ)) z = 0 := by
  simp [dk]

theorem DOapp_contDiffOn {U : Set (Rn d)} (hU : IsOpen U) {P : List (Mono d)}
    (hP : ∀ t ∈ P, ContDiffOn ℝ ∞ t.c U) {G : Rn d → ℝ} (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (DOapp P G) U := by
  induction P with
  | nil => rw [e3_DOapp_nil_fun]; exact contDiffOn_const
  | cons t P ih =>
    rw [e3_DOapp_cons_fun]
    exact ((hP t (List.mem_cons_self ..)).mul (pd_contDiffOn t.β hU hG)).add
      (ih (fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')))

theorem e3_DOapp_Mono_dk (k : Fin d) (t : Mono d) (G : Rn d → ℝ) (z : Rn d) :
    DOapp (Mono.dk k t) G z =
      fderiv ℝ t.c z (eb k) * pd t.β G z + t.c z * pd (Fin.cons k t.β) G z := by
  simp only [Mono.dk, DOapp_cons, DOapp_nil, Mono.app]
  ring

theorem dk_DOapp_on {U : Set (Rn d)} (hU : IsOpen U) {P : List (Mono d)}
    (hP : ∀ t ∈ P, ContDiffOn ℝ ∞ t.c U) {G : Rn d → ℝ} (hG : ContDiffOn ℝ ∞ G U) {z : Rn d}
    (hz : z ∈ U) (k : Fin d) : dk k (DOapp P G) z = DOapp (dP k P) G z := by
  induction P with
  | nil =>
    rw [e3_DOapp_nil_fun, e3_dk_const]
    simp [dP, DOapp_nil]
  | cons t P ih =>
    have hP' : ∀ t' ∈ P, ContDiffOn ℝ ∞ t'.c U := fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')
    have ht : ContDiffOn ℝ ∞ t.c U := hP t (List.mem_cons_self ..)
    have hpd : ContDiffOn ℝ ∞ (pd t.β G) U := pd_contDiffOn t.β hU hG
    rw [e3_DOapp_cons_fun]
    rw [e3_dk_add k (e3_dAt hU (ht.mul hpd) hz) (e3_dAt hU (DOapp_contDiffOn hU hP' hG) hz)]
    rw [e3_dk_mul k (e3_dAt hU ht hz) (e3_dAt hU hpd hz), ih hP']
    have h1 : dP k (t :: P) = Mono.dk k t ++ dP k P := List.flatMap_cons
    rw [h1, DOapp_append, e3_DOapp_Mono_dk, pd_cons_on k t.β hU hG hz]
    simp only [dk]

theorem dP_contDiffOn {U : Set (Rn d)} (hU : IsOpen U) {P : List (Mono d)}
    (hP : ∀ t ∈ P, ContDiffOn ℝ ∞ t.c U) (k : Fin d) : ∀ t ∈ dP k P, ContDiffOn ℝ ∞ t.c U := by
  intro t ht
  obtain ⟨t', ht', htt'⟩ := List.mem_flatMap.1 ht
  simp only [Mono.dk, List.mem_cons] at htt'
  rcases htt' with rfl | rfl | h
  · exact dk_contDiffOn k hU (hP t' ht')
  · exact hP t' ht'
  · simp at h

theorem dP_ord {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m) (k : Fin d) :
    ∀ t ∈ dP k P, t.r ≤ m + 1 := by
  intro t ht
  obtain ⟨t', ht', htt'⟩ := List.mem_flatMap.1 ht
  simp only [Mono.dk, List.mem_cons] at htt'
  rcases htt' with rfl | rfl | h
  · exact (hP t' ht').trans (Nat.le_succ m)
  · exact Nat.succ_le_succ (hP t' ht')
  · simp at h

theorem mulP_contDiffOn {U : Set (Rn d)} {v : Rn d → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    {P : List (Mono d)} (hP : ∀ t ∈ P, ContDiffOn ℝ ∞ t.c U) :
    ∀ t ∈ mulP v P, ContDiffOn ℝ ∞ t.c U := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact hv.mul (hP t' ht')

theorem mulP_ord {v : Rn d → ℝ} {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m) :
    ∀ t ∈ mulP v P, t.r ≤ m := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact hP t' ht'

/-! ### Global operators (smooth compactly supported coefficients) -/

theorem DOapp_SC {P : List (Mono d)} (hP : ∀ t ∈ P, SC t.c) {G : Rn d → ℝ} (hG : ContDiff ℝ ∞ G) :
    SC (DOapp P G) := by
  induction P with
  | nil => rw [e3_DOapp_nil_fun]; exact SC.zero
  | cons t P ih =>
    rw [e3_DOapp_cons_fun]
    exact SC.add (SC.mul_right (hP t (List.mem_cons_self ..)) (pd_contDiff t.β hG))
      (ih (fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')))

theorem dC_SC {P : List (Mono d)} (hP : ∀ t ∈ P, SC t.c) (k : Fin d) : ∀ t ∈ dC k P, SC t.c := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact SC.dk k (hP t' ht')

theorem dC_ord {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m) (k : Fin d) :
    ∀ t ∈ dC k P, t.r ≤ m := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact hP t' ht'

theorem e3_DOapp_dP {G : Rn d → ℝ} (hG : ContDiff ℝ ∞ G) (k : Fin d) (P : List (Mono d))
    (z : Rn d) : DOapp (dP k P) G z = DOapp P (dk k G) z + DOapp (dC k P) G z := by
  induction P with
  | nil => simp [dP, dC, DOapp_nil]
  | cons t P ih =>
    have h1 : dP k (t :: P) = Mono.dk k t ++ dP k P := List.flatMap_cons
    have h2 : dC k (t :: P) = ⟨t.r, fun y => fderiv ℝ t.c y (eb k), t.β⟩ :: dC k P := rfl
    rw [h1, h2, DOapp_append, ih, DOapp_cons, DOapp_cons, e3_DOapp_Mono_dk]
    rw [pd_cons_eq_snoc_on k t.β isOpen_univ hG.contDiffOn (mem_univ z),
      pd_snoc_on t.β k isOpen_univ hG.contDiffOn (mem_univ z)]
    simp only [Mono.app]
    ring

/-- `∂_k (P G) = P (∂_k G) + [∂_k, P] G`. -/
theorem dk_DOapp {P : List (Mono d)} (hP : ∀ t ∈ P, SC t.c) {G : Rn d → ℝ} (hG : ContDiff ℝ ∞ G)
    (k : Fin d) : dk k (DOapp P G) = fun z => DOapp P (dk k G) z + DOapp (dC k P) G z := by
  funext z
  rw [dk_DOapp_on isOpen_univ (fun t ht => (hP t ht).contDiff.contDiffOn) hG.contDiffOn
    (mem_univ z) k]
  exact e3_DOapp_dP hG k P z

/-! ### Bounds for operators -/

theorem e3_app_SC {t : Mono d} (hc : SC t.c) {G : Rn d → ℝ} (hG : ContDiff ℝ ∞ G) :
    SC (t.app G) :=
  SC.mul_right hc (pd_contDiff t.β hG)

theorem e3_app_Nm0_le {t : Mono d} {m : ℕ} (hr : t.r ≤ m) (hc : SC t.c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Rn d → ℝ, SC G → Nm 0 (t.app G) ≤ C * Nm m G := by
  obtain ⟨C, hC0, hC⟩ := Nm_mul_le hc 0
  refine ⟨C, hC0, fun G hG => ?_⟩
  have h1 : Nm 0 (t.app G) ≤ C * Nm 0 (pd t.β G) := hC _ (SC.pd t.β hG)
  have h2 : Nm 0 (pd t.β G) ≤ Nm m G := by
    rw [Nm_zero_eq]; exact integral_pd_sq_le_Nm hr t.β hG
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)

/-- An operator of order `m` with smooth compactly supported coefficients maps `H^m` to `L²`. -/
theorem Nm0_DOapp_le {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Rn d → ℝ, SC G → Nm 0 (DOapp P G) ≤ C * Nm m G := by
  induction P with
  | nil =>
    refine ⟨0, le_refl 0, fun G _ => ?_⟩
    rw [e3_DOapp_nil_fun, Nm_zero_eq]; simp
  | cons t P ih =>
    have ht := hP t (List.mem_cons_self ..)
    have hP' : ∀ t' ∈ P, t'.r ≤ m ∧ SC t'.c := fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')
    obtain ⟨C1, hC1, h1⟩ := e3_app_Nm0_le ht.1 ht.2
    obtain ⟨C2, hC2, h2⟩ := ih hP'
    refine ⟨2 * C1 + 2 * C2, by positivity, fun G hG => ?_⟩
    have e : DOapp (t :: P) G = fun z => t.app G z + DOapp P G z := funext (DOapp_cons t P G)
    rw [e]
    have a0 := Nm_add_le 0 (e3_app_SC ht.2 hG.contDiff)
      (DOapp_SC (fun t' ht' => (hP' t' ht').2) hG.contDiff)
    have a1 := h1 G hG
    have a2 := h2 G hG
    linarith

theorem e3_hs2_succ (n : ℕ) {h : Rn d → ℝ} (hh : ContDiff ℝ ∞ h) (z : Rn d) :
    hs2 (n + 1) h z = ∑ k : Fin d, hs2 n (dk k h) z := by
  have e1 : hs2 (n + 1) h z = ∑ wd : Fin (n + 1) → Fin d, (pd wd h z) ^ 2 := rfl
  have e2 : ∀ k, hs2 n (dk k h) z = ∑ β : Fin n → Fin d, (pd β (dk k h) z) ^ 2 := fun k => rfl
  rw [e1, Finset.sum_congr rfl (fun k _ => e2 k)]
  rw [← (Fin.snocEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun β _ => ?_))
  show (pd (Fin.snoc β k : Fin (n + 1) → Fin d) h z) ^ 2 = _
  rw [pd_snoc_on β k isOpen_univ hh.contDiffOn (mem_univ z)]

theorem e3_Nm_succ_eq (n : ℕ) {h : Rn d → ℝ} (hh : SC h) :
    Nm (n + 1) h = Nm 0 h + ∑ k : Fin d, Nm n (dk k h) := by
  have hr : ∀ r, ∫ z, hs2 (r + 1) h z = ∑ k : Fin d, ∫ z, hs2 r (dk k h) z := by
    intro r
    rw [← integral_finsetSum]
    · congr 1; funext z; exact e3_hs2_succ r hh.contDiff z
    · intro k _; exact SC.hs2_integrable (SC.dk k hh) r
  unfold Nm
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [zero_add, Finset.sum_range_one]
  simp_rw [hr]
  rw [Finset.sum_comm]
  ring

/-- An operator of order `m` maps `H^(n+m)` to `H^n`. -/
theorem Nm_DOapp_le {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Rn d → ℝ, SC G → Nm n (DOapp P G) ≤ C * Nm (n + m) G := by
  induction n generalizing P with
  | zero => simpa using Nm0_DOapp_le hP
  | succ n ih =>
    obtain ⟨C0, hC0, h0⟩ := Nm0_DOapp_le hP
    obtain ⟨C1, hC1, h1⟩ := ih hP
    have hPc : ∀ t ∈ P, SC t.c := fun t ht => (hP t ht).2
    have hdC : ∀ k : Fin d, ∀ t ∈ dC k P, t.r ≤ m ∧ SC t.c := fun k t ht =>
      ⟨dC_ord (fun t ht => (hP t ht).1) k t ht, dC_SC hPc k t ht⟩
    choose C2 hC2 h2 using fun k : Fin d => ih (hdC k)
    refine ⟨C0 + ∑ k : Fin d, (2 * C1 + 2 * C2 k),
      add_nonneg hC0 (Finset.sum_nonneg fun k _ => by have := hC2 k; positivity), fun G hG => ?_⟩
    rw [e3_Nm_succ_eq n (DOapp_SC hPc hG.contDiff)]
    have hk : ∀ k : Fin d,
        Nm n (dk k (DOapp P G)) ≤ (2 * C1 + 2 * C2 k) * Nm (n + 1 + m) G := by
      intro k
      rw [dk_DOapp hPc hG.contDiff k]
      have a0 := Nm_add_le n (DOapp_SC hPc (SC.dk k hG).contDiff)
        (DOapp_SC (dC_SC hPc k) hG.contDiff)
      have a1 := h1 _ (SC.dk k hG)
      have a2 := h2 k _ hG
      have a3 : Nm (n + m) (dk k G) ≤ Nm (n + 1 + m) G :=
        (Nm_dk_le _ k hG).trans (Nm_mono (by omega) G)
      have a4 : Nm (n + m) G ≤ Nm (n + 1 + m) G := Nm_mono (by omega) G
      have a5 := mul_le_mul_of_nonneg_left a3 hC1
      have a6 := mul_le_mul_of_nonneg_left a4 (hC2 k)
      linarith
    have h0' : Nm 0 (DOapp P G) ≤ C0 * Nm (n + 1 + m) G :=
      (h0 G hG).trans (mul_le_mul_of_nonneg_left (Nm_mono (by omega) G) hC0)
    calc Nm 0 (DOapp P G) + ∑ k : Fin d, Nm n (dk k (DOapp P G))
        ≤ C0 * Nm (n + 1 + m) G + ∑ k : Fin d, (2 * C1 + 2 * C2 k) * Nm (n + 1 + m) G :=
          add_le_add h0' (Finset.sum_le_sum fun k _ => hk k)
      _ = (C0 + ∑ k : Fin d, (2 * C1 + 2 * C2 k)) * Nm (n + 1 + m) G := by
          rw [add_mul, Finset.sum_mul]

/-! ### The operators `Mop ε a b` -/

theorem e3_Mop_eq (ε : ℝ) (a b F : Rn d → ℝ) :
    Mop ε a b F = fun z => a z * conv ε (fun y => b y * F y) z := rfl

theorem Mop_SC {ε : ℝ} (hε : 0 < ε) {a b F : Rn d → ℝ} (ha : SC a) (hb : SC b)
    (hF : ContDiff ℝ ∞ F) : SC (Mop ε a b F) := by
  have hbF : SC (fun y => b y * F y) := SC.mul_right hb hF
  exact SC.mul_right ha (conv_SC hε hbF.continuous hbF.hasCompactSupport).contDiff

theorem Mop_congr (ε : ℝ) (a b : Rn d → ℝ) {F G : Rn d → ℝ} (h : ∀ y, b y * F y = b y * G y) :
    Mop ε a b F = Mop ε a b G := by
  rw [e3_Mop_eq, e3_Mop_eq, conv_congr ε h]

theorem Mop_eq_zero_of_not_mem {ε : ℝ} {a b F : Rn d → ℝ} {z : Rn d} (hz : z ∉ tsupport a) :
    Mop ε a b F =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
  simp only [Mop, hy, Pi.zero_apply, zero_mul]

/-- `Mop` is bounded on every `H^m`, uniformly in `ε`. -/
theorem Nm_Mop_le {a b : Rn d → ℝ} (ha : SC a) (hb : SC b) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F → Nm m (Mop ε a b F) ≤ C * Nm m F := by
  obtain ⟨Ca, hCa, hA⟩ := Nm_mul_le ha m
  obtain ⟨Cb, hCb, hB⟩ := Nm_mul_le hb m
  refine ⟨Ca * Cb, mul_nonneg hCa hCb, fun ε hε F hF => ?_⟩
  have hbF : SC (fun y => b y * F y) := SC.mul_right hb hF.contDiff
  have hc : SC (conv ε (fun y => b y * F y)) := conv_SC hε hbF.continuous hbF.hasCompactSupport
  calc Nm m (Mop ε a b F) ≤ Ca * Nm m (conv ε (fun y => b y * F y)) := hA _ hc
    _ ≤ Ca * Nm m (fun y => b y * F y) := mul_le_mul_of_nonneg_left (Nm_conv_le hε hbF m) hCa
    _ ≤ Ca * (Cb * Nm m F) := mul_le_mul_of_nonneg_left (hB F hF) hCa
    _ = Ca * Cb * Nm m F := by ring

theorem dk_Mop {ε : ℝ} (hε : 0 < ε) {a b F : Rn d → ℝ} (ha : SC a) (hb : SC b)
    (hF : ContDiff ℝ ∞ F) (k : Fin d) :
    dk k (Mop ε a b F) = fun z => Mop ε (dk k a) b F z + Mop ε a (dk k b) F z +
      Mop ε a b (dk k F) z := by
  funext z
  have hbF : SC (fun y => b y * F y) := SC.mul_right hb hF
  have hc : SC (conv ε (fun y => b y * F y)) := conv_SC hε hbF.continuous hbF.hasCompactSupport
  have h1 : dk k (Mop ε a b F) z = dk k a z * conv ε (fun y => b y * F y) z +
      a z * dk k (conv ε (fun y => b y * F y)) z :=
    e3_dk_mul k (f := a) (g := conv ε (fun y => b y * F y)) (e3_dAt' ha.contDiff z)
      (e3_dAt' hc.contDiff z)
  rw [h1, dk_conv hε hbF k]
  have h2 : dk k (fun y => b y * F y) = fun y => dk k b y * F y + b y * dk k F y := by
    funext y; exact e3_dk_mul k (e3_dAt' hb.contDiff y) (e3_dAt' hF y)
  rw [h2]
  have hs1 : SC (fun y => dk k b y * F y) := SC.mul_right (SC.dk k hb) hF
  have hs2 : SC (fun y => b y * dk k F y) := SC.mul_right hb (dk_contDiff k hF)
  rw [conv_add hε hs1.continuous hs1.hasCompactSupport hs2.continuous hs2.hasCompactSupport]
  simp only [Mop]
  ring

/-! ### Commutators with `Mop` -/

/-- The commutator of a monomial with `Mop`. -/
noncomputable def e3_cm (t : Mono d) (ε : ℝ) (a b F : Rn d → ℝ) : Rn d → ℝ :=
  fun z => t.app (Mop ε a b F) z - Mop ε a b (t.app F) z

/-- The commutator of an operator with `Mop`. -/
noncomputable def e3_cmL (P : List (Mono d)) (ε : ℝ) (a b F : Rn d → ℝ) : Rn d → ℝ :=
  fun z => DOapp P (Mop ε a b F) z - Mop ε a b (DOapp P F) z

theorem e3_cm_SC {t : Mono d} (hc : SC t.c) {ε : ℝ} (hε : 0 < ε) {a b F : Rn d → ℝ} (ha : SC a)
    (hb : SC b) (hF : ContDiff ℝ ∞ F) : SC (e3_cm t ε a b F) :=
  SC.sub (e3_app_SC hc (Mop_SC hε ha hb hF).contDiff)
    (Mop_SC hε ha hb (e3_app_SC hc hF).contDiff)

theorem e3_cmL_SC {P : List (Mono d)} (hP : ∀ t ∈ P, SC t.c) {ε : ℝ} (hε : 0 < ε)
    {a b F : Rn d → ℝ} (ha : SC a) (hb : SC b) (hF : ContDiff ℝ ∞ F) : SC (e3_cmL P ε a b F) :=
  SC.sub (DOapp_SC hP (Mop_SC hε ha hb hF).contDiff) (Mop_SC hε ha hb (DOapp_SC hP hF).contDiff)

theorem e3_Mop_add {ε : ℝ} (hε : 0 < ε) (a : Rn d → ℝ) {b F G : Rn d → ℝ} (hb : SC b)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (z : Rn d) :
    Mop ε a b (fun y => F y + G y) z = Mop ε a b F z + Mop ε a b G z := by
  have h1 : SC (fun y => b y * F y) := SC.mul_right hb hF
  have h2 : SC (fun y => b y * G y) := SC.mul_right hb hG
  simp only [Mop]
  rw [conv_congr ε (fun y => mul_add (b y) (F y) (G y)),
    conv_add hε h1.continuous h1.hasCompactSupport h2.continuous h2.hasCompactSupport]
  ring

theorem e3_cmL_nil (ε : ℝ) (a b F : Rn d → ℝ) : e3_cmL [] ε a b F = fun _ => 0 := by
  funext z
  have h : conv ε (fun y => b y * DOapp [] F y) = fun z => 0 * conv ε b z := by
    rw [conv_congr ε (g := fun y => 0 * b y) (fun y => by rw [DOapp_nil]; ring)]
    exact conv_const_mul ε 0 b
  show DOapp [] (Mop ε a b F) z - a z * conv ε (fun y => b y * DOapp [] F y) z = 0
  rw [DOapp_nil, h]
  ring

theorem e3_cmL_cons (t : Mono d) (P : List (Mono d)) (hP : ∀ t' ∈ t :: P, SC t'.c) {ε : ℝ}
    (hε : 0 < ε) {a b F : Rn d → ℝ} (hb : SC b) (hF : ContDiff ℝ ∞ F) :
    e3_cmL (t :: P) ε a b F = fun z => e3_cm t ε a b F z + e3_cmL P ε a b F z := by
  funext z
  have ht : SC t.c := hP t (List.mem_cons_self ..)
  have hP' : ∀ t' ∈ P, SC t'.c := fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')
  have e : DOapp (t :: P) F = fun y => t.app F y + DOapp P F y := funext (DOapp_cons t P F)
  simp only [e3_cmL, e3_cm]
  rw [DOapp_cons, e, e3_Mop_add hε a hb (e3_app_SC ht hF).contDiff (DOapp_SC hP' hF).contDiff]
  ring

/-- Summing bounds for monomials. -/
theorem e3_list_bound {a b : Rn d → ℝ} (ha : SC a) (hb : SC b) (T : ((Rn d) → ℝ) → Rn d → ℝ)
    (hT : ∀ F, SC F → SC (T F)) (N : ((Rn d) → ℝ) → ℝ) :
    ∀ P : List (Mono d), (∀ t ∈ P, SC t.c) →
    (∀ t ∈ P, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F →
      Nm 0 (e3_cm t ε a b (T F)) ≤ C * N F) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F → Nm 0 (e3_cmL P ε a b (T F)) ≤ C * N F := by
  intro P
  induction P with
  | nil =>
    intro _ _
    refine ⟨0, le_rfl, fun ε _ F _ => ?_⟩
    rw [e3_cmL_nil, Nm_zero_eq]
    simp
  | cons t P ih =>
    intro hP hbd
    have ht : SC t.c := hP t (List.mem_cons_self ..)
    have hP' : ∀ t' ∈ P, SC t'.c := fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')
    obtain ⟨C1, hC1, h1⟩ := hbd t (List.mem_cons_self ..)
    obtain ⟨C2, hC2, h2⟩ := ih hP' (fun t' ht' => hbd t' (List.mem_cons_of_mem _ ht'))
    refine ⟨2 * C1 + 2 * C2, by positivity, fun ε hε F hF => ?_⟩
    have hTF := (hT F hF).contDiff
    rw [e3_cmL_cons t P hP hε hb hTF]
    have a0 := Nm_add_le 0 (e3_cm_SC ht hε ha hb hTF) (e3_cmL_SC hP' hε ha hb hTF)
    have a1 := h1 ε hε F hF
    have a2 := h2 ε hε F hF
    linarith

/-! #### Monomials of order zero -/

theorem e3_cm_zero (c : Rn d → ℝ) (β : Fin 0 → Fin d) (ε : ℝ) (a b F : Rn d → ℝ) :
    e3_cm ⟨0, c, β⟩ ε a b F =
      fun z => c z * Mop ε a b F z - Mop ε a b (fun y => c y * F y) z := by
  funext z
  simp only [e3_cm, e3_app_eq, pd_zero]

theorem e3_mono_bound_zero {c : Rn d → ℝ} (hc : SC c) (β : Fin 0 → Fin d) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F → Nm 0 (e3_cm ⟨0, c, β⟩ ε a b F) ≤ C * Nm 0 F := by
  obtain ⟨Cc, hCc, hC⟩ := Nm_mul_le hc 0
  obtain ⟨CM, hCM, hM⟩ := Nm_Mop_le ha hb 0
  refine ⟨2 * Cc * CM + 2 * CM * Cc, by positivity, fun ε hε F hF => ?_⟩
  rw [e3_cm_zero]
  have hcF : SC (fun y => c y * F y) := SC.mul_right hc hF.contDiff
  have s0 : SC (Mop ε a b F) := Mop_SC hε ha hb hF.contDiff
  have s1 : SC (fun z => c z * Mop ε a b F z) := SC.mul_right hc s0.contDiff
  have s2 : SC (Mop ε a b (fun y => c y * F y)) := Mop_SC hε ha hb hcF.contDiff
  have a0 := Nm_sub_le 0 s1 s2
  have a1 := hC _ s0
  have a2 := hM ε hε F hF
  have a3 := hM ε hε _ hcF
  have a4 := hC F hF
  have a5 := mul_le_mul_of_nonneg_left a2 hCc
  have a6 := mul_le_mul_of_nonneg_left a4 hCM
  linarith

/-! #### The Friedrichs step -/

theorem e3_fr_bound {c b : Rn d → ℝ} (hc : SC c) (hb : SC b) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F →
      Nm 0 (fun z => c z * conv ε (dk k (fun y => b y * F y)) z -
        conv ε (fun y => c y * dk k (fun y => b y * F y) y) z) ≤ C * Nm 0 F := by
  obtain ⟨CF, hCF⟩ := friedrichs
  obtain ⟨L, hL⟩ := (hc.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.hasCompactSupport.fderiv ℝ)
  obtain ⟨Cb, hCb, hB⟩ := Nm_mul_le hb 0
  refine ⟨|CF| * L ^ 2 * Cb, by positivity, fun ε hε F hF => ?_⟩
  have hg : SC (fun y => b y * F y) := SC.mul_right hb hF.contDiff
  have hfr := hCF hε c L (hc.contDiff.of_le (by simp)) hL (fun y => b y * F y)
    (hg.contDiff.of_le (by simp)) hg.hasCompactSupport (eb k)
  have hv : ‖eb k‖ = 1 := by simp [eb]
  rw [hv] at hfr
  have hI : 0 ≤ ∫ z, (b z * F z) ^ 2 := MeasureTheory.integral_nonneg (fun z => sq_nonneg _)
  have hgN : ∫ z, (b z * F z) ^ 2 ≤ Cb * Nm 0 F := by
    rw [← Nm_zero_eq]; exact hB F hF
  rw [Nm_zero_eq]
  calc ∫ z, (c z * conv ε (dk k (fun y => b y * F y)) z -
        conv ε (fun y => c y * dk k (fun y => b y * F y) y) z) ^ 2
      ≤ CF * L ^ 2 * 1 ^ 2 * ∫ z, (b z * F z) ^ 2 := hfr
    _ = CF * (L ^ 2 * ∫ z, (b z * F z) ^ 2) := by ring
    _ ≤ |CF| * (L ^ 2 * ∫ z, (b z * F z) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self CF) (by positivity)
    _ ≤ |CF| * (L ^ 2 * (Cb * Nm 0 F)) := by gcongr
    _ = |CF| * L ^ 2 * Cb * Nm 0 F := by ring

theorem e3_Y_bound {c d : Rn d → ℝ} (hc : SC c) (hd : SC d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F →
      Nm 0 (fun z => c z * conv ε (fun y => d y * F y) z -
        conv ε (fun y => c y * (d y * F y)) z) ≤ C * Nm 0 F := by
  obtain ⟨Cc, hCc, hC⟩ := Nm_mul_le hc 0
  obtain ⟨Cd, hCd, hD⟩ := Nm_mul_le hd 0
  refine ⟨2 * Cc * Cd + 2 * Cc * Cd, by positivity, fun ε hε F hF => ?_⟩
  have hdF : SC (fun y => d y * F y) := SC.mul_right hd hF.contDiff
  have hcdF : SC (fun y => c y * (d y * F y)) := SC.mul_right hc hdF.contDiff
  have s0 : SC (conv ε (fun y => d y * F y)) := conv_SC hε hdF.continuous hdF.hasCompactSupport
  have s1 : SC (fun z => c z * conv ε (fun y => d y * F y) z) := SC.mul_right hc s0.contDiff
  have s2 : SC (conv ε (fun y => c y * (d y * F y))) :=
    conv_SC hε hcdF.continuous hcdF.hasCompactSupport
  have a0 := Nm_sub_le 0 s1 s2
  have a1 := hC _ s0
  have a2 := Nm_conv_le hε hdF 0
  have a3 := Nm_conv_le hε hcdF 0
  have a4 := hC _ hdF
  have a5 := hD F hF
  have a6 := mul_le_mul_of_nonneg_left a2 hCc
  have a7 := mul_le_mul_of_nonneg_left a5 hCc
  linarith

theorem e3_key_zero {c : Rn d → ℝ} (hc : SC c) {a b : Rn d → ℝ} (ha : SC a) (hb : SC b)
    (β : Fin 0 → Fin d) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F →
      Nm 0 (e3_cm ⟨0, c, β⟩ ε a b (dk k F)) ≤ C * Nm 0 F := by
  obtain ⟨Ca, hCa, hA⟩ := Nm_mul_le ha 0
  obtain ⟨CX, hCX, hX⟩ := e3_fr_bound hc hb k
  obtain ⟨CY, hCY, hY⟩ := e3_Y_bound hc (SC.dk k hb)
  refine ⟨Ca * (2 * CX + 2 * CY), by positivity, fun ε hε F hF => ?_⟩
  have hg : SC (fun y => b y * F y) := SC.mul_right hb hF.contDiff
  have hdg : SC (dk k (fun y => b y * F y)) := SC.dk k hg
  have hdbF : SC (fun y => dk k b y * F y) := SC.mul_right (SC.dk k hb) hF.contDiff
  have hcdg : SC (fun y => c y * dk k (fun y => b y * F y) y) := SC.mul_right hc hdg.contDiff
  have hcdbF : SC (fun y => c y * (dk k b y * F y)) := SC.mul_right hc hdbF.contDiff
  have hdgy : ∀ y, dk k (fun y => b y * F y) y = dk k b y * F y + b y * dk k F y := fun y =>
    e3_dk_mul k (e3_dAt' hb.contDiff y) (e3_dAt' hF.contDiff y)
  have e1 : conv ε (fun y => b y * dk k F y) = fun z =>
      conv ε (dk k (fun y => b y * F y)) z - conv ε (fun y => dk k b y * F y) z := by
    rw [conv_congr ε (g := fun y => dk k (fun y => b y * F y) y - dk k b y * F y)
      (fun y => by rw [hdgy]; ring)]
    exact conv_sub hε hdg.continuous hdg.hasCompactSupport hdbF.continuous hdbF.hasCompactSupport
  have e2 : conv ε (fun y => b y * (c y * dk k F y)) = fun z =>
      conv ε (fun y => c y * dk k (fun y => b y * F y) y) z -
        conv ε (fun y => c y * (dk k b y * F y)) z := by
    rw [conv_congr ε
      (g := fun y => c y * dk k (fun y => b y * F y) y - c y * (dk k b y * F y))
      (fun y => by rw [hdgy]; ring)]
    exact conv_sub hε hcdg.continuous hcdg.hasCompactSupport hcdbF.continuous
      hcdbF.hasCompactSupport
  have hpt : e3_cm ⟨0, c, β⟩ ε a b (dk k F) = fun z => a z *
      ((c z * conv ε (dk k (fun y => b y * F y)) z -
        conv ε (fun y => c y * dk k (fun y => b y * F y) y) z) -
      (c z * conv ε (fun y => dk k b y * F y) z -
        conv ε (fun y => c y * (dk k b y * F y)) z)) := by
    rw [e3_cm_zero]
    funext z
    simp only [Mop, e1, e2]
    ring
  rw [hpt]
  have sX : SC (fun z => c z * conv ε (dk k (fun y => b y * F y)) z -
      conv ε (fun y => c y * dk k (fun y => b y * F y) y) z) :=
    SC.sub (SC.mul_right hc (conv_SC hε hdg.continuous hdg.hasCompactSupport).contDiff)
      (conv_SC hε hcdg.continuous hcdg.hasCompactSupport)
  have sY : SC (fun z => c z * conv ε (fun y => dk k b y * F y) z -
      conv ε (fun y => c y * (dk k b y * F y)) z) :=
    SC.sub (SC.mul_right hc (conv_SC hε hdbF.continuous hdbF.hasCompactSupport).contDiff)
      (conv_SC hε hcdbF.continuous hcdbF.hasCompactSupport)
  have a0 := hA _ (SC.sub sX sY)
  have a1 := Nm_sub_le 0 sX sY
  have a2 := hX ε hε F hF
  have a3 := hY ε hε F hF
  have a4 := mul_le_mul_of_nonneg_left a1 hCa
  have a5 : Ca * (2 * Nm 0 (fun z => c z * conv ε (dk k (fun y => b y * F y)) z -
      conv ε (fun y => c y * dk k (fun y => b y * F y) y) z) +
      2 * Nm 0 (fun z => c z * conv ε (fun y => dk k b y * F y) z -
      conv ε (fun y => c y * (dk k b y * F y)) z)) ≤ Ca * (2 * (CX * Nm 0 F) + 2 * (CY * Nm 0 F)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCa
  calc _ ≤ _ := a0
    _ ≤ _ := a4
    _ ≤ _ := a5
    _ = Ca * (2 * CX + 2 * CY) * Nm 0 F := by ring

/-! #### Monomials of positive order -/

theorem e3_cm_snoc {n : ℕ} (c : Rn d → ℝ) (β : Fin n → Fin d) (k : Fin d) {ε : ℝ} (hε : 0 < ε)
    {a b F : Rn d → ℝ} (ha : SC a) (hb : SC b) (hF : ContDiff ℝ ∞ F) (z : Rn d) :
    e3_cm ⟨n + 1, c, Fin.snoc β k⟩ ε a b F z =
      e3_cm ⟨n, c, β⟩ ε a b (dk k F) z +
        c z * pd β (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y) z := by
  have hM : ContDiff ℝ ∞ (Mop ε a b F) := (Mop_SC hε ha hb hF).contDiff
  have h1 : SC (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y) :=
    SC.add (Mop_SC hε (SC.dk k ha) hb hF) (Mop_SC hε ha (SC.dk k hb) hF)
  have h2 : SC (Mop ε a b (dk k F)) := Mop_SC hε ha hb (dk_contDiff k hF)
  have h3 : pd β (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y +
      Mop ε a b (dk k F) y) z = pd β (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y) z +
      pd β (Mop ε a b (dk k F)) z :=
    pd_add_on β isOpen_univ h1.contDiff.contDiffOn h2.contDiff.contDiffOn (mem_univ z)
  have h4 : (fun y => c y * pd (Fin.snoc β k : Fin (n + 1) → Fin d) F y) =
      fun y => c y * pd β (dk k F) y := by
    funext y; rw [pd_snoc_on β k isOpen_univ hF.contDiffOn (mem_univ y)]
  simp only [e3_cm, e3_app_eq]
  rw [h4, pd_snoc_on β k isOpen_univ hM.contDiffOn (mem_univ z), dk_Mop hε ha hb hF k, h3]
  ring

theorem e3_Mp_bound {c : Rn d → ℝ} (hc : SC c) {n : ℕ} (β : Fin n → Fin d) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ G, SC G →
      Nm 0 (fun z => c z * pd β (fun y => Mop ε (dk k a) b G y + Mop ε a (dk k b) G y) z) ≤
        C * Nm n G := by
  obtain ⟨C0, hC0, h0⟩ := e3_app_Nm0_le (t := ⟨n, c, β⟩) le_rfl hc
  obtain ⟨C1, hC1, h1⟩ := Nm_Mop_le (SC.dk k ha) hb n
  obtain ⟨C2, hC2, h2⟩ := Nm_Mop_le ha (SC.dk k hb) n
  refine ⟨C0 * (2 * C1 + 2 * C2), by positivity, fun ε hε G hG => ?_⟩
  have hs1 := Mop_SC hε (SC.dk k ha) hb hG.contDiff
  have hs2 := Mop_SC hε ha (SC.dk k hb) hG.contDiff
  have e1 : Nm 0 (fun z => c z * pd β (fun y => Mop ε (dk k a) b G y + Mop ε a (dk k b) G y) z)
      ≤ C0 * Nm n (fun y => Mop ε (dk k a) b G y + Mop ε a (dk k b) G y) :=
    h0 _ (SC.add hs1 hs2)
  have e2 := Nm_add_le n hs1 hs2
  have e3 := h1 ε hε G hG
  have e4 := h2 ε hε G hG
  have e5 := mul_le_mul_of_nonneg_left e2 hC0
  have e6 : C0 * (2 * Nm n (Mop ε (dk k a) b G) + 2 * Nm n (Mop ε a (dk k b) G)) ≤
      C0 * (2 * (C1 * Nm n G) + 2 * (C2 * Nm n G)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  calc _ ≤ _ := e1
    _ ≤ _ := e5
    _ ≤ _ := e6
    _ = C0 * (2 * C1 + 2 * C2) * Nm n G := by ring

/-- The key claim: `[c ∂^β, Mop] ∂_k` has order `|β|` in `L²`, uniformly in `ε`. -/
theorem e3_key {c : Rn d → ℝ} (hc : SC c) {a b : Rn d → ℝ} (ha : SC a) (hb : SC b) (n : ℕ) :
    ∀ (β : Fin n → Fin d) (k : Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F →
      Nm 0 (e3_cm ⟨n, c, β⟩ ε a b (dk k F)) ≤ C * Nm n F := by
  induction n with
  | zero => intro β k; exact e3_key_zero hc ha hb β k
  | succ n ih =>
    intro β k
    obtain ⟨β', k', rfl⟩ : ∃ (β' : Fin n → Fin d) (k' : Fin d), β = Fin.snoc β' k' :=
      ⟨Fin.init β, β (Fin.last n), (Fin.snoc_init_self β).symm⟩
    obtain ⟨C1, hC1, h1⟩ := ih β' k'
    obtain ⟨C2, hC2, h2⟩ := e3_Mp_bound hc β' ha hb k'
    refine ⟨2 * C1 + 2 * C2, by positivity, fun ε hε F hF => ?_⟩
    have hdF : SC (dk k F) := SC.dk k hF
    have e : e3_cm ⟨n + 1, c, Fin.snoc β' k'⟩ ε a b (dk k F) = fun z =>
        e3_cm ⟨n, c, β'⟩ ε a b (dk k' (dk k F)) z +
          c z * pd β' (fun y => Mop ε (dk k' a) b (dk k F) y + Mop ε a (dk k' b) (dk k F) y) z :=
      funext (e3_cm_snoc c β' k' hε ha hb hdF.contDiff)
    rw [e]
    have s1 : SC (e3_cm ⟨n, c, β'⟩ ε a b (dk k' (dk k F))) :=
      e3_cm_SC (t := ⟨n, c, β'⟩) hc hε ha hb (dk_contDiff k' hdF.contDiff)
    have s2 : SC (fun z => c z * pd β' (fun y => Mop ε (dk k' a) b (dk k F) y +
        Mop ε a (dk k' b) (dk k F) y) z) :=
      SC.mul_right hc (pd_contDiff β' (SC.add (Mop_SC hε (SC.dk k' ha) hb hdF.contDiff)
        (Mop_SC hε ha (SC.dk k' hb) hdF.contDiff)).contDiff)
    have a0 := Nm_add_le 0 s1 s2
    have a1 := h1 ε hε (dk k F) hdF
    have a2 := h2 ε hε (dk k F) hdF
    have a3 := Nm_dk_le n k hF
    have a4 := mul_le_mul_of_nonneg_left a3 hC1
    have a5 := mul_le_mul_of_nonneg_left a3 hC2
    linarith

theorem e3_mono_bound {t : Mono d} {m : ℕ} (hr : t.r ≤ m) (hc : SC t.c) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F, SC F → Nm 0 (e3_cm t ε a b F) ≤ C * Nm (m - 1) F := by
  obtain ⟨r, c, β⟩ := t
  cases r with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := e3_mono_bound_zero hc β ha hb
    exact ⟨C, hC0, fun ε hε F hF => (hC ε hε F hF).trans
      (mul_le_mul_of_nonneg_left (Nm_mono (Nat.zero_le _) F) hC0)⟩
  | succ n =>
    have hr' : n + 1 ≤ m := hr
    have hn : n ≤ m - 1 := by omega
    obtain ⟨β', k, rfl⟩ : ∃ (β' : Fin n → Fin d) (k : Fin d), β = Fin.snoc β' k :=
      ⟨Fin.init β, β (Fin.last n), (Fin.snoc_init_self β).symm⟩
    obtain ⟨C1, hC1, h1⟩ := e3_key hc ha hb n β' k
    obtain ⟨C2, hC2, h2⟩ := e3_Mp_bound hc β' ha hb k
    refine ⟨2 * C1 + 2 * C2, by positivity, fun ε hε F hF => ?_⟩
    have e : e3_cm ⟨n + 1, c, Fin.snoc β' k⟩ ε a b F = fun z =>
        e3_cm ⟨n, c, β'⟩ ε a b (dk k F) z +
          c z * pd β' (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y) z :=
      funext (e3_cm_snoc c β' k hε ha hb hF.contDiff)
    rw [e]
    have s1 : SC (e3_cm ⟨n, c, β'⟩ ε a b (dk k F)) :=
      e3_cm_SC (t := ⟨n, c, β'⟩) hc hε ha hb (dk_contDiff k hF.contDiff)
    have s2 : SC (fun z => c z * pd β' (fun y => Mop ε (dk k a) b F y +
        Mop ε a (dk k b) F y) z) :=
      SC.mul_right hc (pd_contDiff β' (SC.add (Mop_SC hε (SC.dk k ha) hb hF.contDiff)
        (Mop_SC hε ha (SC.dk k hb) hF.contDiff)).contDiff)
    have a0 := Nm_add_le 0 s1 s2
    have a1 := h1 ε hε F hF
    have a2 := h2 ε hε F hF
    have a3 := Nm_mono hn F
    have a4 := mul_le_mul_of_nonneg_left a3 hC1
    have a5 := mul_le_mul_of_nonneg_left a3 hC2
    linarith

/-! ### Commutator estimates (uniform in `ε`) -/

theorem e3_comm_L2 {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 0 (e3_cmL P ε a b F) ≤ C * Nm (m - 1) F :=
  e3_list_bound ha hb (fun F => F) (fun _ hF => hF) (Nm (m - 1)) P (fun t ht => (hP t ht).2)
    (fun t ht => e3_mono_bound (hP t ht).1 (hP t ht).2 ha hb)

/-- `[P, Mop]` has order `m - 1` in `L²`. -/
theorem comm_L2 {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 0 (fun z => DOapp P (Mop ε a b F) z - Mop ε a b (DOapp P F) z) ≤ C * Nm (m - 1) F := by
  obtain ⟨C, -, hC⟩ := e3_comm_L2 hP ha hb
  exact ⟨C, hC⟩

theorem e3_comm_L2_dk {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c)
    {a b : Rn d → ℝ} (ha : SC a) (hb : SC b) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 0 (e3_cmL P ε a b (dk k F)) ≤ C * Nm m F :=
  e3_list_bound ha hb (dk k) (fun _ hF => SC.dk k hF) (Nm m) P (fun t ht => (hP t ht).2)
    (fun t ht => by
      obtain ⟨C, hC0, hC⟩ := e3_key (hP t ht).2 ha hb t.r t.β k
      exact ⟨C, hC0, fun ε hε F hF => (hC ε hε F hF).trans
        (mul_le_mul_of_nonneg_left (Nm_mono (hP t ht).1 F) hC0)⟩)

theorem e3_cmL_crude {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c)
    {a b : Rn d → ℝ} (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 0 (e3_cmL P ε a b F) ≤ C * Nm m F := by
  have hPc : ∀ t ∈ P, SC t.c := fun t ht => (hP t ht).2
  obtain ⟨CD, hCD, hD⟩ := Nm0_DOapp_le hP
  obtain ⟨CM, hCM, hM⟩ := Nm_Mop_le ha hb m
  obtain ⟨CM0, hCM0, hM0⟩ := Nm_Mop_le ha hb 0
  refine ⟨2 * (CD * CM) + 2 * (CM0 * CD), by positivity, fun ε hε F hF => ?_⟩
  have sM := Mop_SC hε ha hb hF.contDiff
  have s1 := DOapp_SC hPc sM.contDiff
  have sPF := DOapp_SC hPc hF.contDiff
  have s2 := Mop_SC hε ha hb sPF.contDiff
  have a0 := Nm_sub_le 0 s1 s2
  have a1 := hD _ sM
  have a2 := hM ε hε F hF
  have a3 := hM0 ε hε _ sPF
  have a4 := hD F hF
  have a5 := mul_le_mul_of_nonneg_left a2 hCD
  have a6 := mul_le_mul_of_nonneg_left a4 hCM0
  show Nm 0 (fun z => DOapp P (Mop ε a b F) z - Mop ε a b (DOapp P F) z) ≤ _
  linarith

theorem e3_dk_cmL {P : List (Mono d)} (hP : ∀ t ∈ P, SC t.c) {ε : ℝ} (hε : 0 < ε)
    {a b F : Rn d → ℝ} (ha : SC a) (hb : SC b) (hF : ContDiff ℝ ∞ F) (k : Fin d) :
    dk k (e3_cmL P ε a b F) = fun z => e3_cmL P ε (dk k a) b F z + e3_cmL P ε a (dk k b) F z +
      e3_cmL P ε a b (dk k F) z + e3_cmL (dC k P) ε a b F z := by
  funext z
  have hM := Mop_SC hε ha hb hF
  have hPF := DOapp_SC hP hF
  have hMa := Mop_SC hε (SC.dk k ha) hb hF
  have hMb := Mop_SC hε ha (SC.dk k hb) hF
  have hMk := Mop_SC hε ha hb (dk_contDiff k hF)
  have h1 : dk k (e3_cmL P ε a b F) z =
      dk k (DOapp P (Mop ε a b F)) z - dk k (Mop ε a b (DOapp P F)) z :=
    e3_dk_sub k (e3_dAt' (DOapp_SC hP hM.contDiff).contDiff z)
      (e3_dAt' (Mop_SC hε ha hb hPF.contDiff).contDiff z)
  have h2a : DOapp P (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y +
      Mop ε a b (dk k F) y) z = DOapp P (fun y => Mop ε (dk k a) b F y +
      Mop ε a (dk k b) F y) z + DOapp P (Mop ε a b (dk k F)) z :=
    DOapp_add_on P isOpen_univ (SC.add hMa hMb).contDiff.contDiffOn hMk.contDiff.contDiffOn
      (mem_univ z)
  have h2b : DOapp P (fun y => Mop ε (dk k a) b F y + Mop ε a (dk k b) F y) z =
      DOapp P (Mop ε (dk k a) b F) z + DOapp P (Mop ε a (dk k b) F) z :=
    DOapp_add_on P isOpen_univ hMa.contDiff.contDiffOn hMb.contDiff.contDiffOn (mem_univ z)
  have h2 : dk k (DOapp P (Mop ε a b F)) z = DOapp P (Mop ε (dk k a) b F) z +
      DOapp P (Mop ε a (dk k b) F) z + DOapp P (Mop ε a b (dk k F)) z +
      DOapp (dC k P) (Mop ε a b F) z := by
    rw [dk_DOapp hP hM.contDiff k, dk_Mop hε ha hb hF k]
    beta_reduce
    rw [h2a, h2b]
  have h3 : dk k (Mop ε a b (DOapp P F)) z = Mop ε (dk k a) b (DOapp P F) z +
      Mop ε a (dk k b) (DOapp P F) z + Mop ε a b (DOapp P (dk k F)) z +
      Mop ε a b (DOapp (dC k P) F) z := by
    rw [dk_Mop hε ha hb hPF.contDiff k, dk_DOapp hP hF k]
    beta_reduce
    rw [e3_Mop_add hε a hb (DOapp_SC hP (dk_contDiff k hF)).contDiff
      (DOapp_SC (dC_SC hP k) hF).contDiff z]
    ring
  rw [h1, h2, h3]
  simp only [e3_cmL]
  ring

theorem e3_H1_term {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 0 (dk k (e3_cmL P ε a b F)) ≤ C * Nm m F := by
  have hPc : ∀ t ∈ P, SC t.c := fun t ht => (hP t ht).2
  have hdC : ∀ t ∈ dC k P, t.r ≤ m ∧ SC t.c := fun t ht =>
    ⟨dC_ord (fun t ht => (hP t ht).1) k t ht, dC_SC hPc k t ht⟩
  obtain ⟨C1, hC1, h1⟩ := e3_comm_L2 hP (SC.dk k ha) hb
  obtain ⟨C2, hC2, h2⟩ := e3_comm_L2 hP ha (SC.dk k hb)
  obtain ⟨C3, hC3, h3⟩ := e3_comm_L2_dk hP ha hb k
  obtain ⟨C4, hC4, h4⟩ := e3_cmL_crude hdC ha hb
  refine ⟨2 * (2 * (2 * C1 + 2 * C2) + 2 * C3) + 2 * C4, by positivity, fun ε hε F hF => ?_⟩
  rw [e3_dk_cmL hPc hε ha hb hF.contDiff k]
  have s1 := e3_cmL_SC hPc hε (SC.dk k ha) hb hF.contDiff
  have s2 := e3_cmL_SC hPc hε ha (SC.dk k hb) hF.contDiff
  have s3 := e3_cmL_SC hPc hε ha hb (dk_contDiff k hF.contDiff)
  have s4 := e3_cmL_SC (dC_SC hPc k) hε ha hb hF.contDiff
  have a0 := Nm_add_le 0 (SC.add (SC.add s1 s2) s3) s4
  have a1 := Nm_add_le 0 (SC.add s1 s2) s3
  have a2 := Nm_add_le 0 s1 s2
  have b1 := h1 ε hε F hF
  have b2 := h2 ε hε F hF
  have b3 := h3 ε hε F hF
  have b4 := h4 ε hε F hF
  have c1 := Nm_mono (Nat.sub_le m 1) F
  have d1 := mul_le_mul_of_nonneg_left c1 hC1
  have d2 := mul_le_mul_of_nonneg_left c1 hC2
  linarith

/-- `[P, Mop]` maps `H^m` to `H^1`. -/
theorem comm_H1 {P : List (Mono d)} {m : ℕ} (hP : ∀ t ∈ P, t.r ≤ m ∧ SC t.c) {a b : Rn d → ℝ}
    (ha : SC a) (hb : SC b) :
    ∃ C : ℝ, ∀ ε, 0 < ε → ∀ F : Rn d → ℝ, SC F →
      Nm 1 (fun z => DOapp P (Mop ε a b F) z - Mop ε a b (DOapp P F) z) ≤ C * Nm m F := by
  have hPc : ∀ t ∈ P, SC t.c := fun t ht => (hP t ht).2
  obtain ⟨C0, hC0, h0⟩ := e3_comm_L2 hP ha hb
  choose Ck hCk0 hCk using fun k : Fin d => e3_H1_term hP ha hb k
  refine ⟨C0 + ∑ k : Fin d, Ck k, fun ε hε F hF => ?_⟩
  show Nm 1 (e3_cmL P ε a b F) ≤ _
  have e := e3_Nm_succ_eq 0 (e3_cmL_SC hPc hε ha hb hF.contDiff)
  rw [zero_add] at e
  rw [e]
  have a0 := h0 ε hε F hF
  have a1 := mul_le_mul_of_nonneg_left (Nm_mono (Nat.sub_le m 1) F) hC0
  have a2 : ∑ k : Fin d, Nm 0 (dk k (e3_cmL P ε a b F)) ≤ ∑ k : Fin d, Ck k * Nm m F :=
    Finset.sum_le_sum fun k _ => hCk k ε hε F hF
  rw [← Finset.sum_mul] at a2
  linarith

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
