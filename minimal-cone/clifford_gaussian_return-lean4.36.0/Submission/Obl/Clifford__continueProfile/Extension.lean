import Submission.Obl.Clifford__continueProfile.Seam

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Extension.lean.
/-! # Locally uniform estimates and smooth extension of weighted profiles -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

def limitJet (V : Profile) (j : ℕ) (p : Pt) : Jet j :=
  if 0 ≤ p.2 then iteratedFDeriv ℝ j V p else ∑' n, reflectedRow V j n p

variable {S : Set Profile} {K : Set Pt} {V : Profile} {p : Pt}

theorem row_bound (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hk : IsCompact K) (h0 : 0 ∉ K)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ S, ∀ p ∈ K,
      (0 ≤ p.2 → ‖iteratedFDeriv ℝ j V p‖ ≤ C) ∧
      (p.2 ≤ 0 → ∀ n, ‖reflectedRow V j n p‖ ≤ C * (row n).mass (j+1)) := by
  obtain ⟨C,hC,hb'⟩ := reflected_bounds hs hb hk h0 j
  refine ⟨C,hC,fun V hv p hp => ⟨?_,?_⟩⟩
  · intro h
    have he : V ∘ diag 1 1 = V := by funext x; simp [diag_apply]
    simpa only [he,abs_one,one_pow,mul_one] using hb' V hv p hp 1 (by simp) (by simpa)
  intro h n
  delta reflectedRow
  refine (norm_sum_le _ _).trans ?_
  rw [Row.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs, mul_left_comm C]
  have ht := (row n).ht i
  exact mul_le_mul_of_nonneg_left (hb' V hv p hp _ ((row n).one_le i)
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) h)) (abs_nonneg _)

theorem patch_limit (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hk : IsCompact K) (h0 : 0 ∉ K)
    (hv : V ∈ S) (j : ℕ) : TendstoUniformlyOn (patch V j) (limitJet V j) atTop K := by
  obtain ⟨C,_,hc⟩ := row_bound hs hb hk h0 j
  have ht := tendstoUniformlyOn_tsum (f := fun n x => reflectedRow V j n x)
    (s := K ∩ {p | p.2 ≤ 0}) ((mass_summable (j+1)).mul_left C)
    (fun n p hp => (hc V hv p hp.1).2 hp.2 n)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [tendsto_finset_range.eventually (ht ε hε)] with n hn x hx
  by_cases h : 0 ≤ x.2
  · simp [patch,limitJet,h,hε]
  simp only [patch,limitJet,ite_eq_right h]
  exact hn _ ⟨hx,le_of_not_ge h⟩

theorem limit_diff (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hv : V ∈ S) (hp : p ≠ 0) (j : ℕ) :
    HasFDerivAt (limitJet V j) (splitJet j (limitJet V (j+1) p)) p := by
  obtain ⟨K,hk,hpK,ho⟩ := exists_compact_subset isOpen_compl_singleton hp
  have h0 : (0:Pt) ∉ K := fun h => ho h rfl
  let P (n k : ℕ) := patch V k (n + (j+2))
  have eu (k : ℕ) : TendstoUniformlyOn (fun n => P n k) (limitJet V k) atTop (interior K) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_add_atTop_nat (j+2)).eventually
      (Metric.tendstoUniformlyOn_iff.mp
        ((patch_limit hs hb hk h0 hv k).mono interior_subset) ε hε)
  have eu' : TendstoUniformlyOn (fun n y => splitJet j (P n (j+1) y))
      (fun y => splitJet j (limitJet V (j+1) y)) atTop (interior K) := by
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Pt) ℝ).isometry.uniformContinuous.comp_tendstoUniformlyOn (eu (j+1))
  exact hasFDerivAt_of_tendstoUniformlyOn (f := fun n => P n j)
    isOpen_interior eu' (fun n y hy =>
      patch_diff (hs _ hv).1 (ho (interior_subset hy)) (by omega))
    (fun y hy => (eu j).tendsto_at hy) hpK

theorem limit_smooth (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hv : V ∈ S) (j : ℕ) :
    ContDiffOn ℝ ∞ (limitJet V j) {0}ᶜ := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (limit_diff hs hb hv hx j).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
    refine ⟨fun x hx => (limit_diff hs hb hv hx j).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        (L : E →L[ℝ] F) : ContDiff ℝ (n : ℕ∞ω) L := L.contDiff
    have hsplit : ContDiff ℝ (n : ℕ∞ω) (splitJet j) :=
      clm (E := Jet (j+1)) (F := Pt →L[ℝ] Jet j) (splitJet j)
    refine (hsplit.comp_contDiffOn (ih (j+1))).congr ?_
    exact fun x hx => (limit_diff hs hb hv hx j).fderiv

def extend (V : Profile) : Profile :=
  (continuousMultilinearCurryFin0 ℝ Pt ℝ) ∘ limitJet V 0

theorem extend_agrees (V : Profile) (p : Pt) (hp : 0 ≤ p.2) : extend V p = V p := by
  simp [extend,limitJet,hp,iteratedFDeriv_zero_eq_comp]

theorem extend_smooth (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hv : V ∈ S) :
    ContDiffOn ℝ ∞ (extend V) {0}ᶜ :=
  (continuousMultilinearCurryFin0 ℝ Pt ℝ).contDiff.comp_contDiffOn (limit_smooth hs hb hv 0)

theorem extend_jet (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) (hv : V ∈ S) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j (extend V)) (limitJet V j) {0}ᶜ := by
  induction j with
  | zero =>
    intro x _
    simp [extend,iteratedFDeriv_zero_eq_comp]
  | succ j ih =>
    intro p hp
    have eq : iteratedFDeriv ℝ j (extend V) =ᶠ[𝓝 p] limitJet V j :=
      ih.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hp)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,eq.fderiv_eq,
      (limit_diff hs hb hv hp j).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Pt) ℝ).symm_apply_apply _


theorem extend_bounds (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0)
    (hk : IsCompact K) (h0 : (0:Pt) ∉ K) (j : ℕ) :
    ∃ B : ℝ, ∀ V ∈ S, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (extend V) p‖ ≤ B := by
  obtain ⟨C,_,hc⟩ := row_bound hs hb hk h0 j
  refine ⟨max C (∑' n, C * (row n).mass (j+1)),fun V hv p hp => ?_⟩
  rw [extend_jet hs hb hv j (show p ≠ 0 by rintro rfl; exact h0 hp),limitJet]
  split_ifs with h
  · exact ((hc V hv p hp).1 h).trans (le_max_left _ _)
  have le := (hc V hv p hp).2 (le_of_not_ge h)
  have hsum := (mass_summable (j+1)).mul_left C
  have hs' := Summable.of_nonneg_of_le (fun n => norm_nonneg _) le hsum
  exact (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum le hsum).trans (le_max_right _ _))

end Submission.Obl.Clifford__continueProfile
