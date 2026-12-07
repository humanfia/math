import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs

/-!
# Group E1a — partial derivatives along words, `hs2`

Group E1a of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAE1a.lean`. Helper lemmas carry the prefix `e1a_`.

Dimension-dependent constants: there are `d ^ j` words of length `j`, so the comparison between
`hs2 j` and the operator norm of the `j`-th derivative reads `hs2 j g z ≤ d ^ j * ‖D^j g z‖ ^ 2`
(`hs2_le_norm_sq`) and `‖D^j g z‖ ^ 2 ≤ d ^ j * hs2 j g z` (`norm_sq_le_hs2`, and
`norm_fderiv_sq_le_hs2_one` with the factor `d`), where o071 had `2 ^ j`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### `pd` and `dk` -/

theorem pd_zero (β : Fin 0 → Fin d) (g : Rn d → ℝ) (z : Rn d) : pd β g z = g z := rfl

theorem pd_one (β : Fin 1 → Fin d) (g : Rn d → ℝ) (z : Rn d) : pd β g z = dk (β 0) g z := by
  simp only [pd, dk, iteratedFDeriv_one_apply]

theorem pd_congr {n : ℕ} (β : Fin n → Fin d) {g h : Rn d → ℝ} {z : Rn d} (hgh : g =ᶠ[𝓝 z] h) :
    pd β g z = pd β h z := by
  simp only [pd, (hgh.iteratedFDeriv ℝ n).eq_of_nhds]

theorem pd_eventually_congr {n : ℕ} (β : Fin n → Fin d) {g h : Rn d → ℝ} {z : Rn d}
    (hgh : g =ᶠ[𝓝 z] h) : pd β g =ᶠ[𝓝 z] pd β h := by
  filter_upwards [hgh.iteratedFDeriv ℝ n] with y hy
  simp only [pd, hy]

theorem pd_eq_zero_of_eventually {n : ℕ} (β : Fin n → Fin d) {g : Rn d → ℝ} {z : Rn d}
    (hg : g =ᶠ[𝓝 z] 0) : pd β g z = 0 := by
  rw [pd_congr β hg]
  simp [pd]

theorem dk_congr (k : Fin d) {g h : Rn d → ℝ} {z : Rn d} (hgh : g =ᶠ[𝓝 z] h) :
    dk k g z = dk k h z := by
  simp only [dk, hgh.fderiv_eq]

theorem e1a_contDiffAt_of_on {U : Set (Rn d)} (hU : IsOpen U) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) : ContDiffAt ℝ ∞ g z :=
  hg.contDiffAt (hU.mem_nhds hz)

theorem e1a_pd_contDiffAt {n : ℕ} (β : Fin n → Fin d) {g : Rn d → ℝ} {z : Rn d}
    (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (pd β g) z := by
  have h2 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n g) z := hg.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Rn d) ℝ
    (fun m => eb (β m))).contDiff.contDiffAt.comp z h2

theorem pd_contDiffOn {n : ℕ} (β : Fin n → Fin d) {U : Set (Rn d)} (hU : IsOpen U) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (pd β g) U := fun _ hy =>
  (e1a_pd_contDiffAt β (e1a_contDiffAt_of_on hU hg hy)).contDiffWithinAt

theorem pd_contDiff {n : ℕ} (β : Fin n → Fin d) {g : Rn d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pd β g) :=
  contDiff_iff_contDiffAt.mpr fun _ => e1a_pd_contDiffAt β hg.contDiffAt

theorem e1a_dk_eq_pd (k : Fin d) (g : Rn d → ℝ) : dk k g = pd (fun _ : Fin 1 => k) g := by
  funext z
  rw [pd_one]

theorem dk_contDiffOn (k : Fin d) {U : Set (Rn d)} (hU : IsOpen U) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (dk k g) U := by
  rw [e1a_dk_eq_pd]
  exact pd_contDiffOn _ hU hg

theorem dk_contDiff (k : Fin d) {g : Rn d → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dk k g) := by
  rw [e1a_dk_eq_pd]
  exact pd_contDiff _ hg

/-- The leftmost letter of the word is the outermost derivative. -/
theorem pd_cons_on {n : ℕ} (k : Fin d) (β : Fin n → Fin d) {U : Set (Rn d)} (hU : IsOpen U)
    {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    pd (Fin.cons k β : Fin (n + 1) → Fin d) g z = dk k (pd β g) z := by
  have hgz := e1a_contDiffAt_of_on hU hg hz
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z :=
    hgz.differentiableAt_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have ht : (Fin.tail fun m => eb ((Fin.cons k β : Fin (n + 1) → Fin d) m)) =
      fun m => eb (β m) := by
    funext m
    simp [Fin.tail]
  show iteratedFDeriv ℝ (n + 1) g z (fun m => eb ((Fin.cons k β : Fin (n + 1) → Fin d) m)) =
    fderiv ℝ (fun y => iteratedFDeriv ℝ n g y (fun m => eb (β m))) z (eb k)
  rw [hd.iteratedFDeriv_succ_apply_left', ht]
  simp

/-- The rightmost letter of the word is the innermost derivative. -/
theorem pd_snoc_on {n : ℕ} (β : Fin n → Fin d) (k : Fin d) {U : Set (Rn d)} (hU : IsOpen U)
    {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    pd (Fin.snoc β k : Fin (n + 1) → Fin d) g z = pd β (dk k g) z := by
  have hgz := e1a_contDiffAt_of_on hU hg hz
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hgz.fderiv_right (by simp)
  have hi : (Fin.init fun m => eb ((Fin.snoc β k : Fin (n + 1) → Fin d) m)) =
      fun m => eb (β m) := by
    funext m
    simp [Fin.init]
  have e : dk k g = (ContinuousLinearMap.apply ℝ ℝ (eb k)) ∘ fderiv ℝ g := rfl
  show iteratedFDeriv ℝ (n + 1) g z (fun m => eb ((Fin.snoc β k : Fin (n + 1) → Fin d) m)) =
    iteratedFDeriv ℝ n (dk k g) z (fun m => eb (β m))
  rw [iteratedFDeriv_succ_apply_right, hi, e,
    (ContinuousLinearMap.apply ℝ ℝ (eb k)).iteratedFDeriv_comp_left hfd (i := n) (by simp)]
  simp

theorem e1a_dk_comm (k b : Fin d) {U : Set (Rn d)} (hU : IsOpen U) {F : Rn d → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) {z : Rn d} (hz : z ∈ U) :
    dk k (dk b F) z = dk b (dk k F) z := by
  have hFz := e1a_contDiffAt_of_on hU hF hz
  have hsymm := hFz.isSymmSndFDerivAt (by simp)
  have h2 : ∀ v : Fin (1 + 1) → Rn d,
      iteratedFDeriv ℝ (1 + 1) F z v = fderiv ℝ (fderiv ℝ F) z (v 0) (v 1) :=
    fun v => iteratedFDeriv_two_apply F z v
  rw [e1a_dk_eq_pd b F, e1a_dk_eq_pd k F, ← pd_cons_on k _ hU hF hz, ← pd_cons_on b _ hU hF hz]
  simp only [pd]
  rw [h2, h2]
  simpa using hsymm (eb k) (eb b)

/-- Symmetry: moving the first letter to the end. -/
theorem pd_cons_eq_snoc_on {n : ℕ} (k : Fin d) (β : Fin n → Fin d) {U : Set (Rn d)} (hU : IsOpen U)
    {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    pd (Fin.cons k β : Fin (n + 1) → Fin d) g z = pd (Fin.snoc β k : Fin (n + 1) → Fin d) g z := by
  induction n generalizing k z with
  | zero =>
    congr 1
    funext i
    fin_cases i
    rfl
  | succ n ih =>
    obtain ⟨b, β', rfl⟩ : ∃ b β', β = (Fin.cons b β' : Fin (n + 1) → Fin d) :=
      ⟨β 0, Fin.tail β, (Fin.cons_self_tail β).symm⟩
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [pd_cons_on k _ hU hg hz, pd_cons_on b _ hU hg hz]
    have e1 : pd (Fin.cons b β' : Fin (n + 1) → Fin d) g =ᶠ[𝓝 z] dk b (pd β' g) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact pd_cons_on b β' hU hg hy
    have e2 : pd (Fin.snoc β' k : Fin (n + 1) → Fin d) g =ᶠ[𝓝 z] dk k (pd β' g) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [← ih k β' hy]
      exact pd_cons_on k β' hU hg hy
    rw [dk_congr k e1, dk_congr b e2]
    exact e1a_dk_comm k b hU (pd_contDiffOn β' hU hg) hz

theorem e1a_contDiffAt_nat {U : Set (Rn d)} (hU : IsOpen U) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) (n : ℕ) : ContDiffAt ℝ n g z :=
  (e1a_contDiffAt_of_on hU hg hz).of_le (mod_cast (ENat.natCast_lt_top n).le)

theorem pd_add_on {n : ℕ} (β : Fin n → Fin d) {U : Set (Rn d)} (hU : IsOpen U) {f g : Rn d → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    pd β (fun y => f y + g y) z = pd β f z + pd β g z := by
  have e : (fun y => f y + g y) = f + g := rfl
  simp only [pd]
  rw [e, iteratedFDeriv_add_apply (e1a_contDiffAt_nat hU hf hz n)
    (e1a_contDiffAt_nat hU hg hz n)]
  rfl

theorem pd_sub_on {n : ℕ} (β : Fin n → Fin d) {U : Set (Rn d)} (hU : IsOpen U) {f g : Rn d → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    pd β (fun y => f y - g y) z = pd β f z - pd β g z := by
  have e : (fun y => f y - g y) = f - g := rfl
  simp only [pd]
  rw [e, iteratedFDeriv_sub_apply (e1a_contDiffAt_nat hU hf hz n)
    (e1a_contDiffAt_nat hU hg hz n)]
  rfl

theorem pd_const_mul {n : ℕ} (β : Fin n → Fin d) (c : ℝ) (g : Rn d → ℝ) (z : Rn d) :
    pd β (fun y => c * g y) z = c * pd β g z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]
    simp [pd]
  · let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
    have e : (fun y => c * g y) = L ∘ g := by
      funext y
      simp [L, mul_comm]
    simp only [pd]
    rw [e, L.iteratedFDeriv_comp_left]
    simp [L, mul_comm]

theorem pd_sum_on {ι : Type*} (s : Finset ι) {n : ℕ} (β : Fin n → Fin d) {U : Set (Rn d)}
    (hU : IsOpen U) {f : ι → Rn d → ℝ} (hf : ∀ l ∈ s, ContDiffOn ℝ ∞ (f l) U) {z : Rn d}
    (hz : z ∈ U) :
    pd β (fun y => ∑ l ∈ s, f l y) z = ∑ l ∈ s, pd β (f l) z := by
  simp only [pd]
  rw [iteratedFDeriv_fun_sum_apply (fun l hl => e1a_contDiffAt_nat hU (hf l hl) hz n)]
  simp

/-! ### `hs2` -/

theorem hs2_nonneg (j : ℕ) (g : Rn d → ℝ) (z : Rn d) : 0 ≤ hs2 j g z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem hs2_zero (g : Rn d → ℝ) (z : Rn d) : hs2 0 g z = (g z) ^ 2 := by
  simp [hs2]

theorem hs2_one (g : Rn d → ℝ) (z : Rn d) : hs2 1 g z = ∑ k : Fin d, (dk k g z) ^ 2 := by
  simp only [hs2, iteratedFDeriv_one_apply, dk]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun wd => rfl)

theorem hs2_congr (j : ℕ) {g h : Rn d → ℝ} {z : Rn d} (hgh : g =ᶠ[𝓝 z] h) :
    hs2 j g z = hs2 j h z := by
  simp only [hs2, (hgh.iteratedFDeriv ℝ j).eq_of_nhds]

theorem e1a_hs2_eq (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    hs2 j g z = ∑ wd : Fin j → Fin d, (pd wd g z) ^ 2 := rfl

theorem pd_sq_le_hs2 {j : ℕ} (β : Fin j → Fin d) (g : Rn d → ℝ) (z : Rn d) :
    (pd β g z) ^ 2 ≤ hs2 j g z := by
  rw [e1a_hs2_eq]
  exact Finset.single_le_sum (f := fun wd => (pd wd g z) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ β)

theorem hs2_le_norm_sq (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    hs2 j g z ≤ (d : ℝ) ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
  have h1 : ∀ wd : Fin j → Fin d, (pd wd g z) ^ 2 ≤ ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
    intro wd
    have h := (iteratedFDeriv ℝ j g z).le_opNorm (fun m => eb (wd m))
    simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at h
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  calc hs2 j g z = ∑ wd : Fin j → Fin d, (pd wd g z) ^ 2 := rfl
    _ ≤ ∑ _wd : Fin j → Fin d, ‖iteratedFDeriv ℝ j g z‖ ^ 2 :=
        Finset.sum_le_sum (fun wd _ => h1 wd)
    _ = (d : ℝ) ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]

theorem e1a_eb_expand (v : Rn d) : v = ∑ k : Fin d, v k • eb k := by
  simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm

theorem e1a_norm_le_sum_abs {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Rn d) ℝ) :
    ‖T‖ ≤ ∑ wd : Fin j → Fin d, |T (fun m => eb (wd m))| := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro v
  have hv : v = fun m => ∑ k : Fin d, v m k • eb k := by
    funext m
    exact e1a_eb_expand (v m)
  have hexp : T v = ∑ wd : Fin j → Fin d, (∏ m, v m (wd m)) * T (fun m => eb (wd m)) := by
    conv_lhs => rw [hv]
    rw [T.map_sum]
    refine Finset.sum_congr rfl (fun wd _ => ?_)
    rw [T.map_smul_univ (fun m => v m (wd m)) (fun m => eb (wd m))]
    rfl
  rw [hexp, Real.norm_eq_abs]
  calc |∑ wd : Fin j → Fin d, (∏ m, v m (wd m)) * T (fun m => eb (wd m))|
      ≤ ∑ wd : Fin j → Fin d, |(∏ m, v m (wd m)) * T (fun m => eb (wd m))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ wd : Fin j → Fin d, (∏ m, ‖v m‖) * |T (fun m => eb (wd m))| := by
        apply Finset.sum_le_sum
        intro wd _
        rw [abs_mul, Finset.abs_prod]
        gcongr with m _
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (v m) (wd m)
    _ = (∑ wd : Fin j → Fin d, |T (fun m => eb (wd m))|) * ∏ m, ‖v m‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun wd _ => ?_)
        ring

theorem norm_sq_le_hs2 (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    ‖iteratedFDeriv ℝ j g z‖ ^ 2 ≤ (d : ℝ) ^ j * hs2 j g z := by
  have h1 := e1a_norm_le_sum_abs (iteratedFDeriv ℝ j g z)
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun wd : Fin j → Fin d => |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|)
  calc ‖iteratedFDeriv ℝ j g z‖ ^ 2
      ≤ (∑ wd : Fin j → Fin d, |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = (d : ℝ) ^ j * hs2 j g z := by simp [hs2, sq_abs, Finset.card_univ]

theorem norm_fderiv_sq_le_hs2_one (g : Rn d → ℝ) (z : Rn d) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ (d : ℝ) * hs2 1 g z := by
  have h := norm_sq_le_hs2 1 g z
  rw [norm_iteratedFDeriv_one] at h
  simpa using h

theorem hs2_sum_le_on {ι : Type*} (s : Finset ι) (j : ℕ) {U : Set (Rn d)} (hU : IsOpen U)
    {f : ι → Rn d → ℝ} (hf : ∀ l ∈ s, ContDiffOn ℝ ∞ (f l) U) {z : Rn d} (hz : z ∈ U) :
    hs2 j (fun y => ∑ l ∈ s, f l y) z ≤ s.card * ∑ l ∈ s, hs2 j (f l) z := by
  simp only [e1a_hs2_eq]
  calc ∑ wd : Fin j → Fin d, (pd wd (fun y => ∑ l ∈ s, f l y) z) ^ 2
      = ∑ wd : Fin j → Fin d, (∑ l ∈ s, pd wd (f l) z) ^ 2 := by
        refine Finset.sum_congr rfl (fun wd _ => ?_)
        rw [pd_sum_on s wd hU hf hz]
    _ ≤ ∑ wd : Fin j → Fin d, ((s.card : ℝ) * ∑ l ∈ s, (pd wd (f l) z) ^ 2) :=
        Finset.sum_le_sum (fun wd _ => sq_sum_le_card_mul_sum_sq)
    _ = (s.card : ℝ) * ∑ l ∈ s, ∑ wd : Fin j → Fin d, (pd wd (f l) z) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

theorem hs2_add_le_on (j : ℕ) {U : Set (Rn d)} (hU : IsOpen U) {f g : Rn d → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    hs2 j (fun y => f y + g y) z ≤ 2 * hs2 j f z + 2 * hs2 j g z := by
  simp only [e1a_hs2_eq]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun wd _ => ?_)
  rw [pd_add_on wd hU hf hg hz]
  nlinarith [sq_nonneg (pd wd f z - pd wd g z)]

theorem hs2_sub_le_on (j : ℕ) {U : Set (Rn d)} (hU : IsOpen U) {f g : Rn d → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) :
    hs2 j (fun y => f y - g y) z ≤ 2 * hs2 j f z + 2 * hs2 j g z := by
  simp only [e1a_hs2_eq]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun wd _ => ?_)
  rw [pd_sub_on wd hU hf hg hz]
  nlinarith [sq_nonneg (pd wd f z + pd wd g z)]

theorem e1a_iFDW_eq {U : Set (Rn d)} (hU : IsOpen U) {f : Rn d → ℝ} {z : Rn d} (hz : z ∈ U)
    (n : ℕ) : iteratedFDerivWithin ℝ n f U z = iteratedFDeriv ℝ n f z :=
  iteratedFDerivWithin_of_isOpen n hU hz

theorem e1a_leibniz {U : Set (Rn d)} (hU : IsOpen U) {a g : Rn d → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hg : ContDiffOn ℝ ∞ g U) {z : Rn d} (hz : z ∈ U) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => a y * g y) z‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i a z‖ *
        ‖iteratedFDeriv ℝ (m - i) g z‖ := by
  have h := norm_iteratedFDerivWithin_mul_le ha hg hU.uniqueDiffOn hz (n := m)
    (mod_cast (ENat.natCast_lt_top m).le)
  simpa only [e1a_iFDW_eq hU hz] using h

/-- Pointwise Leibniz bound for `hs2` of a product. -/
theorem hs2_mul_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set (Rn d)}, IsOpen U → ∀ {a g : Rn d → ℝ},
    ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ g U → ∀ z ∈ U,
    hs2 m (fun y => a y * g y) z ≤
      C * (∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r a z‖ ^ 2) *
        ∑ r ∈ Finset.range (m + 1), hs2 r g z := by
  refine ⟨((d : ℝ) + 1) ^ m * (((m : ℝ) + 1) * ((4 : ℝ) ^ m * ((d : ℝ) + 1) ^ m)),
    by positivity, ?_⟩
  intro U hU a g ha hg z hz
  set SA := ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r a z‖ ^ 2 with hSA
  set SB := ∑ r ∈ Finset.range (m + 1), hs2 r g z with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg (fun r _ => hs2_nonneg r g z)
  have hG : ∀ i ∈ Finset.range (m + 1),
      ‖iteratedFDeriv ℝ (m - i) g z‖ ^ 2 ≤ ((d : ℝ) + 1) ^ m * SB := by
    intro i _
    calc ‖iteratedFDeriv ℝ (m - i) g z‖ ^ 2 ≤ (d : ℝ) ^ (m - i) * hs2 (m - i) g z :=
          norm_sq_le_hs2 (m - i) g z
      _ ≤ ((d : ℝ) + 1) ^ m * SB := by
          apply mul_le_mul ((pow_le_pow_left₀ (by positivity) (by linarith) (m - i)).trans
            (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
              (Nat.sub_le m i)))
          · exact Finset.single_le_sum (f := fun r => hs2 r g z)
              (fun r _ => hs2_nonneg r g z) (Finset.mem_range.mpr (by omega))
          · exact hs2_nonneg _ g z
          · positivity
  have hC : ∀ i ∈ Finset.range (m + 1), ((m.choose i : ℝ)) ^ 2 ≤ 4 ^ m := by
    intro i _
    have h1 : (m.choose i : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m i
    calc ((m.choose i : ℝ)) ^ 2 ≤ (2 ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hL := e1a_leibniz hU ha hg hz m
  set S := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i a z‖ *
        ‖iteratedFDeriv ℝ (m - i) g z‖ with hS
  calc hs2 m (fun y => a y * g y) z
      ≤ (d : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fun y => a y * g y) z‖ ^ 2 := hs2_le_norm_sq m _ z
    _ ≤ ((d : ℝ) + 1) ^ m * ‖iteratedFDeriv ℝ m (fun y => a y * g y) z‖ ^ 2 := by
        gcongr
        linarith
    _ ≤ ((d : ℝ) + 1) ^ m * S ^ 2 := by
        gcongr
    _ ≤ ((d : ℝ) + 1) ^ m * (((m : ℝ) + 1) * ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i a z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖) ^ 2) := by
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1))
          (f := fun i => (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i a z‖ *
            ‖iteratedFDeriv ℝ (m - i) g z‖)
        simpa using this
    _ ≤ ((d : ℝ) + 1) ^ m * (((m : ℝ) + 1) * ∑ i ∈ Finset.range (m + 1),
          (4 ^ m * ((d : ℝ) + 1) ^ m * SB) * ‖iteratedFDeriv ℝ i a z‖ ^ 2) := by
        gcongr with i hi
        rw [mul_pow, mul_pow]
        have h1 := hC i hi
        have h2 := hG i hi
        have h3 : 0 ≤ ‖iteratedFDeriv ℝ i a z‖ ^ 2 := by positivity
        have h4 : 0 ≤ ‖iteratedFDeriv ℝ (m - i) g z‖ ^ 2 := by positivity
        calc (m.choose i : ℝ) ^ 2 * ‖iteratedFDeriv ℝ i a z‖ ^ 2 *
              ‖iteratedFDeriv ℝ (m - i) g z‖ ^ 2
            ≤ 4 ^ m * ‖iteratedFDeriv ℝ i a z‖ ^ 2 * (((d : ℝ) + 1) ^ m * SB) := by
              gcongr
          _ = 4 ^ m * ((d : ℝ) + 1) ^ m * SB * ‖iteratedFDeriv ℝ i a z‖ ^ 2 := by ring
    _ = ((d : ℝ) + 1) ^ m * (((m : ℝ) + 1) * ((4 : ℝ) ^ m * ((d : ℝ) + 1) ^ m)) * SA * SB := by
        rw [← Finset.mul_sum]
        ring

theorem continuous_hs2 (j : ℕ) {g : Rn d → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (hs2 j g) := by
  have e : hs2 j g = fun z => ∑ wd : Fin j → Fin d, (pd wd g z) ^ 2 := rfl
  rw [e]
  exact continuous_finsetSum _ (fun wd _ => ((pd_contDiff wd hg).continuous).pow 2)

theorem continuousOn_hs2 (j : ℕ) {U : Set (Rn d)} (hU : IsOpen U) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ContinuousOn (hs2 j g) U := by
  have e : hs2 j g = fun z => ∑ wd : Fin j → Fin d, (pd wd g z) ^ 2 := rfl
  rw [e]
  exact continuousOn_finsetSum _ (fun wd _ => ((pd_contDiffOn wd hU hg).continuousOn).pow 2)

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
