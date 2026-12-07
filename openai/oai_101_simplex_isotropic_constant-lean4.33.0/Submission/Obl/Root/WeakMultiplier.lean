import Submission.Obl.Root.BoundedH1Testing
import Submission.Obl.Root.WeakMatrixSquare
import Submission.Obl.Entropy__transport_integrated_multiplier.MatrixCalc

/-! Integrated matrix multipliers for weak transport equations. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakMultiplier

open GaussianH1Duality
open Submission.Obl.Entropy__transport_integrated_multiplier

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- Testing a matrix entry with the corresponding entry of the square of Q. -/
theorem entry_identity (Q W T M : E → Mat) (H K : Fin m → E → Mat)
    (hQ : EntryLp ⊤ Q γ) (hM : EntryLp ⊤ M γ) (hW : EntryLp ⊤ W γ)
    (hT : EntryLp 1 T γ) (hH : ∀ r, EntryLp 2 (H r) γ) (hK : ∀ r, EntryLp 2 (K r) γ)
    (hQw : ∀ i j, HasWeakGradient (fun x => Q x i j) (fun r x => K r x i j))
    (hweak : ∀ i j (z : E → ℝ), ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, z x*(-(if i=j then 1 else 0)+W x i j+T x i j) ∂γ) =
        -∑ r, ∑ s, ∫ x, fderiv ℝ z x (e s)*M x s r*H r x i j ∂γ)
    (i j : Fin m) :
    (∫ x, (Q x*Q x) i j*(-(if i=j then 1 else 0)+W x i j+T x i j) ∂γ) =
      -∑ s, ∑ r, ∫ x, (K s x*Q x+Q x*K s x) i j*M x s r*H r x i j ∂γ := by
  let P (x : E) := (Q x*Q x) i j
  let D (s : Fin m) (x : E) := (K s x*Q x+Q x*K s x) i j
  let R (x : E) := -(if i=j then 1 else 0)+W x i j+T x i j
  let v (s : Fin m) (x : E) := -∑ r, M x s r*H r x i j
  have hP : MemLp P ⊤ γ := (hQ.mul hQ) i j
  have hD (s : Fin m) : MemLp (D s) 2 γ :=
    (((hK s).mul (r := 2) hQ).add (hQ.mul (r := 2) (hK s))) i j
  have hv (s : Fin m) : MemLp (v s) 2 γ := by
    apply MemLp.neg
    exact memLp_finsetSum _ fun r _ => (hH r i j).mul (hM s r)
  have hR : Integrable R γ :=
    ((integrable_const _).add ((hW i j).integrable (by simp))).add (hT.integrable i j)
  have htest (z : E → ℝ) (hz : ContDiff ℝ ∞ z) (hzK : HasCompactSupport z) :
      (∫ x, R x*z x ∂γ) = ∑ s, ∫ x, v s x*fderiv ℝ z x (e s) ∂γ := by
    have hzL : ∀ s, MemLp (fun x => fderiv ℝ z x (e s)) 2 γ := fun s =>
      ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hzK.fderiv_apply ℝ _)
    have he (s : Fin m) : (∫ x, v s x*fderiv ℝ z x (e s) ∂γ) =
        -∑ r, ∫ x, fderiv ℝ z x (e s)*M x s r*H r x i j ∂γ := by
      simp only [v,neg_mul,Finset.sum_mul,integral_neg]
      erw [integral_finsetSum _ (fun r _ =>
        ((hH r i j).mul (r := 2) (hM s r)).integrable_mul (hzL s))]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring
    rw [show (fun x => R x*z x) = fun x => z x*R x by funext x; ring]
    rw [hweak i j z hz hzK]
    simp only [he,Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_comm
  have ht := weak_h1_testing_integrable_source hR hv hP.aestronglyMeasurable
    (lpNorm_nonneg (f := P) (p := ⊤) (μ := γ))
    (ae_le_lpNorm_exponent_top hP) hD (weak_gradient_matrix_square hQ hK hQw i j) htest
  have he (s : Fin m) : (∫ x, v s x*D s x ∂γ) =
      -∑ r, ∫ x, D s x*M x s r*H r x i j ∂γ := by
    simp only [v,neg_mul,Finset.sum_mul,integral_neg]
    erw [integral_finsetSum _ (fun r _ =>
      ((hH r i j).mul (r := 2) (hM s r)).integrable_mul (hD s))]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring
  change (∫ x, R x*P x ∂γ) = ∑ s, ∫ x, v s x*D s x ∂γ at ht
  simp_rw [he,Finset.sum_neg_distrib] at ht
  calc
    _ = ∫ x, R x*P x ∂γ := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = _ := ht

lemma flux_sum_eq {M : Mat} {D H : Fin m → Mat}
    (hM : M.IsHermitian) (hH : ∀ r, (H r).IsHermitian) :
    (∑ i, ∑ j, ∑ s, ∑ r, D s i j*M s r*H r i j) =
      ∑ r, ∑ s, M r s*Matrix.trace (D s*H r) := by
  simp_rw [trace_mul_entries_right (hH _),Finset.mul_sum]
  trans ∑ sr : Fin m × Fin m, ∑ ij : Fin m × Fin m,
    D sr.1 ij.1 ij.2*M sr.1 sr.2*H sr.2 ij.1 ij.2
  · simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun ij sr : Fin m × Fin m => D sr.1 ij.1 ij.2*M sr.1 sr.2*H sr.2 ij.1 ij.2))
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hm : M s r = M r s := hM.apply r s
    rw [hm]
    ring

/-- The integrated multiplier estimate requires only weak derivatives and a.e.
symmetry and nonnegative curvature. -/
theorem abstract_multiplier_bound (Q W T M : E → Mat) (H K : Fin m → E → Mat)
    (hQs : ∀ᵐ x ∂γ, (Q x).IsHermitian) (hMs : ∀ᵐ x ∂γ, (M x).IsHermitian)
    (hHs : ∀ r, ∀ᵐ x ∂γ, (H r x).IsHermitian) (hWp : ∀ᵐ x ∂γ, (W x).PosSemidef)
    (hQ : EntryLp ⊤ Q γ) (hM : EntryLp ⊤ M γ) (hW : EntryLp ⊤ W γ)
    (hT : EntryLp 1 T γ) (hH : ∀ r, EntryLp 2 (H r) γ) (hK : ∀ r, EntryLp 2 (K r) γ)
    (hQw : ∀ i j, HasWeakGradient (fun x => Q x i j) (fun r x => K r x i j))
    (hweak : ∀ i j (z : E → ℝ), ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, z x*(-(if i=j then 1 else 0)+W x i j+T x i j) ∂γ) =
        -∑ r, ∑ s, ∫ x, fderiv ℝ z x (e s)*M x s r*H r x i j ∂γ) :
    (∫ x, (∑ i, ∑ j, (Q x*Q x) i j*T x i j) +
      ∑ r, ∑ s, M x r s*Matrix.trace ((K s x*Q x+Q x*K s x)*H r x) ∂γ) ≤
        ∫ x, ∑ i, ∑ j, (Q x i j)^2 ∂γ := by
  let P (x : E) : Mat := Q x*Q x
  let D (s : Fin m) (x : E) : Mat := K s x*Q x+Q x*K s x
  let a (x : E) := ∑ i, ∑ j, P x i j*T x i j
  let b (x : E) := ∑ i, ∑ j, P x i j*W x i j
  let c (x : E) := ∑ i, ∑ j, ∑ s, ∑ r, D s x i j*M x s r*H r x i j
  let n (x : E) := ∑ i, ∑ j, (Q x i j)^2
  have hP : EntryLp ⊤ P γ := hQ.mul hQ
  have hD (s : Fin m) : EntryLp 2 (D s) γ :=
    ((hK s).mul (r := 2) hQ).add (hQ.mul (r := 2) (hK s))
  have hat (i j : Fin m) : Integrable (fun x => P x i j*T x i j) γ :=
    memLp_one_iff_integrable.mp ((hT i j).mul (hP i j))
  have hbt (i j : Fin m) : Integrable (fun x => P x i j*W x i j) γ :=
    ((hW i j).mul (r := ⊤) (hP i j)).integrable (by simp)
  have hct (i j s r : Fin m) : Integrable (fun x => D s x i j*M x s r*H r x i j) γ :=
    ((hM s r).mul (r := 2) (hD s i j)).integrable_mul (hH r i j)
  have hnt (i j : Fin m) : Integrable (fun x => (Q x i j)^2) γ :=
    ((hQ i j).mono_exponent (p := 2) le_top).integrable_sq
  have ha : Integrable a γ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hat i j
  have hb : Integrable b γ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hbt i j
  have hc : Integrable c γ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => hct i j s r
  have hn : Integrable n γ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hnt i j
  have hlt (i j : Fin m) : Integrable
      (fun x => P x i j*(-(if i=j then 1 else 0)+W x i j+T x i j)) γ := by
    simp only [mul_add]
    exact (((hP i j).integrable (by simp)).mul_const _ |>.add (hbt i j)).add (hat i j)
  have hentries (i j : Fin m) :
      (∫ x, P x i j*(-(if i=j then 1 else 0)+W x i j+T x i j) ∂γ) =
      -∑ s, ∑ r, ∫ x, D s x i j*M x s r*H r x i j ∂γ :=
    entry_identity Q W T M H K hQ hM hW hT hH hK hQw hweak i j
  have hsum : (∫ x, ∑ i, ∑ j, P x i j*(-(if i=j then 1 else 0)+W x i j+T x i j) ∂γ) =
      -(∫ x, c x ∂γ) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hlt i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hlt _ j),hentries]
    simp only [c,Finset.sum_neg_distrib]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => hct i j s r)]
    simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun r _ => hct _ j s r),
      integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun r _ => hct _ _ s r),
      integral_finsetSum _ (fun r _ => hct _ _ _ r)]
  have heq : (∫ x, -n x+b x+a x ∂γ) = -(∫ x, c x ∂γ) := by
    rw [← hsum]
    apply integral_congr_ae
    filter_upwards [hQs] with x hx
    simp only [mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,a,b]
    congr 2
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact congrArg Neg.neg (square_trace_entries hx).symm
  have hb0 : 0 ≤ ∫ x, b x ∂γ := integral_nonneg_of_ae (by
    filter_upwards [hQs,hWp] with x hx hw
    exact square_curvature_nonneg hx hw)
  have hec : (fun x => (∑ i, ∑ j, (Q x*Q x) i j*T x i j) +
      ∑ r, ∑ s, M x r s*Matrix.trace ((K s x*Q x+Q x*K s x)*H r x)) =ᵐ[γ]
      (fun x => a x+c x) := by
    filter_upwards [hMs,ae_all_iff.mpr hHs] with x hx hh
    exact congrArg (fun y => a x+y) (flux_sum_eq (D := fun s => D s x) hx hh).symm
  rw [integral_congr_ae hec,integral_add ha hc]
  erw [integral_add (hn.neg.add hb) ha,integral_add hn.neg hb,integral_neg] at heq
  linarith

end Submission.Obl.Root.WeakMultiplier
