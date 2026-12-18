import Submission.Lib.CliffordElliptic.Jets
import Submission.Lib.CliffordRound

/-! Uniform Cartesian derivative estimates for the cutoff radial extension. -/
noncomputable section
open Set Filter CliffordGaussianReturn
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordSobolev.Angular
open scoped Topology ContDiff
namespace Submission.Obl.Clifford__roundDescent

variable {I A V ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem uj_add {f g : I → A → V} (hf : UJ univ n f) (hg : UJ univ n g) :
    UJ univ n (fun i => f i + g i) :=
  (hf.pair hg).linear (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V)

theorem uj_sum (s : Finset ι) {f : ι → I → A → V} (hf : ∀ j, UJ univ n (f j)) :
    UJ univ n (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact UJ.param _ _ (p := fun _ : I => (0 : V)) isCompact_singleton (fun _ => rfl)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact uj_add (hf j) ih

variable [Fintype ι] [DecidableEq ι]

theorem uj_grad {u : I → E ι → ℝ} (h : ∀ j, UJ univ n (fun i => part j (u i))) :
    UJ univ n (fun i => fderiv ℝ (u i)) := by
  let P (j : ι) := ContinuousLinearMap.smulRightL ℝ (E ι) ℝ (ContinuousLinearMap.proj j)
  have hp : (fun i => fderiv ℝ (u i)) =
      fun i => ∑ j, fun x => P j (part j (u i) x) := by
    funext i x
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ j, v j • basisDir j := by
      ext b
      simp [basisDir,axis,Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum,Finset.sum_apply,sum_apply]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [hp]
  exact uj_sum (f := fun j i x => P j (part j (u i) x)) _ (fun j => (h j).linear (P j))

theorem annulus {u : I → E ι → ℝ} {c : E ι → ℝ}
    (hc : Weight c) (hu : ∀ i, smooth (u i))
    (hb : ∀ i, ∀ L : List (ι × ι), L.length ≤ n → ∀ x, dot x x = 1 → |word L (u i) x| ≤ 1) :
    UJ univ n (fun i => extend c (u i)) := by
  induction n generalizing u c with
  | zero =>
    obtain ⟨C,hC⟩ := hc.support.exists_bound_of_continuous hc.diff.continuous
    refine ⟨fun i _ _ => (hc.extend (hu i)).diff.contDiffAt,fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    refine ⟨max C 0,le_max_right _ _,fun i x _ => ?_⟩
    simp only [norm_iteratedFDeriv_zero,Pi.one_apply,mul_one]
    by_cases hx : x ∈ band ι
    · have he : |u i (proj x)| ≤ 1 := hb i [] le_rfl _ (proj_mem (zero_lt_one.trans_le hx.1))
      rw [extend,norm_mul,Real.norm_eq_abs (u i _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans ((hC x).trans (le_max_left _ _))
    · rw [((hc.extend (hu i)).off x hx).eq_of_nhds,Pi.zero_apply,norm_zero]
      exact le_max_right _ _
  | succ n ih =>
    have h (i) (L : List (ι × ι)) (hL : L.length ≤ n) := hb i L (Nat.le_succ_of_le hL)
    have hlow := ih hc hu h
    have hrot (j : ι × ι) (i) (L : List (ι × ι)) (hL : L.length ≤ n) :
        ∀ x, dot x x = 1 → |word L (rot j (u i)) x| ≤ 1 := by
      rw [← word_snoc]
      exact hb i _ (by simpa using hL)
    have hp (j) : UJ univ n (fun i => part j (extend c (u i))) := by
      simp_rw [part_extend hc (hu _) j]
      exact uj_add (ih (hc.part j) hu h)
        (uj_sum (f := fun b i => extend (coeff c b) (rot (b,j) (u i))) _
          (fun b => ih (hc.coeff b) (fun i => (hu i).rot _) (hrot (b,j))))
    have hd := uj_grad hp
    refine ⟨hlow.sm, fun j hj => ?_⟩
    cases j with
    | zero => exact hlow.bd 0 (Nat.zero_le _)
    | succ j =>
      obtain ⟨C,hC,hb'⟩ := hd.bd j (by omega)
      exact ⟨C,hC,fun i x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hb' i x hx⟩

end Submission.Obl.Clifford__roundDescent
