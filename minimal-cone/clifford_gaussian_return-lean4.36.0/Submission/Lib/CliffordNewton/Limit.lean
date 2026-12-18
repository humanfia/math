import Mathlib.Analysis.Calculus.SmoothSeries
import Submission.Lib.CliffordNewton.Symbol

/-! # Limits of approximate triangle solutions
Joint control of the increments gives unrestricted smoothness in all three coordinates.
-/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordSupport.Variational (ErrorBound)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordJets (JetTendsto)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNewton

def Sym (a : Family) := ∀ l r q, a (l,r,-q) = a (l,r,q)

def Margin (N : ℕ) (a : Family) (D : ℝ) : Prop :=
  ∀ l, (l = 0 ∨ ∃ k ≥ N, l = scale k) → ∀ r q, |q| ≤ r → r ≤ 1 →
    D < a (l,r,q) ∧ |q| * (a (l,r,q) + D)^2 < 1

theorem fits_of_margin {N : ℕ} {a b : Family} {D : ℝ}
    (h : Margin N a D) (hs : Sym b) (hd : ∀ z, |b z - a z| ≤ D)
    {l : ℝ} (hl : l = 0 ∨ ∃ k ≥ N, l = scale k) :
    Fits b (fun _ => (0 : ℝ)) l := by
  refine ⟨fun r q => ⟨hs _ _ _,rfl⟩,?_,?_⟩
  · intro r q hq hr
    have := (h l hl r q hq hr).1
    rw [norm_zero]
    linarith [(abs_le.mp (hd (l,r,q))).1]
  · intro r q hq hr
    obtain ⟨h₁,h₂⟩ := h l hl r q hq hr
    rw [norm_zero,add_zero]
    apply lt_of_le_of_lt _ h₂
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact pow_le_pow_left₀ (by linarith [(abs_le.mp (hd (l,r,q))).1])
      (by linarith [(abs_le.mp (hd (l,r,q))).2]) _

structure Rapid (a : ℕ → Family) (D : ℕ → ℕ → ℝ) : Prop where
  sm : ∀ n, ContDiff ℝ ∞ (a n)
  even : ∀ n, Sym (a n)
  summable : ∀ j, Summable (D j)
  bound : ∀ j n z, ‖iteratedFDeriv ℝ j (a (n+1) - a n) z‖ ≤ D j n

variable {a : ℕ → Family} {D : ℕ → ℕ → ℝ}

theorem Rapid.limit (h : Rapid a D) :
    ∃ b : Family, ContDiff ℝ ∞ b ∧ Sym b ∧ (∀ z, |b z - a 0 z| ≤ ∑' n, D 0 n) ∧
      ∀ z, JetTendsto 2 atTop a b (fun _ => z) z := by
  let d (n : ℕ) := a (n+1) - a n
  let f : Family := fun z => ∑' n, d n z
  have hs (n) : ContDiff ℝ ∞ (d n) := (h.sm _).sub (h.sm _)
  have hf : ContDiff ℝ ∞ f := contDiff_tsum (v := D) hs
    (fun j _ => h.summable j) (fun j n z _ => h.bound j n z)
  have hb := hf.add (h.sm 0)
  refine ⟨f + a 0,hb,?_,?_,fun z => ⟨Eventually.of_forall fun i => (h.sm i).contDiffAt,
    hb.contDiffAt,?_⟩⟩
  · intro l r q
    simp only [f,d,Pi.add_apply,Pi.sub_apply,h.even _ l r q]
  · intro z
    have bd (n) : ‖d n z‖ ≤ D 0 n := by
      simpa only [d,norm_iteratedFDeriv_zero] using h.bound 0 n z
    have sum := (h.summable 0).of_nonneg_of_le (fun _ => norm_nonneg _) bd
    rw [Pi.add_apply,add_sub_cancel_right,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm sum).trans (sum.tsum_le_tsum bd (h.summable 0))
  · intro j _
    have sum : Summable (fun i => iteratedFDeriv ℝ j (d i) z) :=
      .of_norm_bounded (h.summable j) (fun i => h.bound j i z)
    have sm (i) : ContDiffAt ℝ j (a i) z := ((h.sm i).of_le (by simp)).contDiffAt
    rw [iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt (sm _)]
    have lim : iteratedFDeriv ℝ j f z = ∑' i, iteratedFDeriv ℝ j (d i) z :=
      iteratedFDeriv_tsum_apply (v := D) hs (fun k _ => h.summable k)
        (fun k n x _ => h.bound k n x) (by simp) z
    rw [lim]
    refine (sum.hasSum.tendsto_sum_nat.add_const _).congr' (Eventually.of_forall fun n => ?_)
    dsimp only [d]
    simp_rw [iteratedFDeriv_sub_apply (sm _) (sm _)]
    rw [Finset.sum_range_sub (fun i => iteratedFDeriv ℝ j (a i) z),sub_add_cancel]

def Supported (N : ℕ) : Prop :=
  ∃ b : Family, Tube N b (fun _ => (0 : ℝ)) ∧
    ErrorBound (test (N := N) 0 b (fun _ => (0 : ℝ))) (fun _ => (0 : ℝ))

variable {N : ℕ}

def sample (i : Sample N) (a : Family) :=
  symbol (scale i.k,i.z) (jets a (scale i.k,i.z))

theorem supported {b : Family} (hs : ContDiff ℝ ∞ b) (he : Sym b) {a₀ : Family} {δ : ℝ}
    (hh : Margin N a₀ δ) (hd : ∀ z, |b z - a₀ z| ≤ δ)
    (hz : ∀ i : Sample N, sample i b = 0) : Supported N := by
  refine ⟨b,⟨hs,contDiff_const,fits_of_margin hh he hd (.inl rfl),
    fun k hk => fits_of_margin hh he hd (.inr ⟨k,hk,rfl⟩)⟩,?_⟩
  intro s x _
  have h (i : Sample N) : test 0 b (fun _ => (0 : ℝ)) i x = 0 := by
    delta test perturb
    simp only [map_zero,add_zero,pow_zero,one_mul]
    rw [← symbol_eq (slice_smooth hs (scale i.k))]
    exact hz i
  simp [h]

theorem Rapid.support (h : Rapid a D) (hm : Margin N (a 0) (∑' n, D 0 n))
    (hz : ∀ i : Sample N, Tendsto (fun n => sample i (a n)) atTop (𝓝 0)) : Supported N := by
  obtain ⟨b,hs,he,hd,hj⟩ := h.limit
  refine supported hs he hm hd fun i => ?_
  exact tendsto_nhds_unique
    (((symbol_continuous (scale i.k,i.z) i.pos.le).tendsto _).comp
      (jets_tendsto (hj (scale i.k,i.z)))) (hz i)

end Submission.Lib.CliffordNewton
