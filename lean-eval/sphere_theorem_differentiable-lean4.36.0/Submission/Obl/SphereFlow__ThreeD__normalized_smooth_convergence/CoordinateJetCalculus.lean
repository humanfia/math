import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointJetBounds

/-!
# Coordinate derivative bounds from a covariant derivative hierarchy

The product estimates here use Mathlib's higher-order bilinear Leibniz bound.
They allow different positive decay exponents at every derivative order.
-/

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
namespace EndpointJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {T : ℝ} {K U : Set E}

/-- The higher-order bilinear Leibniz estimate on an open coordinate domain. -/
lemma norm_iteratedFDeriv_bilinear_on (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖ := by
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hx
    (n := m) (by simp)
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

/-- Bounded jets remain bounded under a fixed bilinear operation. -/
theorem Bounded.bilinear_jets (B : F →L[ℝ] G →L[ℝ] H)
    {f : ℝ → E → F} {g : ℝ → E → G} (hU : IsOpen U) (hKU : K ⊆ U)
    (hfc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) U)
    (hgc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (g t) U) (m : ℕ)
    (hf : ∀ i ≤ m, Bounded T K (fun t x => iteratedFDeriv ℝ i (f t) x))
    (hg : ∀ i ≤ m, Bounded T K (fun t x => iteratedFDeriv ℝ i (g t) x)) :
    Bounded T K (fun t x => iteratedFDeriv ℝ m (fun y => B (f t y) (g t y)) x) := by
  have hs : Bounded T K (fun t x =>
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (m - i) (g t) x‖) := by
    apply Bounded.sum
    intro i hi
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simpa only [mul_assoc] using
      ((hf i hi').norm.mul (hg (m - i) (Nat.sub_le _ _)).norm).const_mul (m.choose i : ℝ)
  apply (hs.const_mul ‖B‖).of_le
  filter_upwards [hfc, hgc] with t hft hgt x hx
  have hn : 0 ≤ ‖B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (m - i) (g t) x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact norm_iteratedFDeriv_bilinear_on B hU hft hgt (hKU hx) m

/-- A bilinear operation combining bounded jets and integrably decaying jets
preserves the latter property. -/
theorem PowerBound.bilinear_jets (B : F →L[ℝ] G →L[ℝ] H)
    {f : ℝ → E → F} {g : ℝ → E → G} (hU : IsOpen U) (hKU : K ⊆ U)
    (hfc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) U)
    (hgc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (g t) U) (m : ℕ)
    (hf : ∀ i ≤ m, Bounded T K (fun t x => iteratedFDeriv ℝ i (f t) x))
    (hg : ∀ i ≤ m, PowerBound T K (fun t x => iteratedFDeriv ℝ i (g t) x)) :
    PowerBound T K (fun t x => iteratedFDeriv ℝ m (fun y => B (f t y) (g t y)) x) := by
  have hs : PowerBound T K (fun t x =>
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (m - i) (g t) x‖) := by
    apply PowerBound.sum
    intro i hi
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h := ((hg (m - i) (Nat.sub_le _ _)).norm.mul_bounded
      (hf i hi').norm).const_mul (m.choose i : ℝ)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  apply (hs.const_mul ‖B‖).of_le
  filter_upwards [hfc, hgc] with t hft hgt x hx
  have hn : 0 ≤ ‖B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (m - i) (g t) x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact norm_iteratedFDeriv_bilinear_on B hU hft hgt (hKU hx) m

/-- A fixed continuous linear map preserves integrable bounds on jets. -/
theorem PowerBound.linear_jets (L : F →L[ℝ] G) {f : ℝ → E → F}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hfc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) U) (m : ℕ)
    (hf : PowerBound T K (fun t x => iteratedFDeriv ℝ m (f t) x)) :
    PowerBound T K (fun t x => iteratedFDeriv ℝ m (fun y => L (f t y)) x) := by
  apply (hf.norm.const_mul ‖L‖).of_le
  filter_upwards [hfc] with t hft x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact L.norm_iteratedFDeriv_comp_left (hft.contDiffAt (hU.mem_nhds (hKU hx))) (by simp)

/-- Addition preserves integrable bounds on jets. -/
theorem PowerBound.add_jets {f g : ℝ → E → F}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hfc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) U)
    (hgc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (g t) U) (m : ℕ)
    (hf : PowerBound T K (fun t x => iteratedFDeriv ℝ m (f t) x))
    (hg : PowerBound T K (fun t x => iteratedFDeriv ℝ m (g t) x)) :
    PowerBound T K (fun t x => iteratedFDeriv ℝ m (fun y => f t y + g t y) x) := by
  apply (hf.add hg).of_le
  filter_upwards [hfc, hgc] with t hft hgt x hx
  change ‖iteratedFDeriv ℝ m (f t + g t) x‖ ≤ _
  rw [iteratedFDeriv_add_apply
    ((hft.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by simp))
    ((hgt.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by simp))]

/-- A spatial first-order system bounds all coordinate jets of its solution
from bounds on the coefficient jets and on the solution itself. This is the
form of metric compatibility used after controlling the connection. -/
theorem bounded_jets_of_bilinear_first_derivative
    (B : F →L[ℝ] G →L[ℝ] (E →L[ℝ] G))
    (A : ℝ → E → F) (g : ℝ → E → G) (hU : IsOpen U) (hKU : K ⊆ U)
    (hAc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (A t) U)
    (hgc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (g t) U)
    (hd : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ U, fderiv ℝ (g t) x = B (A t x) (g t x))
    (hA : ∀ m : ℕ, Bounded T K (fun t x => iteratedFDeriv ℝ m (A t) x))
    (hg : Bounded T K g) :
    ∀ m : ℕ, Bounded T K (fun t x => iteratedFDeriv ℝ m (g t) x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa only [Bounded, norm_iteratedFDeriv_zero] using hg
    | succ n =>
      have hp := Bounded.bilinear_jets B hU hKU hAc hgc n
        (fun i _ => hA i) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      apply hp.of_le
      filter_upwards [hd] with t hdt x hx
      have he : fderiv ℝ (g t) =ᶠ[𝓝 x] (fun y => B (A t y) (g t y)) :=
        by
        filter_upwards [hU.mem_nhds (hKU hx)] with y hy
        exact hdt y hy
      have hjet := (he.iteratedFDeriv ℝ n).self_of_nhds
      rw [← norm_iteratedFDeriv_fderiv, hjet]

/-- Integration and the covariant-derivative recurrence control every fixed-chart
connection jet. The values `q k` represent covariant derivatives of the connection's
time derivative. Their coordinate derivatives acquire only lower-order connection
jets, making the induction triangular. -/
theorem bounded_connection_jets_of_covariant_time_derivative
    {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
    (L : ∀ k, V (k + 1) →L[ℝ] (E →L[ℝ] V k))
    (B : ∀ k, V 0 →L[ℝ] V k →L[ℝ] (E →L[ℝ] V k))
    (Γ : ℝ → E → V 0) (q : ∀ k, ℝ → E → V k)
    {a : ℝ} (ha : a < T) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΓc : ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (Γ t) U)
    (hqc : ∀ k, ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (q k t) U)
    (hqt : ∀ m : ℕ, ∀ x ∈ K, ∀ t ∈ Ioo a T,
      HasDerivAt (fun s => iteratedFDeriv ℝ m (Γ s) x)
        (iteratedFDeriv ℝ m (q 0 t) x) t)
    (hqd : ∀ k, ∀ t ∈ Ioo a T, ∀ x ∈ U,
      fderiv ℝ (q k t) x = L k (q (k + 1) t x) + B k (Γ t x) (q k t x))
    (hq : ∀ k, PowerBound T K (q k)) :
    ∀ m : ℕ,
      Bounded T K (fun t x => iteratedFDeriv ℝ m (Γ t) x) ∧
      ∀ k, PowerBound T K (fun t x => iteratedFDeriv ℝ m (q k t) x) := by
  have hΓe : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (Γ t) U := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact hΓc t ht
  have hqe (k : ℕ) : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (q k t) U := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact hqc k t ht
  have hΓcont (m : ℕ) (t : ℝ) (ht : t ∈ Ioo a T) :
      ContinuousOn (fun x => iteratedFDeriv ℝ m (Γ t) x) K := by
    intro x hx
    exact (((hΓc t ht).contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hp : ∀ k, PowerBound T K (fun t x => iteratedFDeriv ℝ m (q k t) x) := by
      cases m with
      | zero => simpa only [PowerBound, norm_iteratedFDeriv_zero] using hq
      | succ n =>
        intro k
        have hlin := PowerBound.linear_jets (L k) hU hKU (hqe (k + 1)) n
          ((ih n (Nat.lt_succ_self n)).2 (k + 1))
        have hbil := PowerBound.bilinear_jets (B k) hU hKU hΓe (hqe k) n
          (fun i hi => (ih i (Nat.lt_succ_of_le hi)).1)
          (fun i hi => (ih i (Nat.lt_succ_of_le hi)).2 k)
        have hsum := PowerBound.add_jets hU hKU
          ((hqe (k + 1)).mono fun t ht => (L k).contDiff.comp_contDiffOn ht)
          (hΓe.and (hqe k) |>.mono fun t ht =>
            ((B k).contDiff.comp_contDiffOn ht.1).clm_apply ht.2) n hlin hbil
        apply hsum.of_le
        filter_upwards [Ioo_mem_nhdsLT ha] with t ht x hx
        have he : fderiv ℝ (q k t) =ᶠ[𝓝 x]
            (fun y => L k (q (k + 1) t y) + B k (Γ t y) (q k t y)) := by
          filter_upwards [hU.mem_nhds (hKU hx)] with y hy
          exact hqd k t ht y hy
        have hjet := (he.iteratedFDeriv ℝ n).self_of_nhds
        rw [← norm_iteratedFDeriv_fderiv, hjet]
        exact le_rfl
    exact ⟨bounded_of_time_derivative ha hK (hΓcont m) (hqt m) (hp 0), hp⟩

/-- A fixed smooth function has bounded jets on a compact subset of its open domain. -/
theorem Bounded.constant_jets {f : E → F} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    Bounded T K (fun _ x => iteratedFDeriv ℝ m f x) := by
  have hc : ContinuousOn (fun x => iteratedFDeriv ℝ m f x) K := by
    intro x hx
    exact ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨|C|, abs_nonneg C, Filter.Eventually.of_forall
    (fun _ x hx => (hC x hx).trans (le_abs_self C))⟩

set_option maxHeartbeats 400000 in
/-- Uniform metric-coefficient jets give uniform jets of pairings with fixed
smooth coordinate vector fields. -/
theorem Bounded.pairing_jets
    {g : ℝ → E → (F →L[ℝ] G →L[ℝ] H)} {X : E → F} {Y : E → G}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hgc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (g t) U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hg : ∀ m : ℕ, Bounded T K (fun t x => iteratedFDeriv ℝ m (g t) x)) :
    ∀ m : ℕ, Bounded T K (fun t x => iteratedFDeriv ℝ m
      (fun y => g t y (X y) (Y y)) x) := by
  have hXb (m : ℕ) : Bounded T K (fun _ x => iteratedFDeriv ℝ m X x) :=
    Bounded.constant_jets (T := T) hU hK hKU hX m
  have hYb (m : ℕ) : Bounded T K (fun _ x => iteratedFDeriv ℝ m Y x) :=
    Bounded.constant_jets (T := T) hU hK hKU hY m
  have h1 (m : ℕ) : Bounded T K (fun t x => iteratedFDeriv ℝ m
      (fun y => g t y (X y)) x) := by
    have hb := Bounded.bilinear_jets (f := g) (g := fun _ => X)
      (ContinuousLinearMap.id ℝ (F →L[ℝ] G →L[ℝ] H)) hU hKU
      hgc (Filter.Eventually.of_forall (fun _ => hX)) m
      (fun i _ => hg i) (fun i _ => hXb i)
    simpa only [ContinuousLinearMap.id_apply] using hb
  intro m
  have hb := Bounded.bilinear_jets (f := fun t y => g t y (X y)) (g := fun _ => Y)
    (ContinuousLinearMap.id ℝ (G →L[ℝ] H)) hU hKU
    (hgc.mono fun t ht => ht.clm_apply hX) (Filter.Eventually.of_forall (fun _ => hY)) m
    (fun i _ => h1 i) (fun i _ => hYb i)
  simpa only [ContinuousLinearMap.id_apply] using hb

end EndpointJet
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
