import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointAnalysis

/-!
# Bounds used in the conversion from covariant to coordinate jets

Eventual uniform bounds and integrable power bounds are stable under the finite
sums and bilinear operations that occur in differentiated connection formulas.
Time integration turns an integrable power bound for a jet's time derivative
into an eventual bound for that jet.
-/

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
namespace EndpointJet

variable {X : Type*} {F : Type*} [NormedAddCommGroup F]
  {G : Type*} [NormedAddCommGroup G] {T : ℝ} {K : Set X}

/-- Uniform boundedness near the finite endpoint, on the prescribed spatial set. -/
def Bounded (T : ℝ) (K : Set X) (f : ℝ → X → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖f t x‖ ≤ C

/-- A uniform power bound with an integrable exponent near the endpoint. -/
def PowerBound (T : ℝ) (K : Set X) (f : ℝ → X → F) : Prop :=
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖f t x‖ ≤ C * (T - t) ^ (α - 1)

lemma Bounded.of_le {f : ℝ → X → F} {g : ℝ → X → G} (hg : Bounded T K g)
    (h : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖f t x‖ ≤ ‖g t x‖) : Bounded T K f := by
  obtain ⟨C, hC, hg⟩ := hg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg, h] with t ht hle x hx
  exact (hle x hx).trans (ht x hx)

lemma PowerBound.of_le {f : ℝ → X → F} {g : ℝ → X → G} (hg : PowerBound T K g)
    (h : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖f t x‖ ≤ ‖g t x‖) : PowerBound T K f := by
  obtain ⟨C, α, hC, hα, hg⟩ := hg
  refine ⟨C, α, hC, hα, ?_⟩
  filter_upwards [hg, h] with t ht hle x hx
  exact (hle x hx).trans (ht x hx)

lemma Bounded.norm {f : ℝ → X → F} (hf : Bounded T K f) :
    Bounded T K (fun t x => ‖f t x‖) := by
  simpa only [Bounded, norm_norm] using hf

lemma PowerBound.norm {f : ℝ → X → F} (hf : PowerBound T K f) :
    PowerBound T K (fun t x => ‖f t x‖) := by
  simpa only [PowerBound, norm_norm] using hf

lemma Bounded.add {f g : ℝ → X → F} (hf : Bounded T K f) (hg : Bounded T K g) :
    Bounded T K (fun t x => f t x + g t x) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hf, hg] with t ht hu x hx
  exact (norm_add_le _ _).trans (add_le_add (ht x hx) (hu x hx))

lemma PowerBound.add {f g : ℝ → X → F} (hf : PowerBound T K f) (hg : PowerBound T K g) :
    PowerBound T K (fun t x => f t x + g t x) := by
  obtain ⟨C, α, hC, hα, hf⟩ := hf
  obtain ⟨D, β, hD, hβ, hg⟩ := hg
  refine ⟨C + D, min α β, add_nonneg hC hD, lt_min hα hβ, ?_⟩
  filter_upwards [hf, hg, Ioo_mem_nhdsLT (show T - 1 < T by linarith)] with t ht hu hr x hx
  have hr0 : 0 < T - t := sub_pos.mpr hr.2
  have hr1 : T - t ≤ 1 := by linarith [hr.1]
  have h1 : (T - t) ^ (α - 1) ≤ (T - t) ^ (min α β - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (sub_le_sub_right (min_le_left _ _) 1)
  have h2 : (T - t) ^ (β - 1) ≤ (T - t) ^ (min α β - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (sub_le_sub_right (min_le_right _ _) 1)
  calc
    ‖f t x + g t x‖ ≤ ‖f t x‖ + ‖g t x‖ := norm_add_le _ _
    _ ≤ C * (T - t) ^ (α - 1) + D * (T - t) ^ (β - 1) := add_le_add (ht x hx) (hu x hx)
    _ ≤ C * (T - t) ^ (min α β - 1) + D * (T - t) ^ (min α β - 1) := by gcongr
    _ = _ := by ring

lemma Bounded.zero : Bounded T K (fun _ _ => (0 : F)) :=
  ⟨0, le_rfl, Filter.Eventually.of_forall (by simp)⟩

lemma PowerBound.zero : PowerBound T K (fun _ _ => (0 : F)) :=
  ⟨0, 1, le_rfl, zero_lt_one, Filter.Eventually.of_forall (by simp)⟩

lemma Bounded.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → X → F)
    (hf : ∀ i ∈ s, Bounded T K (f i)) : Bounded T K (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bounded.zero (T := T) (K := K) (F := F))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma PowerBound.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → X → F)
    (hf : ∀ i ∈ s, PowerBound T K (f i)) : PowerBound T K (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PowerBound.zero (T := T) (K := K) (F := F))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma Bounded.const_mul {f : ℝ → X → ℝ} (hf : Bounded T K f) (c : ℝ) :
    Bounded T K (fun t x => c * f t x) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
  filter_upwards [hf] with t ht x hx
  simpa only [norm_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (ht x hx) (abs_nonneg c)

lemma PowerBound.const_mul {f : ℝ → X → ℝ} (hf : PowerBound T K f) (c : ℝ) :
    PowerBound T K (fun t x => c * f t x) := by
  obtain ⟨C, α, hC, hα, hf⟩ := hf
  refine ⟨|c| * C, α, mul_nonneg (abs_nonneg c) hC, hα, ?_⟩
  filter_upwards [hf] with t ht x hx
  simpa only [norm_mul, Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left (ht x hx) (abs_nonneg c)

lemma Bounded.mul {f g : ℝ → X → ℝ} (hf : Bounded T K f) (hg : Bounded T K g) :
    Bounded T K (fun t x => f t x * g t x) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  filter_upwards [hf, hg] with t ht hu x hx
  rw [norm_mul]
  exact mul_le_mul (ht x hx) (hu x hx) (norm_nonneg _) hC

lemma PowerBound.mul_bounded {f g : ℝ → X → ℝ} (hf : PowerBound T K f) (hg : Bounded T K g) :
    PowerBound T K (fun t x => f t x * g t x) := by
  obtain ⟨C, α, hC, hα, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, α, mul_nonneg hC hD, hα, ?_⟩
  filter_upwards [hf, hg, self_mem_nhdsWithin] with t ht hu hr x hx
  rw [norm_mul]
  have h := mul_le_mul (ht x hx) (hu x hx) (norm_nonneg _)
    (mul_nonneg hC (Real.rpow_nonneg (sub_pos.mpr hr).le _))
  simpa only [mul_right_comm] using h

section Time

variable [NormedSpace ℝ F] [TopologicalSpace X]

/-- Integrable uniform bounds for time derivatives give eventual boundedness on
a compact spatial set. The initial time may be chosen after the power estimate
starts, so no common time cutoff is required for different jets. -/
theorem bounded_of_time_derivative {f f' : ℝ → X → F} {a : ℝ} (ha : a < T)
    (hK : IsCompact K)
    (hc : ∀ t ∈ Ioo a T, ContinuousOn (f t) K)
    (hd : ∀ x ∈ K, ∀ t ∈ Ioo a T, HasDerivAt (fun s => f s x) (f' t x) t)
    (hf' : PowerBound T K f') : Bounded T K f := by
  obtain ⟨C, α, hC, hα, hb⟩ := hf'
  obtain ⟨b, hb, hbound⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha).mp hb
  let s := (b + T) / 2
  have hs : s ∈ Ioo b T := ⟨by dsimp [s]; linarith [hb.2], by dsimp [s]; linarith [hb.2]⟩
  have hsa : s ∈ Ioo a T := ⟨hb.1.trans_lt hs.1, hs.2⟩
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hc s hsa)
  refine ⟨|D| + C / α * (T - s) ^ α, add_nonneg (abs_nonneg _)
    (mul_nonneg (div_nonneg hC hα.le) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht x hx
  have hd' : ∀ u ∈ Ioo b T, HasDerivAt (fun t => f t x) (f' u x) u :=
    fun u hu => hd x hx u ⟨hb.1.trans_lt hu.1, hu.2⟩
  have h := norm_sub_le_sub_of_derivative_bound hd'
    (fun u hu => hasDerivAt_power_primitive hα hu.2)
    (fun u hu => hbound hu x hx) hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1.le
  have hnn : 0 ≤ C / α * (T - t) ^ α :=
    mul_nonneg (div_nonneg hC hα.le) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  calc
    ‖f t x‖ ≤ ‖f t x - f s x‖ + ‖f s x‖ := norm_le_norm_sub_add _ _
    _ ≤ (-(C / α) * (T - t) ^ α - -(C / α) * (T - s) ^ α) + |D| :=
      add_le_add h ((hD x hx).trans (le_abs_self D))
    _ ≤ |D| + C / α * (T - s) ^ α := by linarith

end Time

end EndpointJet
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
