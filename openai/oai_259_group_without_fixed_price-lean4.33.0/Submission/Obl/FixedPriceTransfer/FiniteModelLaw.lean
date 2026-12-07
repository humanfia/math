import Submission.Obl.FixedPriceTransfer.AverageBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Set.Card.Arithmetic

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {G V Ω : Type*} [Group G] [MeasurableSpace Ω]

/-- The name seen from a vertex of an exact finite left permutation action,
using the corresponding right action. -/
def modelName (σ : G →* Equiv.Perm V) (v : V) (z : V → Ω) (g : G) : Ω :=
  z (σ g⁻¹ v)

theorem measurable_modelName (σ : G →* Equiv.Perm V) (v : V) :
    Measurable (modelName (Ω := Ω) σ v) := by
  exact measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

/-- Exactness of the finite action gives exact equivariance of names. -/
theorem modelName_equivariant (σ : G →* Equiv.Perm V) (v : V) (z : V → Ω)
    (q g : G) :
    modelName σ (σ q⁻¹ v) z g = modelName σ v z (q * g) := by
  simp [modelName, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- At a source where the coordinates do not collide, the finite name has the
same distribution on those coordinates as the Bernoulli product. -/
theorem modelName_cylinder_law (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : G →* Equiv.Perm V) (v : V) (F : Finset G)
    (hinj : Function.Injective (fun g : F => σ (g : G)⁻¹ v))
    {T : Set (F → Ω)} (hT : MeasurableSet T) :
    (Measure.infinitePi (fun _ : V => P))
        (modelName σ v ⁻¹' cylinder F T) =
      (Measure.infinitePi (fun _ : G => P)) (cylinder F T) := by
  rw [Measure.infinitePi_cylinder _ hT]
  change (Measure.infinitePi (fun _ : V => P))
    ((fun (z : V → Ω) (g : F) => z (σ (g : G)⁻¹ v)) ⁻¹' T) = _
  rw [← Measure.map_apply (by fun_prop) hT,
    Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]

/-- Sources with a collision among a finite family of coordinates. -/
def collisionSources (σ : G →* Equiv.Perm V) (F : Finset G) : Set V :=
  {v | ¬ Function.Injective (fun g : F => σ (g : G)⁻¹ v)}

/-- A coordinate collision forces a fixed point of a nonidentity group element. -/
theorem collisionSources_subset_fixed (σ : G →* Equiv.Perm V) (F : Finset G) :
    collisionSources σ F ⊆ ⋃ (g : F) (h : F),
      {v | (h : G) ≠ g ∧ σ ((h : G) * (g : G)⁻¹) v = v} := by
  intro v hv
  classical
  obtain ⟨g, h, heq, hne⟩ := Function.not_injective_iff.mp hv
  refine Set.mem_iUnion.2 ⟨g, Set.mem_iUnion.2 ⟨h, ?_⟩⟩
  refine ⟨fun hh => hne (Subtype.ext hh.symm), ?_⟩
  change σ ((h : G) * (g : G)⁻¹) v = v
  rw [map_mul, Equiv.Perm.mul_apply, heq]
  rw [← Equiv.Perm.mul_apply, ← map_mul]
  simp

/-- The collision fraction vanishes in an asymptotically free sequence of exact models. -/
theorem tendsto_collision_fraction_zero (n : ℕ → ℕ)
    (σ : (k : ℕ) → G →* Equiv.Perm (Fin (n k)))
    (hfree : ∀ g : G, g ≠ 1 → Tendsto
      (fun k => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
      atTop (nhds 0)) (F : Finset G) :
    Tendsto (fun k => (Set.ncard (collisionSources (σ k) F) : ℝ) / (n k : ℝ))
      atTop (nhds 0) := by
  classical
  let bad (k : ℕ) (g h : F) : Set (Fin (n k)) :=
    {v | (h : G) ≠ g ∧ σ k ((h : G) * (g : G)⁻¹) v = v}
  have hlim (g h : F) : Tendsto
      (fun k => (Set.ncard (bad k g h) : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
    by_cases hgh : h = g
    · subst h
      simp [bad]
    · have hword : (h : G) * (g : G)⁻¹ ≠ 1 := by
        intro heq
        exact hgh (Subtype.ext (mul_inv_eq_one.mp heq))
      simpa [bad, hgh] using hfree ((h : G) * (g : G)⁻¹) hword
  have hsum : Tendsto
      (fun k => ∑ g : F, ∑ h : F, (Set.ncard (bad k g h) : ℝ) / (n k : ℝ))
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun g _ =>
      tendsto_finsetSum Finset.univ (fun h _ => hlim g h))
  apply squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hsum
  intro k
  have hcard : (collisionSources (σ k) F).ncard ≤ ∑ g : F, ∑ h : F, (bad k g h).ncard := by
    calc
      _ ≤ (⋃ (g : F) (h : F), bad k g h).ncard :=
        Set.ncard_le_ncard (collisionSources_subset_fixed (σ k) F)
      _ ≤ ∑ g : F, (⋃ h : F, bad k g h).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ _ := Finset.sum_le_sum fun g _ => Set.ncard_iUnion_le_of_fintype _
  have hcast : (Set.ncard (collisionSources (σ k) F) : ℝ) ≤
      ∑ g : F, ∑ h : F, (Set.ncard (bad k g h) : ℝ) := by
    exact_mod_cast hcard
  simpa only [Finset.sum_div] using div_le_div_of_nonneg_right hcast (Nat.cast_nonneg (n k))

/-- The averaged local law, with the collision proportion as an explicit error bound. -/
theorem modelName_average_cylinder_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (σ : G →* Equiv.Perm (Fin n)) (F : Finset G)
    {T : Set (F → Ω)} (hT : MeasurableSet T) (hn : 0 < n) :
    |(∑ v : Fin n, (Measure.infinitePi (fun _ : Fin n => P)).real
        (modelName σ v ⁻¹' cylinder F T)) / (n : ℝ) -
      (Measure.infinitePi (fun _ : G => P)).real (cylinder F T)| ≤
      (Set.ncard (collisionSources σ F) : ℝ) / (n : ℝ) := by
  classical
  let B : Finset (Fin n) := (collisionSources σ F).toFinset
  have hgood (v : Fin n) (hv : v ∉ B) :
      (Measure.infinitePi (fun _ : Fin n => P)).real
          (modelName σ v ⁻¹' cylinder F T) =
        (Measure.infinitePi (fun _ : G => P)).real (cylinder F T) := by
    have hinj : Function.Injective (fun g : F => σ (g : G)⁻¹ v) := by
      by_contra hnot
      exact hv (Set.mem_toFinset.mpr hnot)
    exact congrArg ENNReal.toReal (modelName_cylinder_law P σ v F hinj hT)
  simpa [B, Set.ncard_eq_toFinset_card'] using abs_average_sub_le
    (fun v => (Measure.infinitePi (fun _ : Fin n => P)).real
      (modelName σ v ⁻¹' cylinder F T))
    ((Measure.infinitePi (fun _ : G => P)).real (cylinder F T)) B
    (fun v => ⟨measureReal_nonneg, measureReal_le_one⟩)
    ⟨measureReal_nonneg, measureReal_le_one⟩ hgood hn

/-- Cylinder frequencies converge in expectation for any asymptotically free exact models. -/
theorem tendsto_modelName_average_cylinder (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ → ℕ) (σ : (k : ℕ) → G →* Equiv.Perm (Fin (n k)))
    (hn : ∀ k, 0 < n k)
    (hfree : ∀ g : G, g ≠ 1 → Tendsto
      (fun k => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
      atTop (nhds 0)) (F : Finset G) {T : Set (F → Ω)} (hT : MeasurableSet T) :
    Tendsto (fun k => (∑ v : Fin (n k), (Measure.infinitePi (fun _ : Fin (n k) => P)).real
      (modelName (σ k) v ⁻¹' cylinder F T)) / (n k : ℝ))
      atTop (nhds ((Measure.infinitePi (fun _ : G => P)).real (cylinder F T))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) ?_ (tendsto_collision_fraction_zero n σ hfree F)
  intro k
  simpa only [Real.norm_eq_abs] using modelName_average_cylinder_bound P (σ k) F hT (hn k)

/-- The local law in a form independent of the chosen cylinder representation. -/
theorem tendsto_modelName_average_measurableCylinder (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ → ℕ) (σ : (k : ℕ) → G →* Equiv.Perm (Fin (n k)))
    (hn : ∀ k, 0 < n k)
    (hfree : ∀ g : G, g ≠ 1 → Tendsto
      (fun k => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
      atTop (nhds 0)) {E : Set (G → Ω)}
    (hE : E ∈ measurableCylinders (fun _ : G => Ω)) :
    Tendsto (fun k => (∑ v : Fin (n k), (Measure.infinitePi (fun _ : Fin (n k) => P)).real
      (modelName (σ k) v ⁻¹' E)) / (n k : ℝ))
      atTop (nhds ((Measure.infinitePi (fun _ : G => P)).real E)) := by
  obtain ⟨F, T, hT, rfl⟩ := (mem_measurableCylinders E).1 hE
  exact tendsto_modelName_average_cylinder P n σ hn hfree F hT

end Submission.Obl.FixedPriceTransfer
