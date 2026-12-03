import Submission.Obl.k4_critical_derivative_evaluation_lists.FiniteKeys
import Submission.Obl.k4_critical_derivative_evaluation_lists.ObserverAssembly
import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupCodes

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

/-- Reassemble the original scalar derivative lists for every true label and
its exact normalized fine observer. This step preserves the current law. -/
theorem horizontal_observer_derivative_lists
    {Y ι : Type*} [MeasurableSpace Y]
    (σ : Measure Y) (G : Set Y) (hG : ∀ᵐ e ∂σ, e ∈ G)
    (b : Y → Fin 6 → ℝ) (time : Y → ℝ) (occurs : ι → Y → Prop)
    (c : ι → Fin 5 → ℝ) (A : ι → Fin 4 → ℝ) (t₀ Z₀ : ι → ℝ)
    (D a δv δt H ξ K M J L : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hδv : 0 < δv) (hδt : 0 < δt)
    (hH : 0 < H) (hξ : 0 < ξ) (hK : 1 ≤ K) (hM : 1 ≤ M) (hJ : 1 ≤ J)
    (hDa : a ≤ J * D) (hL : 0 ≤ L)
    (hHξa : H * ξ ≤ a) (hξa : ξ ≤ a)
    (hHξt : H * ξ ≤ δt) (hξv : ξ ≤ δv)
    (hb : ∀ e ∈ G, ∀ i, |b e i| ≤ K)
    (ht : ∀ e ∈ G, |time e| ≤ 1)
    (hdef : ∀ e ∈ G, |b e 4 + b e 0| ≤ a)
    (hc3 : ∀ i, |c i 3| ≤ K) (hc4 : ∀ i, |c i 4| ≤ K)
    (hA : ∀ i (j : Fin 3), |A i j.succ| ≤ M)
    (hfit : ∀ i e, e ∈ G → occurs i e →
      |b e 1 + time e * b e 4 - c i 2 - time e * c i 3 -
        c i 4 * (b e 0 + time e * b e 3)| ≤ K * a)
    (hx : ∀ i e, e ∈ G → occurs i e →
      |b e 2 + time e * b e 5 -
        (A i 0 + A i 1 * time e + A i 2 * (b e 0 + time e * b e 3) +
          A i 3 * (b e 1 + time e * b e 4))| ≤ K * a)
    (oldLists : (ℤ × (Fin 2 → ℤ)) → ℤ → ℤ → Finset ℤ)
    (hlist : ∀ g u j, ((oldLists g u j).card : ℝ) ≤ L)
    (hmem : ∀ᵐ e ∂σ, ⌊b e 5 / a⌋ ∈ oldLists (coarseGroup D δv (b e))
      ⌊time e / δt⌋ ⌊(b e 2 + time e * b e 5) / a⌋) :
    ∃ lists : ι → (Fin 2 → ℤ) → ℤ → Finset ℤ,
      (∀ i q v, ((lists i q v).card : ℝ) ≤ (32 * K * M * J + 6) ^ 5 * L) ∧
      ∀ i, ∀ᵐ e ∂σ, occurs i e → ⌊b e 5 / a⌋ ∈
        lists i (normalizedPosition H (t₀ i) (Z₀ i) ξ (b e) (time e)) ⌊b e 3 / ξ⌋ := by
  classical
  let key : Y → Fin 5 → ℤ := fun e => coarseKey D a δv δt (b e) (time e)
  have hfinite := coarse_keys_finite b time G D a δv δt K hD ha hδv hδt hK hb ht
  let F := hfinite.toFinset
  have hF : ∀ e ∈ G, key e ∈ F := fun e he => hfinite.mem_toFinset.mpr ⟨e, he, rfl⟩
  let observation : ι → Y → ((Fin 2 → ℤ) × ℤ) := fun i e =>
    (normalizedPosition H (t₀ i) (Z₀ i) ξ (b e) (time e), ⌊b e 3 / ξ⌋)
  let old : (Fin 5 → ℤ) → Finset ℤ := fun q => oldLists (q 2, ![q 0, q 1]) (q 3) (q 4)
  have hcount (i : ι) (o : (Fin 2 → ℤ) × ℤ) :
      ((F.filter (fun q => ∃ e ∈ G, occurs i e ∧ observation i e = o ∧ key e = q)).card : ℝ) ≤
        (32 * K * M * J + 6) ^ 5 := by
    let E : Set Y := {e | e ∈ G ∧ occurs i e ∧ observation i e = o}
    apply coarse_key_count_on_horizontal_observer _ E b time (c i) (A i)
      D a δv δt H (t₀ i) (Z₀ i) ξ K M J o.1 o.2
      hD ha hδv hδt hH hξ hK hM hJ hDa hHξa hξa hHξt hξv (hc3 i) (hc4 i) (hA i)
    · intro q hq
      obtain ⟨e, heG, heocc, heobs, heq⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨e, ⟨heG, heocc, heobs⟩, heq⟩
    · exact fun e he => ht e he.1
    · exact fun e he => hb e he.1 0
    · exact fun e he => hb e he.1 3
    · exact fun e he => hfit i e he.1 he.2.1
    · exact fun e he => hx i e he.1 he.2.1
    · exact fun e he => hdef e he.1
    · intro e he
      exact congrArg Prod.fst he.2.2
    · intro e he
      exact congrArg Prod.snd he.2.2
  have hmem' : ∀ᵐ e ∂σ, ⌊b e 5 / a⌋ ∈ old (key e) := by
    filter_upwards [hmem] with e he
    exact he
  obtain ⟨lists, hcard, hsuccess⟩ := derivative_lists_from_compatible_keys σ G hG occurs
    observation key (fun e => ⌊b e 5 / a⌋) F hF old ((32 * K * M * J + 6) ^ 5) L hL
    (fun q => hlist _ _ _) hcount hmem'
  exact ⟨fun i q v => lists i (q, v), fun i q v => hcard i (q, v), hsuccess⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
