import Submission.Obl.hs304_as_polyhedral_refinement.Cochains
import Mathlib.Topology.Basic

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function

def LocallyZero {X : Type*} [TopologicalSpace X] {n : ℕ} (c : Cochain X n) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ v, (∀ i, v i ∈ U) → c v = 0

def IsExact {X : Type*} [TopologicalSpace X] {n : ℕ} (c : Cochain X (n + 1)) : Prop :=
  ∃ u : Cochain X n, LocallyZero (c - cob u)

/-- A cochain-contiguous pair of functions has the same local exactness property. -/
theorem exact_of_step {X Y : Type*} [TopologicalSpace X] {n : ℕ}
    (c : Cochain Y (n + 1)) (f g : X → Y)
    (hstep : ∀ x, ∃ (U : Set X) (V : Set Y), IsOpen U ∧ x ∈ U ∧
      MapsTo f U V ∧ MapsTo g U V ∧
        ∀ v, (∀ i, v i ∈ V) → cob c v = 0)
    (hex : IsExact (fun v => c (f ∘ v))) : IsExact (fun v => c (g ∘ v)) := by
  obtain ⟨u, hu⟩ := hex
  refine ⟨u + prism f g n c, fun x => ?_⟩
  obtain ⟨A, hAo, hxA, hA⟩ := hu x
  obtain ⟨B, V, hBo, hxB, hf, hg, hc⟩ := hstep x
  refine ⟨A ∩ B, hAo.inter hBo, ⟨hxA, hxB⟩, fun v hv => ?_⟩
  have hzero := prism_eq_zero_on f g (n + 1) (cob c) B V hf hg hc v (fun i => (hv i).2)
  have hi := cob_prism f g n c v
  have hprim := hA v (fun i => (hv i).1)
  rw [cob_add]
  simp only [Pi.add_apply, Pi.sub_apply] at hprim ⊢
  linarith

theorem exact_of_finite_chain {X Y : Type*} [TopologicalSpace X] {n : ℕ}
    (c : Cochain Y (n + 1)) (H : ℕ → X → Y) (k : ℕ)
    (hstep : ∀ j < k, ∀ x, ∃ (U : Set X) (V : Set Y), IsOpen U ∧ x ∈ U ∧
      MapsTo (H j) U V ∧ MapsTo (H (j + 1)) U V ∧
        ∀ v, (∀ i, v i ∈ V) → cob c v = 0)
    (hex : IsExact (fun v => c (H 0 ∘ v))) : IsExact (fun v => c (H k ∘ v)) := by
  induction k with
  | zero => exact hex
  | succ k ih =>
    exact exact_of_step c (H k) (H (k + 1)) (hstep k (by omega))
      (ih (fun j hj => hstep j (by omega)))

end Submission.Obl.hs304_as_polyhedral_refinement
