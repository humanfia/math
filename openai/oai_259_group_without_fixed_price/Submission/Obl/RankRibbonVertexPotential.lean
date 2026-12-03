import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonVertexPotential.PortPotential

set_option autoImplicit false

theorem Submission.RankRibbonVertexPotential : ∀ (K d E:ℕ) (G:Type) (_:Group G) (q:Fin d → Option (Fin K)) (p:Option (Fin K) → List (Fin d)) (z:Fin d → G) (ρ α:Equiv.Perm (Fin d)), (∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) → (∀ i,α (α i) = i) → (∀ i,α i ≠ i) → (∀ i,z (α i) = (z i)⁻¹) → (d = 2 * E ∧ K + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i)))) → (∀ v,((p v).map z).prod = 1) → ∃ t:Fin d → G,(∀ i,t (ρ i) = t i * z i) ∧ (∀ i,t (α i) = t i * z i) := by
  intro K d E G inst q p z ρ α hp hα hn hz hplan hv
  exact Submission.Obl.RankRibbonVertexPotential.corner_transport_from_ports
    K d E G q p z ρ α hp hα hn hz hplan hv
