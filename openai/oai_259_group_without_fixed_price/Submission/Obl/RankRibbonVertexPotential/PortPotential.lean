import Submission.Obl.RankRibbonVertexPotential.SphericalPotential
import Submission.Obl.RankBigonMatching.Local
import Submission.Obl.RankMarkedCut.Cycles

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

open Submission.Lib.PermutationPotentials
open Submission.Obl.RankBigonMatching

noncomputable section

variable {D V H : Type*} [Fintype D] [DecidableEq D] [Fintype V] [Group H]

/-- The nonempty fiber port lists identify the rotation cycles with the vertices. -/
theorem cycleCount_eq_card_vertices (q : D → V) (p : V → List D) (ρ : Equiv.Perm D)
    (hp : PortSystem q p ρ) : cycleCount ρ = Fintype.card V := by
  let f : Quotient (Equiv.Perm.SameCycle.setoid ρ) → V := Quotient.lift q (by
    intro a b hab
    obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
    exact (hp.source_pow a k).symm)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b =>
          change q a = q b at hab
          have ha : a ∈ p (q a) := (hp.mem_iff _ _).mpr rfl
          have hb : b ∈ p (q a) := (hp.mem_iff _ _).mpr hab.symm
          obtain ⟨k, _, hk⟩ := (hp.cycle (q a)).exists_pow_eq ha hb
          apply Quotient.sound
          exact ⟨(k : ℕ), by simpa only [zpow_natCast] using hk⟩
    · intro v
      have hlen := (hp.cycle v).positive
      obtain ⟨i, hi⟩ : ∃ i, i ∈ p v := by
        cases he : p v with
        | nil => simp [he] at hlen
        | cons i P => exact ⟨i, by simp⟩
      refine ⟨Quotient.mk _ i, ?_⟩
      exact (hp.mem_iff v i).mp hi
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (show Nat.card V = Fintype.card V from Nat.card_eq_fintype_card)

/-- A null port word is null at every starting dart of its complete rotation orbit. -/
theorem vertex_orbit_products (q : D → V) (p : V → List D) (ρ : Equiv.Perm D)
    (hp : PortSystem q p ρ) (z : D → H) (hv : ∀ v, ((p v).map z).prod = 1) :
    ∀ i, orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1 := by
  intro i
  have hi : i ∈ p (q i) := (hp.mem_iff _ _).mpr rfl
  rw [(hp.cycle (q i)).minimalPeriod_eq_length hi]
  obtain ⟨k, _, hk⟩ := Submission.Obl.RankMarkedCut.orbit_eq_rotate
    (p (q i)) ρ (hp.cycle (q i)).rotate_one hi
  have he : orbitProduct ρ z i (p (q i)).length =
      (((p (q i)).rotate k).map z).prod := by
    simpa only [orbitProduct, Submission.Obl.RankMarkedCut.orbit, List.map_map,
      Function.comp_def] using congrArg (fun L : List D => (L.map z).prod) hk
  rw [he, List.map_rotate]
  exact List.prod_rotate_eq_one_of_prod_eq_one (hv (q i)) k

/-- The raw port-data form used by the frozen vertex-potential obligation. -/
theorem corner_transport_from_ports (K d E : ℕ) (G : Type) [Group G]
    (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d))
    (z : Fin d → G) (ρ α : Equiv.Perm (Fin d))
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧
      ∀ i, i ∈ p v ↔ q i = v)
    (hα : ∀ i, α (α i) = i) (hn : ∀ i, α i ≠ i)
    (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hplan : d = 2 * E ∧ K + 1 + cycleCount (α * ρ) = E + 2 * componentCount α ρ)
    (hv : ∀ v, ((p v).map z).prod = 1) :
    ∃ t : Fin d → G, (∀ i, t (ρ i) = t i * z i) ∧
      ∀ i, t (α i) = t i * z i := by
  classical
  have hports : PortSystem q p ρ :=
    ⟨fun v => ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩, fun v => (hp v).2.2.2⟩
  have hc : cycleCount ρ = K + 1 := by
    simpa using cycleCount_eq_card_vertices q p ρ hports
  have hs : α.support.card = d := by
    have he : α.support = Finset.univ := by ext i; simp [hn]
    rw [he]
    simp
  have hplan' : 2 * cycleCount ρ + 2 * cycleCount (α * ρ) =
      α.support.card + 4 * componentCount α ρ := by
    omega
  obtain ⟨t, ht⟩ := exists_corner_transport_of_euler α ρ z hα hz
    (fun i hi => (hn i hi).elim) (vertex_orbit_products q p ρ hports z hv) hplan'
  exact ⟨t, fun i => (ht i).1, fun i => (ht i).2.symm.trans (ht i).1⟩

end
end Submission.Obl.RankRibbonVertexPotential
