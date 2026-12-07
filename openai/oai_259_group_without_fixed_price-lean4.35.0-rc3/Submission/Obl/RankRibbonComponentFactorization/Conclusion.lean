import Submission.Obl.RankRibbonComponentFactorization.Recursion
import Submission.Obl.RankRibbonComponentFactorization.Gauge
import Submission.Obl.RankRibbonComponentFactorization.PortBridge

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

open Submission.Obl.RankBigonMatching

variable {D V : Type*}

/-- The named port lists enumerate exactly the vertex-cycle quotient. -/
theorem card_port_cycles [Finite D] (ρ : Equiv.Perm D) (q : D → V) (p : V → List D)
    (hp : ∀ v, PortCycle ρ (p v)) (hmem : ∀ v i, i ∈ p v ↔ q i = v) :
    Nat.card (Cycles ρ) = Nat.card V := by
  let t : Cycles ρ → V := Quotient.lift q
    (fun i j hs => (portLabel_eq_iff_sameCycle ρ q p hp hmem i j).mpr hs)
  apply Nat.card_congr
  apply Equiv.ofBijective t
  constructor
  · intro a b heq
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        exact (portLabel_eq_iff_sameCycle ρ q p hp hmem a b).mp heq
  · intro v
    have hpos := (hp v).positive
    cases he : p v with
    | nil => simp [he] at hpos
    | cons i P =>
      refine ⟨Quotient.mk _ i, ?_⟩
      change q i = v
      exact (hmem v i).mp (by simp [he])

/-- The inverse-labelled factorization with the vertex names from the frozen encoding. -/
theorem plain_port_factorization (N d E : ℕ) (H : Type*) [Group H]
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (ρ α : Equiv.Perm (Fin d)) (a : Fin d → H)
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧
      ∀ i, i ∈ p v ↔ q i = v)
    (hinv : ∀ i, α (α i) = i) (hfree : ∀ i, α i ≠ i)
    (hz : ∀ i, a (α i) = (a i)⁻¹) (hd : d = 2 * E)
    (heuler : N + 1 + Nat.card (Cycles (α * ρ)) = E + 2 * Nat.card (Components α ρ))
    (o : Fin d) (ho : q o = none) :
    ∃ T : List (H × Fin N), (T.map Prod.snd).Nodup ∧
      (∀ e ∈ T, ∀ i, q i = some e.2 → Connected α ρ o i) ∧
      factorProduct (fun v => ((p (some v)).map a).prod) T = ((p none).map a).prod := by
  classical
  have hp' : ∀ v, PortCycle ρ (p v) := fun v =>
    ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩
  have hmem := fun v => (hp v).2.2.2
  have hcount := card_port_cycles ρ q p hp' hmem
  have hc : Nat.card (Cycles ρ) = N + 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using hcount
  have hsupport : α.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => Equiv.Perm.mem_support.mpr (hfree i))
  have hcard : α.support.card = 2 * E := by simpa only [hsupport, Finset.card_univ, Fintype.card_fin] using hd
  have hsph : Spherical α ρ E := by
    unfold Spherical
    rw [hc]
    exact heuler
  obtain ⟨T, hT⟩ := spherical_cycle_factorization E α ρ a hinv hz
    (fun i hi => (hfree i hi).elim) hcard hsph o
  apply cycleFactors_to_ports ρ α a q p hp' hmem o ho T hT.nodup
    (fun e he => ⟨hT.inner e he, hT.connected e he⟩)
  simpa only [factorProduct, cycleProduct, cycleList, Submission.Lib.PermutationPotentials.orbitProduct,
    List.map_map, Function.comp_def] using hT.product

end
end Submission.Obl.RankRibbonComponentFactorization
