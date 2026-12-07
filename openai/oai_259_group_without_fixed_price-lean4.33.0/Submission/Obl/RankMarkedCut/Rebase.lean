import Submission.Obl.RankMarkedCut.InversePorts

namespace Submission.Obl.RankMarkedCut

variable {D X Y : Type*}

/-- The length of a successor list is a period at every port in it. -/
theorem port_period (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) {a : D} (ha : a ∈ L) :
    (ρ ^ L.length) a = a := by
  have he : L.map (ρ ^ L.length) = L.map id := by
    simpa using (rotate_eq_map_pow L ρ hs L.length).symm
  exact List.map_inj_left.mp he a ha

/-- Every successor power remains in its port list. -/
theorem pow_mem_ports (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) {a : D} (ha : a ∈ L) (j : ℕ) :
    (ρ ^ j) a ∈ L := by
  have hm : (ρ ^ j) a ∈ L.map (ρ ^ j) := List.mem_map_of_mem ha
  rw [← rotate_eq_map_pow L ρ hs j] at hm
  exact List.mem_rotate.mp hm

/-- Exponents may be reduced modulo any period at a port. -/
theorem pow_mod_port (ρ : Equiv.Perm D) (a : D) (K : ℕ)
    (hperiod : (ρ ^ K) a = a) (j : ℕ) :
    (ρ ^ (j % K)) a = (ρ ^ j) a := by
  have hp : Function.IsPeriodicPt (fun i => ρ i) K a := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hperiod
  simpa only [← Equiv.Perm.coe_pow] using hp.iterate_mod_apply j

/-- A full cyclic match can be read starting at any simultaneous advance of
    its two initial ports. -/
theorem rebase_full_match (σ τ : Equiv.Perm D) (a b : D) (K : ℕ)
    (hK : 0 < K) (ha : (σ ^ K) a = a) (hb : (τ ^ K) b = b)
    (l l' : D → X) (g g' : D → Y)
    (hm : ∀ j < K, l ((σ ^ j) a) = l' ((τ ^ j) b) ∧
      g ((σ ^ j) a) = g' ((τ ^ (j + 1)) b)) (t j : ℕ) :
    l ((σ ^ j) ((σ ^ t) a)) = l' ((τ ^ j) ((τ ^ t) b)) ∧
      g ((σ ^ j) ((σ ^ t) a)) = g' ((τ ^ (j + 1)) ((τ ^ t) b)) := by
  have hall : ∀ i : ℕ, l ((σ ^ i) a) = l' ((τ ^ i) b) ∧
      g ((σ ^ i) a) = g' ((τ ^ (i + 1)) b) := by
    intro i
    have hs := pow_mod_port σ a K ha i
    have ht := pow_mod_port τ b K hb i
    have ht' := congrArg (fun v => τ v) ht
    have hti : (τ ^ (i % K + 1)) b = (τ ^ (i + 1)) b := by
      simpa only [pow_succ', Equiv.Perm.mul_apply] using ht'
    simpa only [hs, ht, hti] using hm (i % K) (Nat.mod_lt i hK)
  have h := hall (j + t)
  have he : j + t + 1 = j + 1 + t := by omega
  simpa only [he, pow_add, Equiv.Perm.mul_apply] using h

end Submission.Obl.RankMarkedCut
