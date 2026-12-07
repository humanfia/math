import Mathlib
import Submission.Lib.PermutationPotentials.CycleSwaps

/-!
# Group-valued potentials on finite permutation cycles

Trivial ordered products around the cycles of a finite permutation give
multiplicative potentials. The companion module counts cycle joins and splits
under a transposition. Applied to coefficient sectors of a ribbon diagram,
these potentials remove the sectors, preserve inverse edge labels, and conjugate
each boundary product. The final scalar lemma records cancellation after a
dipole edge is contracted. These are algebraic statements; no planar cutting or
surface classification is assumed or proved here.

Developed in this workspace for o024, session x0082.
Adapted from: here:o024
-/

set_option autoImplicit false

namespace Submission.Lib.PermutationPotentials

noncomputable section

variable {D H : Type*} [Group H]

/-- Product of the first `k` labels along a permutation orbit. -/
def orbitProduct (φ : Equiv.Perm D) (a : D → H) (i : D) (k : ℕ) : H :=
  ((List.range k).map (fun j => a ((φ ^ j) i))).prod

@[simp] theorem orbitProduct_zero (φ : Equiv.Perm D) (a : D → H) (i : D) :
    orbitProduct φ a i 0 = 1 := rfl

@[simp] theorem orbitProduct_succ (φ : Equiv.Perm D) (a : D → H) (i : D) (k : ℕ) :
    orbitProduct φ a i (k + 1) = orbitProduct φ a i k * a ((φ ^ k) i) := by
  simp [orbitProduct, List.range_succ]

/-- A coherent representative for each permutation cycle. -/
def cycleRoot (φ : Equiv.Perm D) (i : D) : D :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) i).out

theorem cycleRoot_sameCycle (φ : Equiv.Perm D) (i : D) :
    φ.SameCycle (cycleRoot φ i) i := by
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) i))

@[simp] theorem cycleRoot_next (φ : Equiv.Perm D) (i : D) :
    cycleRoot φ (φ i) = cycleRoot φ i := by
  apply congrArg Quotient.out
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl φ i)

/-- Potentials telescope along a finite directed path. -/
theorem gauge_pathProduct (ρ : D → D) (a t : D → H) (P : List D) (i j : D)
    (hchain : List.IsChain (fun x y => ρ x = y) (i :: P ++ [j])) :
    ((i :: P).map (fun x => t x * a x * (t (ρ x))⁻¹)).prod =
      t i * ((i :: P).map a).prod * (t j)⁻¹ := by
  induction P generalizing i with
  | nil =>
    have hij : ρ i = j := by simpa using hchain
    simp [hij, mul_assoc]
  | cons k P ih =>
    obtain ⟨hik, hrest⟩ := List.isChain_cons_cons.mp hchain
    change (t i * a i * (t (ρ i))⁻¹) *
      ((k :: P).map (fun x => t x * a x * (t (ρ x))⁻¹)).prod =
        t i * (a i * ((k :: P).map a).prod) * (t j)⁻¹
    rw [ih k hrest, hik]
    group

/-- A port list satisfying the cyclic successor equation has conjugate gauged product. -/
theorem portProduct_gauge (ρ : Equiv.Perm D) (a t : D → H) (i : D) (P : List D)
    (hrotate : (i :: P).rotate 1 = (i :: P).map ρ) :
    ((i :: P).map (fun x => t x * a x * (t (ρ x))⁻¹)).prod =
      t i * ((i :: P).map a).prod * (t i)⁻¹ := by
  apply gauge_pathProduct
  apply List.isChain_cons_append_singleton_iff_forall₂.mpr
  have hmap : (i :: P).map ρ = P ++ [i] := by simpa using hrotate.symm
  rw [← hmap]
  clear hrotate hmap
  induction P generalizing i with
  | nil => simp
  | cons j P ih => exact List.Forall₂.cons rfl (ih j)

/-- The scalar cancellation occurring when a gauged same-row edge is contracted. -/
theorem gauged_dipole_tail_cancel (e U V u v z B C : H)
    (he : e = u * z * v⁻¹)
    (hU : e * U = u * B * u⁻¹)
    (hV : e⁻¹ * V = v * C * v⁻¹)
    (hC : C = z⁻¹ * B⁻¹ * z) : U * V = 1 := by
  calc
    U * V = (e⁻¹ * (u * B * u⁻¹)) * (e * (v * C * v⁻¹)) := by
      rw [← hU, ← hV]
      group
    _ = 1 := by rw [he, hC]; group

variable [Finite D]

/-- Each point of a finite permutation cycle has an index shorter than its period. -/
theorem exists_cycleIndex (φ : Equiv.Perm D) (i : D) :
    ∃ k < Function.minimalPeriod φ (cycleRoot φ i), (φ ^ k) (cycleRoot φ i) = i := by
  obtain ⟨k, hk⟩ := (cycleRoot_sameCycle φ i).exists_nat_pow_eq
  refine ⟨k % Function.minimalPeriod φ (cycleRoot φ i), ?_, ?_⟩
  · exact Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts
      (φ.injective.mem_periodicPts _))
  · simpa only [Equiv.Perm.coe_pow] using
      (Function.iterate_mod_minimalPeriod_eq (f := φ) (x := cycleRoot φ i) (n := k)).trans hk

/-- The chosen index in the cycle rooted at `cycleRoot`. -/
def cycleIndex (φ : Equiv.Perm D) (i : D) : ℕ :=
  (exists_cycleIndex φ i).choose

theorem cycleIndex_lt (φ : Equiv.Perm D) (i : D) :
    cycleIndex φ i < Function.minimalPeriod φ (cycleRoot φ i) :=
  (exists_cycleIndex φ i).choose_spec.1

theorem cycleIndex_spec (φ : Equiv.Perm D) (i : D) :
    (φ ^ cycleIndex φ i) (cycleRoot φ i) = i :=
  (exists_cycleIndex φ i).choose_spec.2

theorem cycleIndex_unique (φ : Equiv.Perm D) (i : D) (k : ℕ)
    (hk : k < Function.minimalPeriod φ (cycleRoot φ i))
    (hi : (φ ^ k) (cycleRoot φ i) = i) : cycleIndex φ i = k := by
  apply Function.iterate_injOn_Iio_minimalPeriod (cycleIndex_lt φ i) hk
  simpa only [← Equiv.Perm.coe_pow] using (cycleIndex_spec φ i).trans hi.symm

/-- The cyclic successor increases the chosen index until the final point. -/
theorem cycleIndex_next_of_lt (φ : Equiv.Perm D) (i : D)
    (hk : cycleIndex φ i + 1 < Function.minimalPeriod φ (cycleRoot φ i)) :
    cycleIndex φ (φ i) = cycleIndex φ i + 1 := by
  apply cycleIndex_unique
  · simpa only [cycleRoot_next] using hk
  · simp only [cycleRoot_next, pow_succ', Equiv.Perm.mul_apply, cycleIndex_spec]

/-- The successor of the final point is the chosen cycle root. -/
theorem cycleIndex_next_of_last (φ : Equiv.Perm D) (i : D)
    (hk : cycleIndex φ i + 1 = Function.minimalPeriod φ (cycleRoot φ i)) :
    cycleIndex φ (φ i) = 0 := by
  apply cycleIndex_unique
  · simpa only [cycleRoot_next] using
      Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts (cycleRoot φ i))
  · have ht : (φ ^ (cycleIndex φ i + 1)) (cycleRoot φ i) = cycleRoot φ i := by
      rw [hk, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod (f := φ) (x := cycleRoot φ i)
    simpa only [cycleRoot_next, pow_zero, Equiv.Perm.one_apply, pow_succ',
      Equiv.Perm.mul_apply, cycleIndex_spec] using ht.symm

/-- A product-one label around every cycle admits a multiplicative potential. -/
theorem exists_facePotential (φ : Equiv.Perm D) (a : D → H)
    (hcycle : ∀ i, orbitProduct φ a i (Function.minimalPeriod φ i) = 1) :
    ∃ u : D → H, ∀ i, u (φ i) = u i * a i := by
  let u := fun i => orbitProduct φ a (cycleRoot φ i) (cycleIndex φ i)
  refine ⟨u, fun i => ?_⟩
  dsimp only [u]
  by_cases hk : cycleIndex φ i + 1 < Function.minimalPeriod φ (cycleRoot φ i)
  · rw [cycleIndex_next_of_lt φ i hk, cycleRoot_next, orbitProduct_succ, cycleIndex_spec]
  · have hl : cycleIndex φ i + 1 = Function.minimalPeriod φ (cycleRoot φ i) := by
      have := cycleIndex_lt φ i
      omega
    rw [cycleIndex_next_of_last φ i hl, orbitProduct_zero]
    simpa only [← hl, orbitProduct_succ, cycleIndex_spec] using (hcycle (cycleRoot φ i)).symm

omit [Finite D] in
/-- A potential change conjugates the full product along a closed orbit. -/
theorem orbitProduct_gauge (ρ : Equiv.Perm D) (a t : D → H) (i : D) (k : ℕ) :
    orbitProduct ρ (fun j => t j * a j * (t (ρ j))⁻¹) i k =
      t i * orbitProduct ρ a i k * (t ((ρ ^ k) i))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbitProduct_succ, ih, orbitProduct_succ]
    simp only [pow_succ', Equiv.Perm.mul_apply]
    group

omit [Finite D] in
/-- Full cycle products are conjugated by a potential change. -/
theorem cycleProduct_gauge (ρ : Equiv.Perm D) (a t : D → H) (i : D) :
    orbitProduct ρ (fun j => t j * a j * (t (ρ j))⁻¹) i
        (Function.minimalPeriod ρ i) =
      t i * orbitProduct ρ a i (Function.minimalPeriod ρ i) * (t i)⁻¹ := by
  rw [orbitProduct_gauge]
  congr 2
  rw [Equiv.Perm.coe_pow, Function.iterate_minimalPeriod]

/-- Eliminate coefficient sectors using potentials on the face cycles. -/
theorem exists_gaugedPairing (ρ α : Equiv.Perm D) (z a : D → H)
    (hinv : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hface : ∀ i, orbitProduct (α * ρ) a i (Function.minimalPeriod (α * ρ) i) = 1) :
    ∃ (u b : D → H), (∀ i, b (α i) = (b i)⁻¹) ∧
      (∀ i, b i = u (α i) * (z i * a i) * (u (α (ρ i)))⁻¹) ∧
      (∀ i, orbitProduct ρ b i (Function.minimalPeriod ρ i) =
        u (α i) * orbitProduct ρ (fun j => z j * a j) i
          (Function.minimalPeriod ρ i) * (u (α i))⁻¹) := by
  obtain ⟨u, hu⟩ := exists_facePotential (α * ρ) a hface
  let b := fun i => u (α i) * z i * (u i)⁻¹
  have hb : ∀ i, b i = u (α i) * (z i * a i) * (u (α (ρ i)))⁻¹ := by
    intro i
    change _ = _ * _ * (u ((α * ρ) i))⁻¹
    rw [hu i]
    dsimp only [b]
    group
  refine ⟨u, b, ?_, hb, ?_⟩
  · intro i
    simp only [b, hinv, hz, mul_inv_rev, inv_inv, mul_assoc]
  · intro i
    simpa only [← hb] using cycleProduct_gauge ρ (fun j => z j * a j)
      (fun j => u (α j)) i

end
end Submission.Lib.PermutationPotentials
