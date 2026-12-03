import Mathlib

namespace Submission.Obl.RankBigonMatching

/-- A nonempty list enumerating exactly one rotation cycle. -/
structure PortCycle {D : Type*} (ρ : Equiv.Perm D) (s : List D) : Prop where
  nodup : s.Nodup
  positive : 0 < s.length
  rotate_one : s.rotate 1 = s.map ρ

namespace PortCycle

variable {D : Type*} {ρ : Equiv.Perm D} {s : List D}

 theorem rotate (h : PortCycle ρ s) (k : ℕ) : PortCycle ρ (s.rotate k) where
  nodup := List.nodup_rotate.mpr h.nodup
  positive := by simpa using h.positive
  rotate_one := by
    rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, h.rotate_one,
      List.map_rotate]

 theorem rotate_pow (h : PortCycle ρ s) (k : ℕ) :
    s.rotate k = s.map (ρ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, (h.rotate k).rotate_one, ih, List.map_map]
    congr 1
    funext a
    simp [pow_succ', Equiv.Perm.mul_apply]

 theorem pow_getElem (h : PortCycle ρ s) (k t : ℕ) (ht : t < s.length) :
    (ρ ^ k) s[t] = s[(t + k) % s.length]'(Nat.mod_lt _ h.positive) := by
  have he := congrArg (fun l : List D => l[t]?) (h.rotate_pow k)
  simpa [List.getElem?_rotate ht, ht, List.getElem?_eq_getElem] using he.symm

 theorem pow_length (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    (ρ ^ s.length) a = a := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
  simpa only [Nat.add_mod_right, Nat.mod_eq_of_lt ht] using h.pow_getElem s.length t ht

 theorem pow_mem (h : PortCycle ρ s) {a : D} (ha : a ∈ s) (k : ℕ) :
    (ρ ^ k) a ∈ s := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [h.pow_getElem _ _ ht]
  exact List.getElem_mem _

 theorem mem_apply_iff (h : PortCycle ρ s) (a : D) : ρ a ∈ s ↔ a ∈ s := by
  constructor
  · intro ha
    have hm : ρ a ∈ s.map ρ := by rw [← h.rotate_one]; exact List.mem_rotate.mpr ha
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ρ.injective he ▸ hb
  · intro ha
    simpa using h.pow_mem ha 1

 theorem inv_mem (h : PortCycle ρ s) {a : D} (ha : a ∈ s) : ρ⁻¹ a ∈ s := by
  apply (h.mem_apply_iff _).mp
  simpa using ha

 theorem inv_pow_mem (h : PortCycle ρ s) {a : D} (ha : a ∈ s) (k : ℕ) :
    (ρ⁻¹ ^ k) a ∈ s := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    simpa [pow_succ', Equiv.Perm.mul_apply] using h.inv_mem ih

 theorem exists_pow_eq (h : PortCycle ρ s) {a b : D} (ha : a ∈ s) (hb : b ∈ s) :
    ∃ k < s.length, (ρ ^ k) a = b := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hb
  refine ⟨(s.length + u - t) % s.length, Nat.mod_lt _ h.positive, ?_⟩
  have he : t + (s.length + u - t) = s.length + u := by omega
  simpa only [Nat.add_mod_mod, he, Nat.add_mod_left, Nat.mod_eq_of_lt hu]
    using h.pow_getElem ((s.length + u - t) % s.length) t ht

 theorem pow_injective (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    Set.InjOn (fun k : ℕ => (ρ ^ k) a) (Set.Iio s.length) := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
  intro i hi j hj he
  change (ρ ^ i) s[t] = (ρ ^ j) s[t] at he
  rw [h.pow_getElem _ _ ht, h.pow_getElem _ _ ht] at he
  have hm := h.nodup.getElem_inj_iff.mp he
  have hmod : Nat.ModEq s.length (t + i) (t + j) := hm
  have hc := Nat.ModEq.add_left_cancel' t hmod
  change i % s.length = j % s.length at hc
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hc

 theorem inv_pow_injective (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    Set.InjOn (fun k : ℕ => (ρ⁻¹ ^ k) a) (Set.Iio s.length) := by
  intro i hi j hj he
  change (ρ⁻¹ ^ i) a = (ρ⁻¹ ^ j) a at he
  have he' := congrArg (fun z => ((ρ ^ i) * (ρ ^ j)) z) he
  have hi' : ((ρ ^ i) * (ρ ^ j)) * (ρ⁻¹ ^ i) = ρ ^ j := by group
  have hj' : ((ρ ^ i) * (ρ ^ j)) * (ρ⁻¹ ^ j) = ρ ^ i := by group
  simp only [← Equiv.Perm.mul_apply, hi', hj'] at he'
  exact (h.pow_injective ha hj hi he').symm

 theorem inv_pow_length (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    (ρ⁻¹ ^ s.length) a = a := by
  apply (ρ ^ s.length).injective
  rw [inv_pow]
  change (ρ ^ s.length) ((ρ ^ s.length).symm a) = (ρ ^ s.length) a
  rw [Equiv.apply_symm_apply, h.pow_length ha]

 theorem inv_pow_pred_length (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    (ρ⁻¹ ^ (s.length - 1)) a = ρ a := by
  have he := h.inv_pow_length ha
  have hl : s.length = (s.length - 1) + 1 := by have := h.positive; omega
  rw [hl, pow_succ', Equiv.Perm.mul_apply] at he
  simpa using congrArg ρ he

 theorem minimalPeriod_eq_length (h : PortCycle ρ s) {a : D} (ha : a ∈ s) :
    Function.minimalPeriod ρ a = s.length := by
  have hp : Function.IsPeriodicPt ρ s.length a := by
    change (ρ : D → D)^[s.length] a = a
    simpa only [← Equiv.Perm.coe_pow] using h.pow_length ha
  have hle := hp.minimalPeriod_le h.positive
  have hpos := hp.minimalPeriod_pos h.positive
  apply le_antisymm hle
  by_contra hn
  have hlt : Function.minimalPeriod ρ a < s.length := by omega
  have he : (ρ ^ Function.minimalPeriod ρ a) a = (ρ ^ 0) a := by
    simpa only [Equiv.Perm.coe_pow, pow_zero, Equiv.Perm.one_apply]
      using Function.iterate_minimalPeriod (f := (ρ : D → D)) (x := a)
  have := h.pow_injective ha hlt h.positive he
  omega

 theorem ne_fixed (h : PortCycle ρ s) (hl : 1 < s.length) {a : D} (ha : a ∈ s) :
    ρ a ≠ a := by
  intro he
  have he' : (ρ ^ 1) a = (ρ ^ 0) a := by simpa using he
  have := h.pow_injective ha hl h.positive he'
  omega

end PortCycle

end Submission.Obl.RankBigonMatching
