import Submission.Lib.ModTwoRectangleHomology.TwoOpenChains

-- Adapted from: here:o017
-- x0074, commit 01ce592, Suspension.lean

/-! # Reduced Mayer–Vietoris for the union of two contractible open sets -/

namespace Submission.Lib.ModTwoRectangleHomology.ReducedChains

open Set Submission.Lib.ModTwoSingularChains
attribute [local instance] chainGroup chainModule

noncomputable section
variable {X : Type*} [TopologicalSpace X] {s t : Set X} {T : Type*}

/-- One cycle per class. The labels can be kept fixed when enlarging the patches. -/
def Classifies (s : Set X) (n : ℕ) (r : T → C X n) : Prop :=
  (∀ i, r i ∈ cycles s n) ∧ ∀ z ∈ cycles s n, ∃! i, z - r i ∈ boundaries s n

theorem classifies_zero {s : Set X} {n : ℕ} (h : cycles s n ≤ boundaries s n) :
    Classifies s n (fun _ : Unit => (0 : C X n)) := by
  refine ⟨fun _ => zero_mem _, fun z hz => ⟨(), ?_, fun _ _ => rfl⟩⟩
  simpa only [sub_zero] using h hz

theorem exact_of_classifies_unit {n : ℕ} {r : Unit → C X n} (h : Classifies s n r) :
    cycles s n ≤ boundaries s n := by
  intro z hz
  obtain ⟨⟨⟩, h₀, _⟩ := h.2 0 (zero_mem _)
  obtain ⟨⟨⟩, h₁, _⟩ := h.2 z hz
  simpa only [zero_sub, sub_neg_eq_add, sub_add_cancel] using (boundaries s n).sub_mem h₁ h₀

theorem boundaries_empty (n : ℕ) : boundaries (∅ : Set X) n = ⊥ := by
  change (carried (∅ : Set X) n).map _ = _
  rw [carried_empty, Submodule.map_bot]

theorem empty_bottom :
    Classifies (∅ : Set X) 0 (ULift.up : F → C X 0) := by
  refine ⟨fun _ => trivial, fun z _ => ⟨z.down, by simp, ?_⟩⟩
  intro i hi
  rw [boundaries_empty, Submodule.mem_bot, sub_eq_zero] at hi
  exact (congrArg ULift.down hi).symm

theorem exact_empty_succ (n : ℕ) : cycles (∅ : Set X) (n+1) ≤ boundaries ∅ (n+1) := by
  apply (cycles_carrier _ _).trans
  change carried (∅ : Set X) n ≤ _
  rw [carried_empty]
  exact bot_le

theorem exact_bottom_of_nonempty {s : Set X} (hs : s.Nonempty) : cycles s 0 ≤ boundaries s 0 := by
  obtain ⟨p, hp⟩ := hs
  intro a _
  let b := simplexChain X 0 (.const _ p)
  refine ⟨a.down • b, (carried s 0).smul_mem _ (Finsupp.single_mem_supported _ _ (fun _ => hp)), ?_⟩
  apply ULift.ext
  change weight X 0 (a.down • b) = a.down
  simp [b, weight, chainLift_simplex]

variable (hs : IsOpen s) (ht : IsOpen t) [ContractibleSpace s] [ContractibleSpace t]

include hs ht in
/-- A cycle split as a difference of two chains bounds precisely when the common boundary
of its pieces bounds in the intersection. -/
theorem difference_bounds_iff (n : ℕ) {a b : C X (n+1)}
    (ha : a ∈ carrier s (n+1)) (hb : b ∈ carrier t (n+1)) (he : d X n a = d X n b) :
    a-b ∈ boundaries (s ∪ t) (n+1) ↔ d X n a ∈ boundaries (s ∩ t) n := by
  constructor
  · intro h
    have hsmall := Submodule.sub_mem (carrier s (n+1) ⊔ carrier t (n+1))
      ((le_sup_left : carrier s (n+1) ≤ _) ha) ((le_sup_right : carrier t (n+1) ≤ _) hb)
    obtain ⟨u, hu, v, hv, hd⟩ := decompose_filling hs ht n hsmall h
    rw [map_add] at hd
    refine ⟨a - d X (n+1) u, ?_, by rw [map_sub, d_d, sub_zero]⟩
    rw [carrier_inter]
    refine ⟨(carrier s _).sub_mem ha (d_mem _ hu), ?_⟩
    have heq : a - d X (n+1) u = d X (n+1) v + b := by abel_nf at hd ⊢; grind
    rw [heq]
    exact (carrier t _).add_mem (d_mem _ hv) hb
  · rintro ⟨c, hc, hd⟩
    rw [carrier_inter] at hc
    have ha' : a-c ∈ cycles s (n+1) :=
      ⟨(carrier s _).sub_mem ha hc.1, by change d X n (a-c) = 0; rw [map_sub, hd, sub_self]⟩
    have hb' : b-c ∈ cycles t (n+1) :=
      ⟨(carrier t _).sub_mem hb hc.2, by change d X n (b-c) = 0; rw [map_sub, hd, he, sub_self]⟩
    have hu := boundaries_mono (t := s ∪ t) subset_union_left _ (exact_contractible s _ ha')
    have hv := boundaries_mono (t := s ∪ t) subset_union_right _ (exact_contractible t _ hb')
    simpa only [sub_sub_sub_cancel_right] using (boundaries (s ∪ t) _).sub_mem hu hv

omit [ContractibleSpace s] [ContractibleSpace t] in
theorem boundary_inter_cycle (n : ℕ) {a b : C X (n+1)}
    (ha : a ∈ carrier s (n+1)) (hb : b ∈ carrier t (n+1)) (he : d X n a = d X n b) :
    d X n a ∈ cycles (s ∩ t) n := by
  have hc : d X n a ∈ carrier (s ∩ t) n := by
    rw [carrier_inter]
    exact ⟨d_mem _ ha, he ▸ d_mem _ hb⟩
  cases n with
  | zero => trivial
  | succ n => exact ⟨hc, d_d _ a⟩

include hs ht in
/-- Any choice of fillings in each of the two pieces suspends a complete set of homology
representatives on their intersection to one on the union. -/
theorem classifies_difference (n : ℕ) {r : T → C X n} {u v : T → C X (n+1)}
    (hr : Classifies (s ∩ t) n r)
    (hu : ∀ i, u i ∈ carrier s (n+1)) (hv : ∀ i, v i ∈ carrier t (n+1))
    (hdu : ∀ i, d X n (u i) = r i) (hdv : ∀ i, d X n (v i) = r i) :
    Classifies (s ∪ t) (n+1) (fun i => u i - v i) := by
  constructor
  · intro i
    exact ⟨(carrier (s ∪ t) _).sub_mem (carrier_mono subset_union_left _ (hu i))
      (carrier_mono subset_union_right _ (hv i)), by change d X n (u i - v i) = 0; rw [map_sub, hdu, hdv, sub_self]⟩
  · intro z hz
    obtain ⟨a, ha, b, hb, hzb, hd⟩ := decompose_cycle hs ht n hz
    have he : d X n a = d X n (-b) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left ((map_add ..).symm.trans hd)
    obtain ⟨i, hi, hun⟩ := hr.2 _ (boundary_inter_cycle n ha ((carrier t _).neg_mem hb) he)
    have test (j : T) :
        z - (u j - v j) ∈ boundaries (s ∪ t) (n+1) ↔ d X n a - r j ∈ boundaries (s ∩ t) n := by
      have he' : d X n (a - u j) = d X n (-b - v j) := by rw [map_sub, map_sub, he, hdu, hdv]
      have h := difference_bounds_iff hs ht n ((carrier s _).sub_mem ha (hu j))
        ((carrier t _).sub_mem ((carrier t _).neg_mem hb) (hv j)) he'
      rw [map_sub, hdu] at h
      rw [← h]
      have heq : (a - u j) - (-b - v j) = (z - (u j - v j)) - (z - (a+b)) := by abel
      rw [heq]
      exact (Submodule.sub_mem_iff_left _ hzb).symm
    exact ⟨i, (test i).mpr hi, fun j hj => hun j ((test j).mp hj)⟩

theorem exists_fillings {n : ℕ} {r : T → C X n} (hr : ∀ i, r i ∈ cycles (s ∩ t) n) :
    ∃ u v : T → C X (n+1), (∀ i, u i ∈ carrier s (n+1)) ∧ (∀ i, v i ∈ carrier t (n+1)) ∧
      (∀ i, d X n (u i) = r i) ∧ (∀ i, d X n (v i) = r i) := by
  choose u hu hdu using fun i => exact_contractible s n (cycles_mono inter_subset_left n (hr i))
  choose v hv hdv using fun i => exact_contractible t n (cycles_mono inter_subset_right n (hr i))
  exact ⟨u, v, hu, hv, hdu, hdv⟩

include hs ht in
theorem suspension (n : ℕ) {r : T → C X n} (hr : Classifies (s ∩ t) n r) :
    ∃ R, Classifies (s ∪ t) (n+1) (R : T → C X (n+1)) := by
  obtain ⟨u, v, hu, hv, hdu, hdv⟩ := exists_fillings hr.1
  exact ⟨_, classifies_difference hs ht n hr hu hv hdu hdv⟩

end
end Submission.Lib.ModTwoRectangleHomology.ReducedChains
