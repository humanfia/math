import Submission.Lib.SparseLeePairing

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee LeeComputation SparseLeePairing

variable {b : KnotBraid}

def bits (b : KnotBraid) (m : ℕ) : Resolution b := fun j => m.testBit j.val

theorem bits_ofBits (s : Resolution b) : bits b (Nat.ofBits s) = s := by
  funext j
  simp [bits, j.isLt]

theorem ofBits_bits (m : ℕ) (h : m < 2 ^ b.word.length) : Nat.ofBits (bits b m) = m := by
  exact (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt h)

def nodes (b : KnotBraid) : List (Node b) :=
  (List.finRange b.word.length).flatMap fun j => (List.finRange b.strands).map (fun i => (j,i))

def address (p : Node b) : ℕ := p.1.val * b.strands + p.2.val

theorem address_eq (p : Node b) : address p = (finProdFinEquiv p).val := by
  simp [address, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem nodes_eq (b : KnotBraid) :
    nodes b = List.ofFn (finProdFinEquiv.symm : Fin (b.word.length * b.strands) → Node b) := by
  rw [List.ofFn_mul]
  simp only [nodes, List.flatMap_def, ← List.ofFn_eq_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  exact address_eq (b := b) (i,j) |>.symm

def reps (s : Resolution b) := (nodes b).filter (fun p => circleRepresentative s p == p)

theorem mem_reps (s : Resolution b) (p : Node b) :
    p ∈ reps s ↔ circleRepresentative s p = p := by
  have hp : p ∈ nodes b := by simp [nodes]
  simp [reps, hp]

theorem nodup_reps (s : Resolution b) : (reps s).Nodup := by
  apply List.Nodup.filter
  rw [nodes_eq]
  exact List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

/-- The coordinate of a circle in the certificate's ordered representative list. -/
def circleIndex (s : Resolution b) : Circle s ≃ Fin (reps s).length :=
  (circleEquiv s).trans ((Equiv.subtypeEquiv (Equiv.refl (Node b)) (fun p => (mem_reps s p).symm)).trans
    ((nodup_reps s).getEquiv (reps s)).symm)

def shape (s : Resolution b) : Layout :=
  ⟨(reps s).length, ((nodes b).map fun p => (reps s).idxOf (circleRepresentative s p)).toArray⟩

theorem layout_eq_shape (s : Resolution b) : layout b (Nat.ofBits s) = shape s := by
  change shape (bits b (Nat.ofBits s)) = shape s
  rw [bits_ofBits]

theorem shape_count (s : Resolution b) : (shape s).count = Nat.card (Circle s) := by
  rw [Nat.card_congr (circleIndex s), Nat.card_fin]
  rfl

theorem component_node (s : Resolution b) (p : Node b) :
    (shape s).component.getD (address p) 0 = (circleIndex s (circleOf s p)).val := by
  change (((nodes b).map _).toArray.getD (address p) 0) = (reps s).idxOf (circleRepresentative s p)
  have h := (finProdFinEquiv p).isLt
  rw [nodes_eq, List.map_ofFn, address_eq]
  rw [← Array.getElem_eq_getD (h := by simpa only [List.size_toArray, List.length_ofFn] using h)]
  simp only [List.getElem_toArray, List.getElem_ofFn, Function.comp_apply, Fin.eta,
    Equiv.symm_apply_apply]

def labels (a : Enhancement b) : List Bool :=
  List.ofFn fun i => a.2 ((circleIndex a.1).symm i)

theorem length_labels (a : Enhancement b) : (labels a).length = (shape a.1).count := by
  simp [labels, shape]

theorem labels_at (a : Enhancement b) (c : Circle a.1) :
    (labels a).getD (circleIndex a.1 c).val false = a.2 c := by
  have hi := (circleIndex a.1 c).isLt
  simp [labels, hi]

theorem count_labels (a : Enhancement b) : (labels a).count true = xCount a := by
  classical
  let e := (circleIndex a.1).symm
  change (List.ofFn (fun i => a.2 (e i))).count true = Nat.card {c // a.2 c = true}
  rw [List.count_ofFn, ← Nat.card_congr (e.subtypeEquiv (p := fun i => a.2 (e i) = true)
      (q := fun c => a.2 c = true) (fun _ => Iff.rfl)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

def key (a : Enhancement b) : Key := (Nat.ofBits a.1, labels a)

theorem key_injective : Function.Injective (key (b := b)) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  obtain rfl : s = t := by
    have he := congrArg (fun k : Key => bits b k.1) h
    simpa only [key, bits_ofBits] using he
  have hl := congrArg Prod.snd h
  congr 1
  funext c
  exact (labels_at (b := b) ⟨s,u⟩ c).symm.trans
    ((congrArg (fun ls : List Bool => ls.getD (circleIndex s c).val false) hl).trans
      (labels_at (b := b) ⟨s,v⟩ c))

theorem exists_key {x : Key} (hm : x.1 < 2 ^ b.word.length)
    (hl : x.2.length = (layout b x.1).count) : ∃ a : Enhancement b, key a = x := by
  let s := bits b x.1
  let a : Enhancement b := ⟨s, fun c => x.2.getD (circleIndex s c).val false⟩
  refine ⟨a, Prod.ext (ofBits_bits _ hm) ?_⟩
  change (List.ofFn fun i => x.2.getD (circleIndex s ((circleIndex s).symm i)).val false) = x.2
  simp only [Equiv.apply_symm_apply]
  change x.2.length = (reps s).length at hl
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i hi hj
    simp [hj]
private theorem range_as_ofFn (k : ℕ) : List.range k = List.ofFn (Fin.val : Fin k → ℕ) := by
  apply List.ext_getElem <;> simp

theorem onesBefore_card (m k : ℕ) : onesBefore m k = Nat.card {i : Fin k // m.testBit i = true} := by
  rw [onesBefore, range_as_ofFn, List.countP_ofFn, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem onesBefore_all (s : Resolution b) : onesBefore (Nat.ofBits s) b.word.length = ones s := by
  simp [onesBefore_card, ones]

theorem onesBefore_crossing (s : Resolution b) (j : Crossing b) :
    onesBefore (Nat.ofBits s) j.val = Nat.card {k : Crossing b // k < j ∧ s k = true} := by
  rw [onesBefore_card]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨i,h⟩ => ⟨⟨i, i.isLt.trans j.isLt⟩, i.isLt, by simpa [i.isLt.trans j.isLt] using h⟩
    invFun := fun ⟨k,hk,h⟩ => ⟨⟨k,hk⟩, by simpa using h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def supportTest (lowDual dual : Bool) (q : ℤ) : Prop :=
  lowDual = dual → if dual then q < 1 else 1 ≤ q

theorem compatible_key (lowDual dual : Bool) (a : Enhancement b) :
    compatible b (layout b (key a).1) lowDual dual (key a) = true ↔
      homDegree a = 0 ∧ supportTest lowDual dual (quantumDegree a) := by
  have h := Nat.ofBits_lt_two_pow a.1
  cases lowDual <;> cases dual <;>
    simp [key, compatible, layout_eq_shape, length_labels, onesBefore_all, count_labels,
      shape_count, h, supportTest, quantumDegree, homDegree, sub_eq_zero]

theorem compatible_basis {lowDual dual : Bool} {x : Key}
    (h : compatible b (layout b x.1) lowDual dual x = true) :
    ∃ a : Basis b 0, key a.val = x ∧ supportTest lowDual dual (quantumDegree a.val) := by
  have h' := h
  simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨a,rfl⟩ := exists_key h'.1.1 h'.1.2.1
  obtain ⟨ha,hs⟩ := (compatible_key _ _ a).mp h
  exact ⟨⟨a,ha⟩,rfl,hs⟩

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
