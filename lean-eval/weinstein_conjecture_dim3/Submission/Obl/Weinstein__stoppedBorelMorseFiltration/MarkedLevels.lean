-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, MarkedLevels.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OrbitExcision

/-! Building a finite marked filtration by restoring one disjoint critical
orbit at a time, allowing arbitrarily many of them at the same action. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MarkedLevels

open Set Topology MorseFiltration OrbitExcision

variable {X ι : Type*} [TopologicalSpace X]

def Step (ex rk : ι → ℕ → Prop) (a : Option ι) (U V : Set X) : Prop :=
  ∀ n : ℕ, (ExactPair V U (n+1) ↔ ∀ x, a = some x → ex x (n+1)) ∧
    ((∀ x, a = some x → rk x (n+1)) → RankPair V U (n+1))

structure Chain (ex rk : ι → ℕ → Prop) (A B : Set X) (M : Set ι) where
  length : ℕ
  stage : ℕ → Set X
  mono : Monotone stage
  first : stage 0 = A
  last : stage length = B
  mark : ℕ → Option ι
  eligible : ∀ j < length, ∀ x, mark j = some x → x ∈ M
  covers : ∀ x ∈ M, ∃ j < length, mark j = some x
  unique : ∀ i < length, ∀ j < length, ∀ x, mark i = some x → mark j = some x → i = j
  valid : ∀ j < length, Step ex rk (mark j) (stage j) (stage (j+1))

variable {ex rk : ι → ℕ → Prop} {A B D : Set X} {M : Set ι}

namespace Chain

def start (A : Set X) : Chain ex rk A A ∅ where
  length := 0
  stage := fun _ => A
  mono := monotone_const
  first := rfl
  last := rfl
  mark := fun _ => none
  eligible := by simp
  covers := by simp
  unique := by simp
  valid := by simp

def extend (F : Chain ex rk A B M) (tag : Option ι) (order : B ⊆ D)
    (fresh : ∀ x, tag = some x → x ∉ M) (step : Step ex rk tag B D) :
    Chain ex rk A D (M ∪ {x | tag = some x}) where
  length := F.length+1
  stage j := if j ≤ F.length then F.stage j else D
  mono := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases h : j < F.length
    · simpa [h.le,Nat.succ_le_of_lt h] using F.mono (Nat.le_succ j)
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with h | h
      · subst j
        simpa [F.last] using order
      · simp [Nat.not_le_of_lt h,show ¬j+1 ≤ F.length by omega]
  first := by simp [F.first]
  last := by simp
  mark j := if j < F.length then F.mark j else tag
  eligible := by
    intro j _ x hx
    split at hx
    · exact Or.inl (F.eligible _ ‹_› x hx)
    · exact Or.inr hx
  covers := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨j,hj,he⟩ := F.covers x hx
      exact ⟨j,by omega,by simpa [hj] using he⟩
    · exact ⟨F.length,Nat.lt_succ_self _,by simpa using hx⟩
  unique := by
    intro i hi j hj x hx hy
    by_cases h : i < F.length <;> by_cases h' : j < F.length <;> simp only [h,h',ite_true,ite_false] at hx hy
    · exact F.unique _ h _ h' x hx hy
    · exact (fresh x hy (F.eligible i h x hx)).elim
    · exact (fresh x hx (F.eligible j h' x hy)).elim
    · omega
  valid := by
    intro j hj
    by_cases h : j < F.length
    · simpa [h,h.le,Nat.succ_le_of_lt h] using F.valid j h
    · obtain rfl : j = F.length := by omega
      simpa [F.last] using step

def blank (F : Chain ex rk A B M) (order : B ⊆ D) (h : ∀ n, ExactPair D B (n+1)) :
    Chain ex rk A D M := by
  have hs : Step ex rk none B D := fun n => ⟨iff_of_true (h n) (by simp),fun _ => atMostOne_of_exact (h n)⟩
  simpa using F.extend none order (by simp) hs

end Chain

def cores (I : Finset ι) (K : ι → Set X) := ⋃ i ∈ I, K i

theorem restore [T2Space X] (I : Finset ι) (V : Set X) (K : ι → Set X)
    (compact : ∀ i ∈ I, IsCompact (K i)) (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (groups : ∀ i ∈ I, ∀ n, (ExactPair V (V \ K i) (n+1) ↔ ex i (n+1)) ∧
      (rk i (n+1) → RankPair V (V \ K i) (n+1)))
    (F : Chain ex rk A (V \ cores I K) M) (fresh : ∀ i ∈ I, i ∉ M) :
    Nonempty (Chain ex rk A V (M ∪ ↑I)) := by
  classical
  induction I using Finset.induction_on generalizing M with
  | empty => simpa [cores] using (Nonempty.intro F)
  | insert i I hi ih =>
    have hold {j} (hj : j ∈ I) := Finset.mem_insert_of_mem (b := i) hj
    have hself := Finset.mem_insert_self i I
    let R := cores I K
    have hR : IsClosed R := I.finite_toSet.isClosed_biUnion (fun j hj => (compact j (hold hj)).isClosed)
    have hd : Disjoint (K i) R := Set.disjoint_left.mpr (by
      intro x hx hy
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (apart i hself j (hold hj) (fun he => hi (he.symm ▸ hj))) hx hx')
    have hpre : V \ cores (insert i I) K = (V \ R) \ K i := by
      ext x
      simp only [cores,Finset.set_biUnion_insert,R,mem_sdiff,mem_union,not_or]
      tauto
    have f : Chain ex rk A ((V \ R) \ K i) M := hpre ▸ F
    have step : Step ex rk (some i) ((V \ R) \ K i) (V \ R) := by
      intro n
      have h := remove_others V (K i) R (compact i hself).isClosed hR hd n
      have g := groups i hself n
      simpa using And.intro (h.exactness.trans g.1) (fun hr => h.rank.mpr (g.2 hr))
    have f' := f.extend (some i) sdiff_subset (by simpa using fresh i hself) step
    have he : M ∪ {x | some i = some x} = insert i M := by ext x; simp [eq_comm]
    rw [he] at f'
    have fr (j) (hj : j ∈ I) : j ∉ insert i M := by
      simp only [mem_insert_iff,not_or]
      exact ⟨fun e => hi (e ▸ hj),fresh j (hold hj)⟩
    obtain ⟨g⟩ := ih (fun j hj => compact j (hold hj))
      (fun j hj k hk => apart j (hold hj) k (hold hk)) (fun j hj => groups j (hold hj)) f' fr
    simpa [Set.insert_union,Set.union_insert] using (Nonempty.intro g)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MarkedLevels
