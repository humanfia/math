import Submission.Obl.RankCutSeamFirstReturn.Model
import Submission.Obl.RankCutSeamFirstReturn.CyclicLists

namespace Submission.Obl.RankCutSeamFirstReturn

open Submission.Obl.RankBigonMatching
open Submission.Obl.RankRibbonCyclicExtraction

namespace TaggedReturn

variable {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)

def boundary (v : Option (Fin K)) : List (Tag K b c) :=
  List.ofFn (fun j : Fin (b v) => Sum.inl ⟨v, j⟩)

def left (i : Fin K) : List (Tag K b c) :=
  List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, false)⟩)

def right (i : Fin K) : List (Tag K b c) :=
  (List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, true)⟩)).reverse

def block (i : Fin K) : List (Tag K b c) :=
  left b c i ++ boundary b c (some i) ++ right b c i

theorem boundary_nonempty (hb : ∀ v, 0 < b v) (v : Option (Fin K)) :
    boundary b c v ≠ [] := by simp [boundary, (hb v).ne']

theorem left_nonempty (hc : ∀ i, 0 < c i) (i : Fin K) : left b c i ≠ [] := by
  simp [left, (hc i).ne']

theorem right_nonempty (hc : ∀ i, 0 < c i) (i : Fin K) : right b c i ≠ [] := by
  simp [right, (hc i).ne']

theorem block_nonempty (hc : ∀ i, 0 < c i) (i : Fin K) : block b c i ≠ [] := by
  simp [block, left, (hc i).ne']

theorem boundary_injective (v : Option (Fin K)) :
    Function.Injective (fun j : Fin (b v) => (Sum.inl ⟨v, j⟩ : Tag K b c)) := by
  intro j k he
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj he)).2

theorem boundary_nodup (v : Option (Fin K)) : (boundary b c v).Nodup :=
  List.nodup_ofFn.mpr (boundary_injective b c v)

theorem boundary_flip (v : Option (Fin K)) (x : Tag K b c)
    (hx : x ∈ boundary b c v) : seamFlip x = x := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem block_ends (hc : ∀ i, 0 < c i) (i : Fin K) :
    seamFlip ((block b c i).head (block_nonempty b c hc i)) =
      (block b c i).getLast (block_nonempty b c hc i) := by
  simp only [block]
  simp only [List.getLast_append_right (right_nonempty b c hc i)]
  simp only [List.append_assoc, List.head_append_left (left_nonempty b c hc i)]
  simp only [left, right, List.head_ofFn, List.getLast_reverse, seamFlip, Bool.not_false]

/-- The two end letters of the conjugator adjacent to an inner boundary. -/
theorem inner_ends (hc : ∀ i, 0 < c i) (i : Fin K) :
    seamFlip ((right b c i).head (right_nonempty b c hc i)) =
      (left b c i).getLast (left_nonempty b c hc i) := by
  simp only [right, List.head_reverse, List.getLast_ofFn, left, seamFlip, Bool.not_true]

/-- The span from the last letter on one side to the first on the other side
occurs consecutively in the complete spoke. -/
theorem bridge_infix {D : Type*} (U P V : List D) (hu : U ≠ []) (hv : V ≠ []) :
    (U.getLast hu :: P ++ [V.head hv]) <:+: U ++ P ++ V := by
  cases V with
  | nil => exact (hv rfl).elim
  | cons v V =>
    refine ⟨U.dropLast, V, ?_⟩
    have he := List.dropLast_append_getLast hu
    simpa only [List.head_cons, List.cons_append, List.singleton_append,
      List.append_assoc, List.nil_append] using congrArg (fun L => L ++ P ++ v :: V) he

/-- Every spoke is a consecutive part of the cut word. -/
theorem block_infix (i : Fin K) : block b c i <:+: tagList K b c := by
  have hi : i ∈ (List.finRange K).reverse := by simp
  obtain ⟨L, R, he⟩ := List.append_of_mem hi
  change block b c i <:+: boundary b c none ++
    (List.finRange K).reverse.flatMap (block b c)
  rw [he, List.flatMap_append, List.flatMap_cons]
  exact ⟨boundary b c none ++ L.flatMap (block b c), R.flatMap (block b c),
    by simp only [List.append_assoc]⟩

def mark : Tag K b c → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem left_unmarked (i : Fin K) (x : Tag K b c) (hx : x ∈ left b c i) :
    mark b c x = false := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem right_unmarked (i : Fin K) (x : Tag K b c) (hx : x ∈ right b c i) :
    mark b c x = false := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
  rfl

def seam : Equiv.Perm (Tag K b c) := seamFlip_involutive.toPerm

@[simp] theorem seam_apply (x : Tag K b c) : seam b c x = seamFlip x := rfl

/-- On tags, every boundary is exactly a first-return cycle after the seams
are glued. This argument does not calculate the return time. -/
theorem onTags (hb : ∀ v, 0 < b v) (hc : ∀ i, 0 < c i)
    (σ : Equiv.Perm (Tag K b c)) (hσ : PortCycle σ (tagList K b c))
    (v : Option (Fin K)) (j : Fin (b v)) :
    ∃ m : ℕ, 0 < m ∧
      (((seam b c) * σ) ^ m) (Sum.inl ⟨v, j⟩) =
        Sum.inl ⟨v, finRotate (b v) j⟩ ∧
      ∀ t : ℕ, 0 < t → t < m →
        ¬ ∃ (w : Option (Fin K)) (k : Fin (b w)),
          Sum.inl ⟨w, k⟩ = (((seam b c) * σ) ^ t) (Sum.inl ⟨v, j⟩) := by
  classical
  let G : Option (Fin K) → List (Tag K b c) := fun v => match v with
    | none => (List.finRange K).reverse.map
        (fun i => (block b c i).getLast (block_nonempty b c hc i))
    | some i => [(left b c i).getLast (left_nonempty b c hc i)]
  have haug : ∀ v, PortCycle ((seam b c) * σ) (boundary b c v ++ G v) := by
    intro v
    cases v with
    | none =>
      exact outer_cycle σ (seam b c) (boundary b c none) (List.finRange K).reverse
        (block b c) (block_nonempty b c hc) (boundary_nonempty b c hb none) hσ
        (by intro x hx; exact boundary_flip b c none x hx)
        (by intro i; exact block_ends b c hc i)
    | some i =>
      have hi := (bridge_infix (left b c i) (boundary b c (some i)) (right b c i)
        (left_nonempty b c hc i) (right_nonempty b c hc i)).trans (block_infix b c i)
      exact inner_cycle σ (seam b c)
        ((left b c i).getLast (left_nonempty b c hc i))
        ((right b c i).head (right_nonempty b c hc i)) (boundary b c (some i))
        (hσ.nodup.sublist hi.sublist).of_append_left
        (by
          rcases hi with ⟨U, V, he⟩
          have hh := cycle_chain hσ
          rw [← he] at hh
          exact hh.left_of_append.right_of_append)
        (by intro x hx; exact boundary_flip b c (some i) x hx)
        (inner_ends b c hc i)
  have hg : ∀ v, ∀ x ∈ G v, mark b c x = false := by
    intro v x hx
    cases v with
    | none =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      apply right_unmarked b c i
      simp only [block, List.getLast_append_right (right_nonempty b c hc i)]
      exact List.getLast_mem _
    | some i =>
      have he : x = (left b c i).getLast (left_nonempty b c hc i) := by simpa [G] using hx
      subst x
      exact left_unmarked b c i _ (List.getLast_mem _)
  obtain ⟨m, hm, he, hi⟩ := firstReturn_prefix ((seam b c) * σ) (boundary b c v) (G v)
    (haug v) (boundary_nonempty b c hb v) (mark b c) (hg v)
    (List.mem_ofFn.mpr ⟨j, rfl⟩ : (Sum.inl ⟨v, j⟩ : Tag K b c) ∈ boundary b c v)
  have hnext : (boundary b c v).formPerm (Sum.inl ⟨v, j⟩) =
      Sum.inl ⟨v, finRotate (b v) j⟩ :=
    formPerm_ofFn_apply _ (boundary_injective b c v) j
  refine ⟨m, hm, he.trans hnext, ?_⟩
  intro t ht htm hboundary
  obtain ⟨w, k, hk⟩ := hboundary
  have hm := hi t ht htm
  rw [← hk] at hm
  contradiction

/-- Transport the tagged construction to any enumeration of the word's
positions. The hypotheses are exactly the concrete seam-return interface. -/
theorem onPositions (hb : ∀ v, 0 < b v) (hc : ∀ i, 0 < c i)
    (N : ℕ) (u : Tag K b c ≃ Fin N) (τ : Equiv.Perm (Fin N))
    (hu : List.ofFn u.symm = tagList K b c)
    (hτ : ∀ z, τ (u z) = u (seamFlip z))
    (v : Option (Fin K)) (j : Fin (b v)) :
    ∃ m : ℕ, 0 < m ∧
      ((τ * finRotate N) ^ m) (u (Sum.inl ⟨v, j⟩)) =
        u (Sum.inl ⟨v, finRotate (b v) j⟩) ∧
      ∀ t : ℕ, 0 < t → t < m →
        ¬ ∃ (w : Option (Fin K)) (k : Fin (b w)),
          u (Sum.inl ⟨w, k⟩) = ((τ * finRotate N) ^ t) (u (Sum.inl ⟨v, j⟩)) := by
  classical
  let σ := u.symm.permCongr (finRotate N)
  have hN : 0 < N := (u (Sum.inl ⟨none, ⟨0, hb none⟩⟩)).pos
  have hs : PortCycle σ (tagList K b c) := by
    rw [← hu]
    apply ofFn_cycle u.symm u.symm.injective hN σ
    intro k
    simp [σ]
  have hstep (z : Tag K b c) :
      (τ * finRotate N) (u z) = u (((seam b c) * σ) z) := by
    have he : u (σ z) = finRotate N (u z) := by simp [σ]
    simpa only [Equiv.Perm.mul_apply, seam_apply, he] using hτ (σ z)
  have hpow (m : ℕ) (z : Tag K b c) :
      ((τ * finRotate N) ^ m) (u z) = u ((((seam b c) * σ) ^ m) z) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
  obtain ⟨m, hm, he, hi⟩ := onTags b c hb hc σ hs v j
  refine ⟨m, hm, (hpow m _).trans (congrArg u he), ?_⟩
  intro t ht htm hboundary
  obtain ⟨w, k, hk⟩ := hboundary
  exact hi t ht htm ⟨w, k, u.injective (hk.trans (hpow t _))⟩

end TaggedReturn

end Submission.Obl.RankCutSeamFirstReturn
