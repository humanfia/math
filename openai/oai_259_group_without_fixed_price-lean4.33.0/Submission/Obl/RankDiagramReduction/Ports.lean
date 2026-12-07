import Mathlib
import Submission.Obl.RankLinearSegment.Defs

namespace Submission.Obl.RankDiagramReduction

variable {n N d : ℕ}

/-- The word read around a list of ports, retaining the original gap spellings. -/
def portWord {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) (P : List D) : List (Fin n × Bool) :=
  P.flatMap (fun i => [l i] ++ g i)

/-- An original positive row. -/
def rowWord (c : Fin n → Fin 100 → Fin n) (t : Fin n) : List (Fin n × Bool) :=
  List.ofFn (fun i : Fin 100 => (c t i, true))

/-- An original row, with the chosen orientation. -/
def signedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) :
    List (Fin n × Bool) :=
  if b then rowWord c t else (rowWord c t).reverse.map (fun u => (u.1, !u.2))

/-- The port cycles enumerate the fibers of the source map. -/
def PortCycles (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (ρ : Equiv.Perm (Fin d)) : Prop :=
  ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧
    ∀ i, i ∈ p v ↔ q i = v

@[simp] theorem portWord_nil {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) : portWord l g [] = [] := rfl

@[simp] theorem portWord_cons {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) (i : D) (P : List D) :
    portWord l g (i :: P) = [l i] ++ g i ++ portWord l g P := by
  simp [portWord]

@[simp] theorem portWord_append {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) (P Q : List D) :
    portWord l g (P ++ Q) = portWord l g P ++ portWord l g Q := by
  simp [portWord]

/-- Every port contributes its marked exterior letter. -/
theorem letter_mem_portWord {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) {P : List D} {i : D} (hi : i ∈ P) :
    l i ∈ portWord l g P := by
  exact List.mem_flatMap.mpr ⟨i, hi, by simp⟩

/-- The rotation step cannot leave its source fiber. -/
theorem PortCycles.source_rotate {q : Fin d → Option (Fin N)}
    {p : Option (Fin N) → List (Fin d)} {ρ : Equiv.Perm (Fin d)}
    (hp : PortCycles q p ρ) (i : Fin d) : q (ρ i) = q i := by
  have hi : i ∈ p (q i) := (hp (q i)).2.2.2 i |>.mpr rfl
  apply (hp (q i)).2.2.2 (ρ i) |>.mp
  rw [← List.mem_rotate (n := 1), (hp (q i)).2.2.1]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

/-- Uniform row orientation is inherited by every letter in the row. -/
theorem snd_eq_of_mem_signedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (b : Bool) {u : Fin n × Bool} (hu : u ∈ signedRow c t b) : u.2 = b := by
  cases b <;> simp only [signedRow, Bool.false_eq_true, if_false, if_true] at hu ⊢
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hv)
    simpa [← hi]
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
    simpa [← hi]

/-- The generators at ports belong to the underlying row. -/
theorem fst_mem_row_of_mem_signedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (b : Bool) {u : Fin n × Bool} (hu : u ∈ signedRow c t b) :
    u.1 ∈ Finset.univ.image (c t) := by
  cases b <;> simp only [signedRow, Bool.false_eq_true, if_false, if_true] at hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hv)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩

/-- Every port on an inner disk has the disk's orientation. -/
theorem inner_letter_sign {c : Fin n → Fin 100 → Fin n}
    {r : Fin N → Fin n} {s : Fin N → Bool} {h : Option (Fin N) → ℕ}
    {q : Fin d → Option (Fin N)} {p : Option (Fin N) → List (Fin d)}
    {l : Fin d → Fin n × Bool} {g : Fin d → List (Fin n × Bool)}
    {ρ : Equiv.Perm (Fin d)} (hp : PortCycles q p ρ)
    (hrow : ∀ v, portWord l g (p (some v)) = (signedRow c (r v) (s v)).rotate (h (some v)))
    {v : Fin N} {i : Fin d} (hi : q i = some v) : (l i).2 = s v := by
  apply snd_eq_of_mem_signedRow c (r v) (s v)
  apply (List.mem_rotate (n := h (some v))).mp
  rw [← hrow v]
  exact letter_mem_portWord l g ((hp (some v)).2.2.2 i |>.mpr hi)

end Submission.Obl.RankDiagramReduction
