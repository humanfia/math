import Submission.Obl.hs304_as_nullhomotopy_exact.Cochains

namespace Submission.Obl.hs304_as_nullhomotopy_exact

open Set

variable {X Y : Type*}

/-- A cochain vanishes on a neighborhood of the diagonal. -/
def LocallyZero [TopologicalSpace X] {n : ℕ} (c : (Fin n → X) → ℚ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ v : Fin n → X, (∀ i, v i ∈ U) → c v = 0

/-- Exactness in the local, augmented Alexander–Spanier cochain complex. -/
def LocallyExact [TopologicalSpace X] {d : ℕ} (c : (Fin (d + 1) → X) → ℚ) : Prop :=
  ∃ u : (Fin d → X) → ℚ, LocallyZero (fun v => c v - delta u v)

theorem delta_add {n : ℕ} (c e : (Fin n → X) → ℚ) (v : Fin (n + 1) → X) :
    delta (fun w => c w + e w) v = delta c v + delta e v := by
  simp only [delta, mul_add, Finset.sum_add_distrib]

/-- The prism only evaluates its cochain on the two sets of vertex images. -/
theorem prism_zero_on (f g : X → Y) (W : Set Y) (n : ℕ)
    (c : (Fin (n + 1) → Y) → ℚ) (v : Fin n → X)
    (hc : ∀ w : Fin (n + 1) → Y, (∀ i, w i ∈ W) → c w = 0)
    (hf : ∀ i, f (v i) ∈ W) (hg : ∀ i, g (v i) ∈ W) :
    prism f g n c v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prism]
    have hfirst : c (Fin.cons (f (v 0)) (g ∘ v)) = 0 := by
      apply hc
      intro i
      exact Fin.cases (hf 0) (fun j => hg j) i
    have htail : prism f g n (fun w => c (Fin.cons (f (v 0)) w)) (Fin.tail v) = 0 := by
      apply ih
      · intro w hw
        apply hc
        intro i
        exact Fin.cases (hf 0) (fun j => hw j) i
      · intro i
        exact hf i.succ
      · intro i
        exact hg i.succ
    rw [hfirst, htail, sub_self]

/-- Close vertex maps preserve local exactness of the pullback of a local cocycle. -/
theorem locally_exact_of_close [TopologicalSpace X] {d : ℕ}
    (c : (Fin (d + 1) → Y) → ℚ) (f g : X → Y)
    (hclose : ∀ x : X, ∃ U : Set X, ∃ W : Set Y, IsOpen U ∧ x ∈ U ∧
      (∀ w : Fin (d + 2) → Y, (∀ i, w i ∈ W) → delta c w = 0) ∧
      ∀ y ∈ U, f y ∈ W ∧ g y ∈ W)
    (hf : LocallyExact (fun v => c (f ∘ v))) :
    LocallyExact (fun v => c (g ∘ v)) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨fun w => u w + prism f g d c w, ?_⟩
  intro x
  obtain ⟨U, W, hUo, hxU, hW, hfg⟩ := hclose x
  obtain ⟨V, hVo, hxV, hV⟩ := hu x
  refine ⟨U ∩ V, hUo.inter hVo, ⟨hxU, hxV⟩, ?_⟩
  intro v hv
  have hu0 := hV v (fun i => (hv i).2)
  have hp0 : prism f g (d + 1) (delta c) v = 0 :=
    prism_zero_on f g W (d + 1) (delta c) v hW
      (fun i => (hfg (v i) (hv i).1).1) (fun i => (hfg (v i) (hv i).1).2)
  have hp := prism_identity f g d c v
  dsimp only
  rw [delta_add]
  linarith only [hu0, hp0, hp]

/-- The constant pullback of a local cocycle is exact, by prepending its value. -/
theorem locally_exact_const [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (c : (Fin (d + 1) → Y) → ℚ) (hc : LocallyZero (delta c)) (z : Y) :
    LocallyExact (fun _ : Fin (d + 1) → X => c (fun _ => z)) := by
  obtain ⟨U, _, hzU, hU⟩ := hc z
  refine ⟨fun _ : Fin d → X => c (Fin.cons z (fun _ => z)), ?_⟩
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, ?_⟩
  intro v _
  have hz0 := hU (Fin.cons z (fun _ : Fin (d + 1) => z))
    (fun i => Fin.cases hzU (fun _ => hzU) i)
  rw [delta_cons] at hz0
  exact hz0

end Submission.Obl.hs304_as_nullhomotopy_exact
