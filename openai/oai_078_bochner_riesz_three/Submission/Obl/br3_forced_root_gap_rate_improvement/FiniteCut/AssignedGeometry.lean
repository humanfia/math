import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.AssignedCaps
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PreparedSlices
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators Classical

namespace GreedyCoefficientClasses

variable {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
  {ε ℓ γ H ξ : ℝ}
  (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)

/-- One fixed actual aperture family for every assignment in the original
coefficient population. Its finite label includes the original mass class.
It is chosen before geometric marks, numerical slices and current winners. -/
structure AssignedGeometry where
  count : ℕ
  assignment : Fin n → Fin count
  aperture : Fin count → Aperture
  shape : ∀ a, 0 ≤ (aperture a).b ∧ (aperture a).b ≤ (aperture a).a ∧ (aperture a).a ≤ H
  b_eq : ∀ i, (aperture (assignment i)).b =
    (((M.assignment (M.massTag i) i).2.1 : ℕ) : ℝ) * ξ
  a_eq : ∀ i, (aperture (assignment i)).a =
    (((M.assignment (M.massTag i) i).2.2 : ℕ) : ℝ) * ξ
  geometry : ∀ i,
    InRect (aperture (assignment i)).U (aperture (assignment i)).z
      (ε ^ (aperture (assignment i)).b) (ε ^ (aperture (assignment i)).a) (V i) ∧
    InRect (aperture (assignment i)).U (aperture (assignment i)).w
      (ε ^ (aperture (assignment i)).b) (ε ^ (aperture (assignment i)).a) (X i)
  fiber : ∀ (t : Fin nm × Fin ng) i, i ∈ M.whole t →
    (M.whole t).filter (fun i' => assignment i' = assignment i) =
      (M.source t).filter (fun i' => M.assignment t.1 i' = M.assignment t.1 i)

/-- Construct all assigned apertures at once, including all unused and
empty mass classes. No retained subclass enters this construction. -/
theorem exists_assignedGeometry (hH : 0 ≤ H) (hξ : 0 < ξ) :
    Nonempty M.AssignedGeometry := by
  choose k assign cap hshape hgeom hsame using M.exists_assignment_apertures hH hξ
  let A := (a : Fin nm) × Option (Fin (k a))
  let enc := Fintype.equivFin A
  let assignment : Fin n → Fin (Fintype.card A) := fun i =>
    enc ⟨M.massTag i, assign (M.massTag i) i⟩
  let aperture : Fin (Fintype.card A) → Aperture := fun a =>
    cap (enc.symm a).1 (enc.symm a).2
  have heq (i : Fin n) : aperture (assignment i) = cap (M.massTag i) (assign (M.massTag i) i) := by
    dsimp only [aperture, assignment]
    rw [enc.symm_apply_apply]
  refine ⟨⟨Fintype.card A, assignment, aperture, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    exact hshape _ _
  · intro i
    rw [heq]
    exact (hgeom _ i rfl).1
  · intro i
    rw [heq]
    exact (hgeom _ i rfl).2.1
  · intro i
    rw [heq]
    exact (hgeom _ i rfl).2.2
  · intro t i hi
    have hmass (i : Fin n) (hi : i ∈ M.whole t) : M.massTag i = t.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [← M.whole_assignment_fiber_eq (assign t.1) t.1 (hsame t.1) t.2 i hi]
    apply Finset.filter_congr
    intro i' hi'
    dsimp only [assignment]
    rw [hmass i' hi', hmass i hi]
    constructor
    · intro he
      exact eq_of_heq (Sigma.mk.inj_iff.mp (enc.injective he)).2
    · intro he
      rw [he]

namespace AssignedGeometry

variable {M} (G : M.AssignedGeometry)

/-- The exact original whole assigned fibers give the profile for the
already chosen finite aperture family. -/
theorem fiber_profile (tag : Fin nm × Fin ng) (i : Fin n) (hi : i ∈ M.whole tag) :
    (tag.2.val : ℝ) * ξ - ξ -
      apWeight γ (G.aperture (G.assignment i)).b (G.aperture (G.assignment i)).a <
      Real.log (((M.whole tag).filter (fun y => G.assignment y = G.assignment i)).card : ℝ) / ℓ := by
  have htag : M.tag i = tag := by
    have hi' := hi
    rw [M.whole_eq_filter] at hi'
    exact (Finset.mem_filter.mp hi').2
  have hm : M.massTag i = tag.1 := congrArg Prod.fst htag
  have hw : apWeight γ (G.aperture (G.assignment i)).b (G.aperture (G.assignment i)).a =
      keyWeight γ ξ (M.assignment tag.1 i) := by
    rw [G.b_eq i, G.a_eq i, hm]
    rfl
  rw [hw, G.fiber tag i hi]
  exact (M.fiber tag.1 tag.2 i hi).2

noncomputable def normal (i : Fin n) : ℂ := apertureFrame (G.aperture (G.assignment i))

theorem normal_unit (i : Fin n) : ‖G.normal i‖ = 1 := apertureFrame_norm _

/-- The literal misalignment flag relative to the shared predicted normal
at the original source's coarse grid cell. -/
noncomputable def far {P : Type*} (coarse : Fin n → P) (predict : P → ℂ) (h : ℝ)
    (i : Fin n) : Bool := decide (ε ^ h ≤ |(G.normal i / predict (coarse i)).im|)

/-- Depths and alignment share a fixed geometric alphabet, independent of
all numerical fiber counts and the current coefficient winner. -/
noncomputable def mark {Hbar : ℝ} (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    {P : Type*} (coarse : Fin n → P) (predict : P → ℂ) (h : ℝ) (i : Fin n) :
    (Fin (⌊Hbar / ξ⌋₊ + 1) × Fin (⌊Hbar / ξ⌋₊ + 1)) × Bool :=
  M.assignedGeometryTag hHbar hξ (G.far coarse predict h) i

theorem mark_depths {Hbar : ℝ} (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    {P : Type*} (coarse : Fin n → P) (predict : P → ℂ) (h : ℝ) (i : Fin n) :
    (G.aperture (G.assignment i)).b = ((G.mark hHbar hξ coarse predict h i).1.1.val : ℝ) * ξ ∧
    (G.aperture (G.assignment i)).a = ((G.mark hHbar hξ coarse predict h i).1.2.val : ℝ) * ξ :=
  ⟨G.b_eq i, G.a_eq i⟩

theorem mark_far {Hbar : ℝ} (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    {P : Type*} (coarse : Fin n → P) (predict : P → ℂ) (h : ℝ) (i : Fin n) :
    (G.mark hHbar hξ coarse predict h i).2 = true ↔
      ε ^ h ≤ |(G.normal i / predict (coarse i)).im| := by
  simp only [mark, assignedGeometryTag, far, decide_eq_true_eq]

/-- Members of one prepared marked class have exactly the recorded
assigned depths, even when their assigned cap centers differ. -/
theorem markedWhole_spec {Hbar : ℝ} (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    {P : Type*} (coarse : Fin n → P) (predict : P → ℂ) (h : ℝ)
    (tag : (Fin nm × Fin ng) × ((Fin (⌊Hbar / ξ⌋₊ + 1) × Fin (⌊Hbar / ξ⌋₊ + 1)) × Bool))
    (i : Fin n) (hi : i ∈ M.markedWhole (G.mark hHbar hξ coarse predict h) tag) :
    i ∈ M.whole tag.1 ∧
      (G.aperture (G.assignment i)).b = (tag.2.1.1.val : ℝ) * ξ ∧
      (G.aperture (G.assignment i)).a = (tag.2.1.2.val : ℝ) * ξ ∧
      (tag.2.2 = true ↔ ε ^ h ≤ |(G.normal i / predict (coarse i)).im|) := by
  obtain ⟨hw, hm⟩ := Finset.mem_filter.mp hi
  have hd := G.mark_depths hHbar hξ coarse predict h i
  have hf := G.mark_far hHbar hξ coarse predict h i
  rw [hm] at hd hf
  exact ⟨hw, hd.1, hd.2, hf⟩

end AssignedGeometry

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
