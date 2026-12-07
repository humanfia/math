import Submission.FiniteSampling
import Submission.CrossingArithmetic

namespace Submission.CrossingSystem

open scoped Classical Finset
open Submission.FiniteSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices used by an unordered pair of unordered edges. -/
def crossingVertices (x : Sym2 (Sym2 V)) : Finset V :=
  x.toFinset.biUnion Sym2.toFinset

/-- Objects all of whose supporting vertices survive a colouring. -/
def selectedObjects {ι : Type*} [DecidableEq ι]
    {k N : ℕ} (hk : k ≤ N) (objects : Finset ι)
    (support : ι → Finset V) (ω : V → Fin N) : Finset ι :=
  objects.filter fun o => ∀ v ∈ support o, ω v ∈ goodColors hk

lemma cast_card_selectedObjects {ι : Type*} [DecidableEq ι]
    {k N : ℕ} (hk : k ≤ N) (objects : Finset ι)
    (support : ι → Finset V) (ω : V → Fin N) :
    (#(selectedObjects hk objects support ω) : ℝ) =
      ∑ o ∈ objects, ∏ v ∈ support o, survives hk ω v := by
  classical
  simp only [selectedObjects, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o ho
  by_cases h : ∀ v ∈ support o, ω v ∈ goodColors hk
  · rw [if_pos h]
    have hp :
        (∏ v ∈ support o, survives hk ω v) = (1 : ℝ) := by
      apply Finset.prod_eq_one
      intro v hv
      unfold survives
      rw [if_pos (h v hv)]
    simpa only [Nat.cast_one] using hp.symm
  · simp only [h, if_false]
    push Not at h
    obtain ⟨v, hv, hvbad⟩ := h
    have hp :
        (∏ v ∈ support o, survives hk ω v) = (0 : ℝ) := by
      apply Finset.prod_eq_zero
          (f := fun v => survives hk ω v) hv
      unfold survives
      rw [if_neg hvbad]
    simpa only [Nat.cast_zero] using hp.symm

lemma uniformAverage_card_selectedObjects {ι : Type*} [DecidableEq ι]
    {k N r : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (objects : Finset ι) (support : ι → Finset V)
    (hsupport : ∀ o ∈ objects, #(support o) = r) :
    uniformAverage (V → Fin N)
        (fun ω => (#(selectedObjects hk objects support ω) : ℝ)) =
      (#objects : ℝ) * ((k : ℝ) / N) ^ r := by
  classical
  simp_rw [cast_card_selectedObjects]
  rw [uniformAverage_sum]
  simp_rw [uniformAverage_prod_survives hN hk]
  calc
    (∑ o ∈ objects, ((k : ℝ) / N) ^ #(support o)) =
        ∑ o ∈ objects, ((k : ℝ) / N) ^ r := by
      apply Finset.sum_congr rfl
      intro o ho
      rw [hsupport o ho]
    _ = (#objects : ℝ) * ((k : ℝ) / N) ^ r := by simp

/-- The selected vertices of a colouring. -/
def selectedVertices {k N : ℕ} (hk : k ≤ N) (ω : V → Fin N) : Finset V :=
  Finset.univ.filter fun v => ω v ∈ goodColors hk

/-- The selected edges are those with both endpoints selected. -/
def selectedEdges {k N : ℕ} (hk : k ≤ N)
    (E : Finset (Sym2 V)) (ω : V → Fin N) : Finset (Sym2 V) :=
  selectedObjects hk E Sym2.toFinset ω

/-- The selected proper crossings are those for which all four endpoints
survive.  Equivalently, both crossing edges survive. -/
def selectedCrossings {k N : ℕ} (hk : k ≤ N)
    (X : Finset (Sym2 (Sym2 V))) (ω : V → Fin N) :
    Finset (Sym2 (Sym2 V)) :=
  selectedObjects hk X crossingVertices ω

lemma selectedEdges_subset {k N : ℕ} (hk : k ≤ N)
    (E : Finset (Sym2 V)) (ω : V → Fin N) :
    selectedEdges hk E ω ⊆ E :=
  Finset.filter_subset _ _

lemma selectedCrossings_subset {k N : ℕ} (hk : k ≤ N)
    (X : Finset (Sym2 (Sym2 V))) (ω : V → Fin N) :
    selectedCrossings hk X ω ⊆ X :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
lemma mem_selectedVertices {k N : ℕ} (hk : k ≤ N)
    (ω : V → Fin N) (v : V) :
    v ∈ selectedVertices hk ω ↔ ω v ∈ goodColors hk := by
  classical
  simp [selectedVertices]

lemma mem_selectedEdges {k N : ℕ} (hk : k ≤ N)
    (E : Finset (Sym2 V)) (ω : V → Fin N) (e : Sym2 V) :
    e ∈ selectedEdges hk E ω ↔
      e ∈ E ∧ e.toFinset ⊆ selectedVertices hk ω := by
  simp only [selectedEdges, selectedObjects, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Finset.subset_iff, mem_selectedVertices]

lemma mem_selectedCrossings {k N : ℕ} (hk : k ≤ N)
    (X : Finset (Sym2 (Sym2 V))) (ω : V → Fin N)
    (x : Sym2 (Sym2 V)) :
    x ∈ selectedCrossings hk X ω ↔
      x ∈ X ∧ x.toFinset ⊆ selectedEdges hk
        (X.biUnion Sym2.toFinset) ω := by
  rw [selectedCrossings, selectedObjects, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [crossingVertices]
  constructor
  · intro h e he
    have heX : e ∈ X.biUnion Sym2.toFinset := by
      exact Finset.mem_biUnion.2 ⟨x, ‹x ∈ X›, he⟩
    refine (mem_selectedEdges hk _ ω e).2 ⟨heX, ?_⟩
    intro v hv
    exact (mem_selectedVertices hk ω v).2
      (h v (Finset.mem_biUnion.2 ⟨e, he, hv⟩))
  · intro h v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.1 hv
    exact (mem_selectedVertices hk ω v).1
      (((mem_selectedEdges hk _ ω e).1 (h he)).2 hve)

/-- A set of edges contains no declared crossing pair. -/
def CrossingFree (X : Finset (Sym2 (Sym2 V)))
    (F : Finset (Sym2 V)) : Prop :=
  ∀ x ∈ X, ¬x.toFinset ⊆ F

/-- Delete one representative edge from every crossing pair. -/
noncomputable def crossingDeletion
    (X : Finset (Sym2 (Sym2 V))) : Finset (Sym2 V) :=
  X.image fun x => x.out.1

omit [Fintype V] in
lemma card_crossingDeletion_le
    (X : Finset (Sym2 (Sym2 V))) :
    #(crossingDeletion X) ≤ #X :=
  Finset.card_image_le

omit [Fintype V] in
lemma sdiff_crossingDeletion_crossingFree
    (X : Finset (Sym2 (Sym2 V))) (F : Finset (Sym2 V)) :
    CrossingFree X (F \ crossingDeletion (X.filter fun x => x.toFinset ⊆ F)) := by
  intro x hx hsubset
  have hxf : x.toFinset ⊆ F := fun e he =>
    Finset.mem_sdiff.1 (hsubset he) |>.1
  have hxsel : x ∈ X.filter fun y => y.toFinset ⊆ F :=
    Finset.mem_filter.2 ⟨hx, hxf⟩
  have hout : x.out.1 ∈ x.toFinset := by
    exact Sym2.mem_toFinset.2 (Sym2.out_fst_mem x)
  have hnotdel :=
    (Finset.mem_sdiff.1 (hsubset hout)).2
  exact hnotdel (Finset.mem_image.2 ⟨x, hxsel, rfl⟩)

/-- A linear edge bound for crossing-free subfamilies gives the pointwise
inequality needed by the sampling proof. -/
lemma selectedEdges_le_linear_add_crossings
    (A : ℕ) (E : Finset (Sym2 V)) (X : Finset (Sym2 (Sym2 V)))
    (hX : ∀ x ∈ X, x.toFinset ⊆ E)
    (hsparse : ∀ (S : Finset V) (F : Finset (Sym2 V)),
      F ⊆ E → (∀ e ∈ F, e.toFinset ⊆ S) →
      CrossingFree X F → #F ≤ A * #S)
    {k N : ℕ} (hk : k ≤ N) (ω : V → Fin N) :
    #(selectedEdges hk E ω) ≤
      A * #(selectedVertices hk ω) + #(selectedCrossings hk X ω) := by
  let F := selectedEdges hk E ω
  let XS := X.filter fun x => x.toFinset ⊆ F
  let D := crossingDeletion XS
  have hFD : #(F \ D) ≤ A * #(selectedVertices hk ω) := by
    apply hsparse (selectedVertices hk ω) (F \ D)
    · exact fun e he => selectedEdges_subset hk E ω (Finset.mem_sdiff.1 he).1
    · intro e he
      exact ((mem_selectedEdges hk E ω e).1
        (Finset.mem_sdiff.1 he).1).2
    · exact sdiff_crossingDeletion_crossingFree X F
  have hD : #(F ∩ D) ≤ #XS := by
    exact (Finset.card_le_card (Finset.inter_subset_right)).trans
      (card_crossingDeletion_le XS)
  have hsplit : #F = #(F \ D) + #(F ∩ D) := by
    rw [Finset.card_sdiff_add_card_inter]
  have hXS :
      #XS = #(selectedCrossings hk X ω) := by
    congr 1
    ext x
    simp only [XS, selectedCrossings, selectedObjects, Finset.mem_filter]
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro v hv
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.1 hv
      have heF := hx.2 he
      exact (mem_selectedVertices hk ω v).1
        (((mem_selectedEdges hk E ω e).1 heF).2 hve)
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro e he
      have heE := hX x hx.1 he
      refine (mem_selectedEdges hk E ω e).2 ⟨heE, ?_⟩
      intro v hv
      exact (mem_selectedVertices hk ω v).2
        (hx.2 v (Finset.mem_biUnion.2 ⟨e, he, hv⟩))
  calc
    #F = #(F \ D) + #(F ∩ D) := hsplit
    _ ≤ A * #(selectedVertices hk ω) + #XS := Nat.add_le_add hFD hD
    _ = A * #(selectedVertices hk ω) +
        #(selectedCrossings hk X ω) := by rw [hXS]

/-- Averaging the pointwise deletion inequality over independent uniform
colourings gives the crossing-lemma sampling inequality. -/
lemma sampling_inequality
    (A : ℕ) (E : Finset (Sym2 V)) (X : Finset (Sym2 (Sym2 V)))
    (hE : ∀ e ∈ E, ¬e.IsDiag)
    (hX : ∀ x ∈ X, x.toFinset ⊆ E)
    (hXfour : ∀ x ∈ X, #(crossingVertices x) = 4)
    (hsparse : ∀ (S : Finset V) (F : Finset (Sym2 V)),
      F ⊆ E → (∀ e ∈ F, e.toFinset ⊆ S) →
      CrossingFree X F → #F ≤ A * #S)
    {k N : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    ((k : ℝ) / N) ^ 2 * (#E : ℝ) ≤
      A * ((k : ℝ) / N) * Fintype.card V +
        ((k : ℝ) / N) ^ 4 * (#X : ℝ) := by
  classical
  let Ω := V → Fin N
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  letI : Nonempty Ω := inferInstance
  have hpoint (ω : Ω) :
      (#(selectedEdges hk E ω) : ℝ) ≤
        A * (#(selectedVertices hk ω) : ℝ) +
          (#(selectedCrossings hk X ω) : ℝ) := by
    exact_mod_cast
      selectedEdges_le_linear_add_crossings A E X hX hsparse hk ω
  have havg :
      uniformAverage Ω
          (fun ω => (#(selectedEdges hk E ω) : ℝ)) ≤
        uniformAverage Ω
          (fun ω => A * (#(selectedVertices hk ω) : ℝ) +
            (#(selectedCrossings hk X ω) : ℝ)) :=
    uniformAverage_mono Ω hpoint
  have hV :
      uniformAverage Ω
          (fun ω => (#(selectedVertices hk ω) : ℝ)) =
        (Fintype.card V : ℝ) * ((k : ℝ) / N) := by
    have h :=
      uniformAverage_card_selectedObjects (V := V) hN hk
        (Finset.univ : Finset V) (fun v => {v}) (r := 1)
        (by simp)
    simpa [selectedVertices, selectedObjects, mul_comm] using h
  have hEdges :
      uniformAverage Ω
          (fun ω => (#(selectedEdges hk E ω) : ℝ)) =
        (#E : ℝ) * ((k : ℝ) / N) ^ 2 := by
    exact uniformAverage_card_selectedObjects (V := V) hN hk
      E Sym2.toFinset fun e he => Sym2.card_toFinset_of_not_isDiag e (hE e he)
  have hCrossings :
      uniformAverage Ω
          (fun ω => (#(selectedCrossings hk X ω) : ℝ)) =
        (#X : ℝ) * ((k : ℝ) / N) ^ 4 := by
    exact uniformAverage_card_selectedObjects (V := V) hN hk
      X crossingVertices hXfour
  rw [uniformAverage_add, uniformAverage_nat_mul, hEdges, hV,
    hCrossings] at havg
  nlinarith

/-- The resulting cubic crossing bound for a finite abstract drawing. -/
lemma cubic_edge_bound
    (A : ℕ) (hA : 0 < A)
    (E : Finset (Sym2 V)) (X : Finset (Sym2 (Sym2 V)))
    (hV : 0 < Fintype.card V)
    (hlarge : 2 * A * Fintype.card V < #E)
    (hE : ∀ e ∈ E, ¬e.IsDiag)
    (hX : ∀ x ∈ X, x.toFinset ⊆ E)
    (hXfour : ∀ x ∈ X, #(crossingVertices x) = 4)
    (hsparse : ∀ (S : Finset V) (F : Finset (Sym2 V)),
      F ⊆ E → (∀ e ∈ F, e.toFinset ⊆ S) →
      CrossingFree X F → #F ≤ A * #S) :
    (#E : ℝ) ^ 3 ≤
      8 * (A : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 * (#X : ℝ) := by
  have hEN : 0 < #E := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) hA) hV) hlarge.le
  have hk : 2 * A * Fintype.card V ≤ #E := hlarge.le
  have hs := sampling_inequality A E X hE hX hXfour hsparse hEN hk
  apply Submission.CrossingArithmetic.cubic_of_chosen_sampling_inequality
    (v := (Fintype.card V : ℝ)) (e := (#E : ℝ))
    (x := (#X : ℝ)) (A := (A : ℝ))
  · exact_mod_cast hV
  · exact_mod_cast hA
  · positivity
  · exact_mod_cast hlarge
  · norm_num [Nat.cast_mul] at hs ⊢
    simpa [mul_assoc] using hs

end Submission.CrossingSystem
