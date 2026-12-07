import Submission.Obl.Configuration__existsPoweredPairDirection.SimplexCube
import Submission.Obl.Configuration__existsPoweredPairDirection.Symmetrize

open Convexity Set Topology Function ContinuousMap
open scoped unitInterval

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

variable {J : Type*} [DecidableEq J]

def wallFace (j : J) (b : Bool) : Face J := Function.update (fun _ ↦ none) j (some b)

theorem cell_wall (j : J) (b : Bool) (x : Box J) : x ∈ cell (wallFace j b) ↔ x j = tip b := by
  constructor
  · intro h; exact h j b (by simp [wallFace])
  · intro h i c hi
    by_cases he : i = j
    · subst i; simpa [wallFace, h] using congrArg (Option.elim · (tip b) tip) hi
    · simp [wallFace, Function.update_of_ne he] at hi

def twoWalls (i j : J) : Face J := Function.update (wallFace j true) i (some false)

theorem cell_twoWalls {i j : J} (hij : i ≠ j) (x : Box J) :
    x ∈ cell (twoWalls i j) ↔ x i = 0 ∧ x j = 1 := by
  constructor
  · intro h
    exact ⟨h i false (by simp [twoWalls]), h j true (by simp [twoWalls,hij.symm,wallFace])⟩
  · rintro ⟨hi,hj⟩ k b he
    by_cases hk : k = i
    · subst k
      have : false = b := by simpa [twoWalls] using he
      exact this ▸ hi
    · apply ((cell_wall j true x).mpr hj) k b
      simpa [twoWalls,hk] using he

abbrev Prism (n : ℕ) := I × Delta n

def prismRead (n : ℕ) : C(Box (Fin (n+2)), Prism n) :=
  ⟨fun x ↦ (x 0,fromCube n (fun i ↦ x i.succ)),
    (continuous_apply 0).prodMk ((fromCube n).continuous.comp
      (continuous_pi fun i ↦ continuous_apply i.succ))⟩

def prismWrite (n : ℕ) : C(Prism n,Box (Fin (n+2))) :=
  ⟨fun z ↦ Fin.cons z.1 (toUpper n z.2), continuous_pi (fun i ↦ Fin.cases
    continuous_fst (fun j ↦ ((continuous_apply j).comp (toUpper n).continuous).comp continuous_snd) i)⟩

theorem prismRead_write {n : ℕ} (z : Prism n) : prismRead n (prismWrite n z) = z :=
  Prod.ext rfl (fromCube_toUpper z.2)

structure PrismRule (n : ℕ) (M G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] where
  D : ℕ
  positive : 0 < D
  op : (M → C(Prism n,G)) → C(Prism n,G)
  permute : ∀ a (e : Equiv.Perm M), op (a ∘ e) = op a
  single : ∀ a i, (∀ j, j ≠ i → a j = 1) → op a = a i ^ D
  cap : ∀ (side : Bool) a b, (∀ j p, a j (tip side,p) = b j (tip side,p)) →
    ∀ p, op a (tip side,p) = op b (tip side,p)
  side : ∀ (i : Fin (n+1)) a b,
    (∀ j (z : Prism n), z.2.weights i = 0 → a j z = b j z) →
    ∀ z : Prism n, z.2.weights i = 0 → op a z = op b z

variable {n : ℕ} {M G : Type*} [Fintype M] [DecidableEq M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]

/-- Transfer face-local symmetric products to a prism. On a simplex face the embedding
lies on a lower cubical facet and at least one upper cubical facet. -/
theorem exists_prism_rule : Nonempty (PrismRule n M G) := by
  obtain ⟨A,hA⟩ := exists_symmetric_rule (J := Fin (n+2)) (M := M) (G := G)
  let lift (a : M → C(Prism n,G)) : Tuple (Fin (n+2)) M G := fun j ↦ (a j).comp (prismRead n)
  let op (a : M → C(Prism n,G)) := (A.op (lift a)).comp (prismWrite n)
  refine ⟨⟨A.D,A.positive,op,?_,?_,?_,?_⟩⟩
  · intro a e
    ext z
    exact hA (fun _ ↦ none) (lift a) e (show prismWrite n z ∈ cell (fun _ ↦ none) by
      intro j b h; contradiction)
  · intro a i h
    have ht (j) (hj : j ≠ i) : lift a j = 1 := by simp [lift,h j hj]
    ext z
    change A.op (lift a) (prismWrite n z) = (a i z) ^ A.D
    rw [A.single _ i ht]
    simp [lift,prismRead_write]
  · intro b a c h p
    apply A.restrict_face (wallFace 0 b) (lift a) (lift c) _ ((cell_wall _ _ _).mpr rfl)
    intro j x hx
    have he := (cell_wall 0 b x).mp hx
    change a j (x 0,_) = c j (x 0,_)
    rw [he]
    apply h
  · intro i a c h z hz
    obtain ⟨j,hj⟩ := toUpper_hits z.2
    have hi : toUpper n z.2 i = 0 := Subtype.ext (by change z.2.weights i / _ = 0; rw [hz,zero_div])
    have hij : i ≠ j := by rintro rfl; exact zero_ne_one (hi.symm.trans hj)
    have hij' := (Fin.succ_injective _).ne hij
    have hc := cell_twoWalls hij'
    apply A.restrict_face (twoWalls i.succ j.succ) (lift a) (lift c) _ ((hc _).mpr ⟨hi,hj⟩)
    intro k x hx
    obtain ⟨hx₁,hx₂⟩ := (hc x).mp hx
    apply h
    change (fromCube n (fun k ↦ x k.succ)).weights i = 0
    rw [fromCube_of_upper (fun k ↦ x k.succ) (j := j) hx₂, hx₁]
    exact zero_div _

end
end Submission.Obl.Configuration__existsPoweredPairDirection
