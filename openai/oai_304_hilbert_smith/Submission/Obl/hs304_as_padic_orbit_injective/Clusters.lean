import Mathlib

namespace Submission.Obl.hs304_as_padic_orbit_injective

noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

def proximityGraph (S : Set X) (ε : ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : X) (y : X) < ε
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def SameCluster (S : Set X) (ε : ℝ) (x y : X) : Prop :=
  ∃ (hx : x ∈ S) (hy : y ∈ S),
    (proximityGraph S ε).Reachable ⟨x, hx⟩ ⟨y, hy⟩

theorem SameCluster.refl {S : Set X} {ε : ℝ} {x : X} (hx : x ∈ S) :
    SameCluster S ε x x := ⟨hx, hx, .rfl⟩

theorem SameCluster.symm {S : Set X} {ε : ℝ} {x y : X}
    (h : SameCluster S ε x y) : SameCluster S ε y x := by
  obtain ⟨hx, hy, hxy⟩ := h
  exact ⟨hy, hx, hxy.symm⟩

theorem SameCluster.trans {S : Set X} {ε : ℝ} {x y z : X}
    (hxy : SameCluster S ε x y) (hyz : SameCluster S ε y z) :
    SameCluster S ε x z := by
  obtain ⟨hx, hy, hxy⟩ := hxy
  obtain ⟨_, hz, hyz⟩ := hyz
  exact ⟨hx, hz, hxy.trans hyz⟩

theorem sameCluster_of_dist_lt {S : Set X} {ε : ℝ} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : dist x y < ε) : SameCluster S ε x y := by
  by_cases heq : x = y
  · subst y
    exact SameCluster.refl hx
  · exact ⟨hx, hy, SimpleGraph.Adj.reachable
      (G := proximityGraph S ε) ⟨by simpa using heq, hxy⟩⟩

theorem SameCluster.mono {S T : Set X} {ε : ℝ} (hST : S ⊆ T) {x y : X}
    (h : SameCluster S ε x y) : SameCluster T ε x y := by
  obtain ⟨hx, hy, hxy⟩ := h
  let f : proximityGraph S ε →g proximityGraph T ε :=
    { toFun := fun z => ⟨z.val, hST z.property⟩
      map_rel' := fun {x y} h => ⟨fun heq =>
        h.1 (Subtype.ext (congrArg (fun z : T => (z : X)) heq)), h.2⟩ }
  exact ⟨hST hx, hST hy, hxy.map f⟩

def clusterAnchor (S : Set X) (ε : ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ S then
    ((Quot.out ((proximityGraph S ε).connectedComponentMk ⟨x, hx⟩) : S) : X)
  else x

theorem clusterAnchor_mem {S : Set X} {ε : ℝ} {x : X} (hx : x ∈ S) :
    clusterAnchor S ε x ∈ S := by
  simp only [clusterAnchor, dif_pos hx]
  exact Subtype.property _

theorem sameCluster_anchor {S : Set X} {ε : ℝ} {x : X} (hx : x ∈ S) :
    SameCluster S ε x (clusterAnchor S ε x) := by
  refine ⟨hx, clusterAnchor_mem hx, ?_⟩
  have heq : (⟨clusterAnchor S ε x, clusterAnchor_mem hx⟩ : S) =
      Quot.out ((proximityGraph S ε).connectedComponentMk ⟨x, hx⟩) := by
    apply Subtype.ext
    simp only [clusterAnchor, dite_eq_left hx]
  rw [heq]
  exact SimpleGraph.ConnectedComponent.exact
    (Quot.out_eq ((proximityGraph S ε).connectedComponentMk ⟨x, hx⟩)).symm

theorem SameCluster.anchor_eq {S : Set X} {ε : ℝ} {x y : X}
    (h : SameCluster S ε x y) : clusterAnchor S ε x = clusterAnchor S ε y := by
  obtain ⟨hx, hy, hxy⟩ := h
  simp only [clusterAnchor, dif_pos hx, dif_pos hy,
    SimpleGraph.ConnectedComponent.sound hxy]

theorem proximity_walk_dist_le {S : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    {x y : S} (w : (proximityGraph S ε).Walk x y) :
    dist (x : X) (y : X) ≤ w.length * ε := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    calc
      dist (x : X) (z : X) ≤ dist (x : X) (y : X) + dist (y : X) (z : X) :=
        dist_triangle _ _ _
      _ ≤ ε + w.length * ε := add_le_add h.2.le ih
      _ = (w.length + 1 : ℕ) * ε := by push_cast; ring

theorem SameCluster.dist_le {S : Set X} [Finite S] {ε : ℝ} (hε : 0 ≤ ε)
    {x y : X} (h : SameCluster S ε x y) : dist x y ≤ Nat.card S * ε := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨hx, hy, hxy⟩ := h
  apply hxy.elim_path
  intro w
  have hlen : w.val.length ≤ Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.le_of_lt w.property.length_lt
  exact (proximity_walk_dist_le hε w.val).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hε)

end

end Submission.Obl.hs304_as_padic_orbit_injective
