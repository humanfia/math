-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Combinatorics/OrderedSpanningTree.lean, DifferentialGeometry/Topology/Attachment/QuotientIteration.lean, DifferentialGeometry/Topology/Attachment/BoundaryGluing.lean, DifferentialGeometry/Topology/Attachment/SequentialGluing.lean, DifferentialGeometry/Topology/ThreeManifold/PartialRealizationSeam.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Setoid.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Submission.DG.Topology.ThreeManifold.PartialRealizationAnalytic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Combinatorics/OrderedSpanningTree.lean ======
section


namespace DifferentialGeometry.Topology

namespace SimpleGraph

private lemma exists_lt_of_mem_take {V : Type*} {l : List V} {k : ℕ} {y : V}
    (hy : y ∈ l.take k) : ∃ j : Fin l.length, (j : ℕ) < k ∧ l.get j = y := by
  obtain ⟨j, hj, hjget⟩ := List.mem_take_iff_getElem.mp hy
  exact ⟨⟨j, lt_of_lt_of_le hj (Nat.min_le_right _ _)⟩,
    lt_of_lt_of_le hj (Nat.min_le_left _ _), by simpa [List.get_eq_getElem] using hjget⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_expansion (G : SimpleGraph V) (hG : G.Connected) :
    ∀ N : ℕ, ∀ S : Finset V, (Finset.univ \ S).card ≤ N → S.Nonempty →
      ∃ (W : List V) (E : List (Sym2 V)),
        W.Nodup ∧ E.length = W.length ∧
          Disjoint W.toFinset S ∧ S ∪ W.toFinset = Finset.univ ∧
          ∀ (k : ℕ) (hk : k < W.length),
            ∃ y ∈ S ∪ (W.take k).toFinset,
              E[k]? = some (s(y, W.get ⟨k, hk⟩)) ∧ G.Adj y (W.get ⟨k, hk⟩) := by
  classical
  intro N
  induction N with
  | zero =>
      intro S hN hS
      have hSU : S = Finset.univ := by
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
          by_contra h
          exact hne (Finset.eq_univ_iff_forall.mpr fun x => by
            simpa using not_exists.mp h x)
        have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      exact ⟨[], [], by simp, by simp, by simp [hSU], by simp [hSU], by simp⟩
  | succ N ih =>
      intro S hN hS
      by_cases hSU : S = Finset.univ
      · exact ⟨[], [], by simp, by simp, by simp [hSU], by simp [hSU], by simp⟩
      · obtain ⟨x, hxS⟩ : ∃ x, x ∉ S := by
          by_contra h
          exact hSU (Finset.eq_univ_iff_forall.mpr fun x => by
            simpa using not_exists.mp h x)
        obtain ⟨s, hsS⟩ := hS
        obtain ⟨p⟩ := hG s x
        have hex : ∃ i, i ≤ p.length ∧ p.getVert i ∉ S :=
          ⟨p.length, le_rfl, by rw [p.getVert_length]; exact hxS⟩
        let i := Nat.find hex
        have hi_le : i ≤ p.length := (Nat.find_spec hex).1
        have hi_not : p.getVert i ∉ S := (Nat.find_spec hex).2
        have hi_pos : 0 < i := by
          rcases Nat.eq_zero_or_pos i with h | h
          · rw [h, p.getVert_zero] at hi_not
            exact absurd hsS hi_not
          · exact h
        have hprev : p.getVert (i - 1) ∈ S := by
          by_contra hc
          exact Nat.find_min hex (by omega) ⟨by omega, hc⟩
        have hadj : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
          have h := p.adj_getVert_succ (i := i - 1) (by omega)
          have h' : i - 1 + 1 = i := by omega
          rwa [h'] at h
        have hcard : (Finset.univ \ insert (p.getVert i) S).card ≤ N := by
          rw [Finset.sdiff_insert, Finset.card_erase_of_mem]
          · omega
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not⟩
        obtain ⟨W', E', hWn', hlen', hdisj', hcov', hstep'⟩ :=
          ih (insert (p.getVert i) S) hcard ⟨p.getVert i, Finset.mem_insert_self _ _⟩
        have hx'W : p.getVert i ∉ W' := by
          intro hmem
          exact Finset.disjoint_left.mp hdisj' (List.mem_toFinset.mpr hmem)
            (Finset.mem_insert_self _ _)
        refine ⟨p.getVert i :: W', s(p.getVert (i - 1), p.getVert i) :: E',
          ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨hx'W, hWn'⟩
        · simp [hlen']
        · rw [List.toFinset_cons, Finset.disjoint_insert_left]
          exact ⟨hi_not, Finset.disjoint_left.mpr fun z hzW hzS =>
            Finset.disjoint_left.mp hdisj' hzW (Finset.mem_insert_of_mem hzS)⟩
        · have hcov'' : insert (p.getVert i) (S ∪ W'.toFinset) = Finset.univ := by
            rw [← Finset.insert_union]
            exact hcov'
          rw [List.toFinset_cons, Finset.union_insert]
          exact hcov''
        · intro k hk
          rcases k with _ | k
          · exact ⟨p.getVert (i - 1), Finset.mem_union_left _ hprev, by simp, hadj⟩
          · have hkW : k < W'.length := by
              simp only [List.length_cons] at hk
              omega
            obtain ⟨y, hy, hget, hadj'⟩ := hstep' k hkW
            refine ⟨y, ?_, ?_, ?_⟩
            · have hy' : y ∈ insert (p.getVert i) (S ∪ (W'.take k).toFinset) := by
                rw [← Finset.insert_union]
                exact hy
              rw [List.take_succ_cons, List.toFinset_cons, Finset.union_insert]
              exact hy'
            · simpa only [List.getElem?_cons_succ, List.get_cons_succ] using hget
            · simpa only [List.get_cons_succ] using hadj'

theorem exists_rooted_orderedSpanningTree (G : SimpleGraph V) (hG : G.Connected) (root : V) :
    ∃ (W : List V) (E : List (Sym2 V)),
      W.Nodup ∧ E.length = W.length ∧ root ∉ W.toFinset ∧
        insert root W.toFinset = Finset.univ ∧
        ∀ (k : ℕ) (hk : k < W.length),
          ∃ y ∈ insert root (W.take k).toFinset,
            E[k]? = some (s(y, W.get ⟨k, hk⟩)) ∧ G.Adj y (W.get ⟨k, hk⟩) := by
  obtain ⟨W, E, hW, hlen, hdisj, hcov, hstep⟩ :=
    exists_expansion G hG (Finset.univ \ {root}).card {root} le_rfl
      (Finset.singleton_nonempty root)
  refine ⟨W, E, hW, hlen, ?_, ?_, ?_⟩
  · intro hmem
    exact Finset.disjoint_left.mp hdisj hmem (Finset.mem_singleton_self root)
  · rw [← Finset.singleton_union]
    exact hcov
  · intro k hk
    obtain ⟨y, hy, hstepk⟩ := hstep k hk
    rw [Finset.singleton_union] at hy
    exact ⟨y, hy, hstepk⟩

theorem exists_spanningTree_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    ∃ T : Set (Sym2 V), T ⊆ G.edgeSet ∧ T.Finite ∧ T.ncard + 1 = Fintype.card V ∧
      (Fintype.card G.edgeSet - T.ncard) + Fintype.card V = Fintype.card G.edgeSet + 1 ∧
      (SimpleGraph.fromEdgeSet T).IsTree := by
  classical
  let root := Classical.choice hG.nonempty
  obtain ⟨W, E, hW, hlen, hroot, hcov, hstep⟩ :=
    exists_rooted_orderedSpanningTree G hG root
  set T : Set (Sym2 V) := (E.toFinset : Set (Sym2 V)) with hT
  have hTcard : T.ncard = E.toFinset.card := by
    rw [hT]
    exact Set.ncard_coe_finset E.toFinset
  have hsub : ∀ e ∈ E.toFinset, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨k, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp he)
    have hk : (k : ℕ) < W.length := by
      rw [← hlen]
      exact k.isLt
    obtain ⟨y, -, hget, hadj⟩ := hstep (k : ℕ) hk
    have hEq : E.get k = s(y, W.get ⟨(k : ℕ), hk⟩) := by
      obtain ⟨_, hget'⟩ := List.getElem?_eq_some_iff.mp hget
      simpa [List.get_eq_getElem] using hget'
    rw [hEq, SimpleGraph.mem_edgeSet]
    exact hadj
  have hcardV : Nat.card V = W.length + 1 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hcov,
      Finset.card_insert_of_notMem hroot, List.toFinset_card_of_nodup hW]
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet T
  have hAdjH : ∀ {a b : V}, s(a, b) ∈ E.toFinset → H.Adj a b := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨hab, ((SimpleGraph.mem_edgeSet G).mp (hsub (s(a, b)) hab)).ne⟩
  have hreach : ∀ (k : ℕ) (hk : k < W.length), H.Reachable root (W.get ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        obtain ⟨y, hy, hget, hadj⟩ := hstep k hk
        have hzy : s(y, W.get ⟨k, hk⟩) ∈ E.toFinset := by
          have hkE : k < E.length := by rw [hlen]; exact hk
          have hEq : E.get ⟨k, hkE⟩ = s(y, W.get ⟨k, hk⟩) := by
            obtain ⟨_, hget'⟩ := List.getElem?_eq_some_iff.mp hget
            simpa [List.get_eq_getElem] using hget'
          have hmem : E.get ⟨k, hkE⟩ ∈ E := by
            rw [List.get_eq_getElem]
            exact List.getElem_mem hkE
          rw [← hEq]
          exact List.mem_toFinset.mpr hmem
        have hAdjHy : H.Adj y (W.get ⟨k, hk⟩) := hAdjH hzy
        rcases Finset.mem_insert.mp hy with rfl | hyW
        · exact hAdjHy.reachable
        · obtain ⟨j, hjk, hjget⟩ := exists_lt_of_mem_take (List.mem_toFinset.mp hyW)
          have hrec : H.Reachable root (W.get j) := ih (j : ℕ) hjk j.isLt
          exact hrec.trans (by rw [hjget]; exact hAdjHy.reachable)
  have hreachAll : ∀ w : V, H.Reachable root w := by
    intro w
    rcases eq_or_ne w root with rfl | hwne
    · exact SimpleGraph.Reachable.rfl
    · have hw : w ∈ W.toFinset := by
        rcases Finset.mem_insert.mp (hcov ▸ Finset.mem_univ w) with h | h
        · exact absurd h hwne
        · exact h
      obtain ⟨k, hkget⟩ := List.get_of_mem (List.mem_toFinset.mp hw)
      rw [← hkget]
      exact hreach (k : ℕ) k.isLt
  have hconn : H.Connected := by
    exact (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨root, hreachAll⟩
  have hle1 : Nat.card V ≤ Nat.card (↥H.edgeSet) + 1 := hconn.card_vert_le_card_edgeSet_add_one
  have hcardEset : Nat.card (↥(E.toFinset : Set (Sym2 V))) = E.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hle2 : Nat.card (↥H.edgeSet) ≤ E.toFinset.card := by
    have hset : H.edgeSet ⊆ (E.toFinset : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have h := Nat.card_le_card_of_injective (Set.inclusion hset) (Set.inclusion_injective hset)
    rwa [hcardEset] at h
  have hle3 : E.toFinset.card ≤ E.length := List.toFinset_card_le E
  have hcardE : E.toFinset.card = E.length := by
    have h1 : W.length + 1 ≤ E.toFinset.card + 1 := by
      calc W.length + 1 = Nat.card V := hcardV.symm
        _ ≤ Nat.card (↥H.edgeSet) + 1 := hle1
        _ ≤ E.toFinset.card + 1 := Nat.add_le_add_right hle2 1
    omega
  have hedge : Nat.card (↥H.edgeSet) = E.toFinset.card := by
    have hset : H.edgeSet = (E.toFinset : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      exact ⟨fun he => (Set.mem_sdiff e).mp he |>.1,
        fun he => Set.mem_sdiff e |>.mpr ⟨he, fun hdiag =>
          SimpleGraph.not_isDiag_of_mem_edgeSet G (hsub e he) hdiag⟩⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardGE : E.toFinset.card ≤ Nat.card (↥G.edgeSet) := by
    have hset : (E.toFinset : Set (Sym2 V)) ⊆ G.edgeSet := fun e he => hsub e he
    have h := Nat.card_le_card_of_injective (Set.inclusion hset) (Set.inclusion_injective hset)
    rwa [hcardEset] at h
  have htree : H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by rw [hedge, hcardE, hlen, hcardV]⟩
  refine ⟨T, ?_, ?_, ?_, ?_, htree⟩
  · rw [hT]
    exact fun e he => hsub e he
  · rw [hT]
    exact E.toFinset.finite_toSet
  · rw [hTcard, hcardE, hlen, ← Nat.card_eq_fintype_card, hcardV]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hTcard, hcardE, hlen, hcardV]
    omega

end SimpleGraph

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/OrderedSpanningTree.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/QuotientIteration.lean ======
section


set_option autoImplicit false
noncomputable section

namespace Quotient

@[simp]
theorem mapRight_mk {α : Type*} {r s : Setoid α} (h : r ≤ s) (a : α) :
    Quot.mapRight h (Quotient.mk'' a) = (Quotient.mk'' a : Quotient s) := rfl

@[simp]
theorem mapRight_refl {α : Type*} (r : Setoid α) (x : Quotient r) :
    Quot.mapRight (le_refl r) x = x := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

end Quotient

open Set Function Topology

namespace DifferentialGeometry.Topology

variable {P : Type*} [TopologicalSpace P]

def quotientQuotientMap {r s : Setoid P} (h : r ≤ s) :
    Quotient (Setoid.ker (Quot.mapRight h)) → Quotient s :=
  Quotient.lift (fun w => Quot.mapRight h w) (fun _ _ hw => hw)

theorem continuous_quotientQuotientMap {r s : Setoid P} (h : r ≤ s) :
    Continuous (quotientQuotientMap h) :=
  Continuous.quotient_lift (continuous_quot_map (fun _ _ hab => h hab) continuous_id)
    (fun _ _ hw => hw)

def quotientQuotientMapInv {r s : Setoid P} (h : r ≤ s) :
    Quotient s → Quotient (Setoid.ker (Quot.mapRight h)) :=
  Quotient.lift (fun a => Quotient.mk'' (Quotient.mk'' a))
    (fun _ _ hab => Quotient.sound (Quotient.sound hab))

theorem continuous_quotientQuotientMapInv {r s : Setoid P} (h : r ≤ s) :
    Continuous (quotientQuotientMapInv h) :=
  Continuous.quotient_lift
    (continuous_quotient_mk'.comp (continuous_quotient_mk' :
      Continuous (Quotient.mk'' : P → Quotient r)))
    (fun _ _ hab => Quotient.sound (Quotient.sound hab))

omit [TopologicalSpace P] in
theorem quotientQuotientMap_leftInverse {r s : Setoid P} (h : r ≤ s) :
    Function.LeftInverse (quotientQuotientMapInv h) (quotientQuotientMap h) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ w => induction w using Quotient.inductionOn with | _ a => rfl

omit [TopologicalSpace P] in
theorem quotientQuotientMap_rightInverse {r s : Setoid P} (h : r ≤ s) :
    Function.RightInverse (quotientQuotientMapInv h) (quotientQuotientMap h) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ a => rfl

def quotientQuotientHomeomorph {r s : Setoid P} (h : r ≤ s) :
    Quotient (Setoid.ker (Quot.mapRight h)) ≃ₜ Quotient s where
  toFun := quotientQuotientMap h
  invFun := quotientQuotientMapInv h
  left_inv := quotientQuotientMap_leftInverse h
  right_inv := quotientQuotientMap_rightInverse h
  continuous_toFun := continuous_quotientQuotientMap h
  continuous_invFun := continuous_quotientQuotientMapInv h

def quotientQuotientHomeomorphComap {r : Setoid P} (u : Setoid (Quotient r)) :
    Quotient u ≃ₜ Quotient (Setoid.comap (Quotient.mk'' : P → Quotient r) u) := by
  have hle : r ≤ Setoid.comap (Quotient.mk'' : P → Quotient r) u := fun x y hxy => by
    have hxy' : (Quotient.mk'' x : Quotient r) = Quotient.mk'' y := Quotient.sound hxy
    change u (Quotient.mk'' x) (Quotient.mk'' y)
    exact hxy' ▸ u.refl _
  have hmap : ∀ a : P, Quot.mapRight hle (Quotient.mk'' a) =
      (Quotient.mk'' a : Quotient (Setoid.comap (Quotient.mk'' : P → Quotient r) u)) :=
    fun _ => rfl
  have hker : ∀ x y, u x y ↔ Setoid.ker (Quot.mapRight hle) x y := by
    intro x y
    change u x y ↔ Quot.mapRight hle x = Quot.mapRight hle y
    constructor
    · intro hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          have hab : Setoid.comap (Quotient.mk'' : P → Quotient r) u a b := hxy
          exact Quotient.sound hab
    · intro hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          rw [hmap a, hmap b] at hxy
          exact Quotient.exact
            (s := Setoid.comap (Quotient.mk'' : P → Quotient r) u) hxy
  let e : Quotient u ≃ₜ Quotient (Setoid.ker (Quot.mapRight hle)) :=
    Homeomorph.Quotient.congrRight hker
  exact e.trans (quotientQuotientHomeomorph hle)

theorem ker_mapRight_homeomorph_congr {P' : Type*} [TopologicalSpace P']
    {r s : Setoid P} {r' s' : Setoid P'} (h : r ≤ s) (h' : r' ≤ s')
    (e : P ≃ₜ P') (hr : ∀ x y, r x y ↔ r' (e x) (e y))
    (hs : ∀ x y, s x y ↔ s' (e x) (e y)) :
    ∀ x y, Setoid.ker (Quot.mapRight h) x y ↔
      Setoid.ker (Quot.mapRight h') ((Homeomorph.Quotient.congr e hr) x)
        ((Homeomorph.Quotient.congr e hr) y) := by
  have key : ∀ z : Quotient r, Quot.mapRight h' ((Homeomorph.Quotient.congr e hr) z) =
      (Homeomorph.Quotient.congr e hs) (Quot.mapRight h z) := by
    intro z
    induction z using Quotient.inductionOn with
    | _ a => rfl
  intro x y
  change Quot.mapRight h x = Quot.mapRight h y ↔
    Quot.mapRight h' ((Homeomorph.Quotient.congr e hr) x) =
      Quot.mapRight h' ((Homeomorph.Quotient.congr e hr) y)
  rw [key x, key y]
  exact ⟨fun hxy => congrArg (Homeomorph.Quotient.congr e hs) hxy,
    fun hxy => (Homeomorph.Quotient.congr e hs).injective hxy⟩

@[simp]
theorem quotientQuotientHomeomorph_mk {r s : Setoid P} (h : r ≤ s) (x : Quotient r) :
    quotientQuotientHomeomorph h (Quotient.mk'' x) = Quot.mapRight h x := rfl

theorem quotientQuotientHomeomorph_mk_mk {r s : Setoid P} (h : r ≤ s) (a : P) :
    quotientQuotientHomeomorph h (Quotient.mk'' (Quotient.mk'' a)) = Quotient.mk'' a := by
  simp only [quotientQuotientHomeomorph_mk, Quotient.mapRight_mk]

@[simp]
theorem quotientQuotientHomeomorph_symm_mk {r s : Setoid P} (h : r ≤ s) (a : P) :
    (quotientQuotientHomeomorph h).symm (Quotient.mk'' a)
      = Quotient.mk'' (Quotient.mk'' a) := rfl

@[simp]
theorem quotientQuotientHomeomorphComap_mk_mk {r : Setoid P} (u : Setoid (Quotient r))
    (a : P) :
    quotientQuotientHomeomorphComap u (Quotient.mk'' (Quotient.mk'' a))
      = Quotient.mk'' a := rfl

@[simp]
theorem quotientQuotientHomeomorphComap_symm_mk {r : Setoid P} (u : Setoid (Quotient r))
    (a : P) :
    (quotientQuotientHomeomorphComap u).symm (Quotient.mk'' a)
      = Quotient.mk'' (Quotient.mk'' a) := rfl

theorem quotientQuotientHomeomorph_refl_mk (r : Setoid P) (x : Quotient r) :
    quotientQuotientHomeomorph (le_refl r) (Quotient.mk'' x) = x := by
  simp only [quotientQuotientHomeomorph_mk, Quotient.mapRight_refl]

@[simp]
theorem quotientQuotientHomeomorph_refl_symm (r : Setoid P) (x : Quotient r) :
    (quotientQuotientHomeomorph (le_refl r)).symm x = Quotient.mk'' x := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

theorem quotientQuotientHomeomorph_naturality
    {P' : Type*} [TopologicalSpace P'] {r s : Setoid P} {r' s' : Setoid P'}
    (h : r ≤ s) (h' : r' ≤ s') (e : P ≃ₜ P')
    (hr : ∀ x y, r x y ↔ r' (e x) (e y)) (hs : ∀ x y, s x y ↔ s' (e x) (e y)) :
    (quotientQuotientHomeomorph h).trans (Homeomorph.Quotient.congr e hs) =
      (Homeomorph.Quotient.congr (Homeomorph.Quotient.congr e hr)
        (ker_mapRight_homeomorph_congr h h' e hr hs)
        : Quotient (Setoid.ker (Quot.mapRight h)) ≃ₜ
          Quotient (Setoid.ker (Quot.mapRight h'))).trans
        (quotientQuotientHomeomorph h') := by
  ext z
  induction z using Quotient.inductionOn with
  | _ x => induction x using Quotient.inductionOn with | _ a =>
      simp only [Homeomorph.trans_apply]
      rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/QuotientIteration.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/BoundaryGluing.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Topology

universe u v

theorem isClosed_range_of_continuous_of_compactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosed (range f) := by
  simpa [Set.image_univ] using (isCompact_univ (X := X)).image hf |>.isClosed

theorem isClosed_class_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) (a : X) :
    IsClosed {y : X | r a y} := by
  have hset : {y : X | r a y}
      = Prod.snd '' ({p : X × X | r p.1 p.2} ∩ ({a} ×ˢ univ)) := by
    ext y
    constructor
    · intro hy
      exact ⟨(a, y), ⟨hy, ⟨rfl, trivial⟩⟩, rfl⟩
    · rintro ⟨⟨c, b⟩, ⟨hrc, hca, -⟩, hb⟩
      change r c b at hrc
      have hca' : c = a := hca
      have hb' : b = y := hb
      rw [hca', hb'] at hrc
      exact hrc
  rw [hset]
  exact ((hr.inter (isClosed_singleton.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

theorem isClosedMap_quotient_mk_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) :
    IsClosedMap (Quotient.mk' : X → Quotient r) := by
  intro C hC
  rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isClosed_preimage]
  have hset : (Quotient.mk' : X → Quotient r) ⁻¹'
        ((Quotient.mk' : X → Quotient r) '' C)
      = Prod.snd '' ({p : X × X | r p.1 p.2} ∩ C ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨c, hc, hcx⟩
      exact ⟨(c, x), ⟨(Quotient.eq' (s₁ := r)).mp hcx, hc, trivial⟩, rfl⟩
    · rintro ⟨⟨c, y⟩, ⟨hrc, hc, -⟩, hy⟩
      change r c y at hrc
      have hy' : y = x := hy
      rw [hy'] at hrc
      exact ⟨c, hc, Quotient.sound' hrc⟩
  rw [hset]
  exact ((hr.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

theorem isOpen_quotient_mk_image_of_saturated {X : Type*} [TopologicalSpace X] {r : Setoid X}
    {W : Set X} (hW : ∀ x y, r x y → (x ∈ W ↔ y ∈ W)) (ho : IsOpen W) :
    IsOpen ((Quotient.mk' : X → Quotient r) '' W) := by
  rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isOpen_preimage]
  have hpre : (Quotient.mk' : X → Quotient r) ⁻¹'
      ((Quotient.mk' : X → Quotient r) '' W) = W := by
    ext x
    constructor
    · rintro ⟨w, hw, hwx⟩
      exact (hW w x ((Quotient.eq' (s₁ := r)).mp hwx)).mp hw
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hpre]
  exact ho

theorem t2Space_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) :
    T2Space (Quotient r) := by
  have hclosed : IsClosedMap (Quotient.mk' : X → Quotient r) :=
    isClosedMap_quotient_mk_of_isClosed_rel hr
  rw [t2Space_iff]
  intro q₁ q₂ hne
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hc₁ : IsClosed {y : X | r x₁ y} := isClosed_class_of_isClosed_rel hr x₁
  have hc₂ : IsClosed {y : X | r x₂ y} := isClosed_class_of_isClosed_rel hr x₂
  have hdj : Disjoint {y : X | r x₁ y} {y : X | r x₂ y} := by
    rw [Set.disjoint_left]
    intro y hy hz
    exact hne (Quotient.sound' (r.trans hy (r.symm hz)))
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hdjU⟩ := normal_separation hc₁ hc₂ hdj
  have hW₁ : IsOpen {z : X | ∀ y : X, r z y → y ∈ U₁} := by
    have hcl : IsClosed ((Quotient.mk' : X → Quotient r) '' U₁ᶜ) :=
      hclosed U₁ᶜ hU₁.isClosed_compl
    have hpre : (Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₁ᶜ)
        = {z : X | ∃ y : X, y ∉ U₁ ∧ r z y} := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, r.symm ((Quotient.eq' (s₁ := r)).mp hzy)⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, Quotient.sound' (r.symm hzy)⟩
    have hset : {z : X | ∀ y : X, r z y → y ∈ U₁}
        = ((Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₁ᶜ))ᶜ := by
      ext z
      rw [hpre]
      change (∀ y : X, r z y → y ∈ U₁) ↔ ¬ (∃ y : X, y ∉ U₁ ∧ r z y)
      exact ⟨fun h hc => by obtain ⟨y, hy, hry⟩ := hc; exact hy (h y hry),
        fun h y hry => by by_contra hy; exact h ⟨y, hy, hry⟩⟩
    rw [hset]
    exact hcl.isOpen_compl.preimage continuous_quotient_mk'
  have hW₂ : IsOpen {z : X | ∀ y : X, r z y → y ∈ U₂} := by
    have hcl : IsClosed ((Quotient.mk' : X → Quotient r) '' U₂ᶜ) :=
      hclosed U₂ᶜ hU₂.isClosed_compl
    have hpre : (Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₂ᶜ)
        = {z : X | ∃ y : X, y ∉ U₂ ∧ r z y} := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, r.symm ((Quotient.eq' (s₁ := r)).mp hzy)⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, Quotient.sound' (r.symm hzy)⟩
    have hset : {z : X | ∀ y : X, r z y → y ∈ U₂}
        = ((Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₂ᶜ))ᶜ := by
      ext z
      rw [hpre]
      change (∀ y : X, r z y → y ∈ U₂) ↔ ¬ (∃ y : X, y ∉ U₂ ∧ r z y)
      exact ⟨fun h hc => by obtain ⟨y, hy, hry⟩ := hc; exact hy (h y hry),
        fun h y hry => by by_contra hy; exact h ⟨y, hy, hry⟩⟩
    rw [hset]
    exact hcl.isOpen_compl.preimage continuous_quotient_mk'
  have hsat₁ : ∀ x y, r x y →
      (x ∈ {z : X | ∀ w : X, r z w → w ∈ U₁} ↔
        y ∈ {z : X | ∀ w : X, r z w → w ∈ U₁}) := by
    intro x y hxy
    exact ⟨fun h w hw => h w (r.trans hxy hw), fun h w hw => h w (r.trans (r.symm hxy) hw)⟩
  have hsat₂ : ∀ x y, r x y →
      (x ∈ {z : X | ∀ w : X, r z w → w ∈ U₂} ↔
        y ∈ {z : X | ∀ w : X, r z w → w ∈ U₂}) := by
    intro x y hxy
    exact ⟨fun h w hw => h w (r.trans hxy hw), fun h w hw => h w (r.trans (r.symm hxy) hw)⟩
  have hdjW : Disjoint {z : X | ∀ y : X, r z y → y ∈ U₁}
      {z : X | ∀ y : X, r z y → y ∈ U₂} := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hdjU.le_bot ⟨hz₁ z (r.refl z), hz₂ z (r.refl z)⟩
  refine ⟨_, _, isOpen_quotient_mk_image_of_saturated hsat₁ hW₁,
    isOpen_quotient_mk_image_of_saturated hsat₂ hW₂, ⟨x₁, fun y hy => hs₁ hy, rfl⟩,
    ⟨x₂, fun y hy => hs₂ hy, rfl⟩, ?_⟩
  rw [Set.disjoint_left] at hdjW ⊢
  rintro q ⟨z, hz₁, rfl⟩ ⟨z', hz₂, hzq⟩
  have hz'z : r z' z := (Quotient.eq' (s₁ := r)).mp hzq
  exact hdjW hz₁ (fun y hy => hz₂ y (r.trans hz'z hy))

structure BoundaryGluing (X : Type u) [TopologicalSpace X] (ι : Type v) [Finite ι] where
  left : ι → Set X
  right : ι → Set X
  attaching : ∀ i, (left i) ≃ₜ (right i)
  isClosed_left : ∀ i, IsClosed (left i)
  isClosed_right : ∀ i, IsClosed (right i)
  disjoint_left_right : ∀ i, Disjoint (left i) (right i)
  disjoint_blocks : ∀ i j, i ≠ j → Disjoint (left i ∪ right i) (left j ∪ right j)

namespace BoundaryGluing

variable {X : Type u} {X' : Type v} {ι : Type*} [Finite ι]
variable [TopologicalSpace X] [TopologicalSpace X']

def block (G : BoundaryGluing X ι) (i : ι) : Set X := G.left i ∪ G.right i

theorem isClosed_block (G : BoundaryGluing X ι) (i : ι) : IsClosed (G.block i) :=
  (G.isClosed_left i).union (G.isClosed_right i)

open Classical in
def flip (G : BoundaryGluing X ι) (i : ι) : X → X := fun x =>
  if hx : x ∈ G.left i then G.attaching i ⟨x, hx⟩
  else if hx : x ∈ G.right i then (G.attaching i).symm ⟨x, hx⟩ else x

theorem flip_of_mem_left (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∈ G.left i) :
    G.flip i x = G.attaching i ⟨x, hx⟩ := by
  rw [flip, dite_eq_left hx]

theorem flip_of_mem_right (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∈ G.right i) :
    G.flip i x = (G.attaching i).symm ⟨x, hx⟩ := by
  rw [flip, dite_eq_right (fun h => (G.disjoint_left_right i).le_bot ⟨h, hx⟩), dite_eq_left hx]

theorem flip_of_notMem (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∉ G.block i) :
    G.flip i x = x := by
  rw [flip, dite_eq_right (fun h => hx (Or.inl h)), dite_eq_right (fun h => hx (Or.inr h))]

theorem flip_mem_block (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∈ G.block i) :
    G.flip i x ∈ G.block i := by
  rcases hx with hx | hx
  · rw [G.flip_of_mem_left hx]
    exact Or.inr (G.attaching i ⟨x, hx⟩).2
  · rw [G.flip_of_mem_right hx]
    exact Or.inl ((G.attaching i).symm ⟨x, hx⟩).2

theorem flip_attaching (G : BoundaryGluing X ι) (i : ι) (z : G.left i) :
    G.flip i ((G.attaching i z : X)) = (z : X) := by
  rw [G.flip_of_mem_right (G.attaching i z).2]
  have h : (⟨((G.attaching i) z : X), (G.attaching i z).2⟩ : ↥(G.right i)) = G.attaching i z :=
    Subtype.ext rfl
  exact congrArg Subtype.val (by rw [h, Homeomorph.symm_apply_apply])

theorem flip_symm_attaching (G : BoundaryGluing X ι) (i : ι) (w : G.right i) :
    G.flip i (((G.attaching i).symm w : X)) = (w : X) := by
  rw [G.flip_of_mem_left ((G.attaching i).symm w).2]
  have h : (⟨(((G.attaching i).symm w : X)), ((G.attaching i).symm w).2⟩ : ↥(G.left i))
      = (G.attaching i).symm w := Subtype.ext rfl
  exact congrArg Subtype.val (by rw [h, Homeomorph.apply_symm_apply])

theorem flip_involutive (G : BoundaryGluing X ι) (i : ι) : Function.Involutive (G.flip i) := by
  intro x
  rcases em (x ∈ G.left i) with hx | hx
  · rw [G.flip_of_mem_left hx, G.flip_attaching]
  · rcases em (x ∈ G.right i) with hx' | hx'
    · rw [G.flip_of_mem_right hx', G.flip_symm_attaching]
    · rw [G.flip_of_notMem (fun h => h.elim hx hx'), G.flip_of_notMem (fun h => h.elim hx hx')]

def rel (G : BoundaryGluing X ι) (x y : X) : Prop :=
  x = y ∨ ∃ i, x ∈ G.block i ∧ y = G.flip i x

private theorem isEquivalence_of_blocks {Y : Type*} {κ : Type*} {block : κ → Set Y}
    (hdisj : Pairwise fun i j => Disjoint (block i) (block j)) {f : κ → Y → Y}
    (hflip : ∀ i, Function.Involutive (f i)) (hmem : ∀ i, ∀ x ∈ block i, f i x ∈ block i) :
    Equivalence fun x y => x = y ∨ ∃ i, x ∈ block i ∧ y = f i x := by
  refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
  · rintro x y (rfl | ⟨i, hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hy ▸ hmem i x hx, by rw [hy, hflip i x]⟩
  · rintro x y z hxy hyz
    rcases hxy with rfl | ⟨i, hx, hy⟩
    · exact hyz
    rcases hyz with rfl | ⟨j, hx', hz⟩
    · exact Or.inr ⟨i, hx, hy⟩
    · have hyi : y ∈ block i := by rw [hy]; exact hmem i x hx
      have hij : i = j := by
        by_contra h
        exact (hdisj h).le_bot ⟨hyi, hx'⟩
      subst hij
      exact Or.inl (by rw [hz, hy, hflip i x])

theorem isEquivalence_rel (G : BoundaryGluing X ι) : Equivalence G.rel :=
  isEquivalence_of_blocks (block := G.block) (fun _ _ hij => G.disjoint_blocks _ _ hij)
    (fun i => G.flip_involutive i) (fun _ _ hx => G.flip_mem_block hx)

def setoid (G : BoundaryGluing X ι) : Setoid X := ⟨G.rel, G.isEquivalence_rel⟩

theorem rel_of_mem_left (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∈ G.left i) :
    G.rel x (G.attaching i ⟨x, hx⟩) :=
  Or.inr ⟨i, Or.inl hx, (G.flip_of_mem_left hx).symm⟩

theorem rel_of_mem_right (G : BoundaryGluing X ι) {i : ι} {x : X} (hx : x ∈ G.right i) :
    G.rel x ((G.attaching i).symm ⟨x, hx⟩) :=
  Or.inr ⟨i, Or.inr hx, (G.flip_of_mem_right hx).symm⟩

theorem rel_of_attaching (G : BoundaryGluing X ι) (i : ι) (z : G.left i) :
    G.rel ((G.attaching i z : X)) (z : X) :=
  Or.inr ⟨i, Or.inr (G.attaching i z).2, (G.flip_attaching i z).symm⟩

theorem isClosed_setOf_rel (G : BoundaryGluing X ι) [T2Space X] [CompactSpace X] :
    IsClosed {p : X × X | G.rel p.1 p.2} := by
  have hgraph : ∀ i, IsClosed (range fun z : (G.left i) =>
      ((z : X), (G.attaching i z : X))) := fun i => by
    have hc : CompactSpace (G.left i) := isCompact_iff_compactSpace.mp (G.isClosed_left i).isCompact
    exact isClosed_range_of_continuous_of_compactSpace
      (continuous_subtype_val.prodMk (continuous_subtype_val.comp (G.attaching i).continuous))
  have hgraph' : ∀ i, IsClosed (range fun z : (G.left i) =>
      ((G.attaching i z : X), (z : X))) := fun i => by
    have hc : CompactSpace (G.left i) := isCompact_iff_compactSpace.mp (G.isClosed_left i).isCompact
    exact isClosed_range_of_continuous_of_compactSpace
      ((continuous_subtype_val.comp (G.attaching i).continuous).prodMk continuous_subtype_val)
  have hset : {p : X × X | G.rel p.1 p.2} = diagonal X ∪ ⋃ i,
      (range fun z : (G.left i) => ((z : X), (G.attaching i z : X)))
        ∪ (range fun z : (G.left i) => ((G.attaching i z : X), (z : X))) := by
    ext p
    constructor
    · intro hp
      rcases hp with hxy | ⟨i, hx, hy⟩
      · exact Or.inl (Set.mem_diagonal_iff.mpr hxy)
      · refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
        rcases hx with hx | hx
        · refine Or.inl ⟨⟨p.1, hx⟩, ?_⟩
          rw [G.flip_of_mem_left hx] at hy
          exact Prod.ext rfl hy.symm
        · refine Or.inr ⟨(G.attaching i).symm ⟨p.1, hx⟩, ?_⟩
          rw [G.flip_of_mem_right hx] at hy
          exact Prod.ext
            (congrArg Subtype.val ((G.attaching i).apply_symm_apply ⟨p.1, hx⟩)) hy.symm
    · intro hp
      rcases hp with h | h
      · exact Or.inl (Set.mem_diagonal_iff.mp h)
      · obtain ⟨i, h | h⟩ := mem_iUnion.mp h
        · obtain ⟨z, hz⟩ := h
          rw [← hz]
          exact G.rel_of_mem_left z.2
        · obtain ⟨z, hz⟩ := h
          rw [← hz]
          exact G.rel_of_attaching i z
  rw [hset]
  exact isClosed_diagonal.union (isClosed_iUnion_of_finite fun i => (hgraph i).union (hgraph' i))

instance instT2SpaceQuotient (G : BoundaryGluing X ι) [T2Space X] [CompactSpace X] :
    T2Space (Quotient G.setoid) :=
  t2Space_quotient_of_isClosed_rel G.isClosed_setOf_rel

theorem eq_of_rel_of_notMem (G : BoundaryGluing X ι) {x y : X}
    (hx : ∀ i, x ∉ G.block i) (h : G.rel x y) : x = y := by
  rcases h with rfl | ⟨i, hx', -⟩
  · rfl
  · exact absurd hx' (hx i)

theorem injOn_quotientMk (G : BoundaryGluing X ι) :
    InjOn (Quotient.mk'' : X → Quotient G.setoid) {x : X | ∀ i, x ∉ G.block i} := by
  intro x hx y hy hxy
  exact G.eq_of_rel_of_notMem hx ((Quotient.eq' (s₁ := G.setoid)).mp hxy)

def congrHomeomorph (G : BoundaryGluing X ι) (G' : BoundaryGluing X' ι) (e : X ≃ₜ X')
    (h : ∀ x y, G.rel x y ↔ G'.rel (e x) (e y)) :
    Quotient G.setoid ≃ₜ Quotient G'.setoid :=
  Homeomorph.Quotient.congr e h

def restrict (G : BoundaryGluing X ι) (s : Set ι) : BoundaryGluing X s where
  left i := G.left i.1
  right i := G.right i.1
  attaching i := G.attaching i.1
  isClosed_left i := G.isClosed_left i.1
  isClosed_right i := G.isClosed_right i.1
  disjoint_left_right i := G.disjoint_left_right i.1
  disjoint_blocks i j hij := G.disjoint_blocks i.1 j.1 fun h => hij (Subtype.ext h)

theorem block_restrict (G : BoundaryGluing X ι) (s : Set ι) (i : s) :
    (G.restrict s).block i = G.block i.1 := rfl

theorem flip_restrict (G : BoundaryGluing X ι) (s : Set ι) (i : s) :
    (G.restrict s).flip i = G.flip i.1 := rfl

theorem rel_restrict_iff (G : BoundaryGluing X ι) (s : Set ι) (x y : X) :
    (G.restrict s).rel x y ↔
      x = y ∨ ∃ i : s, x ∈ G.block i.1 ∧ y = G.flip i.1 x :=
  Iff.rfl

theorem rel_restrict_imp (G : BoundaryGluing X ι) (s : Set ι) {x y : X}
    (h : (G.restrict s).rel x y) : G.rel x y := by
  rcases h with h | ⟨i, hx, hy⟩
  · exact Or.inl h
  · exact Or.inr ⟨i.1, hx, hy⟩

theorem setoid_restrict_le (G : BoundaryGluing X ι) (s : Set ι) :
    (G.restrict s).setoid ≤ G.setoid :=
  fun _ _ h => G.rel_restrict_imp s h

theorem rel_restrict_univ_iff (G : BoundaryGluing X ι) (x y : X) :
    (G.restrict univ).rel x y ↔ G.rel x y := by
  refine ⟨G.rel_restrict_imp univ, fun h => ?_⟩
  rcases h with h | ⟨i, hx, hy⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨i, trivial⟩, hx, hy⟩

theorem setoid_restrict_univ (G : BoundaryGluing X ι) :
    (G.restrict univ).setoid = G.setoid :=
  Setoid.ext (G.rel_restrict_univ_iff · ·)

theorem setoid_restrict_empty (G : BoundaryGluing X ι) :
    (G.restrict (∅ : Set ι)).setoid = ⊥ := by
  refine Setoid.ext fun x y => ?_
  change (G.restrict (∅ : Set ι)).rel x y ↔ x = y
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | ⟨i, -⟩
  · exact h
  · exact absurd i.2 (Set.notMem_empty i.1)

def successiveQuotientHomeomorph (G : BoundaryGluing X ι) (s : Set ι) :
    Quotient (Setoid.ker (Quot.mapRight (G.setoid_restrict_le s))) ≃ₜ Quotient G.setoid :=
  quotientQuotientHomeomorph (G.setoid_restrict_le s)

def isEmpty (X : Type u) [TopologicalSpace X] : BoundaryGluing X Empty where
  left i := nomatch i
  right i := nomatch i
  attaching i := nomatch i
  isClosed_left i := nomatch i
  isClosed_right i := nomatch i
  disjoint_left_right i := nomatch i
  disjoint_blocks i := nomatch i

theorem rel_isEmpty (X : Type u) [TopologicalSpace X] (x y : X) :
    (isEmpty X).rel x y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | ⟨i, -⟩
  · exact h
  · exact isEmptyElim i

theorem setoid_isEmpty (X : Type u) [TopologicalSpace X] : (isEmpty X).setoid = ⊥ := by
  refine Setoid.ext fun x y => ?_
  change (isEmpty X).rel x y ↔ x = y
  exact rel_isEmpty X x y

def quotientHomeomorphIsEmpty (X : Type u) [TopologicalSpace X] :
    Quotient (isEmpty X).setoid ≃ₜ X :=
  (Homeomorph.Quotient.congrRight (fun x y => by rw [setoid_isEmpty])).trans
    Homeomorph.quotientBot

end BoundaryGluing

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/BoundaryGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/SequentialGluing.lean ======
section


noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Topology

namespace BoundaryGluing

variable {X : Type*} {ι : Type*} [TopologicalSpace X] [Finite ι]

theorem rel_restrict_union_iff (G : BoundaryGluing X ι) (s t : Set ι) (x y : X) :
    (G.restrict (s ∪ t)).rel x y ↔ (G.restrict s).rel x y ∨ (G.restrict t).rel x y := by
  rw [rel_restrict_iff, rel_restrict_iff, rel_restrict_iff]
  constructor
  · rintro (h | ⟨i, hx, hy⟩)
    · exact Or.inl (Or.inl h)
    · rcases i.2 with hs | ht
      · exact Or.inl (Or.inr ⟨⟨i.1, hs⟩, hx, hy⟩)
      · exact Or.inr (Or.inr ⟨⟨i.1, ht⟩, hx, hy⟩)
  · rintro (h | h)
    · rcases h with h | ⟨i, hx, hy⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨i.1, Or.inl i.2⟩, hx, hy⟩
    · rcases h with h | ⟨i, hx, hy⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨i.1, Or.inr i.2⟩, hx, hy⟩

theorem setoid_restrict_mono (G : BoundaryGluing X ι) {s t : Set ι} (h : s ⊆ t) :
    (G.restrict s).setoid ≤ (G.restrict t).setoid := by
  intro x y hxy
  change (G.restrict s).rel x y at hxy
  change (G.restrict t).rel x y
  rw [rel_restrict_iff] at hxy
  rcases hxy with hxy | ⟨i, hx, hy⟩
  · exact Or.inl hxy
  · exact Or.inr ⟨⟨i.1, h i.2⟩, hx, hy⟩

theorem setoid_restrict_union (G : BoundaryGluing X ι) (s t : Set ι) :
    (G.restrict (s ∪ t)).setoid = (G.restrict s).setoid ⊔ (G.restrict t).setoid := by
  have hleft : (G.restrict s).setoid ≤ (G.restrict s).setoid ⊔ (G.restrict t).setoid :=
    le_sup_left
  have hright : (G.restrict t).setoid ≤ (G.restrict s).setoid ⊔ (G.restrict t).setoid :=
    le_sup_right
  apply le_antisymm
  · intro x y hxy
    change (G.restrict (s ∪ t)).rel x y at hxy
    rw [rel_restrict_iff] at hxy
    rcases hxy with hxy | ⟨i, hx, hy⟩
    · exact hleft (Or.inl hxy)
    · rcases i.2 with hs | ht
      · exact hleft (Or.inr ⟨⟨i.1, hs⟩, hx, hy⟩)
      · exact hright (Or.inr ⟨⟨i.1, ht⟩, hx, hy⟩)
  · exact sup_le (G.setoid_restrict_mono Set.subset_union_left)
      (G.setoid_restrict_mono Set.subset_union_right)

theorem rel_restrict_insert_iff (G : BoundaryGluing X ι) (s : Set ι) (i : ι) (x y : X) :
    (G.restrict (insert i s)).rel x y ↔ (G.restrict s).rel x y ∨ (G.restrict {i}).rel x y := by
  have h : insert i s = s ∪ ({i} : Set ι) := by
    rw [Set.insert_eq, Set.union_comm]
  rw [h, G.rel_restrict_union_iff]

theorem setoid_restrict_insert (G : BoundaryGluing X ι) (s : Set ι) (i : ι) :
    (G.restrict (insert i s)).setoid =
      (G.restrict s).setoid ⊔ (G.restrict ({i} : Set ι)).setoid := by
  have h : insert i s = s ∪ ({i} : Set ι) := by
    rw [Set.insert_eq, Set.union_comm]
  rw [h, G.setoid_restrict_union]

theorem setoid_restrict_finset (G : BoundaryGluing X ι) (s : Finset ι) :
    (G.restrict (s : Set ι)).setoid = s.sup (fun i => (G.restrict ({i} : Set ι)).setoid) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.coe_empty, Finset.sup_empty]
      exact G.setoid_restrict_empty
  | insert i s _ ih =>
      rw [Finset.coe_insert, Finset.sup_insert, G.setoid_restrict_insert, ih, sup_comm]

section

variable [DecidableEq ι]

theorem setoid_restrict_list (G : BoundaryGluing X ι) (L : List ι) :
    (G.restrict (L.toFinset : Set ι)).setoid =
      L.toFinset.sup (fun i => (G.restrict ({i} : Set ι)).setoid) :=
  G.setoid_restrict_finset L.toFinset

theorem setoid_restrict_append_singleton (G : BoundaryGluing X ι) (L : List ι) (i : ι) :
    (G.restrict ((L ++ [i]).toFinset : Set ι)).setoid =
      (G.restrict (L.toFinset : Set ι)).setoid ⊔ (G.restrict ({i} : Set ι)).setoid := by
  have hfin : (L ++ [i]).toFinset = insert i L.toFinset := by
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
    tauto
  rw [hfin, Finset.coe_insert, G.setoid_restrict_insert]

theorem setoid_restrict_take_succ (G : BoundaryGluing X ι) (L : List ι) (k : ℕ)
    (hk : k < L.length) :
    (G.restrict ((L.take (k + 1)).toFinset : Set ι)).setoid =
      (G.restrict ((L.take k).toFinset : Set ι)).setoid ⊔
        (G.restrict ({L[k]} : Set ι)).setoid := by
  rw [← List.take_concat_get' L k hk]
  exact G.setoid_restrict_append_singleton (L.take k) L[k]

theorem foldl_sup_eq_restrict_list (G : BoundaryGluing X ι) (s : Set ι) (L : List ι) :
    L.foldl (fun acc i => acc ⊔ (G.restrict ({i} : Set ι)).setoid)
        (G.restrict s).setoid =
      (G.restrict (s ∪ (L.toFinset : Set ι))).setoid := by
  induction L generalizing s with
  | nil =>
      rw [List.foldl_nil, List.toFinset_nil, Finset.coe_empty, Set.union_empty]
  | cons i L ih =>
      have hset : (s ∪ ({i} : Set ι)) ∪ (L.toFinset : Set ι) =
          s ∪ ((i :: L).toFinset : Set ι) := by
        rw [List.toFinset_cons, Finset.coe_insert]
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff]
        tauto
      rw [List.foldl_cons, ← G.setoid_restrict_union s ({i} : Set ι),
        ih (s ∪ ({i} : Set ι)), hset]

end

variable (G : BoundaryGluing X ι) (s : Set ι) (i : ι)

def stepSetoid : Setoid (Quotient (G.restrict s).setoid) :=
  Setoid.ker (Quot.mapRight (G.setoid_restrict_mono (Set.subset_insert i s)))

def stepMap : Quotient (G.restrict s).setoid → Quotient (G.restrict (insert i s)).setoid :=
  Quot.mapRight (G.setoid_restrict_mono (Set.subset_insert i s))

theorem stepMap_mk (x : X) :
    G.stepMap s i (Quotient.mk'' x) =
      (Quotient.mk'' x : Quotient (G.restrict (insert i s)).setoid) := rfl

theorem continuous_stepMap : Continuous (G.stepMap s i) :=
  continuous_quot_map (G.setoid_restrict_mono (Set.subset_insert i s)) continuous_id

theorem stepSetoid_iff (a b : Quotient (G.restrict s).setoid) :
    G.stepSetoid s i a b ↔ a = b ∨ ∃ x : X, x ∈ G.block i ∧
      Quotient.mk'' x = a ∧ Quotient.mk'' (G.flip i x) = b := by
  constructor
  · intro hab
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        have hxy : (G.restrict (insert i s)).rel x y := by
          have h : (Quotient.mk'' x : Quotient (G.restrict (insert i s)).setoid) =
              Quotient.mk'' y := hab
          have h' := Quotient.exact h
          change (G.restrict (insert i s)).rel x y at h'
          exact h'
        rcases (G.rel_restrict_insert_iff s i x y).mp hxy with hxy' | hxy'
        · exact Or.inl (Quotient.sound' hxy')
        · rcases hxy' with hxy' | ⟨j, hxj, hyj⟩
          · exact Or.inl (by rw [hxy'])
          · have hji : (j : ι) = i := Set.mem_singleton_iff.mp j.2
            have hflip : (G.restrict ({i} : Set ι)).flip j = G.flip i := by
              change G.flip (j : ι) = G.flip i
              rw [hji]
            refine Or.inr ⟨x, ?_, rfl, ?_⟩
            · rw [← hji]
              exact hxj
            · rw [hyj, hflip]
  · rintro (h | ⟨x, hx, rfl, hb⟩)
    · rw [h]
    · rw [← hb]
      have hrel : (G.restrict ({i} : Set ι)).rel x (G.flip i x) :=
        Or.inr ⟨⟨i, Set.mem_singleton i⟩, hx, rfl⟩
      exact Quotient.sound' ((G.rel_restrict_insert_iff s i x (G.flip i x)).mpr (Or.inr hrel))

def stepQuotientHomeomorph :
    Quotient (G.stepSetoid s i) ≃ₜ Quotient (G.restrict (insert i s)).setoid :=
  quotientQuotientHomeomorph (G.setoid_restrict_mono (Set.subset_insert i s))

theorem stepSetoid_iff_block (a b : Quotient (G.restrict s).setoid) :
    G.stepSetoid s i a b ↔
      Relation.Map (G.restrict ({i} : Set ι)).rel
        (Quotient.mk'' : X → Quotient (G.restrict s).setoid)
        (Quotient.mk'' : X → Quotient (G.restrict s).setoid) a b := by
  rw [G.stepSetoid_iff]
  constructor
  · rintro (rfl | ⟨x, hx, hxa, hxb⟩)
    · obtain ⟨x, hx⟩ := Quotient.exists_rep a
      subst hx
      exact ⟨x, x, Or.inl rfl, rfl, rfl⟩
    · exact ⟨x, G.flip i x, Or.inr ⟨⟨i, Set.mem_singleton i⟩, hx, rfl⟩, hxa, hxb⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    rcases hxy with hxy | ⟨j, hxj, hyj⟩
    · exact Or.inl (by rw [← hx, ← hy, hxy])
    · have hji : (j : ι) = i := Set.mem_singleton_iff.mp j.2
      have hflip : (G.restrict ({i} : Set ι)).flip j = G.flip i := by
        change G.flip (j : ι) = G.flip i
        rw [hji]
      refine Or.inr ⟨x, ?_, hx, ?_⟩
      · rw [← hji]
        exact hxj
      · rw [← hy, hyj, hflip]

def quotientHomeomorphRestrictEmpty :
    Quotient (G.restrict (∅ : Set ι)).setoid ≃ₜ X :=
  (Homeomorph.Quotient.congrRight (fun x y => by
    rw [G.setoid_restrict_empty])).trans Homeomorph.quotientBot

end BoundaryGluing

namespace SimpleGraph

theorem exists_ordered_edgeList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) :
    ∃ (L : List G.edgeSet) (W : List V) (root : V),
      W.Nodup ∧ L.length = W.length ∧ root ∉ W.toFinset ∧
      insert root W.toFinset = Finset.univ ∧
      (∀ (k : ℕ) (hk : k < W.length),
        ∃ y ∈ insert root (W.take k).toFinset,
          (L.map Subtype.val)[k]? = some (s(y, W.get ⟨k, hk⟩)) ∧ G.Adj y (W.get ⟨k, hk⟩)) ∧
      L.length + 1 = Fintype.card V := by
  classical
  let root : V := Classical.choice hG.nonempty
  obtain ⟨W, E, hWn, hElen, hroot, hcov, hstep⟩ :=
    SimpleGraph.exists_rooted_orderedSpanningTree G hG root
  have hsub : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨k, rfl⟩ := List.get_of_mem he
    have hk : (k : ℕ) < W.length := by rw [← hElen]; exact k.isLt
    obtain ⟨y, -, hget, hadj⟩ := hstep (k : ℕ) hk
    have hEq : E.get k = s(y, W.get ⟨(k : ℕ), hk⟩) := by
      obtain ⟨_, hget'⟩ := List.getElem?_eq_some_iff.mp hget
      simpa [List.get_eq_getElem] using hget'
    rw [hEq]
    rw [SimpleGraph.mem_edgeSet]
    exact hadj
  let L : List G.edgeSet := E.attach.map fun x => ⟨x.1, hsub x.1 x.2⟩
  have hLval : L.map Subtype.val = E := by
    simp only [L, List.map_map, Function.comp_def]
    exact List.attach_map_subtype_val E
  have hcardV : Fintype.card V = W.length + 1 := by
    rw [← Finset.card_univ, ← hcov, Finset.card_insert_of_notMem hroot,
      List.toFinset_card_of_nodup hWn]
  have hLlen : L.length = E.length := by
    rw [← List.length_map (f := Subtype.val), hLval]
  refine ⟨L, W, root, hWn, ?_, hroot, hcov, ?_, ?_⟩
  · rw [hLlen, hElen]
  · intro k hk
    obtain ⟨y, hy, hget, hadj⟩ := hstep k hk
    refine ⟨y, hy, ?_, hadj⟩
    rw [hLval]
    exact hget
  · rw [hLlen, hElen, hcardV]

end SimpleGraph

namespace BoundaryGluing

theorem exists_foldl_sup_eq_restrict_of_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    {X : Type*} [TopologicalSpace X] (B : BoundaryGluing X G.edgeSet) :
    ∃ (L : List G.edgeSet) (W : List V) (root : V),
      W.Nodup ∧ L.length = W.length ∧ root ∉ W.toFinset ∧
      insert root W.toFinset = Finset.univ ∧
      (∀ (k : ℕ) (hk : k < W.length),
        ∃ y ∈ insert root (W.take k).toFinset,
          (L.map Subtype.val)[k]? = some (s(y, W.get ⟨k, hk⟩)) ∧ G.Adj y (W.get ⟨k, hk⟩)) ∧
      L.length + 1 = Fintype.card V ∧
      L.foldl (fun acc i => acc ⊔ (B.restrict ({i} : Set G.edgeSet)).setoid) ⊥ =
        (B.restrict (L.toFinset : Set G.edgeSet)).setoid := by
  obtain ⟨L, W, root, h1, h2, h3, h4, h5, h6⟩ := SimpleGraph.exists_ordered_edgeList G hG
  refine ⟨L, W, root, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [← B.setoid_restrict_empty]
  have h := B.foldl_sup_eq_restrict_list (∅ : Set G.edgeSet) L
  rw [Set.empty_union] at h
  exact h

end BoundaryGluing

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/SequentialGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PartialRealizationSeam.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

local instance seamClosedCellCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance seamClosedCellIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

universe u

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Tube" => S² × Set.Icc (-2 : ℝ) 2

theorem sphereToClosedCell_injective : Function.Injective sphereToClosedCell := by
  intro z w h
  exact Subtype.ext (congrArg (fun u : ClosedCell 3 => (u : EuclideanSpace ℝ (Fin 3))) h)

theorem isEmbedding_sphereToClosedCell : Topology.IsEmbedding sphereToClosedCell :=
  ⟨Topology.IsEmbedding.subtypeVal.isInducing.of_comp_iff.mp
      (show Topology.IsInducing
        ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ sphereToClosedCell)
        from Topology.IsInducing.subtypeVal),
    sphereToClosedCell_injective⟩

theorem tubeEndLevel_false_ne_true : tubeEndLevel false ≠ tubeEndLevel true := by
  intro h
  have hval := congrArg (fun t : Set.Icc (-2 : ℝ) 2 => (t : ℝ)) h
  rw [tubeEndLevel_false, tubeEndLevel_true] at hval
  norm_num at hval

theorem tubeEndLevel_ne {b b' : Bool} (h : b ≠ b') : tubeEndLevel b ≠ tubeEndLevel b' := by
  cases b <;> cases b'
  · exact absurd rfl h
  · exact tubeEndLevel_false_ne_true
  · exact fun hh => tubeEndLevel_false_ne_true hh.symm
  · exact absurd rfl h

namespace MarkedBall

variable {N : ClosedOrientedManifold.{u} 3}

theorem ball_ne_of_disjoint_neighborhood {B B' : MarkedBall N} (h : Disjoint B.neighborhood B'.neighborhood) :
    B.ball ≠ B'.ball := by
  intro hball
  have hx : B.ball (closedCellCenter 3) ∈ range B.ball := mem_range_self _
  exact (Set.disjoint_left.mp (disjoint_range_ball h) hx) (by rw [← hball]; exact hx)

end MarkedBall

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

theorem flagBoundary_injective (S : Finset G.Edge) (e : G.Edge) (b : Bool) :
    Function.Injective (G.flagBoundaryPoint S e b) := by
  intro z w h
  have hb : (G.flag e b).ball (sphereToClosedCell z) =
      (G.flag e b).ball (sphereToClosedCell w) := congrArg Subtype.val h
  exact sphereToClosedCell_injective ((G.flag e b).ball_embedding.isEmbedding.injective hb)

theorem isEmbedding_flagBoundaryPoint (S : Finset G.Edge) (e : G.Edge) (b : Bool) :
    Topology.IsEmbedding (G.flagBoundaryPoint S e b) :=
  ((G.flag e b).ball_embedding.isEmbedding.comp isEmbedding_sphereToClosedCell).codRestrict
    {x | x ∉ G.removedBallSet S (G.endpoint e b)} fun z => (G.flagBoundaryPoint S e b z).2

def stepLeftLeg (S : Finset G.Edge) (e : G.Edge) : Bool → S² → G.stepCarrier S e
  | false, z => Sum.inl (G.flagBoundaryPoint (insert e S) e false z)
  | true, z => Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z))

def stepTubeEndLeg (S : Finset G.Edge) (e : G.Edge) (b : Bool) : S² → G.stepCarrier S e :=
  fun z => Sum.inr (Sum.inl (z, tubeEndLevel b))

theorem isEmbedding_stepLeftLeg (S : Finset G.Edge) (e : G.Edge) (b : Bool) :
    Topology.IsEmbedding (G.stepLeftLeg S e b) := by
  cases b with
  | false =>
    exact Topology.IsEmbedding.inl.comp (isEmbedding_flagBoundaryPoint G (insert e S) e false)
  | true =>
    exact Topology.IsEmbedding.inr.comp (Topology.IsEmbedding.inr.comp
      (isEmbedding_flagBoundaryPoint G (insert e S) e true))

theorem isEmbedding_stepTubeEndLeg (S : Finset G.Edge) (e : G.Edge) (b : Bool) :
    Topology.IsEmbedding (G.stepTubeEndLeg S e b) :=
  Topology.IsEmbedding.inr.comp
    (Topology.IsEmbedding.inl.comp (isEmbedding_prodMkLeft (tubeEndLevel b)))

def stepAttaching (S : Finset G.Edge) (e : G.Edge) (b : Bool) :
    ↥(range (G.stepLeftLeg S e b)) ≃ₜ ↥(range (G.stepTubeEndLeg S e b)) :=
  ((isEmbedding_stepLeftLeg G S e b).toHomeomorph).symm.trans
    ((isEmbedding_stepTubeEndLeg G S e b).toHomeomorph)

def stepBoundaryGluing (S : Finset G.Edge) (e : G.Edge) :
    BoundaryGluing (G.stepCarrier S e) Bool where
  left b := range (G.stepLeftLeg S e b)
  right b := range (G.stepTubeEndLeg S e b)
  attaching b := stepAttaching G S e b
  isClosed_left b := isClosed_range_of_continuous_of_compactSpace
    (isEmbedding_stepLeftLeg G S e b).toIsInducing.continuous
  isClosed_right b := isClosed_range_of_continuous_of_compactSpace
    (isEmbedding_stepTubeEndLeg G S e b).toIsInducing.continuous
  disjoint_left_right b := by
    rw [Set.disjoint_left]
    intro x hx hy
    cases b with
    | false =>
      rcases hx with ⟨z, rfl⟩
      rcases hy with ⟨w, hw⟩
      have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel false)) : G.stepCarrier S e) =
          Sum.inl (G.flagBoundaryPoint (insert e S) e false z) := hw
      injection hw'
    | true =>
      rcases hx with ⟨z, rfl⟩
      rcases hy with ⟨w, hw⟩
      have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel true)) : G.stepCarrier S e) =
          Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z)) := hw
      injection hw' with h1
      injection h1
  disjoint_blocks i j hij := by
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx hy
      rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw' : (Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true w)) :
              G.stepCarrier S e) = Sum.inl (G.flagBoundaryPoint (insert e S) e false z) := hw
          injection hw'
        · have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel true)) : G.stepCarrier S e) =
              Sum.inl (G.flagBoundaryPoint (insert e S) e false z) := hw
          injection hw'
      · rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw' : (Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true w)) :
              G.stepCarrier S e) = Sum.inr (Sum.inl (z, tubeEndLevel false)) := hw
          injection hw' with h1
          injection h1
        · have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel true)) : G.stepCarrier S e) =
              Sum.inr (Sum.inl (z, tubeEndLevel false)) := hw
          injection hw' with h1
          injection h1 with h2
          injection h2 with _ h3
          exact tubeEndLevel_ne (by simp) h3
    · rw [Set.disjoint_left]
      intro x hx hy
      rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw' : (Sum.inl (G.flagBoundaryPoint (insert e S) e false w) :
              G.stepCarrier S e) =
              Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z)) := hw
          injection hw'
        · have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel false)) : G.stepCarrier S e) =
              Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z)) := hw
          injection hw' with h1
          injection h1
      · rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw' : (Sum.inl (G.flagBoundaryPoint (insert e S) e false w) :
              G.stepCarrier S e) = Sum.inr (Sum.inl (z, tubeEndLevel true)) := hw
          injection hw'
        · have hw' : (Sum.inr (Sum.inl (w, tubeEndLevel false)) : G.stepCarrier S e) =
              Sum.inr (Sum.inl (z, tubeEndLevel true)) := hw
          injection hw' with h1
          injection h1 with h2
          injection h2 with _ h3
          exact tubeEndLevel_ne (by simp) h3
    · exact absurd rfl hij

theorem stepAttaching_coe (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²)
    (hx : G.stepLeftLeg S e b z ∈ range (G.stepLeftLeg S e b)) :
    ((stepAttaching G S e b) ⟨G.stepLeftLeg S e b z, hx⟩ : G.stepCarrier S e) =
      G.stepTubeEndLeg S e b z := by
  have hstep : ((isEmbedding_stepLeftLeg G S e b).toHomeomorph).symm
      ⟨G.stepLeftLeg S e b z, hx⟩ = z := by
    refine ((isEmbedding_stepLeftLeg G S e b).toHomeomorph).injective ?_
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext
      (Topology.IsEmbedding.toHomeomorph_apply_coe (isEmbedding_stepLeftLeg G S e b) z)
  rw [stepAttaching, Homeomorph.trans_apply, hstep]
  exact Topology.IsEmbedding.toHomeomorph_apply_coe (isEmbedding_stepTubeEndLeg G S e b) z

theorem stepBoundaryGluing_attaching_coe (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²)
    (hx : G.stepLeftLeg S e b z ∈ (G.stepBoundaryGluing S e).left b) :
    ((G.stepBoundaryGluing S e).attaching b ⟨G.stepLeftLeg S e b z, hx⟩ :
        G.stepCarrier S e) = G.stepTubeEndLeg S e b z :=
  stepAttaching_coe G S e b z hx

theorem stepBoundaryGluing_attaching_symm_coe (S : Finset G.Edge) (e : G.Edge) (b : Bool)
    (z : S²) (hy : G.stepTubeEndLeg S e b z ∈ (G.stepBoundaryGluing S e).right b) :
    (((G.stepBoundaryGluing S e).attaching b).symm ⟨G.stepTubeEndLeg S e b z, hy⟩ :
        G.stepCarrier S e) = G.stepLeftLeg S e b z := by
  have hs : ((G.stepBoundaryGluing S e).attaching b).symm
      ⟨G.stepTubeEndLeg S e b z, hy⟩ =
      ⟨G.stepLeftLeg S e b z, mem_range_self z⟩ := by
    apply ((G.stepBoundaryGluing S e).attaching b).injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (stepBoundaryGluing_attaching_coe G S e b z (mem_range_self _)).symm
  exact congrArg Subtype.val hs

theorem stepBoundaryGluing_flip_left (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²) :
    (G.stepBoundaryGluing S e).flip b (G.stepLeftLeg S e b z) = G.stepTubeEndLeg S e b z := by
  rw [BoundaryGluing.flip_of_mem_left (G := G.stepBoundaryGluing S e) (mem_range_self _)]
  exact stepBoundaryGluing_attaching_coe G S e b z (mem_range_self _)

theorem stepBoundaryGluing_flip_right (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²) :
    (G.stepBoundaryGluing S e).flip b (G.stepTubeEndLeg S e b z) = G.stepLeftLeg S e b z := by
  rw [BoundaryGluing.flip_of_mem_right (G := G.stepBoundaryGluing S e) (mem_range_self _)]
  exact stepBoundaryGluing_attaching_symm_coe G S e b z (mem_range_self _)

theorem stepBoundaryGluing_rel_of_stepRel (S : Finset G.Edge) (e : G.Edge)
    {x y : G.stepCarrier S e} (h : G.stepRel S e x y) :
    (G.stepBoundaryGluing S e).rel x y := by
  have hsymm : ∀ {a b : G.stepCarrier S e}, (G.stepBoundaryGluing S e).rel a b →
      (G.stepBoundaryGluing S e).rel b a := fun hab =>
    (G.stepBoundaryGluing S e).isEquivalence_rel.symm hab
  rcases h with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · have hrel := BoundaryGluing.rel_of_attaching (G.stepBoundaryGluing S e) false
      ⟨G.stepLeftLeg S e false z, mem_range_self _⟩
    rw [stepBoundaryGluing_attaching_coe G S e false z (mem_range_self _)] at hrel
    exact hsymm hrel
  · have hrel := BoundaryGluing.rel_of_attaching (G.stepBoundaryGluing S e) false
      ⟨G.stepLeftLeg S e false z, mem_range_self _⟩
    rw [stepBoundaryGluing_attaching_coe G S e false z (mem_range_self _)] at hrel
    exact hrel
  · have hrel := BoundaryGluing.rel_of_attaching (G.stepBoundaryGluing S e) true
      ⟨G.stepLeftLeg S e true z, mem_range_self _⟩
    rw [stepBoundaryGluing_attaching_coe G S e true z (mem_range_self _)] at hrel
    exact hrel
  · have hrel := BoundaryGluing.rel_of_attaching (G.stepBoundaryGluing S e) true
      ⟨G.stepLeftLeg S e true z, mem_range_self _⟩
    rw [stepBoundaryGluing_attaching_coe G S e true z (mem_range_self _)] at hrel
    exact hsymm hrel

theorem stepBoundaryGluing_rel_of_eqvGen (S : Finset G.Edge) (e : G.Edge)
    {x y : G.stepCarrier S e} (h : Relation.EqvGen (G.stepRel S e) x y) :
    (G.stepBoundaryGluing S e).rel x y := by
  induction h with
  | rel a b hab => exact stepBoundaryGluing_rel_of_stepRel G S e hab
  | refl => exact Or.inl rfl
  | symm a b hab ih => exact (G.stepBoundaryGluing S e).isEquivalence_rel.symm ih
  | trans a b c hab hbc ih1 ih2 =>
    exact (G.stepBoundaryGluing S e).isEquivalence_rel.trans ih1 ih2

theorem eqvGen_stepRel_of_stepBoundaryGluing_rel (S : Finset G.Edge) (e : G.Edge)
    {x y : G.stepCarrier S e} (h : (G.stepBoundaryGluing S e).rel x y) :
    Relation.EqvGen (G.stepRel S e) x y := by
  rcases h with rfl | ⟨i, hx, hy⟩
  · exact Relation.EqvGen.refl x
  · subst hy
    cases i with
    | false =>
      rcases (mem_union x _ _).mp hx with hxl | hxr
      · obtain ⟨z, rfl⟩ := hxl
        rw [stepBoundaryGluing_flip_left]
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨z, rfl, rfl⟩)
      · obtain ⟨z, rfl⟩ := hxr
        rw [stepBoundaryGluing_flip_right]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
    | true =>
      rcases (mem_union x _ _).mp hx with hxl | hxr
      · obtain ⟨z, rfl⟩ := hxl
        rw [stepBoundaryGluing_flip_left]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr ⟨z, rfl, rfl⟩)))
      · obtain ⟨z, rfl⟩ := hxr
        rw [stepBoundaryGluing_flip_right]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))

theorem stepBoundaryGluing_rel_iff_eqvGen (S : Finset G.Edge) (e : G.Edge)
    (x y : G.stepCarrier S e) :
    (G.stepBoundaryGluing S e).rel x y ↔ Relation.EqvGen (G.stepRel S e) x y :=
  ⟨eqvGen_stepRel_of_stepBoundaryGluing_rel G S e,
    stepBoundaryGluing_rel_of_eqvGen G S e⟩

theorem eq_of_eqvGen_stepRel_of_notMem_block (S : Finset G.Edge) (e : G.Edge)
    {x y : G.stepCarrier S e} (hx : ∀ i : Bool, x ∉ (G.stepBoundaryGluing S e).block i)
    (h : Relation.EqvGen (G.stepRel S e) x y) : x = y :=
  BoundaryGluing.eq_of_rel_of_notMem (G.stepBoundaryGluing S e) hx
    ((stepBoundaryGluing_rel_iff_eqvGen G S e x y).mpr h)

def stepQuotientHomeomorphBoundaryGluing (S : Finset G.Edge) (e : G.Edge) :
    G.stepQuotient S e ≃ₜ Quotient (G.stepBoundaryGluing S e).setoid where
  toFun := Quot.lift (fun x => Quotient.mk'' x)
    (fun _ _ hab => Quotient.sound (stepBoundaryGluing_rel_of_stepRel G S e hab))
  invFun := Quotient.lift (fun x => Quot.mk (G.stepRel S e) x)
    (fun _ _ hab => Quot.eq.mpr ((stepBoundaryGluing_rel_iff_eqvGen G S e _ _).mp hab))
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
  continuous_invFun := Continuous.quotient_lift continuous_quot_mk _

theorem stepBoundaryGluing_setoid_eq_sup (S : Finset G.Edge) (e : G.Edge) :
    (G.stepBoundaryGluing S e).setoid =
      ((G.stepBoundaryGluing S e).restrict ({false} : Set Bool)).setoid ⊔
        ((G.stepBoundaryGluing S e).restrict ({true} : Set Bool)).setoid := by
  have huniv : (({false} : Set Bool) ∪ {true}) = univ := by
    ext b
    cases b <;> simp
  have hsup := BoundaryGluing.setoid_restrict_union (G.stepBoundaryGluing S e)
    ({false} : Set Bool) {true}
  rw [huniv, BoundaryGluing.setoid_restrict_univ] at hsup
  exact hsup

theorem t2Space_stepQuotient (S : Finset G.Edge) (e : G.Edge)
    [CompactSpace (G.stepCarrier S e)] : T2Space (G.stepQuotient S e) :=
  Homeomorph.t2Space (G.stepQuotientHomeomorphBoundaryGluing S e).symm

abbrev assemblyCarrier (S : Finset G.Edge) : Type u :=
  (Σ v : G.Vertex, G.puncturedCarrier S v) ⊕
    (Σ f : {f : G.Edge // f ∈ S}, G.cylinderCarrier f.1)

def stepAssemblyRel (S : Finset G.Edge) (e : G.Edge) :
    G.assemblyCarrier (insert e S) → G.assemblyCarrier (insert e S) → Prop :=
  fun x y =>
    (∃ z : S², x = Sum.inl ⟨G.endpoint e false,
        G.flagBoundaryPoint (insert e S) e false z⟩ ∧
      y = Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel false)⟩) ∨
    (∃ z : S², y = Sum.inl ⟨G.endpoint e false,
        G.flagBoundaryPoint (insert e S) e false z⟩ ∧
      x = Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel false)⟩) ∨
    (∃ z : S², x = Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel true)⟩ ∧
      y = Sum.inl ⟨G.endpoint e true,
        G.flagBoundaryPoint (insert e S) e true z⟩) ∨
    (∃ z : S², y = Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel true)⟩ ∧
      x = Sum.inl ⟨G.endpoint e true,
        G.flagBoundaryPoint (insert e S) e true z⟩)

theorem stepAssemblyRel_quot_mk_pointSet (S : Finset G.Edge) (e : G.Edge) :
    Continuous (Quot.mk (G.stepAssemblyRel S e)) ∧
      Function.Surjective (Quot.mk (G.stepAssemblyRel S e)) ∧
      (∀ z : S², Quot.mk (G.stepAssemblyRel S e)
          (Sum.inl ⟨G.endpoint e false,
            G.flagBoundaryPoint (insert e S) e false z⟩) =
        Quot.mk (G.stepAssemblyRel S e)
          (Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel false)⟩)) ∧
      (∀ z : S², Quot.mk (G.stepAssemblyRel S e)
          (Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel true)⟩) =
        Quot.mk (G.stepAssemblyRel S e)
          (Sum.inl ⟨G.endpoint e true,
            G.flagBoundaryPoint (insert e S) e true z⟩)) ∧
      (∀ p q : G.assemblyCarrier (insert e S),
        Quot.mk (G.stepAssemblyRel S e) p = Quot.mk (G.stepAssemblyRel S e) q →
          Relation.EqvGen (G.stepAssemblyRel S e) p q) :=
  ⟨continuous_quot_mk, Quot.exists_rep, fun z => Quot.sound (Or.inl ⟨z, rfl, rfl⟩),
    fun z => Quot.sound (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))),
    fun _ _ h => Quot.eq.mp h⟩

end MarkedManifoldGraph

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge} {e : G.Edge}

structure FlagMarking (P : PartialRealization G S) where
  marked : (e : G.Edge) → (b : Bool) → e ∉ S → MarkedBall P.realization
  transport : ∀ (e : G.Edge) (b : Bool) (he : e ∉ S) (x : ClosedCell 3),
    (marked e b he).ball x = P.vertexPiece (G.endpoint e b) (G.flagBallPoint S e b he x)
  neighborhood_disjoint : ∀ (e e' : G.Edge) (b b' : Bool) (he : e ∉ S) (he' : e' ∉ S),
    (e, b) ≠ (e', b') → Disjoint (marked e b he).neighborhood (marked e' b' he').neighborhood

namespace FlagMarking

variable {P : PartialRealization G S} (M : P.FlagMarking)

def toSurvivingFlag (e : G.Edge) (he : e ∉ S) : MarkedBall P.realization :=
  M.marked e false he

theorem disjoint_toSurvivingFlag (e e' : G.Edge) (he : e ∉ S) (he' : e' ∉ S) (hne : e ≠ e') :
    Disjoint (M.toSurvivingFlag e he).neighborhood (M.toSurvivingFlag e' he').neighborhood :=
  M.neighborhood_disjoint e e' false false he he' fun h => hne (Prod.mk.inj h).1

theorem toSurvivingFlag_transport (e : G.Edge) (he : e ∉ S) (x : ClosedCell 3) :
    (M.toSurvivingFlag e he).ball x = P.vertexPiece (G.endpoint e false)
      (G.flagBallPoint S e false he x) :=
  M.transport e false he x

end FlagMarking

def flagMarkingOneVertexLoopEmpty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    (oneVertexLoopEmpty N B B' hdisj).FlagMarking where
  marked := fun _ b _ => if b then B' else B
  transport := fun _ _ _ _ => rfl
  neighborhood_disjoint := fun _ _ b b' _ _ hne => by
    have hbb : b ≠ b' := fun h => hne (Prod.ext rfl h)
    exact MarkedManifoldGraph.disjoint_neighborhood_if_flags_ne hdisj hbb

theorem not_flagMarkerTransport_constBall_oneVertexLoopEmpty
    (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    ¬ (oneVertexLoopEmpty N B B' hdisj).FlagMarkerTransport (fun _ => B)
      PUnit.unit (Finset.notMem_empty PUnit.unit) := by
  intro htrans
  have htrue : B.ball = B'.ball := by
    funext x
    have h : B.ball x = (if true then B' else B).ball x := htrans true x
    simpa using h
  exact MarkedBall.ball_ne_of_disjoint_neighborhood hdisj htrue

theorem seamEquation_iff_boundaryGluing_rel (P : PartialRealization G (insert e S)) :
    P.SeamEquation e (Finset.mem_insert_self e S) ↔
      ∀ x y : G.stepCarrier S e,
        (G.stepBoundaryGluing S e).rel x y → P.stepMap x = P.stepMap y := by
  constructor
  · intro h x y hxy
    exact P.eqvGen_stepMap_eq ((P.seamEquation_iff_stepRel_related).mp h)
      (MarkedManifoldGraph.eqvGen_stepRel_of_stepBoundaryGluing_rel G S e hxy)
  · intro h
    exact (P.seamEquation_iff_stepRel_related).mpr fun x y hxy =>
      h x y (MarkedManifoldGraph.stepBoundaryGluing_rel_of_stepRel G S e hxy)

structure StepAssemblyData (G : MarkedManifoldGraph.{u}) (S : Finset G.Edge) (e : G.Edge) where
  realization : ClosedOrientedManifold.{u} 3
  quotient : Quot (G.stepAssemblyRel S e) ≃ₜ realization.Carrier
  survivingFlag : (f : G.Edge) → (b : Bool) → f ∉ insert e S → MarkedBall realization
  survivingFlag_transport : ∀ (f : G.Edge) (b : Bool) (hf : f ∉ insert e S)
    (x : ClosedCell 3),
    (survivingFlag f b hf).ball x = quotient (Quot.mk (G.stepAssemblyRel S e)
      (Sum.inl ⟨G.endpoint f b, G.flagBallPoint (insert e S) f b hf x⟩))
  survivingFlag_neighborhood_disjoint : ∀ (f f' : G.Edge) (b b' : Bool) (hf : f ∉ insert e S)
    (hf' : f' ∉ insert e S), (f, b) ≠ (f', b') →
    Disjoint (survivingFlag f b hf).neighborhood (survivingFlag f' b' hf').neighborhood

namespace StepAssemblyData

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge} {e : G.Edge}
variable (D : StepAssemblyData G S e)

def partialRealization : PartialRealization G (insert e S) where
  realization := D.realization
  vertexPiece v :=
    ⟨fun y => D.quotient (Quot.mk (G.stepAssemblyRel S e) (Sum.inl ⟨v, y⟩)),
      D.quotient.continuous.comp ((continuous_quot_mk).comp
        (continuous_inl.comp continuous_sigmaMk))⟩
  cylinderPiece f hf :=
    ⟨fun q => D.quotient (Quot.mk (G.stepAssemblyRel S e) (Sum.inr ⟨⟨f, hf⟩, q⟩)),
      D.quotient.continuous.comp ((continuous_quot_mk).comp
        (continuous_inr.comp continuous_sigmaMk))⟩
  survivingFlag f hf := D.survivingFlag f false hf
  covers x := by
    obtain ⟨s, hs⟩ := Quot.exists_rep (D.quotient.symm x)
    have hx : D.quotient (Quot.mk (G.stepAssemblyRel S e) s) = x := by
      rw [hs, Homeomorph.apply_symm_apply]
    rcases s with p | q
    · refine Or.inl ⟨p.1, ⟨p.2, ?_⟩⟩
      change D.quotient (Quot.mk (G.stepAssemblyRel S e) (Sum.inl ⟨p.1, p.2⟩)) = x
      exact hx
    · refine Or.inr ⟨q.1.1, q.1.2, ⟨q.2, ?_⟩⟩
      change D.quotient (Quot.mk (G.stepAssemblyRel S e) (Sum.inr ⟨q.1, q.2⟩)) = x
      exact hx
  survivingFlag_neighborhood_disjoint f f' hf hf' hne :=
    D.survivingFlag_neighborhood_disjoint f f' false false hf hf'
      (fun h => hne (Prod.mk.inj h).1)

theorem partialRealization_seamEquation :
    (D.partialRealization).SeamEquation e (Finset.mem_insert_self e S) := by
  constructor
  · intro z
    have hq : Quot.mk (G.stepAssemblyRel S e)
          (Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel false)⟩) =
        Quot.mk (G.stepAssemblyRel S e)
          (Sum.inl ⟨G.endpoint e false, G.flagBoundaryPoint (insert e S) e false z⟩) :=
      Quot.sound (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
    exact congrArg D.quotient hq
  · intro z
    have hq : Quot.mk (G.stepAssemblyRel S e)
          (Sum.inr ⟨⟨e, Finset.mem_insert_self e S⟩, (z, tubeEndLevel true)⟩) =
        Quot.mk (G.stepAssemblyRel S e)
          (Sum.inl ⟨G.endpoint e true, G.flagBoundaryPoint (insert e S) e true z⟩) :=
      Quot.sound (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))
    exact congrArg D.quotient hq

def partialRealizationFlagMarking : (D.partialRealization).FlagMarking where
  marked := D.survivingFlag
  transport := fun f b hf x => D.survivingFlag_transport f b hf x
  neighborhood_disjoint := fun f f' b b' hf hf' hne =>
    D.survivingFlag_neighborhood_disjoint f f' b b' hf hf' hne

theorem exists_partialRealization_and_flagMarking (D : StepAssemblyData G S e) :
    ∃ P' : PartialRealization G (insert e S),
      P'.SeamEquation e (Finset.mem_insert_self e S) ∧ Nonempty P'.FlagMarking :=
  ⟨D.partialRealization, D.partialRealization_seamEquation,
    ⟨D.partialRealizationFlagMarking⟩⟩

end StepAssemblyData

end PartialRealization

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PartialRealizationSeam.lean ======
