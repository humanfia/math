import ChallengeDeps
import Submission.SpanningForest

namespace Submission.ForestRotation

open scoped Classical Finset

variable {V : Type*}

/-- Right-multiplication by a transposition between two different cycles
joins those cycles without separating any old cycle.  This is the
permutation-theoretic splice used when a forest edge joins two previously
separate components. -/
lemma sameCycle_mul_swap_of_not_sameCycle
    {α : Type*} [Fintype α] (f : Equiv.Perm α) {a b x y : α}
    (hab : ¬f.SameCycle a b) (hxy : f.SameCycle x y) :
    (f * Equiv.swap a b).SameCycle x y := by
  classical
  let g : Equiv.Perm α := f * Equiv.swap a b
  let p : ℕ := Function.minimalPeriod (f : α → α) b
  have hbPeriodic : b ∈ Function.periodicPts (f : α → α) :=
    f.injective.mem_periodicPts b
  have hp : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts hbPeriodic
  have hwalk :
      ∀ k ≤ p, g^[k] a = if k = 0 then a else f^[k] b := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < p := Nat.lt_of_succ_le hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hklt)]
        by_cases hkzero : k = 0
        · subst k
          simp [g]
        · have hka : f^[k] b ≠ a := by
            intro h
            apply hab
            exact
              (show f.SameCycle b a from
                ⟨(k : ℤ), by
                  rw [zpow_natCast]
                  simpa [f.iterate_eq_pow] using h⟩).symm
          have hkb : f^[k] b ≠ b := by
            intro h
            have hkEq : k = 0 := by
              apply
                (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
                  hklt hp).1
              simpa using h
            exact hkzero hkEq
          simp only [hkzero, if_false, Nat.succ_ne_zero]
          change f (Equiv.swap a b (f^[k] b)) = f^[k + 1] b
          rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
          exact
            (Function.iterate_succ_apply' f k b).symm.trans
              (Function.iterate_succ_apply f k b)
  have habg : g.SameCycle a b := by
    refine ⟨(p : ℤ), ?_⟩
    rw [zpow_natCast]
    change g^[p] a = b
    rw [hwalk p le_rfl, if_neg hp.ne']
    exact
      Function.iterate_minimalPeriod
        (f := (f : α → α)) (x := b)
  have hself (z : α) : g.SameCycle z (g z) := by
    exact ⟨1, by simp⟩
  have hstep : ∀ z : α, g.SameCycle z (f z) := by
    intro z
    by_cases hza : z = a
    · subst z
      have hgb : g b = f a := by simp [g]
      exact habg.trans ((hself b).trans (hgb.sameCycle g))
    · by_cases hzb : z = b
      · subst z
        have hga : g a = f b := by simp [g]
        exact habg.symm.trans ((hself a).trans (hga.sameCycle g))
      · have hgz : g z = f z := by
          simp [g, Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact (hself z).trans (hgz.sameCycle g)
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : ∀ m : ℕ, g.SameCycle x ((f ^ m) x) := by
    intro m
    induction m with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ m ih =>
        rw [pow_succ']
        exact ih.trans (hstep ((f ^ m) x))
  have hpowN := hpow n
  rw [hn] at hpowN
  simpa [g] using hpowN

/-- A transposition between different cycles puts its two entries into one
cycle of the resulting permutation. -/
lemma sameCycle_mul_swap_left_right
    {α : Type*} [Fintype α] (f : Equiv.Perm α) {a b : α}
    (hab : ¬f.SameCycle a b) :
    (f * Equiv.swap a b).SameCycle a b := by
  classical
  let g : Equiv.Perm α := f * Equiv.swap a b
  have hstep : g.SameCycle a (g a) :=
    ⟨1, by simp⟩
  have hfb : f.SameCycle (f b) b := by
    rw [Equiv.Perm.sameCycle_apply_left]
  have hfb' : g.SameCycle (f b) b :=
    sameCycle_mul_swap_of_not_sameCycle f hab hfb
  have hga : g a = f b := by simp [g]
  exact hstep.trans (hga ▸ hfb')

/-- Exact orbit description after joining two different cycles. -/
lemma sameCycle_mul_swap_iff
    {α : Type*} [Fintype α] (f : Equiv.Perm α) {a b x y : α}
    (hab : ¬f.SameCycle a b) :
    (f * Equiv.swap a b).SameCycle x y ↔
      f.SameCycle x y ∨
        (f.SameCycle x a ∧ f.SameCycle b y) ∨
        (f.SameCycle x b ∧ f.SameCycle a y) := by
  classical
  let g : Equiv.Perm α := f * Equiv.swap a b
  let M : α → α → Prop := fun u v =>
    f.SameCycle u v ∨
      (f.SameCycle u a ∧ f.SameCycle b v) ∨
      (f.SameCycle u b ∧ f.SameCycle a v)
  have hrefl (u : α) : M u u :=
    Or.inl Equiv.Perm.SameCycle.rfl
  have htrans {u v w : α} (huv : M u v) (hvw : M v w) :
      M u w := by
    rcases huv with huv | huv | huv <;>
      rcases hvw with hvw | hvw | hvw
    · exact Or.inl (huv.trans hvw)
    · exact Or.inr <| Or.inl ⟨huv.trans hvw.1, hvw.2⟩
    · exact Or.inr <| Or.inr ⟨huv.trans hvw.1, hvw.2⟩
    · exact Or.inr <| Or.inl ⟨huv.1, huv.2.trans hvw⟩
    · exfalso
      exact hab (huv.2.trans hvw.1).symm
    · exact Or.inl (huv.1.trans hvw.2)
    · exact Or.inr <| Or.inr ⟨huv.1, huv.2.trans hvw⟩
    · exact Or.inl (huv.1.trans hvw.2)
    · exfalso
      exact hab (huv.2.trans hvw.1)
  have hstep (z : α) : M z (g z) := by
    by_cases hza : z = a
    · subst z
      have hga : g a = f b := by simp [g]
      rw [hga]
      exact Or.inr <| Or.inl
        ⟨Equiv.Perm.SameCycle.rfl,
          Equiv.Perm.sameCycle_apply_right.2
            Equiv.Perm.SameCycle.rfl⟩
    · by_cases hzb : z = b
      · subst z
        have hgb : g b = f a := by simp [g]
        rw [hgb]
        exact Or.inr <| Or.inr
          ⟨Equiv.Perm.SameCycle.rfl,
            Equiv.Perm.sameCycle_apply_right.2
              Equiv.Perm.SameCycle.rfl⟩
      · have hgz : g z = f z := by
          simp [g, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [hgz]
        exact Or.inl
          (Equiv.Perm.sameCycle_apply_right.2
            Equiv.Perm.SameCycle.rfl)
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have hpow : ∀ m : ℕ, M x ((g ^ m) x) := by
      intro m
      induction m with
      | zero => simpa using hrefl x
      | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact htrans ih (hstep ((g ^ m) x))
    have := hpow n
    rw [hn] at this
    exact this
  · intro h
    have hold {u v : α} (huv : f.SameCycle u v) :
        g.SameCycle u v :=
      sameCycle_mul_swap_of_not_sameCycle f hab huv
    have habg : g.SameCycle a b :=
      sameCycle_mul_swap_left_right f hab
    rcases h with h | h | h
    · exact hold h
    · exact (hold h.1).trans (habg.trans (hold h.2))
    · exact (hold h.1).trans (habg.symm.trans (hold h.2))

/-- Adding one edge between two different connected components merges exactly
those two components. -/
lemma reachable_sup_edge_iff_of_not_reachable
    (G : SimpleGraph V) {a b x y : V}
    (hab : ¬G.Reachable a b) :
    (G ⊔ SimpleGraph.edge a b).Reachable x y ↔
      G.Reachable x y ∨
        (G.Reachable x a ∧ G.Reachable b y) ∨
        (G.Reachable x b ∧ G.Reachable a y) := by
  let M : V → V → Prop := fun u v =>
    G.Reachable u v ∨
      (G.Reachable u a ∧ G.Reachable b v) ∨
      (G.Reachable u b ∧ G.Reachable a v)
  have hrefl (u : V) : M u u :=
    Or.inl SimpleGraph.Reachable.rfl
  have htrans {u v w : V} (huv : M u v) (hvw : M v w) :
      M u w := by
    rcases huv with huv | huv | huv <;>
      rcases hvw with hvw | hvw | hvw
    · exact Or.inl (huv.trans hvw)
    · exact Or.inr <| Or.inl ⟨huv.trans hvw.1, hvw.2⟩
    · exact Or.inr <| Or.inr ⟨huv.trans hvw.1, hvw.2⟩
    · exact Or.inr <| Or.inl ⟨huv.1, huv.2.trans hvw⟩
    · exfalso
      exact hab (huv.2.trans hvw.1).symm
    · exact Or.inl (huv.1.trans hvw.2)
    · exact Or.inr <| Or.inr ⟨huv.1, huv.2.trans hvw⟩
    · exact Or.inl (huv.1.trans hvw.2)
    · exfalso
      exact hab (huv.2.trans hvw.1)
  have hstep {u v : V} (huv : (G ⊔ SimpleGraph.edge a b).Adj u v) :
      M u v := by
    change G.Adj u v ∨ (SimpleGraph.edge a b).Adj u v at huv
    rcases huv with huv | huv
    · exact Or.inl huv.reachable
    · have habne : a ≠ b := by
        intro h
        apply hab
        exact h ▸ SimpleGraph.Reachable.rfl
      rcases (SimpleGraph.edge_adj a b u v).1 huv with ⟨huv | huv, _⟩
      · rcases huv with ⟨rfl, rfl⟩
        exact Or.inr <| Or.inl
          ⟨SimpleGraph.Reachable.rfl, SimpleGraph.Reachable.rfl⟩
      · rcases huv with ⟨rfl, rfl⟩
        exact Or.inr <| Or.inr
          ⟨SimpleGraph.Reachable.rfl, SimpleGraph.Reachable.rfl⟩
  constructor
  · intro hxy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
    induction hxy using Relation.ReflTransGen.trans_induction_on with
    | refl u => exact hrefl u
    | single huv => exact hstep huv
    | trans _ _ huv hvw => exact htrans huv hvw
  · intro hxy
    have hedge : (G ⊔ SimpleGraph.edge a b).Reachable a b := by
      apply SimpleGraph.Adj.reachable
      change G.Adj a b ∨ (SimpleGraph.edge a b).Adj a b
      right
      exact (SimpleGraph.edge_adj a b a b).2
        ⟨Or.inl ⟨rfl, rfl⟩, fun h => hab (h ▸ SimpleGraph.Reachable.rfl)⟩
    rcases hxy with hxy | hxy | hxy
    · exact hxy.mono le_sup_left
    · exact (hxy.1.mono le_sup_left).trans
        (hedge.trans (hxy.2.mono le_sup_left))
    · exact (hxy.1.mono le_sup_left).trans
        (hedge.symm.trans (hxy.2.mono le_sup_left))

/-- Reversing the orientation of a dart, packaged as a permutation. -/
def dartSymmPerm (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

@[simp]
lemma dartSymmPerm_apply (G : SimpleGraph V) (d : G.Dart) :
    dartSymmPerm G d = d.symm :=
  rfl

@[simp]
lemma dartSymmPerm_symm (G : SimpleGraph V) :
    (dartSymmPerm G).symm = dartSymmPerm G := by
  apply Equiv.ext
  intro d
  rfl

/-- One canonical orientation of an undirected edge.  No property of the
chosen orientation is used; it merely names the two darts exchanged by that
edge. -/
noncomputable def edgeDart
    [Fintype V] (G : SimpleGraph V) (e : ↥G.edgeFinset) : G.Dart := by
  have heSet : e.1 ∈ G.edgeSet :=
    SimpleGraph.mem_edgeFinset.1 e.2
  have heOut :
      s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
    simpa [Sym2.mk, e.1.out_eq] using heSet
  exact
    ⟨e.1.out, (G.mem_edgeSet).1 heOut⟩

@[simp]
lemma edgeDart_edge [Fintype V]
    (G : SimpleGraph V) (e : ↥G.edgeFinset) :
    (edgeDart G e).edge = e.1 := by
  change s(e.1.out.1, e.1.out.2) = e.1
  rw [Sym2.mk, e.1.out_eq]

/-- The transposition reversing the two darts over one edge. -/
noncomputable def edgeSwap
    [Fintype V] (G : SimpleGraph V) (e : ↥G.edgeFinset) :
    Equiv.Perm G.Dart :=
  Equiv.swap (edgeDart G e) (edgeDart G e).symm

@[simp]
lemma edgeSwap_apply_of_edge_eq
    [Fintype V] (G : SimpleGraph V) (e : ↥G.edgeFinset) (d : G.Dart)
    (hd : d.edge = e.1) :
    edgeSwap G e d = d.symm := by
  rcases (SimpleGraph.dart_edge_eq_iff d (edgeDart G e)).1
      (hd.trans (edgeDart_edge G e).symm) with h | h
  · subst d
    simp [edgeSwap]
  · subst d
    simp [edgeSwap]

@[simp]
lemma edgeSwap_apply_of_edge_ne
    [Fintype V] (G : SimpleGraph V) (e : ↥G.edgeFinset) (d : G.Dart)
    (hd : d.edge ≠ e.1) :
    edgeSwap G e d = d := by
  have h₁ : d ≠ edgeDart G e := by
    intro h
    apply hd
    simp [h]
  have h₂ : d ≠ (edgeDart G e).symm := by
    intro h
    apply hd
    simp [h]
  exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- A cyclic ordering of the darts emanating from every vertex.  The
permutation formulation makes the boundary walk of a forest a single
finite permutation. -/
structure RotationSystem (G : SimpleGraph V) where
  rotation : Equiv.Perm G.Dart
  fst_rotation : ∀ d, (rotation d).fst = d.fst
  sameCycle_of_fst_eq :
    ∀ d e, d.fst = e.fst → rotation.SameCycle d e

namespace RotationSystem

variable {G : SimpleGraph V}

/-- Traverse an edge in reverse and then take the next dart in the cyclic
order at the new vertex. -/
def boundaryStep (R : RotationSystem G) : Equiv.Perm G.Dart :=
  R.rotation * dartSymmPerm G

@[simp]
lemma boundaryStep_apply (R : RotationSystem G) (d : G.Dart) :
    R.boundaryStep d = R.rotation d.symm :=
  rfl

lemma boundaryStep_fst (R : RotationSystem G) (d : G.Dart) :
    (R.boundaryStep d).fst = d.snd := by
  rw [boundaryStep_apply, R.fst_rotation]
  rfl

/-- The local rotation orbits are exactly the vertex stars. -/
lemma sameCycle_rotation_iff_fst_eq
    [Fintype V] (R : RotationSystem G) (d e : G.Dart) :
    R.rotation.SameCycle d e ↔ d.fst = e.fst := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hpow : ∀ (m : ℕ) (z : G.Dart),
        ((R.rotation ^ m) z).fst = z.fst := by
      intro m
      induction m with
      | zero =>
          intro z
          simp
      | succ m ih =>
          intro z
          rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rotation, ih]
    calc
      d.fst = ((R.rotation ^ n) d).fst := (hpow n d).symm
      _ = e.fst := congrArg (fun z : G.Dart => z.fst) hn
  · exact R.sameCycle_of_fst_eq d e

/-- Reverse precisely the darts whose unoriented edge belongs to `S`. -/
noncomputable def reverseOn (S : Finset (Sym2 V)) : Equiv.Perm G.Dart where
  toFun d := if d.edge ∈ S then d.symm else d
  invFun d := if d.edge ∈ S then d.symm else d
  left_inv d := by
    by_cases hd : d.edge ∈ S
    · simp [hd]
    · simp [hd]
  right_inv d := by
    by_cases hd : d.edge ∈ S
    · simp [hd]
    · simp [hd]

@[simp]
lemma reverseOn_apply (S : Finset (Sym2 V)) (d : G.Dart) :
    reverseOn S d = if d.edge ∈ S then d.symm else d :=
  rfl

@[simp]
lemma reverseOn_empty :
    (reverseOn (G := G) ∅) = 1 := by
  apply Equiv.ext
  intro d
  simp

lemma reverseOn_insert
    [Fintype V] (S : Finset (Sym2 V)) (e : ↥G.edgeFinset)
    (he : e.1 ∉ S) :
    reverseOn (insert e.1 S) =
      reverseOn S * edgeSwap G e := by
  classical
  apply Equiv.ext
  intro d
  by_cases hda : d = edgeDart G e
  · subst d
    simp [edgeSwap, he]
  · by_cases hdas : d = (edgeDart G e).symm
    · subst d
      simp [edgeSwap, he]
    · have hde : d.edge ≠ e.1 := by
        intro h
        have h' :
            d = edgeDart G e ∨ d = (edgeDart G e).symm := by
          rw [← edgeDart_edge G e] at h
          exact (SimpleGraph.dart_edge_eq_iff d (edgeDart G e)).1 h
        exact h'.elim hda hdas
      simp [reverseOn_apply, edgeSwap, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hda hdas, hde]

@[simp]
lemma reverseOn_edgeFinset [Fintype V] :
    reverseOn G.edgeFinset = dartSymmPerm G := by
  apply Equiv.ext
  intro d
  simp [reverseOn_apply, SimpleGraph.mem_edgeFinset]

/-- The partial boundary permutation obtained after activating only the
edge reversals in `S`. -/
noncomputable def boundaryOn (R : RotationSystem G) (S : Finset (Sym2 V)) :
    Equiv.Perm G.Dart :=
  R.rotation * reverseOn S

@[simp]
lemma boundaryOn_empty (R : RotationSystem G) :
    R.boundaryOn ∅ = R.rotation := by
  simp [boundaryOn]

lemma boundaryOn_insert
    [Fintype V] (R : RotationSystem G) (S : Finset (Sym2 V))
    (e : ↥G.edgeFinset) (he : e.1 ∉ S) :
    R.boundaryOn (insert e.1 S) =
      R.boundaryOn S * edgeSwap G e := by
  simp only [boundaryOn, reverseOn_insert S e he, mul_assoc]

@[simp]
lemma boundaryOn_edgeFinset [Fintype V] (R : RotationSystem G) :
    R.boundaryOn G.edgeFinset = R.boundaryStep := by
  simp [boundaryOn, boundaryStep]

/-- Removing an unselected edge of a forest separates its endpoints already
in every smaller selected subgraph. -/
lemma not_reachable_fromEdgeSet_of_not_mem
    [Fintype V]
    (hG : G.IsAcyclic)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (d : G.Dart) (hd : d.edge ∉ S) :
    ¬(SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable
      d.fst d.snd := by
  have hbridge : G.IsBridge d.edge :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hG) d.edge_mem
  have hdelete :
      ¬(G.deleteEdges {d.edge}).Reachable d.fst d.snd := by
    change ¬(G.deleteEdges {s(d.fst, d.snd)}).Reachable d.fst d.snd
    exact SimpleGraph.isBridge_iff.mp hbridge
  have hle :
      SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤
        G.deleteEdges {d.edge} := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet,
      SimpleGraph.edgeSet_fromEdgeSet,
      SimpleGraph.edgeSet_deleteEdges]
    intro e he
    refine ⟨SimpleGraph.mem_edgeFinset.mp (hS he.1), ?_⟩
    intro hed
    rw [Set.mem_singleton_iff] at hed
    subst e
    exact hd he.1
  exact fun h => hdelete (h.mono hle)

/-- During the forest construction, the partial boundary cycles are exactly
the connected components of the activated edge set. -/
lemma sameCycle_boundaryOn_iff_reachable
    [Fintype V] (R : RotationSystem G) (hG : G.IsAcyclic)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (d e : G.Dart) :
    (R.boundaryOn S).SameCycle d e ↔
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable
        d.fst e.fst := by
  classical
  induction S using Finset.induction_on generalizing d e with
  | empty =>
      rw [R.boundaryOn_empty, R.sameCycle_rotation_iff_fst_eq]
      simp [SimpleGraph.reachable_bot]
  | @insert q T hq ih =>
      have hqG : q ∈ G.edgeFinset :=
        hS (Finset.mem_insert_self q T)
      let qe : ↥G.edgeFinset := ⟨q, hqG⟩
      let a : G.Dart := edgeDart G qe
      have haedge : a.edge = q := by
        simp [a, qe]
      have hT : T ⊆ G.edgeFinset := by
        intro f hf
        exact hS (Finset.mem_insert_of_mem hf)
      have hnot :
          ¬(SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Reachable
            a.fst a.snd := by
        apply not_reachable_fromEdgeSet_of_not_mem hG T hT a
        simpa [haedge] using hq
      have hcycle :
          ¬(R.boundaryOn T).SameCycle a a.symm := by
        rw [ih hT]
        simpa using hnot
      have hgraph :
          SimpleGraph.fromEdgeSet
              ((insert q T : Finset (Sym2 V)) : Set (Sym2 V)) =
            SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ⊔
              SimpleGraph.edge a.fst a.snd := by
        have hqedge : q = s(a.fst, a.snd) := by
          change q = a.edge
          exact haedge.symm
        calc
          SimpleGraph.fromEdgeSet
                ((insert q T : Finset (Sym2 V)) : Set (Sym2 V)) =
              SimpleGraph.fromEdgeSet
                ({q} ∪ (T : Set (Sym2 V))) := by
                  rw [Finset.coe_insert, Set.insert_eq]
          _ = SimpleGraph.fromEdgeSet {q} ⊔
                SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) :=
              SimpleGraph.fromEdgeSet_union _ _
          _ = SimpleGraph.edge a.fst a.snd ⊔
                SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) := by
              rw [hqedge]
              rfl
          _ = SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ⊔
                SimpleGraph.edge a.fst a.snd := sup_comm _ _
      have hswap :
          edgeSwap G qe =
            @Equiv.swap G.Dart
              (fun x y => Classical.propDecidable (x = y))
              a a.symm := by
        apply Equiv.ext
        intro z
        by_cases hza : z = a
        · simp [edgeSwap, a, hza]
        · by_cases hzas : z = a.symm
          · simp [edgeSwap, a, hzas]
          · simp [edgeSwap, a, Equiv.swap_apply_def, hza, hzas]
      rw [R.boundaryOn_insert T qe hq, hswap]
      refine
        (sameCycle_mul_swap_iff (R.boundaryOn T) hcycle).trans ?_
      rw [hgraph,
        reachable_sup_edge_iff_of_not_reachable
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) hnot]
      simp_rw [ih hT]
      rfl

/-- For a full forest boundary, two darts lie on the same contour walk iff
their initial vertices lie in the same forest component. -/
lemma sameCycle_boundaryStep_iff_reachable
    [Fintype V] (R : RotationSystem G) (hG : G.IsAcyclic)
    (d e : G.Dart) :
    R.boundaryStep.SameCycle d e ↔ G.Reachable d.fst e.fst := by
  rw [← R.boundaryOn_edgeFinset,
    R.sameCycle_boundaryOn_iff_reachable hG G.edgeFinset
      (fun _ h => h)]
  simp

end RotationSystem

/-- The dart type of a finite forest has at most two elements per ambient
vertex.  These darts will be the corners of its contour. -/
lemma card_dart_le_two_mul_card
    [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Fintype.card G.Dart ≤ 2 * Fintype.card V := by
  classical
  rw [G.dart_card_eq_twice_card_edges]
  exact Nat.mul_le_mul_left 2
    (Submission.SpanningForest.card_edgeFinset_le_card G hG)

end Submission.ForestRotation
