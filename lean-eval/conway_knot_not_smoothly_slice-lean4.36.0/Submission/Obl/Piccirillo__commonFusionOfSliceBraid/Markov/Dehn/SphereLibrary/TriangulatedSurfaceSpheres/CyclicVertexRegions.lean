-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/CyclicVertexRegions.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Mathlib
import LeanPool.ClassificationOfSurfaces.Moise.IntrinsicComplex

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

/-! Vertex regions for the half-height cut of a triangulated surface.
Adapted from this tree, obligation o014, session x0096, branch x0043, commit dcbd42e.
The original module names are recorded below. -/

noncomputable section
open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.CyclicVertexRegions

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexComplex.lean, dcbd42e.
open Set LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex)

def positiveStar (i : K.Vertex) : Set K.realization := {x | 0 < x.val i}

def incidentFaces (e : K.Edge) : Finset K.Face :=
  Finset.univ.filter fun t : K.Face => e.val ⊆ t.val

@[local simp] theorem mem_incidentFaces {e : K.Edge} {t : K.Face} :
    t ∈ incidentFaces K e ↔ e.val ⊆ t.val := by simp [incidentFaces]

def TwoFacesPerEdge : Prop := ∀ e, (incidentFaces K e).card = 2

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphCycle.lean, dcbd42e.
open Set Function

structure GraphCycle {V : Type} (G : SimpleGraph V) where
  length : ℕ
  three : 3 ≤ length
  vertex : ZMod length ≃ V
  adjacent : ∀ i, G.Adj (vertex i) (vertex (i + 1))
  neighbors : ∀ i w, G.Adj (vertex i) w → w = vertex (i - 1) ∨ w = vertex (i + 1)

theorem graphCycle_of_two {V : Type} [Finite V] (G : SimpleGraph V)
    (conn : G.Connected) (two : ∀ v, Nat.card (G.neighborSet v) = 2) : Nonempty (GraphCycle G) := by
  classical
  let := conn.nonempty
  let := Fintype.ofFinite V
  have deg (v : V) : G.degree v = 2 := by simpa only [Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree] using two v
  have edges := G.sum_degrees_eq_twice_card_edges
  simp only [deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at edges
  change Fintype.card V * 2 = 2 * G.edgeFinset.card at edges
  have bound : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, ncard_coe_finset]
    omega
  obtain ⟨z, p, hp⟩ := SimpleGraph.exists_isCycle_of_card_le bound
  let n := p.length
  have hn : 3 ≤ n := hp.three_le_length
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨by omega⟩
  let u (i : ZMod n) := p.getVert i.val
  have inj : Injective u := by
    intro a b eq
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    apply ZMod.val_injective n
    apply hp.getVert_injOn' (show a.val ≤ n-1 by omega) (show b.val ≤ n-1 by omega) eq
  have adj (i : ZMod n) : G.Adj (u i) (u (i+1)) := by
    have h := p.adj_getVert_succ (show i.val < p.length from ZMod.val_lt i)
    have next : (i + 1).val = (i.val + 1) % n := by rw [ZMod.val_add, ZMod.val_one]
    dsimp [u]
    rw [next]
    by_cases hi : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt hi]
    · have lt := ZMod.val_lt i
      have e : i.val+1 = n := by omega
      rw [e, Nat.mod_self, p.getVert_zero]
      simpa only [e, n, p.getVert_length] using h
  have distinct (i : ZMod n) : i-1 ≠ i+1 := by
    intro eq
    have hz : (2 : ZMod n) = 0 := by
      calc
        2 = (i+1)-(i-1) := by ring
        _ = 0 := sub_eq_zero.mpr eq.symm
    have hdvd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have neighbors (i : ZMod n) (w : V) (h : G.Adj (u i) w) :
      w = u (i-1) ∨ w = u (i+1) := by
    have prev : G.Adj (u i) (u (i-1)) := by simpa using (adj (i-1)).symm
    have sub : {u (i-1),u (i+1)} ⊆ G.neighborFinset (u i) :=
      Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset _ _).mpr prev,
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (adj i))⟩
    have card := Finset.card_pair (inj.ne (distinct i))
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [card]; exact (deg _).le)
    have mem := (G.mem_neighborFinset _ _).mpr h
    simpa [← eq] using mem
  have sur : Surjective u := by
    intro y
    obtain ⟨p⟩ := conn (u 0) y
    have reachable {x y} (q : G.Walk x y) (hx : x ∈ range u) : y ∈ range u := by
      induction q with
      | nil => exact hx
      | cons adj _ ih =>
        obtain ⟨i, rfl⟩ := hx
        rcases neighbors i _ adj with rfl | rfl
        · exact ih (mem_range_self _)
        · exact ih (mem_range_self _)
    exact reachable p (mem_range_self _)
  exact ⟨⟨n, hn, Equiv.ofBijective u ⟨inj, sur⟩, adj, neighbors⟩⟩

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CyclicArcCircle.lean, dcbd42e.
open Set Function Topology

variable {n : ℕ} [NeZero n]

def cyclePhase (i : ZMod n) (r : unitInterval) : Circle :=
  Circle.exp ((2 * Real.pi / n) * ((i.val:ℝ) + r))

omit [NeZero n] in
theorem continuous_cyclePhase : Continuous (fun x : ZMod n × unitInterval => cyclePhase x.1 x.2) := by
  have ci : Continuous (fun x : ZMod n => (x.val:ℝ)) := continuous_of_discreteTopology
  exact Circle.exp.continuous.comp (continuous_const.mul ((ci.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)))

private theorem cyclePhase_end (hn : 1 < n) (i : ZMod n) : cyclePhase i 1 = cyclePhase (i+1) 0 := by
  let : Fact (1 < n) := ⟨hn⟩
  have lt := ZMod.val_lt i
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [cyclePhase, show ((1:unitInterval):ℝ) = 1 from rfl,
    show ((0:unitInterval):ℝ) = 0 from rfl, add_zero,
    ZMod.val_add, ZMod.val_one]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
  · have e : i.val + 1 = n := by omega
    have re : (i.val:ℝ) + 1 = (n:ℝ) := by exact_mod_cast e
    rw [re, e, Nat.mod_self, Nat.cast_zero, mul_zero, div_mul_cancel₀ _ hn',
      Circle.exp_two_pi, Circle.exp_zero]

private theorem cyclePhase_unique {i j : ZMod n} {r s : unitInterval} (hr : (r:ℝ) < 1)
    (hs : (s:ℝ) < 1) (h : cyclePhase i r = cyclePhase j s) : i = j ∧ r = s := by
  let α : ℝ := 2 * Real.pi / n
  have npos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have pos : 0 < α := div_pos Real.two_pi_pos npos
  have span : α * n = 2 * Real.pi := div_mul_cancel₀ _ npos.ne'
  have inArc (k : ZMod n) (u : unitInterval) (hu : (u:ℝ) < 1) :
      α * ((k.val:ℝ)+u) ∈ Ico 0 (2*Real.pi) := by
    have le : k.val+1 ≤ n := ZMod.val_lt k
    have re : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast le
    exact ⟨mul_nonneg pos.le (add_nonneg (by positivity) u.property.1),
      (mul_lt_mul_of_pos_left (by linarith : (k.val:ℝ)+u < n) pos).trans_eq span⟩
  have angles := Circle.exp_injOn_Ico (a := 0) (b := 2*Real.pi) (by simp) (inArc i r hr)
    (inArc j s hs) h
  have eq := mul_left_cancel₀ pos.ne' angles
  have le {k l : ZMod n} {x y : unitInterval} (hxy : (k.val:ℝ)+x = (l.val:ℝ)+y)
      (ly : (y:ℝ) < 1) : k.val ≤ l.val := by
    by_contra! hkl
    have add : (l.val:ℝ)+1 ≤ k.val := by exact_mod_cast hkl
    linarith [x.property.1]
  have ij := (ZMod.val_injective n) (le_antisymm (le eq hs) (le eq.symm hr))
  subst j
  exact ⟨rfl, Subtype.ext (add_left_cancel eq)⟩

private theorem cyclePhase_surjective : Surjective (fun x : ZMod n × unitInterval => cyclePhase x.1 x.2) := by
  intro z
  let α : ℝ := 2 * Real.pi / n
  have npos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have pos : 0 < α := div_pos Real.two_pi_pos npos
  have span : (n:ℝ)*α = 2*Real.pi := by dsimp [α]; field_simp
  obtain ⟨θ, hθ, eqθ⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (z:ℂ).arg
  let t := θ / α
  let k := ⌊t⌋₊
  have ht : 0 ≤ t := div_nonneg hθ.1 pos.le
  have htn : t < n := (div_lt_iff₀ pos).mpr (hθ.2.trans_eq span.symm)
  have hk : k < n := (Nat.floor_lt ht).mpr htn
  let i : ZMod n := k
  let r : unitInterval := ⟨t - k, sub_nonneg.mpr (Nat.floor_le ht),
    by linarith [Nat.lt_floor_add_one t]⟩
  refine ⟨(i,r), ?_⟩
  have eq : α * ((i.val:ℝ)+r) = θ := by
    rw [show i.val = k from ZMod.val_natCast_of_lt hk]
    change α * ((k:ℝ) + (θ/α - k)) = θ
    field_simp
    ring
  exact (congrArg Circle.exp eq).trans (eqθ.symm.trans (Circle.exp_arg z))

theorem circle_of_cyclic_arcs {X : Type} [TopologicalSpace X] [T2Space X] (hn : 1 < n)
    (g : C(ZMod n × unitInterval,X)) (sur : Surjective g)
    (endpoints : ∀ i, g (i,1) = g (i+1,0))
    (unique : ∀ i j (r s : unitInterval), (r:ℝ) < 1 → (s:ℝ) < 1 →
      g (i,r) = g (j,s) → i = j ∧ r = s) :
    ∃ e : Circle ≃ₜ X, ∀ i r, e (cyclePhase i r) = g (i,r) := by
  classical
  let phase (x : ZMod n × unitInterval) := cyclePhase x.1 x.2
  have cp : Continuous phase := continuous_cyclePhase
  have surp : Surjective phase := cyclePhase_surjective
  have rep (x : ZMod n × unitInterval) :
      ∃ (i : ZMod n) (r : unitInterval), (r:ℝ) < 1 ∧ phase x = cyclePhase i r ∧ g x = g (i,r) := by
    obtain ⟨i,r⟩ := x
    rcases r.property.2.lt_or_eq with hr | hr
    · exact ⟨i,r,hr,rfl,rfl⟩
    · have eq : r = 1 := Subtype.ext hr
      subst r
      exact ⟨i+1,0,by norm_num,cyclePhase_end hn i,endpoints i⟩
  have same (x y) : phase x = phase y ↔ g x = g y := by
    obtain ⟨i,r,hr,px,gx⟩ := rep x
    obtain ⟨j,s,hs,py,gy⟩ := rep y
    rw [px,py,gx,gy]
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := cyclePhase_unique hr hs h
      rfl
    · intro h
      obtain ⟨rfl,rfl⟩ := unique i j r s hr hs h
      rfl
  let f (z : Circle) := g ((surp z).choose)
  have commute (x) : f (phase x) = g x := (same _ _).mp (surp (phase x)).choose_spec
  have cf : Continuous f := (cp.isClosedMap.isQuotientMap cp surp).continuous_iff.mpr
    (g.continuous.congr (fun x => (commute x).symm))
  have bij : Bijective f := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := surp a
      obtain ⟨y, rfl⟩ := surp b
      exact (same x y).mpr ((commute x).symm.trans (h.trans (commute y)))
    · intro y
      obtain ⟨x, rfl⟩ := sur y
      exact ⟨phase x, commute x⟩
  exact ⟨cf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij), fun i r => commute (i,r)⟩

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CyclicLinks.lean, dcbd42e.
open Set Function LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex) (v : K.UsedVertex)

abbrev LinkVertex := {u : K.Vertex // {v.val,u} ∈ K.edges}

theorem linkVertex_ne (a : LinkVertex K v) : a.val ≠ v.val := by
  intro h
  have card := K.card_of_mem_edges a.property
  rw [h] at card
  simp at card

def linkGraph : SimpleGraph (LinkVertex K v) where
  Adj a b := a ≠ b ∧ {v.val,a.val,b.val} ∈ K.faces
  symm.symm a b h := ⟨Ne.symm h.1, (congrArg (insert v.val) (Finset.pair_comm a.val b.val)) ▸ h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem third_in_face (t : K.Face) {a b : K.Vertex} (ha : a ∈ t.val)
    (hb : b ∈ t.val) (h : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ t.val = {a,b,c} := by
  obtain ⟨c, hc, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset K.Vertex).card < t.val.card by
      rw [Finset.card_pair h, K.faces_card t.val t.property]; decide)
  have ca : c ≠ a := fun e => hne (by simp [e])
  have cb : c ≠ b := fun e => hne (by simp [e])
  refine ⟨c, ca, cb, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨ha, hb, hc⟩
  · simp [K.faces_card t.val t.property, h, Ne.symm ca, Ne.symm cb]

theorem linkVertex_of_face (t : K.Face) (hv : v.val ∈ t.val) {a : K.Vertex}
    (ha : a ∈ t.val) (ne : a ≠ v.val) : {v.val,a} ∈ K.edges :=
  Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hv ha,
    Finset.card_pair (Ne.symm ne)⟩⟩

private theorem adj_in_face {a b : LinkVertex K v} (ne : a ≠ b) {t : K.Face}
    (hv : v.val ∈ t.val) (ha : a.val ∈ t.val) (hb : b.val ∈ t.val) : (linkGraph K v).Adj a b := by
  have ab : a.val ≠ b.val := fun eq => ne (Subtype.ext eq)
  have eq : {v.val,a.val,b.val} = t.val := Finset.eq_of_subset_of_card_le (by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨hv,ha,hb⟩)
    (by simp [K.faces_card t.val t.property, ab, Ne.symm (linkVertex_ne K v a),
      Ne.symm (linkVertex_ne K v b)])
  exact ⟨ne, eq ▸ t.property⟩

private theorem reachable_in_face {a b : LinkVertex K v} {t : K.Face}
    (hv : v.val ∈ t.val) (ha : a.val ∈ t.val) (hb : b.val ∈ t.val) :
    (linkGraph K v).Reachable a b := by
  by_cases eq : a = b
  · exact eq ▸ SimpleGraph.Reachable.rfl
  · exact (adj_in_face K v eq hv ha hb).reachable

theorem linkGraph_connected (strong : TriangleFamily.IsStrongVertexStarConnected K.faces) :
    (linkGraph K v).Connected := by
  classical
  obtain ⟨t₀, ht₀, hv₀⟩ := v.property
  obtain ⟨a₀, ha₀, hne₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v.val} : Finset K.Vertex).card < t₀.card by rw [Finset.card_singleton, K.faces_card _ ht₀]; decide)
  let : Nonempty (LinkVertex K v) :=
    ⟨⟨a₀, linkVertex_of_face K v ⟨t₀, ht₀⟩ hv₀ ha₀ (by simpa using hne₀)⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨t, ht, ha⟩ := K.exists_face_of_mem_edges a.property
  obtain ⟨u, hu, hb⟩ := K.exists_face_of_mem_edges b.property
  have vt : v.val ∈ t := ha (by simp)
  have vu : v.val ∈ u := hb (by simp)
  have path := strong v.val ⟨t, ht⟩ ⟨u, hu⟩ vt vu
  have extend {s : K.Face} (q : Relation.ReflTransGen (TriangleFamily.FaceAdjacentAtVertex
      K.faces v.val) (⟨t, ht⟩ : K.Face) s) :
      ∀ c : LinkVertex K v, c.val ∈ s.val → (linkGraph K v).Reachable a c := by
    induction q with
    | refl => exact fun c hc => reachable_in_face K v vt (ha (by simp)) hc
    | tail q adj ih =>
      obtain ⟨e, card, ve, left, right⟩ := adj
      obtain ⟨d, de, dne⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({v.val} : Finset K.Vertex).card < e.card by rw [Finset.card_singleton, card]; decide)
      let x : LinkVertex K v := ⟨d, linkVertex_of_face K v _ (left ve) (left de) (by simpa using dne)⟩
      exact fun c hc => (ih x (left de)).trans (reachable_in_face K v (right ve) (right de) hc)
  exact extend path b (hb (by simp))

theorem linkGraph_degree (two : TwoFacesPerEdge K) (a : LinkVertex K v) :
    Nat.card ((linkGraph K v).neighborSet a) = 2 := by
  classical
  let e : K.Edge := ⟨{v.val,a.val}, a.property⟩
  let f (b : (linkGraph K v).neighborSet a) : incidentFaces K e :=
    ⟨⟨{v.val,a.val,b.val.val}, b.property.2⟩, (mem_incidentFaces K).mpr (by
      change ({v.val,a.val} : Finset K.Vertex) ⊆ {v.val,a.val,b.val.val}
      simp [Finset.insert_subset_iff])⟩
  have inj : Injective f := by
    intro b c h
    have eq := congrArg (fun t : incidentFaces K e => t.val.val) h
    change {v.val,a.val,b.val.val} = {v.val,a.val,c.val.val} at eq
    have mem : b.val.val ∈ ({v.val,a.val,c.val.val} : Finset K.Vertex) := eq ▸ (by simp)
    have ne : b.val.val ≠ a.val := fun hv => b.property.1 (Subtype.ext hv.symm)
    have bc : b.val.val = c.val.val := by simpa [linkVertex_ne K v b.val, ne] using mem
    exact Subtype.ext (Subtype.ext bc)
  have sur : Surjective f := by
    intro t
    have sub := (mem_incidentFaces K).mp t.property
    obtain ⟨b, bv, ba, eq⟩ := third_in_face K t.val (sub (by simp [e])) (sub (by simp [e]))
      (Ne.symm (linkVertex_ne K v a))
    let w : LinkVertex K v := ⟨b, linkVertex_of_face K v t.val (sub (by simp [e]))
      (by rw [eq]; simp) bv⟩
    have n : a ≠ w := fun h => ba (congrArg Subtype.val h).symm
    refine ⟨⟨w, n, eq ▸ t.val.property⟩, Subtype.ext (Subtype.ext eq.symm)⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact two e

theorem exists_link_cycle (two : TwoFacesPerEdge K)
    (strong : TriangleFamily.IsStrongVertexStarConnected K.faces) :
    Nonempty (GraphCycle (linkGraph K v)) :=
  graphCycle_of_two _ (linkGraph_connected K v strong) (linkGraph_degree K v two)

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexLinkCone.lean, dcbd42e.
open Set Metric Function Topology LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex) (v : K.UsedVertex)

/-- The geometric link sits in the opposite edges of triangles incident to
the given vertex. -/
def vertexLink : Set K.realization :=
  {x | x.val v.val = 0 ∧ ∃ t : K.Face, v.val ∈ t.val ∧ x ∈ K.faceCarrier t.val}

def puncturedStar : Set K.realization := positiveStar K v.val \ {K.vertexPoint v}

theorem coordinate_eq_one_iff {x : K.realization} :
    x.val v.val = 1 ↔ x = K.vertexPoint v := by
  constructor
  · intro hv
    apply Subtype.ext
    funext i
    by_cases hi : i = v.val
    · subst i
      simpa [IntrinsicTwoComplex.vertexPoint] using hv
    · have bound := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({v.val,i} : Finset K.Vertex)) (fun j _ _ => x.property.1.1 j)
      rw [Finset.sum_pair (Ne.symm hi), x.property.1.2, hv] at bound
      have hz : x.val i = 0 := le_antisymm (by linarith) (x.property.1.1 i)
      simp [IntrinsicTwoComplex.vertexPoint, hi, hz]
  · rintro rfl
    simp [IntrinsicTwoComplex.vertexPoint]

theorem link_coordinate_lt_one (x : puncturedStar K v) : x.val.val v.val < 1 :=
  lt_of_le_of_ne ((LeanEval.Topology.ClassificationOfSurfaces.mem_Icc_of_mem_stdSimplex
    x.val.property.1 v.val).2)
    (fun h => x.property.2 ((coordinate_eq_one_iff K v).mp h))

def linkRay (y : vertexLink K v) (r : unitInterval) : K.realization :=
  ⟨AffineMap.lineMap (K.vertexPoint v).val y.val.val (r:ℝ),
    (LeanEval.Topology.ClassificationOfSurfaces.convex_stdSimplex ℝ K.Vertex).lineMap_mem
      (K.vertexPoint v).property.1 y.val.property.1 r.property, by
        obtain ⟨t, hv, hy⟩ := y.property.2
        refine ⟨t.val, t.property, fun j hj => ?_⟩
        have hz := (K.vertexPoint_mem_faceCarrier_iff v t.val).mpr hv j hj
        simp [AffineMap.lineMap_apply_module, hz, hy j hj]⟩

theorem linkRay_at_zero (y : vertexLink K v) : linkRay K v y 0 = K.vertexPoint v :=
  Subtype.ext (by simp [linkRay])

theorem linkRay_vertex (y : vertexLink K v) (r : unitInterval) :
    (linkRay K v y r).val v.val = 1 - (r:ℝ) := by
  simp [linkRay, AffineMap.lineMap_apply_module, IntrinsicTwoComplex.vertexPoint, y.property.1]

theorem linkRay_other (y : vertexLink K v) (r : unitInterval) {i : K.Vertex} (hi : i ≠ v.val) :
    (linkRay K v y r).val i = (r:ℝ) * y.val.val i := by
  simp [linkRay, AffineMap.lineMap_apply_module, IntrinsicTwoComplex.vertexPoint, hi]

theorem continuous_linkRay : Continuous (fun z : vertexLink K v × unitInterval => linkRay K v z.1 z.2) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

def linkProjection (x : puncturedStar K v) : vertexLink K v := by
  let a := x.val.val v.val
  let w := (1 - a)⁻¹ • (x.val.val - Pi.single v.val a)
  have ha : 0 < 1 - a := sub_pos.mpr (link_coordinate_lt_one K v x)
  have zero : w v.val = 0 := by simp [w, a]
  let t := x.val.property.2.choose
  have ht : t ∈ K.faces := x.val.property.2.choose_spec.1
  have support : ∀ i ∉ t, x.val.val i = 0 := x.val.property.2.choose_spec.2
  have vt : v.val ∈ t := by
    by_contra hv
    exact (ne_of_gt x.property.1) (support v.val hv)
  have outside (i : K.Vertex) (hi : i ∉ t) : w i = 0 := by
    have ne : i ≠ v.val := fun e => hi (e ▸ vt)
    simp [w, support i hi, ne]
  have hw : w ∈ LeanEval.Topology.ClassificationOfSurfaces.stdSimplex ℝ K.Vertex := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases eq : i = v.val
      · rw [eq, zero]
      · simpa [w, eq] using mul_nonneg (inv_nonneg.mpr ha.le) (x.val.property.1.1 i)
    · simp only [w, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, x.val.property.1.2]
      simp [ha.ne']
  exact ⟨⟨w, hw, t, ht, outside⟩, zero, ⟨t, ht⟩, vt, outside⟩

theorem continuous_linkProjection : Continuous (linkProjection K v) := by
  have ev (j : K.Vertex) : Continuous (fun x : puncturedStar K v => x.val.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i = v.val
  · subst i
    exact continuous_const.congr (fun x => (linkProjection K v x).property.1.symm)
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hi,
      sub_zero, smul_eq_mul]
    apply Continuous.mul
    · apply Continuous.inv₀
      · exact continuous_const.sub (ev v.val)
      · exact fun x => (sub_pos.mpr (link_coordinate_lt_one K v x)).ne'
    · exact ev i

theorem ray_mem_puncturedStar (y : vertexLink K v) {r : unitInterval}
    (h₀ : 0 < (r:ℝ)) (h₁ : (r:ℝ) < 1) : linkRay K v y r ∈ puncturedStar K v := by
  refine ⟨show 0 < (linkRay K v y r).val v.val by rw [linkRay_vertex]; linarith, ?_⟩
  intro he
  have h := (coordinate_eq_one_iff K v).mpr he
  rw [linkRay_vertex] at h
  linarith

theorem linkProjection_ray (y : vertexLink K v) {r : unitInterval}
    (h₀ : 0 < (r:ℝ)) (h₁ : (r:ℝ) < 1) :
    linkProjection K v ⟨linkRay K v y r, ray_mem_puncturedStar K v y h₀ h₁⟩ = y := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i = v.val
  · subst i
    exact (linkProjection K v _).property.1.trans y.property.1.symm
  · simp only [linkProjection, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero,
      smul_eq_mul, linkRay_vertex, sub_sub_cancel, linkRay_other K v y r hi]
    exact inv_mul_cancel_left₀ h₀.ne' _

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexLinkCircle.lean, dcbd42e.
open Set Function LeanEval.Topology.ClassificationOfSurfaces Moise
variable (K : IntrinsicTwoComplex) (v : K.UsedVertex) (C : GraphCycle (linkGraph K v))

def rimVertex (i : ZMod C.length) : K.Vertex := (C.vertex i).val

theorem rimVertex_inj : Injective (rimVertex K v C) := Subtype.val_injective.comp C.vertex.injective

theorem rimVertex_next_ne (i : ZMod C.length) : rimVertex K v C i ≠ rimVertex K v C (i+1) :=
  fun eq => (C.adjacent i).1 (Subtype.ext eq)

theorem cycle_face (i : ZMod C.length) :
    {v.val, rimVertex K v C i, rimVertex K v C (i+1)} ∈ K.faces := (C.adjacent i).2

theorem enumerate_vertex_faces (t : K.Face) (hv : v.val ∈ t.val) :
    ∃ i, t.val = {v.val, rimVertex K v C i, rimVertex K v C (i+1)} := by
  classical
  obtain ⟨a, ha, av⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v.val} : Finset K.Vertex).card < t.val.card by
      rw [Finset.card_singleton, K.faces_card t.val t.property]
      decide)
  have av' : a ≠ v.val := by simpa using av
  obtain ⟨b, bv, ba, et⟩ := third_in_face K t hv ha (Ne.symm av')
  let u : LinkVertex K v := ⟨a, linkVertex_of_face K v t hv ha av'⟩
  let w : LinkVertex K v := ⟨b, linkVertex_of_face K v t hv (by simp [et]) bv⟩
  have edge : (linkGraph K v).Adj u w := ⟨fun h => ba (congrArg Subtype.val h).symm,
    et ▸ t.property⟩
  let i := C.vertex.symm u
  have ui : C.vertex i = u := C.vertex.apply_symm_apply _
  have ae : rimVertex K v C i = a := congrArg Subtype.val ui
  obtain prev | next := C.neighbors i w (ui ▸ edge)
  · have be : rimVertex K v C (i-1) = b := congrArg Subtype.val prev.symm
    exact ⟨i-1, by rw [sub_add_cancel, ae, be, et, Finset.pair_comm a b]⟩
  · exact ⟨i, by rw [ae, show rimVertex K v C (i+1) = b from congrArg Subtype.val next.symm, et]⟩

def rimArc (i : ZMod C.length) (r : unitInterval) : vertexLink K v := by
  let a := rimVertex K v C i
  let b := rimVertex K v C (i+1)
  let t : K.Face := ⟨{v.val,a,b}, cycle_face K v C i⟩
  let w : K.Vertex → ℝ := AffineMap.lineMap (Pi.single a (1:ℝ) : K.Vertex → ℝ)
    (Pi.single b (1:ℝ)) (r:ℝ)
  have hz (j : K.Vertex) (ja : j ≠ a) (jb : j ≠ b) : w j = 0 := by
    simp [w, AffineMap.lineMap_apply_module, ja, jb]
  have supp (j : K.Vertex) (hj : j ∉ t.val) : w j = 0 :=
    hz j (fun h => hj (by simp [t, h])) (fun h => hj (by simp [t, h]))
  have simplex : w ∈ LeanEval.Topology.ClassificationOfSurfaces.stdSimplex ℝ K.Vertex :=
    (LeanEval.Topology.ClassificationOfSurfaces.convex_stdSimplex ℝ K.Vertex).lineMap_mem
      (LeanEval.Topology.ClassificationOfSurfaces.single_mem_stdSimplex ℝ a)
      (LeanEval.Topology.ClassificationOfSurfaces.single_mem_stdSimplex ℝ b) r.property
  exact ⟨⟨w, simplex, t.val, t.property, supp⟩, hz _ (Ne.symm (linkVertex_ne K v (C.vertex i)))
    (Ne.symm (linkVertex_ne K v (C.vertex (i+1)))), t, by simp [t], supp⟩

theorem rimArc_first (i : ZMod C.length) (r : unitInterval) :
    (rimArc K v C i r).val.val (rimVertex K v C i) = 1-r := by
  simp [rimArc, AffineMap.lineMap_apply_module, rimVertex_next_ne K v C i]

theorem rimArc_second (i : ZMod C.length) (r : unitInterval) :
    (rimArc K v C i r).val.val (rimVertex K v C (i+1)) = r := by
  simp [rimArc, AffineMap.lineMap_apply_module, Ne.symm (rimVertex_next_ne K v C i)]

theorem rimArc_other (i : ZMod C.length) (r : unitInterval) {j : K.Vertex}
    (a : j ≠ rimVertex K v C i) (b : j ≠ rimVertex K v C (i+1)) :
    (rimArc K v C i r).val.val j = 0 := by
  simp [rimArc, AffineMap.lineMap_apply_module, a, b]

theorem continuous_rimArc :
    Continuous (fun x : ZMod C.length × unitInterval => rimArc K v C x.1 x.2) := by
  have ca : Continuous (fun i : ZMod C.length => (Pi.single (rimVertex K v C i) (1:ℝ) : K.Vertex → ℝ)) :=
    continuous_of_discreteTopology
  have cb : Continuous (fun i : ZMod C.length => (Pi.single (rimVertex K v C (i+1)) (1:ℝ) : K.Vertex → ℝ)) :=
    continuous_of_discreteTopology
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (ca.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd).smul
      (cb.comp continuous_fst))

private theorem rimArc_surjective :
    Surjective (fun x : ZMod C.length × unitInterval => rimArc K v C x.1 x.2) := by
  intro y
  obtain ⟨t, hv, ht⟩ := y.property.2
  obtain ⟨i, face⟩ := enumerate_vertex_faces K v C t hv
  let a := rimVertex K v C i
  let b := rimVertex K v C (i+1)
  have ne : a ≠ b := rimVertex_next_ne K v C i
  have zero (j : K.Vertex) (hj : j ∉ ({a,b} : Finset K.Vertex)) : y.val.val j = 0 := by
    by_cases jv : j = v.val
    · simpa [jv] using y.property.1
    · exact ht j (by simpa [face, a, b, jv] using hj)
  have total := Finset.sum_subset (Finset.subset_univ ({a,b} : Finset K.Vertex))
    (fun j _ hj => zero j hj)
  rw [Finset.sum_pair ne, y.val.property.1.2] at total
  let r : unitInterval := ⟨y.val.val b, LeanEval.Topology.ClassificationOfSurfaces.mem_Icc_of_mem_stdSimplex
    y.val.property.1 b⟩
  refine ⟨(i, r), Subtype.ext (Subtype.ext (funext fun j => ?_))⟩
  by_cases ja : j = a
  · subst j
    rw [rimArc_first]
    change 1 - y.val.val b = y.val.val a
    linarith
  by_cases jb : j = b
  · subst j
    exact rimArc_second K v C i r
  · exact (rimArc_other K v C i r ja jb).trans (zero j (by simp [ja, jb])).symm

private theorem rimArc_injective_half_open (i j : ZMod C.length) (r s : unitInterval)
    (hr : (r:ℝ) < 1) (hs : (s:ℝ) < 1) (eq : rimArc K v C i r = rimArc K v C j s) :
    i = j ∧ r = s := by
  have first_mem {i j : ZMod C.length} {r s : unitInterval} (hr : (r:ℝ) < 1)
      (eq : rimArc K v C i r = rimArc K v C j s) : i = j ∨ i = j+1 := by
    by_contra! h
    have coord := congrArg (fun z : vertexLink K v => z.val.val (rimVertex K v C i)) eq
    change (rimArc K v C i r).val.val _ = (rimArc K v C j s).val.val _ at coord
    rw [rimArc_first, rimArc_other K v C j s ((rimVertex_inj K v C).ne h.1)
      ((rimVertex_inj K v C).ne h.2)] at coord
    linarith
  have ij : i = j := by
    by_contra ne
    have f := (first_mem hr eq).resolve_left ne
    have g := (first_mem hs eq.symm).resolve_left (Ne.symm ne)
    have h₂ : (2:ZMod C.length) = 0 := by
      calc
        2 = ((i+1)+1)-i := by ring
        _ = 0 := by rw [← g, ← f, sub_self]
    have bound := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 C.length).mp h₂)
    have := C.three
    omega
  subst j
  refine ⟨rfl, Subtype.ext ?_⟩
  exact (rimArc_second K v C i r).symm.trans ((congrArg
    (fun z : vertexLink K v => z.val.val (rimVertex K v C (i+1))) eq).trans (rimArc_second K v C i s))

theorem link_circle_of_cycle :
    ∃ h : Circle ≃ₜ vertexLink K v, ∀ i r, h (cyclePhase i r) = rimArc K v C i r := by
  let : NeZero C.length := ⟨by have := C.three; omega⟩
  apply circle_of_cyclic_arcs (by have := C.three; omega)
    ⟨fun x => rimArc K v C x.1 x.2, continuous_rimArc K v C⟩ (rimArc_surjective K v C)
  · intro i
    apply Subtype.ext
    apply Subtype.ext
    simp [rimArc]
  · exact rimArc_injective_half_open K v C

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexDisks.lean, dcbd42e.
open Set Metric Function Topology LeanEval.Topology.ClassificationOfSurfaces Moise

def polarDiskPoint (z : Circle) (t : unitInterval) : closedBall (0:ℂ) 1 :=
  ⟨(t:ℝ) • (z:ℂ), mem_closedBall_zero_iff.mpr (by simpa [norm_smul, Real.norm_of_nonneg t.property.1]
    using t.property.2)⟩

theorem polarDisk_norm (z : Circle) (t : unitInterval) : ‖(polarDiskPoint z t).val‖ = (t:ℝ) := by
  simp [polarDiskPoint, Real.norm_of_nonneg t.property.1]

theorem polarDisk_onto : Surjective (fun x : Circle × unitInterval => polarDiskPoint x.1 x.2) := by
  intro w
  by_cases hz : w.val = 0
  · exact ⟨(1,0), Subtype.ext (by simp [polarDiskPoint, hz])⟩
  let t : unitInterval := ⟨‖w.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp w.property⟩
  let z : Circle := ⟨‖w.val‖⁻¹ • w.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩
  exact ⟨(z,t), Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _)⟩

private theorem polarDisk_descend {Y : Type} [TopologicalSpace Y]
    (F : C(Circle × unitInterval,Y)) (center : ∀ z w, F (z,0) = F (w,0)) :
    ∃ d : C(closedBall (0:ℂ) 1, Y), ∀ z t, d (polarDiskPoint z t) = F (z,t) := by
  let q (x : Circle × unitInterval) := polarDiskPoint x.1 x.2
  have cq : Continuous q := ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have onto : Surjective q := polarDisk_onto
  have fibers {x y} (eq : q x = q y) : F x = F y := by
    obtain ⟨a,r⟩ := x
    obtain ⟨b,s⟩ := y
    have er : r = s := Subtype.ext ((polarDisk_norm a r).symm.trans
      ((congrArg (fun w : closedBall (0:ℂ) 1 => ‖w.val‖) eq).trans (polarDisk_norm b s)))
    subst s
    by_cases zero : (r:ℝ) = 0
    · have er : r = 0 := Subtype.ext zero
      simpa [er] using center a b
    · have h : (r:ℝ) • (a:ℂ) = (r:ℝ) • (b:ℂ) := congrArg Subtype.val eq
      have eqab : a = b := Subtype.ext ((smul_right_injective _ zero) h)
      rw [eqab]
  let d (x : closedBall (0:ℂ) 1) := F (onto x).choose
  have normal (x) : d (q x) = F x := fibers (onto (q x)).choose_spec
  have cd : Continuous d := (cq.isClosedMap.isQuotientMap cq onto).continuous_iff.mpr
    (F.continuous.congr fun x => (normal x).symm)
  exact ⟨⟨d,cd⟩, fun z t => normal (z,t)⟩

variable (K : IntrinsicTwoComplex) (v : K.UsedVertex)

theorem reconstruct_linkRay (x : puncturedStar K v) :
    linkRay K v (linkProjection K v x)
        ⟨1-x.val.val v.val, (sub_pos.mpr (link_coordinate_lt_one K v x)).le,
          sub_le_self _ (x.val.property.1.1 _)⟩ = x.val := by
  apply Subtype.ext
  funext j
  by_cases hj : j = v.val
  · subst j
    rw [linkRay_vertex]
    simp
  · rw [linkRay_other _ _ _ _ hj]
    simp [linkProjection, hj, (sub_pos.mpr (link_coordinate_lt_one K v x)).ne']

set_option maxHeartbeats 800000 in
theorem radial_vertex_disk (h : Circle ≃ₜ vertexLink K v) (R : C(vertexLink K v,ℝ))
    (pos : ∀ y, 0 < R y) (small : ∀ y, R y < 1) :
    ∃ d : C(closedBall (0:ℂ) 1, K.realization), Injective d ∧
      (∀ z t, d (polarDiskPoint z t) = linkRay K v (h z)
        ⟨(t:ℝ) * R (h z), mul_nonneg t.property.1 (pos _).le,
          (mul_le_of_le_one_left (pos _).le t.property.2).trans (small _).le⟩) ∧
      (∀ x : K.realization, x ∈ range d ↔ x = K.vertexPoint v ∨
        ∃ p : puncturedStar K v, p.val = x ∧ 1-x.val v.val ≤ R (linkProjection K v p)) := by
  let r (z : Circle) (t : unitInterval) : unitInterval :=
    ⟨(t:ℝ) * R (h z), mul_nonneg t.property.1 (pos _).le,
      (mul_le_of_le_one_left (pos _).le t.property.2).trans (small _).le⟩
  have ch : Continuous (fun p : Circle × unitInterval => h p.1) := h.continuous.comp continuous_fst
  have ct : Continuous (fun p : Circle × unitInterval => (p.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have cr : Continuous (fun p : Circle × unitInterval => r p.1 p.2) :=
    (ct.mul (R.continuous.comp ch)).subtype_mk _
  let coords : C(Circle × unitInterval,vertexLink K v × unitInterval) :=
    ⟨fun p => (h p.1,r p.1 p.2), ch.prodMk cr⟩
  let cone : C(vertexLink K v × unitInterval,K.realization) :=
    ⟨fun p => linkRay K v p.1 p.2, continuous_linkRay K v⟩
  let F := cone.comp coords
  have atZero (z : Circle) : F (z,0) = K.vertexPoint v := by
    change linkRay K v (h z) (r z 0) = _
    rw [show r z 0 = 0 from Subtype.ext (zero_mul _), linkRay_at_zero]
  obtain ⟨d, comm⟩ := polarDisk_descend F (fun a b => (atZero a).trans (atZero b).symm)
  have strict (z : Circle) (t : unitInterval) : (r z t:ℝ) < 1 :=
    (mul_le_of_le_one_left (pos _).le t.property.2).trans_lt (small _)
  have inj : Injective d := by
    intro x y eq
    obtain ⟨⟨z,t⟩,rfl⟩ := polarDisk_onto x
    obtain ⟨⟨w,s⟩,rfl⟩ := polarDisk_onto y
    change d (polarDiskPoint z t) = d (polarDiskPoint w s) at eq
    rw [comm, comm] at eq
    have radii := congrArg (fun x : K.realization => x.val v.val) eq
    change (linkRay K v (h z) (r z t)).val _ = (linkRay K v (h w) (r w s)).val _ at radii
    rw [linkRay_vertex, linkRay_vertex] at radii
    have same : (r z t:ℝ) = (r w s:ℝ) := by linarith
    by_cases ht : (t:ℝ) = 0
    · have hs : (s:ℝ) = 0 := by
        change (t:ℝ) * R (h z) = (s:ℝ) * R (h w) at same
        rw [ht, zero_mul] at same
        exact (mul_eq_zero.mp same.symm).resolve_right (pos _).ne'
      exact Subtype.ext (by simp [polarDiskPoint, ht, hs])
    · have rt : 0 < (r z t:ℝ) := mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (pos _)
      have rs : 0 < (r w s:ℝ) := same ▸ rt
      have directions : h z = h w := by
        rw [← linkProjection_ray K v (h z) rt (strict z t),
          ← linkProjection_ray K v (h w) rs (strict w s)]
        exact congrArg (linkProjection K v) (Subtype.ext eq)
      have zw := h.injective directions
      subst w
      have ts : t = s := Subtype.ext (mul_right_cancel₀ (pos _).ne' same)
      rw [ts]
  refine ⟨d, inj, comm, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨⟨z,t⟩,rfl⟩ := polarDisk_onto w
    change d (polarDiskPoint z t) = _ ∨ _
    rw [comm]
    by_cases ht : (t:ℝ) = 0
    · exact Or.inl ((show t = 0 from Subtype.ext ht) ▸ atZero z)
    · have hr : 0 < (r z t:ℝ) := mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (pos _)
      let p : puncturedStar K v := ⟨F (z,t), ray_mem_puncturedStar K v (h z) hr (strict z t)⟩
      refine Or.inr ⟨p, rfl, ?_⟩
      change 1 - (linkRay K v (h z) (r z t)).val v.val ≤ _
      rw [linkRay_vertex, sub_sub_cancel, show linkProjection K v p = h z from
        linkProjection_ray K v (h z) hr (strict z t)]
      exact mul_le_of_le_one_left (pos _).le t.property.2
  · rintro (rfl | ⟨p, rfl, bound⟩)
    · exact ⟨polarDiskPoint 1 0, (comm 1 0).trans (atZero 1)⟩
    · let z := h.symm (linkProjection K v p)
      have hz : h z = linkProjection K v p := h.apply_symm_apply _
      let a := 1-p.val.val v.val
      have ha : 0 < a := sub_pos.mpr (link_coordinate_lt_one K v p)
      let t : unitInterval := ⟨a/R (h z), div_nonneg ha.le (pos _).le,
        (div_le_one (pos _)).mpr (hz ▸ bound)⟩
      refine ⟨polarDiskPoint z t, (comm z t).trans ?_⟩
      change linkRay K v (h z) (r z t) = p.val
      have ert : (r z t:ℝ) = a := div_mul_cancel₀ _ (pos _).ne'
      convert reconstruct_linkRay K v p using 2
      exact Subtype.ext ert

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexPieces.lean, dcbd42e.
open Set Function Metric Topology LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex) (P : Set (Finset K.Vertex)) (v : K.UsedVertex)

def vertexMax (f : K.Vertex → ℝ) : ℝ := Finset.univ.sup' ⟨v.val, Finset.mem_univ _⟩ f

theorem vertexMax_eq_at (f : K.Vertex → ℝ) (i : K.Vertex) (hi : ∀ j, f j ≤ f i) :
    vertexMax K v f = f i :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => hi j) (Finset.le_sup' f (Finset.mem_univ i))

private theorem vertexMax_scale (a : ℝ) (ha : 0 ≤ a) (f : K.Vertex → ℝ) :
    vertexMax K v (fun i => a*f i) = a*vertexMax K v f := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (show Finset.univ.Nonempty from ⟨v.val, Finset.mem_univ _⟩) f
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' f (Finset.mem_univ i)) ha)
  · rw [vertexMax, hj]
    exact Finset.le_sup' (fun i => a*f i) (Finset.mem_univ j)

def otherMaximum (x : K.realization) : ℝ :=
  vertexMax K v fun i => if i = v.val then 0 else x.val i

def primalAdvantage (x : K.realization) : ℝ := by
  classical
  exact vertexMax K v fun i => if i ≠ v.val ∧ {v.val,i} ∈ P then
    max 0 (2*x.val i - (1-x.val v.val)) else 0

def vertexPiece : Set K.realization :=
  {x | otherMaximum K v x ≤ x.val v.val ∧ 1/2 ≤ x.val v.val - otherMaximum K v x + 2*primalAdvantage K P v x}

theorem le_otherMaximum (x : K.realization) {i : K.Vertex} (hi : i ≠ v.val) :
    x.val i ≤ otherMaximum K v x := by
  unfold otherMaximum vertexMax
  simpa only [ite_eq_right hi] using (Finset.le_sup' (fun j => if j = v.val then 0 else x.val j) (Finset.mem_univ i))

theorem continuous_otherMaximum : Continuous (otherMaximum K v) := by
  apply Continuous.finset_sup'_apply ⟨v.val, Finset.mem_univ _⟩
  intro i _
  by_cases hi : i = v.val
  · simpa only [ite_eq_left hi] using (continuous_const (X := K.realization) (y := (0:ℝ)))
  · simp only [ite_eq_right hi]
    exact (continuous_apply i).comp continuous_subtype_val

theorem continuous_primalAdvantage : Continuous (primalAdvantage K P v) := by
  classical
  apply Continuous.finset_sup'_apply ⟨v.val, Finset.mem_univ _⟩
  intro i _
  by_cases hi : i ≠ v.val ∧ {v.val,i} ∈ P
  · simp only [ite_eq_left hi]
    have ev (j : K.Vertex) : Continuous (fun x : K.realization => x.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    exact continuous_const.max ((continuous_const.mul (ev i)).sub (continuous_const.sub (ev v.val)))
  · simpa only [ite_eq_right hi] using (continuous_const (X := K.realization) (y := (0:ℝ)))

private theorem link_max_pos (q : vertexLink K v) : 0 < otherMaximum K v q.val := by
  by_contra! h
  have hz (j : K.Vertex) : q.val.val j = 0 := by
    by_cases jv : j = v.val
    · simpa [jv] using q.property.1
    · exact le_antisymm ((le_otherMaximum K v _ jv).trans h) (q.val.property.1.1 j)
  have := q.val.property.1.2
  simp [hz] at this

theorem otherMaximum_ray (q : vertexLink K v) (t : unitInterval) :
    otherMaximum K v (linkRay K v q t) = (t:ℝ)*otherMaximum K v q.val := by
  unfold otherMaximum
  rw [← vertexMax_scale K v _ t.property.1]
  congr 1
  funext i
  by_cases hi : i = v.val <;> simp [hi, linkRay_other K v q t]

theorem primalAdvantage_ray (q : vertexLink K v) (t : unitInterval) :
    primalAdvantage K P v (linkRay K v q t) = (t:ℝ)*primalAdvantage K P v q.val := by
  classical
  unfold primalAdvantage
  rw [← vertexMax_scale K v _ t.property.1]
  congr 1
  funext i
  by_cases hi : i ≠ v.val ∧ {v.val,i} ∈ P
  · simp only [ite_eq_left hi, linkRay_other K v q t hi.1, linkRay_vertex, sub_sub_cancel, q.property.1,
      sub_zero, mul_max_of_nonneg _ _ t.property.1, mul_zero]
    congr 1
    ring
  · simp [hi]

def pieceRadius (q : vertexLink K v) : ℝ :=
  1 / max (1 + otherMaximum K v q.val)
    (2 * (1 + otherMaximum K v q.val - 2*primalAdvantage K P v q.val))

private theorem denom_gt_one (q : vertexLink K v) :
    1 < max (1 + otherMaximum K v q.val)
      (2 * (1 + otherMaximum K v q.val - 2*primalAdvantage K P v q.val)) :=
  (lt_add_of_pos_right _ (link_max_pos K v q)).trans_le (le_max_left _ _)

theorem pieceRadius_pos (q : vertexLink K v) : 0 < pieceRadius K P v q :=
  one_div_pos.mpr (zero_lt_one.trans (denom_gt_one K P v q))

theorem pieceRadius_lt_one (q : vertexLink K v) : pieceRadius K P v q < 1 :=
  (div_lt_one (zero_lt_one.trans (denom_gt_one K P v q))).mpr (denom_gt_one K P v q)

theorem continuous_pieceRadius : Continuous (pieceRadius K P v) := by
  have m := (continuous_otherMaximum K v).comp
    (continuous_subtype_val : Continuous (Subtype.val : vertexLink K v → _))
  have b := (continuous_primalAdvantage K P v).comp
    (continuous_subtype_val : Continuous (Subtype.val : vertexLink K v → _))
  exact continuous_const.div ((continuous_const.add m).max (continuous_const.mul
    ((continuous_const.add m).sub (continuous_const.mul b))))
    (fun q => (zero_lt_one.trans (denom_gt_one K P v q)).ne')

theorem piece_on_ray (q : vertexLink K v) (t : unitInterval) :
    linkRay K v q t ∈ vertexPiece K P v ↔ (t:ℝ) ≤ pieceRadius K P v q := by
  change _ ∧ _ ↔ _ ≤ 1/_
  rw [le_div_iff₀ (zero_lt_one.trans (denom_gt_one K P v q)), mul_max_of_nonneg _ _ t.property.1,
    max_le_iff, otherMaximum_ray, linkRay_vertex, primalAdvantage_ray]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem piece_coordinate_pos {x : K.realization} (hx : x ∈ vertexPiece K P v) :
    0 < x.val v.val := by
  by_contra! hv
  have hz (i : K.Vertex) : x.val i = 0 := by
    by_cases hi : i = v.val
    · exact hi ▸ le_antisymm hv (x.property.1.1 _)
    · exact le_antisymm ((le_otherMaximum K v x hi).trans (hx.1.trans hv)) (x.property.1.1 _)
  have := x.property.1.2
  simp [hz] at this

/-- Each vertex piece is an embedded disk. Its radial boundary at direction
q lies at exactly the prescribed threshold in the barycentric subdivision. -/
theorem vertexPiece_disk (two : TwoFacesPerEdge K)
    (strong : TriangleFamily.IsStrongVertexStarConnected K.faces) :
    ∃ d : C(closedBall (0:ℂ) 1, K.realization), Injective d ∧ range d = vertexPiece K P v := by
  obtain ⟨C⟩ := exists_link_cycle K v two strong
  obtain ⟨h, _⟩ := link_circle_of_cycle K v C
  obtain ⟨d, inj, _, image⟩ := radial_vertex_disk K v h ⟨pieceRadius K P v, continuous_pieceRadius K P v⟩
    (pieceRadius_pos K P v) (pieceRadius_lt_one K P v)
  refine ⟨d, inj, Set.ext fun x => ?_⟩
  rw [image]
  constructor
  · rintro (rfl | ⟨p,rfl,hr⟩)
    · rw [← linkRay_at_zero K v (h 1), piece_on_ray]
      exact (pieceRadius_pos K P v _).le
    · rw [← reconstruct_linkRay K v p, piece_on_ray]
      exact hr
  · intro hx
    by_cases hv : x = K.vertexPoint v
    · exact Or.inl hv
    · let p : puncturedStar K v := ⟨x, piece_coordinate_pos K P v hx, hv⟩
      refine Or.inr ⟨p, rfl, ?_⟩
      have hp : p.val ∈ vertexPiece K P v := hx
      exact (piece_on_ray K P v _ _).mp ((reconstruct_linkRay K v p).symm ▸ hp)

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexFlags.lean, dcbd42e.
open Set Function LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex) (P : Set (Finset K.Vertex))

theorem sum_on_triangle {x : K.realization} {a b c : K.Vertex} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (support : x ∈ K.faceCarrier {a,b,c}) :
    x.val a + x.val b + x.val c = 1 := by
  have h := Finset.sum_subset (Finset.subset_univ ({a,b,c} : Finset K.Vertex))
    (fun i _ hi => support i hi)
  rw [Finset.sum_insert (by simp [ab, ac] : a ∉ ({b,c} : Finset K.Vertex)),
    Finset.sum_pair bc, x.property.1.2] at h
  simpa only [add_assoc] using h

open Classical in
theorem piece_on_flag (v : K.UsedVertex) {x : K.realization} {b c : K.Vertex}
    (vb : v.val ≠ b) (vc : v.val ≠ c) (bc : b ≠ c)
    (support : x ∈ K.faceCarrier {v.val,b,c}) (order : x.val c ≤ x.val b) :
    x ∈ vertexPiece K P v ↔ x.val b ≤ x.val v.val ∧
      1/2 ≤ x.val v.val - x.val b + (if {v.val,b} ∈ P then 2*(x.val b-x.val c) else 0) := by
  have sum := sum_on_triangle K vb vc bc support
  have coord (j : K.Vertex) (jv : j ≠ v.val) (jb : j ≠ b) (jc : j ≠ c) : x.val j = 0 :=
    support _ (by simp [jv, jb, jc])
  let m (j : K.Vertex) := if j = v.val then 0 else x.val j
  have mb : m b = x.val b := by simp [m, Ne.symm vb]
  have maxb : otherMaximum K v x = x.val b := by
    change vertexMax K v m = _
    rw [← mb]
    apply vertexMax_eq_at
    intro j
    rw [mb]
    by_cases jv : j = v.val
    · simpa [m,jv] using x.property.1.1 b
    by_cases jb : j = b
    · simp [m,jb,Ne.symm vb]
    by_cases jc : j = c
    · simpa [m,jc,Ne.symm vc] using order
    · simpa [m,jv,coord j jv jb jc] using x.property.1.1 b
  let f (j : K.Vertex) : ℝ := if j ≠ v.val ∧ {v.val,j} ∈ P then
    max 0 (2*x.val j - (1-x.val v.val)) else 0
  have fb : f b = if {v.val,b} ∈ P then x.val b-x.val c else 0 := by
    by_cases hp : {v.val,b} ∈ P
    · simp [f, hp, Ne.symm vb, max_eq_right (by linarith : 0 ≤ 2*x.val b-(1-x.val v.val))]
      linarith
    · simp [f, hp]
  have fb0 : 0 ≤ f b := by rw [fb]; split <;> linarith
  have rest (j : K.Vertex) (jb : j ≠ b) : f j = 0 := by
    dsimp [f]
    split
    · rename_i good
      apply max_eq_left
      by_cases jc : j = c
      · rw [jc]
        linarith
      · rw [coord j good.1 jb jc]
        linarith [x.property.1.1 b, x.property.1.1 c]
    · rfl
  have adv : primalAdvantage K P v x = f b := by
    apply vertexMax_eq_at K v f
    intro j
    by_cases eq : j = b
    · rw [eq]
    · rwa [rest _ eq]
  change _ ∧ _ ↔ _
  rw [maxb, adv, fb]
  split <;> simp

theorem equal_coordinates_of_piece_inter {v w : K.UsedVertex} (ne : v ≠ w) {x : K.realization}
    (mem : x ∈ vertexPiece K P v ∩ vertexPiece K P w) : x.val v.val = x.val w.val :=
  le_antisymm ((le_otherMaximum K w x (fun h => ne (Subtype.ext h))).trans mem.2.1)
    ((le_otherMaximum K v x (fun h => ne (Subtype.ext h.symm))).trans mem.1.1)

theorem vertex_piece_inter_iff {v w : K.UsedVertex} (ne : v ≠ w) (x : K.realization) :
    x ∈ vertexPiece K P v ∩ vertexPiece K P w ↔
    {v.val,w.val} ∈ P ∧ x.val v.val = x.val w.val ∧
      ∃ c : K.Vertex, c ≠ v.val ∧ c ≠ w.val ∧ {v.val,w.val,c} ∈ K.faces ∧
        x ∈ K.faceCarrier {v.val,w.val,c} ∧ x.val c ≤ 1/6 := by
  classical
  have vw : v.val ≠ w.val := fun e => ne (Subtype.ext e)
  constructor
  · intro mem
    have both := equal_coordinates_of_piece_inter K P ne mem
    obtain ⟨t, ht, supp⟩ := x.property.2
    have vt : v.val ∈ t := by
      by_contra h
      exact (ne_of_gt (piece_coordinate_pos K P v mem.1)) (supp _ h)
    have wt : w.val ∈ t := by
      by_contra h
      exact (ne_of_gt (piece_coordinate_pos K P w mem.2)) (supp _ h)
    obtain ⟨c, cv, cw, eq⟩ := third_in_face K ⟨t,ht⟩ vt wt vw
    change t = {v.val,w.val,c} at eq
    have xs : x ∈ K.faceCarrier {v.val,w.val,c} := eq ▸ supp
    have ord := (le_otherMaximum K w x cw).trans mem.2.1
    have height := ((piece_on_flag K P v vw (Ne.symm cv) (Ne.symm cw) xs ord).mp mem.1).2
    have primary : {v.val,w.val} ∈ P := by
      by_contra hp
      simp [hp,both] at height
      linarith
    have total := sum_on_triangle K vw (Ne.symm cv) (Ne.symm cw) xs
    simp only [ite_eq_left primary] at height
    exact ⟨primary, both, c, cv, cw, eq ▸ ht, xs, by linarith⟩
  · rintro ⟨primary, both, c, cv, cw, _, xs, hsmall⟩
    have total := sum_on_triangle K vw (Ne.symm cv) (Ne.symm cw) xs
    have swap : ({w.val,v.val,c} : Finset K.Vertex) = {v.val,w.val,c} := Finset.insert_comm _ _ _
    have prim' : {w.val,v.val} ∈ P := (Finset.pair_comm v.val w.val) ▸ primary
    rw [Set.mem_inter_iff, piece_on_flag K P v vw (Ne.symm cv) (Ne.symm cw) xs (by linarith),
      piece_on_flag K P w (Ne.symm vw) (Ne.symm cw) (Ne.symm cv) (swap ▸ xs) (by linarith),
      ite_eq_left primary, ite_eq_left prim']
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- Adapted from same-tree o014, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/VertexCrossing.lean, dcbd42e.
open Set Function LeanEval.Topology.ClassificationOfSurfaces Moise

variable (K : IntrinsicTwoComplex)

structure EdgeBranches (a b : K.Vertex) where
  up : K.Vertex
  down : K.Vertex
  ends_ne : a ≠ b
  up_a : up ≠ a
  up_b : up ≠ b
  down_a : down ≠ a
  down_b : down ≠ b
  apart : up ≠ down
  face_up : {a,b,up} ∈ K.faces
  face_down : {a,b,down} ∈ K.faces
  all_faces : ∀ c, c ≠ a → c ≠ b → {a,b,c} ∈ K.faces → c = up ∨ c = down

theorem two_edge_branches (two : TwoFacesPerEdge K) {a b : K.Vertex} (ab : a ≠ b)
    (edge : {a,b} ∈ K.edges) : Nonempty (EdgeBranches K a b) := by
  let e : K.Edge := ⟨{a,b},edge⟩
  obtain ⟨t,u,tu,eq⟩ := Finset.card_eq_two.mp (two e)
  have et : e.val ⊆ t.val := (mem_incidentFaces K).mp (eq ▸ Finset.mem_insert_self _ _)
  have eu : e.val ⊆ u.val := (mem_incidentFaces K).mp (eq ▸ (by simp))
  obtain ⟨c,ca,cb,ft⟩ := third_in_face K t (et (by simp [e])) (et (by simp [e])) ab
  obtain ⟨d,da,db,fu⟩ := third_in_face K u (eu (by simp [e])) (eu (by simp [e])) ab
  have cd : c ≠ d := by
    intro h
    exact tu (Subtype.ext (by rw [ft, fu, h]))
  refine ⟨⟨c, d, ab, ca, cb, da, db, cd, ft ▸ t.property, fu ▸ u.property, ?_⟩⟩
  intro j ja jb jf
  let f : K.Face := ⟨{a,b,j}, jf⟩
  have mem : f ∈ incidentFaces K e := (mem_incidentFaces K).mpr (by
    change ({a,b} : Finset K.Vertex) ⊆ {a,b,j}
    simp [Finset.insert_subset_iff])
  rw [eq, Finset.mem_insert, Finset.mem_singleton] at mem
  have atf : j ∈ f.val := by simp [f]
  rcases mem with he | he
  · exact Or.inl (by simpa [he, ft, ja, jb] using atf)
  · exact Or.inr (by simpa [he, fu, ja, jb] using atf)

namespace EdgeBranches
variable {K} {a b : K.Vertex} (B : EdgeBranches K a b)

private def weights (s : ℝ) (j : K.Vertex) : ℝ :=
  if j = a ∨ j = b then (1-max 0 s-max 0 (-s))/2
  else if j = B.up then max 0 s else if j = B.down then max 0 (-s) else 0

private theorem at_a (s : ℝ) : B.weights s a = (1-max 0 s-max 0 (-s))/2 := by simp [weights]
private theorem at_b (s : ℝ) : B.weights s b = (1-max 0 s-max 0 (-s))/2 := by simp [weights]
private theorem at_up (s : ℝ) : B.weights s B.up = max 0 s := by simp [weights, B.up_a, B.up_b]
private theorem at_down (s : ℝ) : B.weights s B.down = max 0 (-s) := by
  simp [weights, B.down_a, B.down_b, Ne.symm B.apart]
private theorem outside (s : ℝ) {j : K.Vertex} (ja : j ≠ a) (jb : j ≠ b)
    (ju : j ≠ B.up) (jd : j ≠ B.down) : B.weights s j = 0 := by simp [weights,ja,jb,ju,jd]

private theorem supported_up {s : ℝ} (hs : 0 ≤ s) {j : K.Vertex} (hj : j ∉ ({a,b,B.up} : Finset K.Vertex)) :
    B.weights s j = 0 := by
  have h : j ≠ a ∧ j ≠ b ∧ j ≠ B.up := by simpa using hj
  simp [weights, h, max_eq_left (neg_nonpos.mpr hs)]

private theorem supported_down {s : ℝ} (hs : s ≤ 0) {j : K.Vertex} (hj : j ∉ ({a,b,B.down} : Finset K.Vertex)) :
    B.weights s j = 0 := by
  have h : j ≠ a ∧ j ≠ b ∧ j ≠ B.down := by simpa using hj
  simp [weights, h, max_eq_left hs]

private theorem sum_four (f : K.Vertex → ℝ) (other : ∀ j, j ≠ a → j ≠ b → j ≠ B.up → j ≠ B.down → f j = 0) :
    f a + f b + f B.up + f B.down = ∑ j, f j := by
  have sum := Finset.sum_subset (Finset.subset_univ ({a,b,B.up,B.down} : Finset K.Vertex))
    (fun j _ hj => by
      have h : j ≠ a ∧ j ≠ b ∧ j ≠ B.up ∧ j ≠ B.down := by simpa using hj
      exact other j h.1 h.2.1 h.2.2.1 h.2.2.2)
  simpa [B.ends_ne, Ne.symm B.up_a, Ne.symm B.up_b, Ne.symm B.down_a, Ne.symm B.down_b,
    B.apart, add_assoc] using sum

private theorem in_realization (s : ℝ) (lo : -(1/6) ≤ s) (hi : s ≤ 1/6) :
    B.weights s ∈ GeometricRealization K.Vertex K.faces := by
  have bounds : max 0 s ≤ 1/6 ∧ max 0 (-s) ≤ 1/6 :=
    ⟨max_le (by norm_num) hi, max_le (by norm_num) (by linarith)⟩
  refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
  · dsimp [weights]
    split
    · linarith [bounds.1,bounds.2]
    · split
      · exact le_max_left _ _
      · split
        · exact le_max_left _ _
        · rfl
  · rw [← B.sum_four _ (fun j => B.outside s), B.at_a, B.at_b, B.at_up, B.at_down]
    ring
  · rcases le_total 0 s with hs | hs
    · exact ⟨_,B.face_up,fun _ => B.supported_up hs⟩
    · exact ⟨_,B.face_down,fun _ => B.supported_down hs⟩

private def signedAmount (r : unitInterval) : ℝ := (2*(r:ℝ)-1)/6

def crossing : C(unitInterval, K.realization) where
  toFun r := ⟨B.weights (signedAmount r), B.in_realization _ (by unfold signedAmount; linarith [r.property.1])
    (by unfold signedAmount; linarith [r.property.2])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    unfold weights
    split_ifs <;> fun_prop [signedAmount]

private theorem diff (s : ℝ) : max 0 s - max 0 (-s) = s := by
  rcases le_total 0 s with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]

theorem crossing_injective : Injective B.crossing := by
  intro r t eq
  have up := congrArg (fun x : K.realization => x.val B.up) eq
  have down := congrArg (fun x : K.realization => x.val B.down) eq
  change B.weights (signedAmount r) B.up = B.weights (signedAmount t) B.up at up
  change B.weights (signedAmount r) B.down = B.weights (signedAmount t) B.down at down
  simp only [at_up, at_down] at up down
  have s : signedAmount r = signedAmount t := by rw [← diff (signedAmount r), up, down, diff]
  apply Subtype.ext
  unfold signedAmount at s
  linarith

private theorem weights_of_data {x : K.realization} (s : ℝ)
    (equal : x.val a = x.val b) (up : x.val B.up = max 0 s)
    (down : x.val B.down = max 0 (-s))
    (other : ∀ j, j ≠ a → j ≠ b → j ≠ B.up → j ≠ B.down → x.val j = 0) :
    B.weights s = x.val := by
  have total := (B.sum_four x.val other).trans x.property.1.2
  funext j
  by_cases ja : j = a
  · rw [ja, B.at_a]
    linarith
  by_cases jb : j = b
  · rw [jb, B.at_b]
    linarith
  by_cases ju : j = B.up
  · rwa [ju, B.at_up, eq_comm]
  by_cases jd : j = B.down
  · rwa [jd, B.at_down, eq_comm]
  · rw [B.outside s ja jb ju jd, other j ja jb ju jd]

end EdgeBranches

variable (P : Set (Finset K.Vertex))

theorem crossing_range {v w : K.UsedVertex} (ne : v ≠ w)
    (B : EdgeBranches K v.val w.val) (primal : {v.val,w.val} ∈ P) :
    range B.crossing = vertexPiece K P v ∩ vertexPiece K P w := by
  ext x
  rw [vertex_piece_inter_iff K P ne]
  constructor
  · rintro ⟨t,rfl⟩
    let s := EdgeBranches.signedAmount t
    have lo : -(1/6) ≤ s := by dsimp [s, EdgeBranches.signedAmount]; linarith [t.property.1]
    have hi : s ≤ 1/6 := by dsimp [s, EdgeBranches.signedAmount]; linarith [t.property.2]
    change _ ∧ B.weights s v.val = B.weights s w.val ∧ _
    refine ⟨primal, (B.at_a s).trans (B.at_b s).symm, ?_⟩
    rcases le_total 0 s with hs | hs
    · refine ⟨B.up, B.up_a, B.up_b, B.face_up, fun _ => B.supported_up hs, ?_⟩
      change B.weights s B.up ≤ 1/6
      rw [B.at_up, max_eq_right hs]
      exact hi
    · refine ⟨B.down, B.down_a, B.down_b, B.face_down, fun _ => B.supported_down hs, ?_⟩
      change B.weights s B.down ≤ 1/6
      rw [B.at_down, max_eq_right (neg_nonneg.mpr hs)]
      linarith
  · rintro ⟨_, equal, c, cv, cw, face, support, small⟩
    let s := x.val B.up - x.val B.down
    have data : (-(1/6) ≤ s ∧ s ≤ 1/6) ∧
        x.val B.up = max 0 s ∧ x.val B.down = max 0 (-s) ∧
        ∀ j, j ≠ v.val → j ≠ w.val → j ≠ B.up → j ≠ B.down → x.val j = 0 := by
      rcases B.all_faces c cv cw face with h | h
      · subst c
        have zero : x.val B.down = 0 := support _ (by simp [B.down_a, B.down_b, Ne.symm B.apart])
        have pos := x.property.1.1 B.up
        have val : s = x.val B.up := by simp [s, zero]
        rw [val, max_eq_right pos, max_eq_left (neg_nonpos.mpr pos)]
        exact ⟨⟨by linarith, small⟩, rfl, zero, fun j jv jw ju _ => support _ (by simp [jv,jw,ju])⟩
      · subst c
        have zero : x.val B.up = 0 := support _ (by simp [B.up_a, B.up_b, B.apart])
        have pos := x.property.1.1 B.down
        have val : s = -x.val B.down := by simp [s, zero]
        rw [val, neg_neg, max_eq_right pos, max_eq_left (neg_nonpos.mpr pos)]
        exact ⟨⟨by linarith, by linarith⟩, zero, rfl, fun j jv jw _ jd => support _ (by simp [jv,jw,jd])⟩
    let t : unitInterval := ⟨(6*s+1)/2, by constructor <;> linarith [data.1.1, data.1.2]⟩
    refine ⟨t, Subtype.ext ?_⟩
    change B.weights (EdgeBranches.signedAmount t) = x.val
    have val : EdgeBranches.signedAmount t = s := by dsimp [EdgeBranches.signedAmount, t]; ring
    rw [val]
    exact B.weights_of_data s equal data.2.1 data.2.2.1 data.2.2.2

/-- Distinct vertex disks can meet only at the ends of a primal edge. -/
theorem edge_of_vertex_inter {v w : K.UsedVertex} (ne : v ≠ w)
    (hit : (vertexPiece K P v ∩ vertexPiece K P w).Nonempty) :
    {v.val,w.val} ∈ K.edges ∧ {v.val,w.val} ∈ P := by
  obtain ⟨x,hx⟩ := hit
  obtain ⟨primal, _, c, _, _, face, _⟩ := (vertex_piece_inter_iff K P ne x).mp hx
  exact ⟨linkVertex_of_face K v ⟨{v.val,w.val,c},face⟩ (by simp) (by simp)
    (fun eq => ne (Subtype.ext eq.symm)), primal⟩

/-- The intersection of the disks at the ends of a primal edge is an embedded interval. -/
theorem vertex_inter_arc (two : TwoFacesPerEdge K) {v w : K.UsedVertex} (ne : v ≠ w)
    (edge : {v.val,w.val} ∈ K.edges) (primal : {v.val,w.val} ∈ P) :
    ∃ γ : C(unitInterval,K.realization), Injective γ ∧ range γ = vertexPiece K P v ∩ vertexPiece K P w := by
  obtain ⟨B⟩ := two_edge_branches K two (fun eq => ne (Subtype.ext eq)) edge
  exact ⟨B.crossing, B.crossing_injective, crossing_range K P ne B primal⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.CyclicVertexRegions
