import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionOrder
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.EdgeLocations

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

/-- The incoming, horizontal, and outgoing edges in the slab of an isolated
horizontal edge. Both axes put the three in the same order and every other
strand lies outside their interval. -/
structure FlatLanes (V : Type*) where
  left : V
  mid : V
  right : V
  lm : left≠mid
  mr : mid≠right
  lr : left≠right
  band : Set ℤ
  point : V → ℤ → ℝ × ℝ
  ordered : ∀ b j, j∈band → axis b (point left j)<axis b (point mid j) ∧
    axis b (point mid j)<axis b (point right j)
  outside : ∀ b j, j∈band → ∀ v, v≠left → v≠mid → v≠right →
    axis b (point v j)<axis b (point left j) ∨ axis b (point right j)<axis b (point v j)

namespace FlatLanes

variable {V : Type*} (P : FlatLanes V)

def Inside (v : V) := v=P.left ∨ v=P.mid ∨ v=P.right

def index [DecidableEq V] (v : V) : ℕ := if v=P.left then 0 else if v=P.mid then 1 else 2

@[simp] theorem index_l [DecidableEq V] : P.index P.left=0 := by simp [index]
@[simp] theorem index_m [DecidableEq V] : P.index P.mid=1 := by simp [index,P.lm.symm]
@[simp] theorem index_r [DecidableEq V] : P.index P.right=2 := by simp [index,P.lr.symm,P.mr.symm]

theorem index_inj [DecidableEq V] {v w : V} (hv : P.Inside v) (hw : P.Inside w) (eq : P.index v=P.index w) : v=w := by
  rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> simp_all

theorem bounds {v : V} (h : P.Inside v) (b : Bool) {j : ℤ} (hj : j∈P.band) :
    axis b (P.point P.left j)≤axis b (P.point v j) ∧ axis b (P.point v j)≤axis b (P.point P.right j) := by
  obtain ⟨x,y⟩ := P.ordered b j hj
  rcases h with rfl|rfl|rfl <;> constructor <;> order

theorem axis_lt [DecidableEq V] {v w : V} (hv : P.Inside v) (hw : P.Inside w)
    (b : Bool) {j : ℤ} (hj : j∈P.band) :
    axis b (P.point v j)<axis b (P.point w j) ↔ P.index v<P.index w := by
  obtain ⟨x,y⟩ := P.ordered b j hj
  rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> simp <;> order

private theorem outside_of {v : V} (hv : ¬P.Inside v) (b : Bool) {j : ℤ} (hj : j∈P.band) :
    axis b (P.point v j)<axis b (P.point P.left j) ∨ axis b (P.point P.right j)<axis b (P.point v j) :=
  P.outside b j hj v (fun h => hv (.inl h)) (fun h => hv (.inr (.inl h))) (fun h => hv (.inr (.inr h)))

def chart (D : SlicedCycle V) : SectionChart V := ⟨D,fun p => P.point p.1 (D.slice p)⟩

/-- Each lane moves by at most one place in a common direction. An injection
preserving the plane therefore preserves the order of all its remaining labels. -/
theorem order_of_shift [DecidableEq V] {D E : SlicedCycle V} (f : D.Node → E.Node)
    (inj : Function.Injective f) (plane : ∀ p, E.slice (f p)=D.slice p)
    (moves : ∀ p, (f p).1=p.1 ∨ (D.slice p∈P.band ∧ P.Inside p.1 ∧ P.Inside (f p).1))
    (shift : (∀ p, P.Inside p.1 → P.index (f p).1≤P.index p.1 ∧ P.index p.1≤P.index (f p).1+1) ∨
      ∀ p, P.Inside p.1 → P.index p.1≤P.index (f p).1 ∧ P.index (f p).1≤P.index p.1+1) :
    (P.chart D).WithinOrder (P.chart E) f := by
  change ∀ (b : Bool) (p q : D.Node), D.slice p=D.slice q →
    axis b (P.point p.1 (D.slice p))<axis b (P.point q.1 (D.slice q)) →
    axis b (P.point (f p).1 (E.slice (f p)))<axis b (P.point (f q).1 (E.slice (f q)))
  intro b p q same lt
  rw [plane,plane,←same]
  rw [←same] at lt
  by_cases band : D.slice p∈P.band
  · have target {z : D.Node} (hz : P.Inside z.1) : P.Inside (f z).1 :=
      (moves z).elim (fun eq => eq ▸ hz) (fun h => h.2.2)
    by_cases hp : P.Inside p.1
    · by_cases hq : P.Inside q.1
      · have rank := (P.axis_lt hp hq b band).mp lt
        apply (P.axis_lt (target hp) (target hq) b band).mpr
        have distinct : P.index (f p).1≠P.index (f q).1 := by
          intro e
          have s := E.node_eq_of_edge_slice (P.index_inj (target hp) (target hq) e)
            ((plane p).trans (same.trans (plane q).symm))
          exact rank.ne (congrArg (fun z : D.Node => P.index z.1) (inj s))
        rcases shift with pos|neg <;> first
          | have := pos p hp; have := pos q hq; omega
          | have := neg p hp; have := neg q hq; omega
      · have eq := (moves q).resolve_right (fun h => hq h.2.1)
        rw [eq]
        rcases P.outside_of hq b band with below|above
        · exact (lt.asymm (below.trans_le (P.bounds hp b band).1)).elim
        · exact (P.bounds (target hp) b band).2.trans_lt above
    · have eq := (moves p).resolve_right (fun h => hp h.2.1)
      rw [eq]
      by_cases hq : P.Inside q.1
      · rcases P.outside_of hp b band with below|above
        · exact below.trans_le (P.bounds (target hq) b band).1
        · exact (lt.asymm ((P.bounds hq b band).2.trans_lt above)).elim
      · rwa [(moves q).resolve_right (fun h => hq h.2.1)]
  · rw [(moves p).resolve_right (fun h => band h.1),
      (moves q).resolve_right (fun h => band (same ▸ h.1))]
    exact lt

theorem empty_pair [DecidableEq V] (D : SlicedCycle V) {u v : D.Node} (hu : P.Inside u.1) (hv : P.Inside v.1)
    (band : D.slice u∈P.band) (same : D.slice u=D.slice v)
    (adj : P.index u.1+1=P.index v.1 ∨ P.index v.1+1=P.index u.1)
    (b : Bool) (w : D.Node) (level : D.slice w=D.slice u)
    (inside : axis b ((P.chart D).point w)∈uIcc (axis b ((P.chart D).point u)) (axis b ((P.chart D).point v))) :
    w=u ∨ w=v := by
  change axis b (P.point w.1 (D.slice w))∈uIcc (axis b (P.point u.1 (D.slice u)))
    (axis b (P.point v.1 (D.slice v))) at inside
  rw [level,←same,mem_uIcc] at inside
  by_cases hw : P.Inside w.1
  · have le {x y : V} (hx : P.Inside x) (hy : P.Inside y) :
        axis b (P.point x (D.slice u))≤axis b (P.point y (D.slice u)) → P.index x≤P.index y :=
      fun e => le_of_not_gt (fun bad => e.not_gt ((P.axis_lt hy hx b band).mpr bad))
    have choices : P.index w.1=P.index u.1 ∨ P.index w.1=P.index v.1 := by
      rcases inside with ⟨a,d⟩|⟨a,d⟩
      · have := le hu hw a; have := le hw hv d; omega
      · have := le hv hw a; have := le hw hu d; omega
    exact choices.imp (fun e => D.node_eq_of_edge_slice (P.index_inj hw hu e) level)
      (fun e => D.node_eq_of_edge_slice (P.index_inj hw hv e) (level.trans same))
  · obtain ⟨ul,ur⟩ := P.bounds hu b band
    obtain ⟨vl,vr⟩ := P.bounds hv b band
    rcases P.outside_of hw b band with low|high <;> rcases inside with h|h <;> exfalso <;> order

end FlatLanes

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
