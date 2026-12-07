import Submission.Lib.LeeTripleGrid

/-! Parametrization of both signed cancellation pairs by their exterior
resolution and the labeling of its closed boundary matching. -/

namespace Submission.Obl.Piccirillo__leeTriplePivotCoefficients
namespace TriplePivot

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTriple Submission.Lib.LeeTripleGrid
open scoped Classical
noncomputable section

inductive Patch where
  | first | last | bubbleOne | bubbleX | full
  deriving DecidableEq

namespace Patch

def mask : Patch → Grid.Mask
  | .first => 1
  | .last => 4
  | .bubbleOne | .bubbleX => 5
  | .full => 7

def bubble : Patch → Bool
  | .bubbleX => true
  | _ => false

theorem shape (p : Patch) (s : Bool) : Grid.shape s p.mask = Grid.shape s 5 := by
  cases s <;> cases p <;> rfl

end Patch

variable (b : Strip) (s : Bool)

def tuple (v : Grid.Mask) := (Grid.bit v 0, Grid.bit v 1, Grid.bit v 2)

theorem tuple_injective : Function.Injective tuple := by decide

abbrev Labels := (t : b.ExtRes) × (b.Body t (Grid.shape s 5) → Bool)

def bodyEquiv (p : Patch) (t : b.ExtRes) :
    b.Body t (Grid.shape s p.mask) ≃ b.Body t (Grid.shape s 5) :=
  Equiv.cast (congrArg (b.Body t) (p.shape s))

theorem bodyEquiv_anchor (p : Patch) (t : b.ExtRes) (e : b.EPt) :
    bodyEquiv b s p t (b.anchor e) = b.anchor e := by cases s <;> cases p <;> rfl

def viewLabels (p : Patch) (x : Labels b s) : b.CircleView s p.mask x.1 → Bool :=
  Sum.elim (fun c => x.2 (bodyEquiv b s p x.1 c)) (fun _ => p.bubble)

def state (p : Patch) (x : Labels b s) : Enhancement (b.diagram s) :=
  b.enhancementChart s ⟨(p.mask,x.1),viewLabels b s p x⟩

theorem state_resolution (p : Patch) (x : Labels b s) :
    (state b s p x).1 = b.bits s p.mask x.1 := rfl

theorem chart_tuple (v : Grid.Mask) (t : b.ExtRes) (l : b.CircleView s v t → Bool) :
    (b.front s).bits (b.enhancementChart s ⟨(v,t),l⟩) = tuple v := by
  change (b.bits s v t (b.localRow 0), b.bits s v t (b.localRow 1), b.bits s v t (b.localRow 2)) = _
  simp only [b.bits_local,tuple]

theorem state_tuple (p : Patch) (x : Labels b s) :
    (b.front s).bits (state b s p x) = tuple p.mask := chart_tuple ..

theorem state_frame (p : Patch) (x : Labels b s) (e : b.EPt) :
    (state b s p x).2 (circleOf _ (b.frameNode e)) = x.2 (b.anchor e) := by
  rw [state,b.chart_label,b.node_frame]
  exact congrArg x.2 (bodyEquiv_anchor ..)

theorem state_bubble (p : Patch) (h : p.mask = 5) (x : Labels b s) :
    (state b s p x).2 (circleOf _ (b.gridNode Grid.bubblePoint)) = p.bubble := by
  have hm : Grid.trace s p.mask Grid.bubblePoint = none := h ▸ Grid.trace_bubble s
  rw [state,b.chart_label,b.node_grid,b.view_none _ hm]
  rfl

def probe (s : Bool) : Grid.Point := (1,if s then 2 else 1)

theorem probe_node : b.gridNode (probe s) = ((b.front s).pos 1,(b.front s).outer) := by
  apply Prod.ext
  · exact b.grid_before 1
  · cases s <;> apply Fin.ext <;> simp [Strip.gridNode,probe,Strip.front,Strip.genIndex,Strip.column,Grid.generator]

theorem probe_trace : ∀ s, Grid.trace s 5 (probe s) = none := by decide

def loopValue (a : Enhancement (b.diagram s)) := a.2 (circleOf a.1 (b.gridNode (probe s)))

theorem loopValue_eq (a : Enhancement (b.diagram s)) :
    a.2 (circleOf a.1 ((b.front s).pos 1,(b.front s).outer)) = loopValue b s a :=
  congrArg (fun q => a.2 (circleOf a.1 q)) (probe_node b s).symm

theorem chart_loop (t : b.ExtRes) (l : b.CircleView s 5 t → Bool) :
    loopValue b s (b.enhancementChart s ⟨(5,t),l⟩) = l (.inr ⟨(),rfl⟩) := by
  rw [loopValue, b.chart_label, b.node_grid, b.view_none _ (probe_trace s)]

theorem state_loop (p : Patch) (h : p.mask = 5) (x : Labels b s) :
    loopValue b s (state b s p x) = p.bubble := by
  have hm : Grid.trace s p.mask (probe s) = none := h ▸ probe_trace s
  rw [loopValue,state,b.chart_label,b.node_grid,b.view_none _ hm]
  rfl

/-- All enhancements in a patch are recovered from the boundary circles.
The two patches over mask five prescribe the free-circle value. -/
theorem represent (p : Patch) (a : Enhancement (b.diagram s))
    (hv : (b.front s).bits a = tuple p.mask)
    (hl : p.mask = 5 → loopValue b s a = p.bubble) :
    ∃ x, state b s p x = a := by
  obtain ⟨⟨⟨v,t⟩,l⟩,rfl⟩ := (b.enhancementChart s).surjective a
  rw [chart_tuple] at hv
  obtain rfl : v = p.mask := tuple_injective hv
  let e := bodyEquiv b s p t
  let x : Labels b s := ⟨t, fun c => l (.inl (e.symm c))⟩
  refine ⟨x,congrArg (b.enhancementChart s) ?_⟩
  apply congrArg (Sigma.mk (p.mask,t))
  funext c
  cases c with
  | inl c => exact congrArg (fun q => l (.inl q)) (e.symm_apply_apply c)
  | inr h =>
    have hv := h.property
    have hz := hl hv
    rw [loopValue,b.chart_label,b.node_grid,
      b.view_none _ (show Grid.trace s p.mask (probe s) = none from hv ▸ probe_trace s)] at hz
    exact hz.symm

theorem labels_eq {x y : Labels b s} (he : x.1 = y.1)
    (hl : ∀ e : b.EPt, x.2 (b.anchor e) = y.2 (b.anchor e)) : x = y := by
  obtain ⟨t,l⟩ := x
  obtain ⟨u,m⟩ := y
  obtain rfl : t = u := he
  exact congrArg (Sigma.mk t) (funext (Quot.ind hl))

theorem state_injective (p : Patch) : Function.Injective (state b s p) := by
  intro x y he
  apply labels_eq
  · funext j
    simpa only [state_resolution,b.bits_tail] using congrArg (fun a : Enhancement (b.diagram s) => a.1 (b.tailRow j)) he
  · intro e
    simpa only [state_frame] using congrArg (fun a : Enhancement (b.diagram s) => a.2 (circleOf a.1 (b.frameNode e))) he

def classify (v : Bool × Bool × Bool) (loop : Bool) : Front.Part :=
  match v with
  | (false, false, true) => .source
  | (true, false, true) => if loop then .target else .source
  | (true, true, true) => .target
  | _ => .keep

theorem part_eq (a : Enhancement (b.diagram s)) :
    (b.front s).part a = classify ((b.front s).bits a) (loopValue b s a) := by
  rw [← loopValue_eq b s a]
  rfl

def patchFor (isTarget arm : Bool) : Patch :=
  if isTarget then (if arm then .full else .bubbleX)
  else (if arm then .bubbleOne else .last)

def partFor (isTarget : Bool) : Front.Part := if isTarget then .target else .source

private theorem patch_test : ∀ (isTarget : Bool) (v : Bool × Bool × Bool) (l : Bool),
    classify v l = partFor isTarget ↔ ∃ arm : Bool, v = tuple (patchFor isTarget arm).mask ∧
      ((patchFor isTarget arm).mask = 5 → l = (patchFor isTarget arm).bubble) := by decide

private theorem patch_distinguishes : ∀ (isTarget u v : Bool),
    tuple (patchFor isTarget u).mask = tuple (patchFor isTarget v).mask → u = v := by decide

abbrev Block (isTarget : Bool) := {a : Enhancement (b.diagram s) // (b.front s).part a = partFor isTarget}

def paramMap (isTarget : Bool) (x : Bool × Labels b s) : Block b s isTarget :=
  ⟨state b s (patchFor isTarget x.1) x.2, by
    rw [part_eq, (patch_test ..).2 ⟨x.1,state_tuple ..,fun h => state_loop _ _ _ h _⟩]⟩

/-- Both the sources and the targets are two copies of the same labeled
exterior. The first copy pairs mask four with mask five labelled X, and the
second pairs mask five labelled one with mask seven. -/
def param (isTarget : Bool) : Bool × Labels b s ≃ Block b s isTarget :=
  Equiv.ofBijective (paramMap b s isTarget) ⟨by
    rintro ⟨k,x⟩ ⟨j,y⟩ h
    have he : state b s (patchFor isTarget k) x = state b s (patchFor isTarget j) y :=
      congrArg Subtype.val h
    have hv := congrArg (b.front s).bits he
    simp only [state_tuple] at hv
    obtain rfl : k = j := patch_distinguishes _ _ _ hv
    exact congrArg (Prod.mk k) (state_injective _ _ _ he),by
    rintro ⟨a,ha⟩
    rw [part_eq, patch_test] at ha
    obtain ⟨k,hv,hl⟩ := ha
    obtain ⟨x,h⟩ := represent b s (patchFor isTarget k) a hv hl
    exact ⟨(k,x),Subtype.ext h⟩⟩

theorem param_val (isTarget : Bool) (x : Bool × Labels b s) :
    ((param b s isTarget x).val) = state b s (patchFor isTarget x.1) x.2 := rfl

def mate : (b.front s).Source ≃ (b.front s).Target :=
  (param b s false).symm.trans (param b s true)

theorem mate_param (x : Bool × Labels b s) :
    mate b s (param b s false x) = param b s true x := (param b s true).congr_arg ((param b s false).symm_apply_apply x)

private theorem frame_exterior (e : b.EPt) :
    (b.frameNode e).1.val = 0 ∨ 3 ≤ (b.frameNode e).1.val := by
  change (e.1.val + 3) % (b.w.length + 3) = 0 ∨ 3 ≤ (e.1.val + 3) % (b.w.length + 3)
  by_cases he : e.1.val = b.w.length
  · simp [he]
  have h := e.1.isLt
  change _ < b.w.length+1 at h
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem from_frame (p : b.Pt) (hp : p.1.val = 0 ∨ 3 ≤ p.1.val) :
    ∃ e, b.frameNode e = p := by
  rcases hp with h | h
  · exact ⟨(b.top,p.2), Prod.ext (Fin.ext (by change (b.w.length+3) % (b.w.length+3) = _; simp [h])) rfl⟩
  let i : b.ERow := ⟨p.1.val-3,by have := p.1.isLt; change _ < b.w.length+3 at this; omega⟩
  refine ⟨(i,p.2),Prod.ext (Fin.ext ?_) rfl⟩
  change (p.1.val - 3 + 3) % (b.w.length+3) = _
  rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt p.1.isLt]

/-- Matching every exterior bit and label is precisely equality of the
parameters, even if the two enhancements belong to different patches. -/
theorem sameExterior_iff (p q : Patch) (x y : Labels b s) :
    (b.front s).sameExterior (state b s p x) (state b s q y) ↔ x = y := by
  constructor
  · intro h
    apply labels_eq
    · funext j
      have hh := h.1 (b.tailRow j) (by change 3 ≤ j.val + 3; omega)
      simpa only [state_resolution,b.bits_tail] using hh
    · intro e
      exact (state_frame b s p x e).symm.trans ((h.2 (b.frameNode e) (frame_exterior b e)).trans (state_frame b s q y e))
  · rintro rfl
    constructor
    · refine b.rows (P := fun j => 3 ≤ j.val → b.bits s p.mask x.1 j = b.bits s q.mask x.1 j) ?_ ?_
      · intro r hr
        have := r.isLt
        change 3 ≤ r.val at hr
        omega
      · intro j _
        rw [b.bits_tail,b.bits_tail]
    · intro pt h
      obtain ⟨e,rfl⟩ := from_frame b pt h
      exact (state_frame b s p x e).trans (state_frame b s q x e).symm

theorem frames_eq_iff (p q : Patch) (x y : Labels b s) (h : x.1 = y.1) :
    (∀ e : b.EPt, (state b s p x).2 (circleOf _ (b.frameNode e)) =
      (state b s q y).2 (circleOf _ (b.frameNode e))) ↔ x = y := by
  simp only [state_frame]
  exact ⟨labels_eq b s h, fun he _ => by subst y; rfl⟩

end
end TriplePivot
end Submission.Obl.Piccirillo__leeTriplePivotCoefficients
