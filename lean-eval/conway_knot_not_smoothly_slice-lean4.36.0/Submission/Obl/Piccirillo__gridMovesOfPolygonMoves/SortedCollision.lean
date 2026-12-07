import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightRanks
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalEvent

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set Function Submission.Lib.GridMoveCalculus

namespace HeightRanks

variable {V : Type*} {n : ℕ} {x : V → ℝ} {e f : V ≃ Fin n} {a b : V}

/-- The tie between an isolated pair occupies two consecutive ranks. -/
private theorem successive (ord : Refines x e) (ab : x a = x b) (asc : e a < e b)
    (only : ∀ i, x i = x a → i=a ∨ i=b) : (e a).val+1 = (e b).val := by
  have hn := (e b).isLt
  have lt : (e a).val < (e b).val := asc
  by_contra notNext
  let i : Fin n := ⟨(e a).val+1,by omega⟩
  have ai : e a < i := Nat.lt_succ_self _
  have ib : i < e b := by change (e a).val+1 < _; omega
  have mon := monotone_sorted ord
  have left : x a ≤ x (e.symm i) := by simpa using mon ai.le
  have right : x (e.symm i) ≤ x b := by simpa using mon ib.le
  obtain h|h := only (e.symm i) (le_antisymm (right.trans ab.ge) left)
  · exact ai.ne ((e.symm_apply_eq.mp h).symm)
  · exact ib.ne (e.symm_apply_eq.mp h)

def UniquePair (x : V → ℝ) (a b : V) :=
  ∀ i j, i ≠ j → x i = x j → (i=a ∧ j=b) ∨ (i=b ∧ j=a)

private theorem rank_cases (he : Refines x e) (hf : Refines x f) (unique : UniquePair x a b) (v : V) :
    f v = e v ∨ (v=a ∧ f v=e b) ∨ (v=b ∧ f v=e a) := by
  let w := e.symm (f v)
  have eq : x w = x v := by
    simpa [w] using congrFun (sorted_eq he hf) (f v)
  by_cases same : w=v
  · exact .inl (e.symm_apply_eq.mp same)
  rcases unique w v same eq with ⟨wa,vb⟩|⟨wb,va⟩
  · exact .inr (.inr ⟨vb,e.symm_apply_eq.mp wa⟩)
  · exact .inr (.inl ⟨va,e.symm_apply_eq.mp wb⟩)

theorem ranks_eq_or_swap (he : Refines x e) (hf : Refines x f) (ne : a ≠ b) (unique : UniquePair x a b) :
    e=f ∨ (f a=e b ∧ f b=e a ∧ ∀ v, v ≠ a → v ≠ b → f v=e v) := by
  have others (v) (va : v≠a) (vb : v≠b) : f v=e v :=
    (rank_cases he hf unique v).resolve_right (by tauto)
  have ac := rank_cases he hf unique a
  have bc := rank_cases he hf unique b
  have inv := f.injective.ne ne
  by_cases same : f a=e a
  · have sameB : f b=e b := by rcases bc with h|h|h <;> grind
    exact .inl (Equiv.ext fun v => by by_cases va : v=a <;> by_cases vb : v=b <;> grind)
  · exact .inr ⟨by tauto,by rcases ac with h|h|h <;> rcases bc with k|k|k <;> grind,others⟩

variable (hn : 0<n) (ord : Refines x e) (tie : x a=x b) (diff : a≠b) (unique : UniquePair x a b)

include ord tie diff unique in
theorem consecutive_tie :
    let k := min (e a).val (e b).val
    ((e a).val=k ∧ (e b).val=k+1) ∨ ((e a).val=k+1 ∧ (e b).val=k) := by
  have tied {i} (hi : x i=x a) : i=a ∨ i=b := by
    by_cases ia : i=a
    · exact .inl ia
    · exact .inr (by rcases unique i a ia hi with u|u <;> tauto)
  rcases lt_or_gt_of_ne (e.injective.ne diff) with asc|desc
  · have s := successive ord tie asc (fun _ => tied)
    exact .inl (by omega)
  · have s := successive ord tie.symm desc (fun _ h => (tied (h.trans tie.symm)).symm)
    exact .inr (by omega)

include ord unique in
theorem only_flat_plane (i : ℕ) (hi : i ≠ min (e a).val (e b).val) :
    planes hn (x ∘ e.symm) i < planes hn (x ∘ e.symm) (i+1) := by
  let z := x ∘ e.symm
  have mon := monotone_sorted ord
  by_cases inside : i+1<n
  · let j : Fin n := ⟨i,by omega⟩
    let k : Fin n := ⟨i+1,inside⟩
    have jk : j<k := Nat.lt_succ_self _
    have ne : e.symm j ≠ e.symm k := e.symm.injective.ne jk.ne
    rw [show i=j.val from rfl,at_rank,show j.val+1=k.val from rfl,at_rank]
    refine lt_of_le_of_ne (mon jk.le) (fun eq => hi ?_)
    rcases unique _ _ ne eq with ⟨u,v⟩|⟨u,v⟩
    · rw [← e.symm_apply_eq.mp u,← e.symm_apply_eq.mp v, min_eq_left (Nat.le_succ _)]
    · rw [← e.symm_apply_eq.mp u,← e.symm_apply_eq.mp v, min_eq_right (Nat.le_succ _)]
  · unfold planes
    apply add_lt_add_of_le_of_lt _ (Nat.cast_lt.mpr (by omega))
    exact mon (min_le_min_right _ (Nat.le_succ _))

end HeightRanks

namespace Configuration

variable {V : Type} [Fintype V] [Nonempty V] (P : Configuration V) (g h k : R3 →L[ℝ] ℝ)
  (gn : g depthAxis < 0) (hn : h depthAxis < 0) (kn : k depthAxis < 0)
  (gi : Injective (P.score g)) (hi : Injective (P.score h))
  (left : Refines (P.score k) (P.order g)) (right : Refines (P.score k) (P.order h))

include kn left right

private theorem transverse_wall (slope : ∀ v, k (P.pos (P.next v)) ≠ k (P.pos v)) :
    (P.read g gn gi).Compatible (P.read h hn hi) := by
  let L : (P.read g gn gi).Limit := {
    normal := k, hemisphere := mul_pos_of_neg_of_neg kn gn
    height := P.planes k (P.order g)
    monotone := HeightRanks.planes_mono _ (HeightRanks.monotone_sorted left)
    at_vertex := P.at_rank k _, sloped := slope }
  let R : (P.read h hn hi).Limit := {
    normal := k, hemisphere := mul_pos_of_neg_of_neg kn hn
    height := P.planes k (P.order h)
    monotone := HeightRanks.planes_mono _ (HeightRanks.monotone_sorted right)
    at_vertex := P.at_rank k _, sloped := slope }
  exact L.join R rfl rfl rfl (P.sorted_planes_eq left right)

/-- A possibly singular time shared by neighboring regular frames. Ties
away from an edge are handled by the transverse wall theorem. -/
theorem compare_at_collision (horizontal : SliceFrame.HorizontalInvariance)
    (single : ∀ a b, a≠b → P.score k a=P.score k b → HeightRanks.UniquePair (P.score k) a b) :
    (P.read g gn gi).Compatible (P.read h hn hi) := by
  by_cases sloped : ∀ v, k (P.pos (P.next v)) ≠ k (P.pos v)
  · exact P.transverse_wall g h k gn hn kn gi hi left right sloped
  push Not at sloped
  obtain ⟨a,tie'⟩ := sloped
  let b := P.next a
  have ne : a≠b := fun e => P.long a ((congrArg P.next e.symm).trans e.symm)
  have tie : P.score k a=P.score k b := tie'.symm
  let e := P.order g
  let f := P.order h
  let z := P.planes k e
  have uniq := single a b ne tie
  rcases HeightRanks.ranks_eq_or_swap left right ne uniq with eq|⟨fa,fb,fixed⟩
  · apply SliceFrame.moves_in_chamber (P.read g gn gi) (P.read h hn hi) _ rfl (mul_pos_of_neg_of_neg gn hn)
    change (⟨P.next,P.long,fun v => (P.order g v).val,_⟩ : SlicedCycle V) =
      ⟨P.next,P.long,fun v => (P.order h v).val,_⟩
    congr 2
    rw [eq]
  · let m := min (e a).val (e b).val
    have adj := HeightRanks.consecutive_tie left tie ne uniq
    have eq₁ : z (e a).val = k (P.pos a) := P.at_rank k e a
    have eq₂ : z (e b).val = k (P.pos b) := P.at_rank k e b
    have eqa := eq₁.trans (tie.trans eq₂.symm)
    have contact : z m=z (m+1) := by
      rcases adj with ⟨u,v⟩|⟨v,u⟩
      · exact (congrArg z u.symm).trans (eqa.trans (congrArg z v))
      · exact (congrArg z u.symm).trans (eqa.symm.trans (congrArg z v))
    apply horizontal V
    exact {
      next := rfl, pos := rfl, normal := k
      hemisphere_left := mul_pos_of_neg_of_neg kn gn, hemisphere_right := mul_pos_of_neg_of_neg kn hn
      plane := z, monotone := HeightRanks.planes_mono _ (HeightRanks.monotone_sorted left)
      at_left := P.at_rank k _, at_right := fun v => by
        change P.planes k e (f v).val=_
        rw [P.sorted_planes_eq left right]; exact P.at_rank k f v
      edge := a, lower := m, contact := contact
      strict := HeightRanks.only_flat_plane Fintype.card_pos left uniq
      adjacent := adj, swap_start := congrArg Fin.val fa, swap_end := congrArg Fin.val fb
      fixed := fun v va vb => congrArg Fin.val (fixed v va vb)
      distinct := Fin.val_injective.comp e.injective }

end Configuration
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
