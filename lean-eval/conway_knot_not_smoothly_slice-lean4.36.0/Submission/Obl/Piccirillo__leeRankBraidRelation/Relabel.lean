import Submission.Lib.LeeCubeSigns
import Submission.Obl.Piccirillo__leeRankBraidRelation.SignedRank

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank Submission.Lib.LeeCubeSigns

abbrev diag (n : ℕ) (u : List ℤ) : Diagram := ⟨n,u⟩

/-- How a map of nodes acts on smoothing arcs and on the four corners of each crossing. -/
structure NodeMap {n : ℕ} {u v : List ℤ} (e : Fin u.length ≃ Fin v.length) where
  node : Node (diag n u) → Node (diag n v)
  strand : ∀ p, (node p).2 = p.2
  arcs : ∀ {s : Resolution (diag n u)} {t : Resolution (diag n v)},
    (∀ j, t (e j) = s j) → ∀ {p q}, joined s p q →
      circleOf t (node p) = circleOf t (node q)
  corners : ∀ (t : Resolution (diag n v)) (j : Fin u.length) (p : Node (diag n u)),
    incident j p → ∃ q, incident (e j) q ∧ circleOf t (node p) = circleOf t q

/-- Two-way node maps can contract or expand straight arcs. Their composites must
fix every component of every resolution. -/
structure Relabel (n : ℕ) (u v : List ℤ) where
  cross : Fin u.length ≃ Fin v.length
  letter : ∀ j, v[cross j] = u[j]
  perm : u.Perm v
  fwd : NodeMap (n := n) cross
  bwd : NodeMap (n := n) cross.symm
  left : ∀ (s : Resolution (diag n u)) p,
    circleOf s (bwd.node (fwd.node p)) = circleOf s p
  right : ∀ (t : Resolution (diag n v)) q,
    circleOf t (fwd.node (bwd.node q)) = circleOf t q

noncomputable section
variable {n : ℕ} {u v : List ℤ} {e : Fin u.length ≃ Fin v.length}

def NodeMap.onCircle (f : NodeMap (n := n) e)
    {s : Resolution (diag n u)} {t : Resolution (diag n v)} (h : ∀ j, t (e j) = s j) :
    Circle s → Circle t := Quot.lift (fun p => circleOf t (f.node p)) (fun _ _ => f.arcs h)

private def Off {d : Diagram} (j : Crossing d) (s : Resolution d) (p : Node d) : Prop :=
  ∀ q, incident j q → circleOf s p ≠ circleOf s q

private theorem pull_off (f : NodeMap (n := n) e)
    {s : Resolution (diag n u)} {t : Resolution (diag n v)} (h : ∀ j, t (e j) = s j)
    {j : Fin u.length} {p : Node (diag n u)} (hp : Off (e j) t (f.node p)) : Off j s p := by
  intro q hq he
  obtain ⟨r, hr, heq⟩ := f.corners t j q hq
  exact hp r hr ((congrArg (f.onCircle h) he).trans heq)

namespace Relabel

variable (R : Relabel n u v)

def res : Resolution (diag n u) ≃ Resolution (diag n v) :=
  R.cross.arrowCongr (Equiv.refl Bool)

theorem res_apply (s : Resolution (diag n u)) (i : Fin u.length) : R.res s (R.cross i) = s i := by
  change s (R.cross.symm (R.cross i)) = _
  simp

def circles (s : Resolution (diag n u)) : Circle s ≃ Circle (R.res s) where
  toFun := R.fwd.onCircle (R.res_apply s)
  invFun := R.bwd.onCircle (fun _ => rfl)
  left_inv := fun c => Quot.inductionOn c (R.left s)
  right_inv := fun c => Quot.inductionOn c (R.right (R.res s))

def enh : Enhancement (diag n u) ≃ Enhancement (diag n v) :=
  R.res.sigmaCongr (fun s => (R.circles s).arrowCongr (Equiv.refl Bool))

theorem enh_fwd (a : Enhancement (diag n u)) (p : Node (diag n u)) :
    (R.enh a).2 (circleOf (R.enh a).1 (R.fwd.node p)) = a.2 (circleOf a.1 p) :=
  congrArg a.2 (R.left _ _)

theorem enh_bwd (a : Enhancement (diag n u)) (q : Node (diag n v)) :
    (R.enh a).2 (circleOf (R.enh a).1 q) = a.2 (circleOf a.1 (R.bwd.node q)) := rfl

theorem ones_eq (s : Resolution (diag n u)) : ones (R.res s) = ones s :=
  (Nat.card_congr (R.cross.subtypeEquiv (fun i => by rw [R.res_apply]))).symm

theorem xCount_eq (a : Enhancement (diag n u)) : xCount (R.enh a) = xCount a := by
  apply Eq.symm
  apply Nat.card_congr ((R.circles a.1).subtypeEquiv _)
  intro c
  change (a.2 c = true) ↔ (a.2 ((R.circles a.1).symm ((R.circles a.1) c)) = true)
  simp

theorem hom_eq (a : Enhancement (diag n u)) : homDegree (R.enh a) = homDegree a := by
  unfold homDegree
  rw [show (R.enh a).1 = R.res a.1 from rfl, R.ones_eq, R.perm.countP_eq]

theorem quantum_eq (a : Enhancement (diag n u)) : quantumDegree (R.enh a) = quantumDegree a := by
  unfold quantumDegree
  rw [R.xCount_eq, show (R.enh a).1 = R.res a.1 from rfl, R.ones_eq,
    ← Nat.card_congr (R.circles a.1)]
  change _ + (v.countP _ : ℤ) - 2 * (v.countP _ : ℤ) =
    _ + (u.countP _ : ℤ) - 2 * (u.countP _ : ℤ)
  rw [R.perm.countP_eq (· > 0), R.perm.countP_eq (· < 0)]

theorem edge_iff (j : Fin u.length) (s t : Resolution (diag n u)) :
    cubeEdge (R.cross j) (R.res s) (R.res t) ↔ cubeEdge j s t := by
  unfold cubeEdge
  rw [R.res_apply, R.res_apply, ← R.cross.forall_congr_right]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, R.res_apply]

theorem saddle_iff (j : Fin u.length) (a z : Enhancement (diag n u)) :
    saddleLabels (R.cross j) (R.enh a) (R.enh z) ↔ saddleLabels j a z := by
  unfold saddleLabels
  have card (a : Enhancement (diag n u)) : Nat.card (Circle (R.enh a).1) = Nat.card (Circle a.1) :=
    (Nat.card_congr (R.circles a.1)).symm
  rw [R.xCount_eq, R.xCount_eq, card, card]
  apply and_congr_left
  intro _
  constructor
  · intro H p hp
    rw [← R.enh_fwd a p, ← R.enh_fwd z p]
    apply H
    apply pull_off R.bwd (s := R.res a.1) (t := a.1) (fun _ => rfl)
    simpa only [Off, R.cross.symm_apply_apply, R.left] using hp
  · intro H q hq
    rw [R.enh_bwd, R.enh_bwd]
    apply H
    apply pull_off R.fwd (t := R.res a.1) (R.res_apply _)
    change Off (R.cross j) (R.res a.1) q at hq
    simpa only [Off, R.right] using hq

theorem coefficient_eq (a z : Enhancement (diag n u)) :
    coefficient (R.enh a) (R.enh z) =
    cubePermutationSign R.cross a.1 * cubePermutationSign R.cross z.1 * coefficient a z := by
  classical
  unfold coefficient
  rw [← R.cross.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [R.saddle_iff, show (R.enh a).1 = R.res a.1 from rfl,
    show (R.enh z).1 = R.res z.1 from rfl, R.edge_iff]
  split_ifs with h
  · have he := cube_sign_reindex R.cross a.1 z.1 j h.1.1 h.1.2.1 h.1.2.2
    change (-1 : ℚ) ^ Nat.card {k // k < R.cross j ∧ a.1 (R.cross.symm k) = true} = _
    linear_combination cubePermutationSign R.cross z.1 * he -
      ((-1 : ℚ) ^ Nat.card {k // k < R.cross j ∧ a.1 (R.cross.symm k) = true}) *
        cubePermutationSign_sq R.cross z.1
  · simp

theorem res_oriented : R.res (oriented (diag n u)) = oriented (diag n v) := by
  funext j
  obtain ⟨i,rfl⟩ := R.cross.surjective j
  rw [R.res_apply]
  simp only [oriented, diag, R.letter]

end Relabel

/-- At the oriented smoothing, a strand lies in the same circle at every level. -/
theorem oriented_zero {d : Diagram} (h : 0 < d.word.length) (j : Crossing d) (k : Fin d.strands) :
    circleOf (oriented d) (j,k) = circleOf (oriented d) (⟨0,h⟩,k) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < d.word.length := by omega
    apply Eq.trans _ (ih hj')
    symm
    apply Quot.sound
    refine ⟨⟨j,hj'⟩, Or.inl ⟨rfl, ?_, rfl, Or.inl rfl⟩⟩
    exact (Nat.mod_eq_of_lt hj).symm

namespace Relabel

theorem rank_eq (R : Relabel n u v) (dual : Bool) (k : ℤ) :
    rank (diag n u) dual k = rank (diag n v) dual k := by
  by_cases hu : u = []
  · subst u
    have hv := R.perm.symm.eq_nil
    rw [hv]
  have hp := List.length_pos_iff.mpr hu
  have hq : 0 < v.length := R.perm.length_eq ▸ hp
  let sign (s : Resolution (diag n u)) := cubePermutationSign R.cross s
  let o := oriented (diag n u)
  apply rank_signed_congr hp hq R.enh (fun a => sign a.1 * sign o) _ R.hom_eq R.quantum_eq _ _
  · intro a
    calc
      _ = (sign a.1 * sign a.1) * (sign o * sign o) := by ring
      _ = 1 := by simp only [sign, cubePermutationSign_sq, one_mul]
  · intro a z
    rw [R.coefficient_eq]
    change sign a.1 * sign z.1 * _ = _
    linear_combination -(sign a.1 * sign z.1 * coefficient a z) * cubePermutationSign_sq R.cross o
  · rintro ⟨⟨s,l⟩,ha⟩ b
    have hv : R.res s = oriented (diag n v) ↔ s = o := by
      rw [← R.res_oriented, EmbeddingLike.apply_eq_iff_eq]
    unfold orientationRows
    simp only [show (R.enh ⟨s,l⟩).1 = R.res s from rfl, hv]
    by_cases h : s = o
    · subst s
      simp only [ite_true, o, sign, cubePermutationSign_sq, mul_one]
      apply congrArg (character b)
      funext i
      change l (circleOf o (R.bwd.node (⟨0,hq⟩,i))) = l (circleOf o (⟨0,hp⟩,i))
      rcases hn : R.bwd.node (⟨0,hq⟩,i) with ⟨j,t⟩
      have ht := R.bwd.strand (⟨0,hq⟩,i)
      rw [hn] at ht
      change t = i at ht
      subst t
      exact congrArg l (oriented_zero hp j i)
    · change s ≠ oriented (diag n u) at h
      simp [o, h]

end Relabel
end
end Submission.Obl.Piccirillo__leeRankBraidRelation
