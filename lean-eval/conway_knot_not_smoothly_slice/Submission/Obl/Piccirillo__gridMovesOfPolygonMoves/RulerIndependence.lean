import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RulerLimits

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open Set LeanEval.KnotTheory

variable {V : Type*}

private def lower (k j : ℕ) := if j = k+1 then k else j

private def closeGap (k j : ℕ) := if j = k then k+1 else j

private theorem closeGap_mono (k : ℕ) : Monotone (closeGap k) := by
  intro i j hij
  unfold closeGap
  split_ifs <;> omega

private noncomputable def shifted (z : ℕ → ℝ) (k j : ℕ) :=
  if j = k then z (k+1) else if j = k+1 then (z (k+1) + z (k+2))/2 else z j

private theorem shifted_strict {z : ℕ → ℝ} (h : StrictMono z) (k : ℕ) : StrictMono (shifted z k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have half₁ : z (k+1) < (z (k+1) + z (k+2))/2 := by linarith [h (Nat.lt_succ_self (k+1))]
  have half₂ : (z (k+1) + z (k+2))/2 < z (k+2) := by linarith [h (Nat.lt_succ_self (k+1))]
  unfold shifted
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> first
    | exact half₁
    | apply lt_of_lt_of_le half₂ (h.monotone (by omega))
    | apply h (by omega)
    | omega

private theorem shifted_lower {z : ℕ → ℝ} {k j : ℕ} (hj : j ≠ k) :
    shifted z k (lower k j) = z j := by
  by_cases he : j=k+1 <;> simp [shifted,lower,he,hj]

private theorem closeGap_lower {k j : ℕ} (hj : j ≠ k) : closeGap k (lower k j) = j := by
  by_cases he : j=k+1 <;> simp [closeGap,lower,he,hj]

/-- Move all vertices on a single occupied plane down to the vacant slot
immediately below it. Other occupied planes keep their indices. -/
private noncomputable def lowerFrame (A : SliceFrame V) (k : ℕ) (gap : ∀ v, A.cycle.level v ≠ k) :
    SliceFrame V where
  cycle := {
    next := A.cycle.next
    long := A.cycle.long
    level := fun v => lower k (A.cycle.level v)
    sloped := fun v e => A.cycle.sloped v (by
      simpa only [closeGap_lower (gap _)] using congrArg (closeGap k) e) }
  pos := A.pos
  embedded := A.embedded
  normal := A.normal
  transverse := A.transverse
  height := shifted A.height k
  increasing := shifted_strict A.increasing k
  at_vertex v := (shifted_lower (gap v)).trans (A.at_vertex v)

private theorem lower_compatible [Fintype V] [Nonempty V] (A : SliceFrame V)
    (k : ℕ) (gap : ∀ v, A.cycle.level v ≠ k) : A.Compatible (lowerFrame A k gap) := by
  let z := A.height ∘ closeGap k
  have mono : Monotone z := A.increasing.monotone.comp (closeGap_mono k)
  let L := A.fixedLimit z mono (fun v => by
    simpa [z,closeGap,gap v] using A.at_vertex v)
  let K := (lowerFrame A k gap).fixedLimit z mono (fun v => by
    change A.height (closeGap k (lower k (A.cycle.level v))) = A.normal (A.pos v)
    rw [closeGap_lower (gap v), A.at_vertex])
  exact L.join K rfl rfl rfl rfl

/-- Every occupied plane of positive index has an occupied predecessor. -/
private def Packed (A : SliceFrame V) : Prop :=
  ∀ v k, A.cycle.level v = k+1 → ∃ w, A.cycle.level w = k

private theorem pack [Fintype V] [Nonempty V] (A : SliceFrame V) :
    ∃ B : SliceFrame V, B.cycle.next = A.cycle.next ∧ B.pos = A.pos ∧ B.normal = A.normal ∧
      Packed B ∧ A.Compatible B := by
  classical
  by_cases packed : Packed A
  · exact ⟨A,rfl,rfl,rfl,packed,Compatible.refl _⟩
  · unfold Packed at packed
    push Not at packed
    obtain ⟨v,k,occupied,gap⟩ := packed
    let B := lowerFrame A k gap
    have smaller : ∑ w, B.cycle.level w < ∑ w, A.cycle.level w := by
      apply Finset.sum_lt_sum
      · intro w _
        change lower k (A.cycle.level w) ≤ _
        unfold lower
        split <;> omega
      · exact ⟨v,Finset.mem_univ _,by change lower k (A.cycle.level v) < _; simp [lower,occupied]⟩
    obtain ⟨C,cyc,point,normal,packed,rest⟩ := pack B
    exact ⟨C,cyc,point,normal,packed,(lower_compatible A k gap).trans rest⟩
termination_by ∑ w, A.cycle.level w

private theorem packed_le {A B : SliceFrame V} (hp : Packed A)
    (ord : ∀ v w, A.cycle.level v < A.cycle.level w → B.cycle.level v < B.cycle.level w) :
    ∀ v, A.cycle.level v ≤ B.cycle.level v := by
  suffices aux : ∀ k v, A.cycle.level v = k → k ≤ B.cycle.level v from fun v => aux _ v rfl
  intro k
  induction k with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    intro v hv
    obtain ⟨w,hw⟩ := hp v k hv
    have := ih w hw
    have := ord w v (by omega)
    omega

/-- At a fixed slicing direction the equivalence class is independent of
the number, numbering and spacing of all the auxiliary cutting planes. -/
theorem compatible_rulers [Fintype V] [Nonempty V] (A B : SliceFrame V)
    (cycle : A.cycle.next = B.cycle.next) (point : A.pos = B.pos) (normal : A.normal = B.normal) :
    A.Compatible B := by
  obtain ⟨C,ca,cp,cn,hc,ac⟩ := pack A
  obtain ⟨D,db,dp,dn,hd,bd⟩ := pack B
  have points := cp.trans (point.trans dp.symm)
  have norm := cn.trans (normal.trans dn.symm)
  have ord (v w : V) : C.cycle.level v < C.cycle.level w ↔ D.cycle.level v < D.cycle.level w := by
    rw [← C.increasing.lt_iff_lt, ← D.increasing.lt_iff_lt]
    simp only [C.at_vertex,D.at_vertex,points,norm]
  have same : C.cycle = D.cycle := by
    have nh := ca.trans (cycle.trans db.symm)
    have lh : C.cycle.level = D.cycle.level := funext fun v =>
      le_antisymm (packed_le hc (fun v w => (ord v w).mp) v) (packed_le hd (fun v w => (ord v w).mpr) v)
    cases e : C.cycle
    cases f : D.cycle
    rw [e,f] at nh lh
    congr
  have mid : C.Compatible D := C.moves_in_chamber D same points (by rw [norm]; exact mul_self_pos.mpr D.transverse)
  exact ac.trans (mid.trans bd.symm)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
