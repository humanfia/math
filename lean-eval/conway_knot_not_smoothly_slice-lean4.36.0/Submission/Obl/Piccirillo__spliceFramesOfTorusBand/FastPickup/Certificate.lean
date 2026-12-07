-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/FastPickup/Certificate.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.HintedMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Data

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup

theorem bit_mask {α} {f : α → ℕ} {xs : List α} {i : ℕ} :
    (mask f xs).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp [mask,ih]

theorem bit_flag {i j : ℕ} : (flag i).testBit j = true ↔ i = j := by
  rw [flag,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

private theorem from_batch {E n c xs} (h : batch E n c xs = true) {i}
    (hi : (mask flag xs).testBit i = true) :
    n.form c.point ≤ n.form (E i).1.point ∧ n.form c.point ≤ n.form (E i).2.point := by
  obtain ⟨j,hj,hbit⟩ := bit_mask.mp hi
  obtain rfl := bit_flag.mp hbit
  have b := of_decide_eq_true ((List.all_eq_true.mp h) j hj)
  exact ⟨(nonpos_delta ..).mp b.1,(nonpos_delta ..).mp b.2⟩

private theorem Bounds.sound {E n c bits} (B : Bounds E n c bits) :
    ∀ i, bits.testBit i = true →
      n.form c.point ≤ n.form (E i).1.point ∧ n.form c.point ≤ n.form (E i).2.point := by
  induction B with
  | first c bits xs h =>
    intro i hi
    exact from_batch (Bool.and_eq_true_iff.mp h).2
      ((of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) ▸ hi)
  | extend prior c bits xs h ih =>
    intro i hi
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hm,hc⟩ := of_decide_eq_true s
    rw [hm,Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with old | fresh
    · exact (ih i old).imp ((nonpos_delta ..).mp hc).trans ((nonpos_delta ..).mp hc).trans
    · exact from_batch t fresh

private theorem Region.separates {E} {r : Region E} {a c b}
    (h : r.check a c b = true) {i} (hi : r.members.testBit i = true) :
    separates r.normal a c b (E i).1 (E i).2 = true := by
  obtain ⟨x,y,z⟩ := of_decide_eq_true h
  obtain ⟨p,q⟩ := r.lower.sound i hi
  have one {v : Vertex} (h : r.normal.form r.cutoff.point ≤ r.normal.form v.point) :=
    And.intro (((neg_delta ..).mp x).trans_le h)
      (And.intro (((neg_delta ..).mp y).trans_le h) (((neg_delta ..).mp z).trans_le h))
  exact separates_of_strict (one p) (one q)

theorem Certificate.sound {E : Geometry} {C : Certificate E} {a c b active}
    (hc : C.check a c b active = true) {i} (hi : active.testBit i = true) :
    ∃ l, separates l a c b (E i).1 (E i).2 = true := by
  simp only [Certificate.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have hit := congrArg (fun n : ℕ => n.testBit i) hc.2
  simp only [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with regionHit | edge
  · obtain ⟨r,hr,inside⟩ := bit_mask.mp regionHit
    exact ⟨_,Region.separates (hc.1.1 r hr) inside⟩
  · obtain ⟨⟨j,k⟩,hw,hbit⟩ := bit_mask.mp edge
    obtain rfl := bit_flag.mp hbit
    exact ⟨_,hc.1.2 (j,k) hw⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup
