import Submission.Lib.LeeTriple
import Submission.Obl.Piccirillo__leeRankPositiveTripleFront.Cancellation
import Submission.Obl.Piccirillo__leeRankPositiveTripleFront.Differential
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SignedEquiv

namespace Submission.Obl.Piccirillo__leeRankPositiveTripleFront

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section

attribute [local instance] smoothCircleFintype Front.sourceFintype

private def grouped (b : Front) :
    (b.Kept ⊕ (b.Source ⊕ b.Target)) ≃ Enhancement b.diagram where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun a :=
    if hk : b.part a = .keep then .inl ⟨a, hk⟩
    else if hl : b.part a = .source then .inr (.inl ⟨a, hl⟩)
    else .inr (.inr ⟨a, by cases he : b.part a <;> simp_all⟩)
  left_inv := by
    rintro (k | u | v)
    · simp [k.property]
    · simp [u.property]
    · simp [v.property]
  right_inv a := by
    dsimp only
    split <;> first | rfl | split <;> rfl

private def partition {b : Front} (p : b.Pivots) :
    Partition (Enhancement b.diagram) b.Kept b.Source :=
  ⟨((Equiv.refl b.Kept).sumCongr ((Equiv.refl b.Source).sumCongr p.mate)).trans (grouped b)⟩

private abbrev model (b : Front) := diagramModel b.diagram (by simp [Front.diagram])
private abbrev invBlock (b : Front) := Matrix.diagonal b.weight
private abbrev reduced {b : Front} (p : b.Pivots) := (partition p).reduced (model b) (invBlock b)

private theorem diagram_valid {b : Front} (hb : b.Valid) : b.diagram.Valid := by
  obtain ⟨hw, houter, hinner, _⟩ := hb
  refine ⟨hw.1, ?_⟩
  intro g hg
  simp only [Front.diagram, List.mem_cons] at hg
  rcases hg with rfl | rfl | rfl | hg
  · exact ⟨houter, b.outer.isLt⟩
  · exact ⟨hinner, b.inner.isLt⟩
  · exact ⟨houter, b.outer.isLt⟩
  exact hw.2 _ hg

private theorem source_bits {b : Front} (u : b.Source) :
    b.bits u.val = (false, false, true) ∨ b.bits u.val = (true, false, true) := by
  have hp := u.property
  rcases he : b.bits u.val with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp_all [Front.part]

private theorem target_ends {b : Front} (v : b.Target) :
    v.val.1 (b.pos 0) = true ∧ v.val.1 (b.pos 2) = true := by
  have hp := v.property
  cases he : v.val.1 (b.pos 0) <;> cases hm : v.val.1 (b.pos 1) <;>
    cases ht : v.val.1 (b.pos 2) <;> simp_all [Front.part, Front.bits]

private theorem kept_misses_end {b : Front} (s : b.Kept) :
    ¬(s.val.1 (b.pos 0) = true ∧ s.val.1 (b.pos 2) = true) := by
  rintro ⟨hf,hl⟩
  have hp := s.property
  cases hm : s.val.1 (b.pos 1) <;> simp [Front.part, Front.bits, hf, hl, hm] at hp
  split at hp <;> contradiction

private theorem oriented_ends (b : Front) :
    oriented b.diagram (b.pos 0) = false ∧ oriented b.diagram (b.pos 2) = false := by
  simp [oriented, Front.diagram, Front.pos, Int.not_lt.mpr (Int.natCast_nonneg b.outer.val)]

private theorem source_last {b : Front} (u : b.Source) : u.val.1 (b.pos 2) = true := by
  rcases source_bits u with h | h <;> exact congrArg (fun t => t.2.2) h

private theorem row_zero {b : Front} {a : Enhancement b.diagram}
    (ha : a.1 ≠ oriented b.diagram) (o : Bool) : (model b).rows o a = 0 := by
  simp [model, diagramModel, totalRows, ha]

private theorem last_row_zero {b : Front} {a : Enhancement b.diagram}
    (ha : a.1 (b.pos 2) = true) (o : Bool) : (model b).rows o a = 0 := by
  apply row_zero _ o
  intro he
  rw [he, (oriented_ends b).2] at ha
  contradiction

private theorem to_target_zero {b : Front} {a : Enhancement b.diagram}
    (ha : a.1 = oriented b.diagram) (v : b.Target) : coefficient a v.val = 0 := by
  by_contra h
  obtain ⟨j, he, _⟩ := edge_of_coeff h
  obtain ⟨h0,h2⟩ := target_ends v
  by_cases hj : b.pos 0 = j
  · have hn : b.pos 2 ≠ j := by rw [← hj]; exact fun e => by cases congrArg Fin.val e
    have eq := he.2.2 _ hn
    rw [ha, (oriented_ends b).2, h2] at eq
    contradiction
  have eq := he.2.2 _ hj
  rw [ha, (oriented_ends b).1, h0] at eq
  contradiction

private theorem weight_sq {b : Front} (u : b.Source) : b.weight u * b.weight u = 1 := by
  delta Front.weight
  split <;> norm_num

private theorem weight_ne {b : Front} (u : b.Source) : b.weight u ≠ 0 :=
  fun h => by simpa [h] using weight_sq u

private theorem pivot_matrix {b : Front} (p : b.Pivots) :
    (partition p).H.transpose * (model b).D * (partition p).L = invBlock b := by
  ext z a
  rw [mul_inc, proj_mul]
  change coefficient a.val (p.mate z).val = _
  rw [p.entry]
  by_cases h : z = a <;> simp [invBlock, Matrix.diagonal, h]

private theorem inverse_self {b : Front} : invBlock b * invBlock b = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [weight_sq, Matrix.diagonal_one]

private theorem inverse_degree {b : Front} (p : b.Pivots) (d : DifferentialLaws b.diagram) :
    OfDegree (model b) (model b) (-1) ((partition p).homotopy (invBlock b)) := by
  constructor
  intro z a h
  rw [Partition.homotopy, Matrix.mul_assoc] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) h
  obtain ⟨hl,hh⟩ := mul_ne_zero_iff.mp hu
  change (Matrix.diagonal b.weight * (partition p).H.transpose) u a ≠ 0 at hh
  rw [Matrix.diagonal_mul] at hh
  have heq (f : b.Source → Enhancement b.diagram) {x} (hc : incMatrix f x u ≠ 0) : x = f u := by
    by_contra hn
    exact hc (by simp [incMatrix, hn])
  have hz : z = u.val := heq (partition p).low hl
  have ha : a = (p.mate u).val := heq (partition p).high (mul_ne_zero_iff.mp hh).2
  subst z a
  have hp : coefficient u.val (p.mate u).val ≠ 0 := by simpa [p.entry] using weight_ne u
  have hh' := (d.degrees _ _ hp).1
  exact ⟨by change homDegree u.val = homDegree (p.mate u).val + (-1); omega, (p.quantum u).le⟩

private theorem rank_eq_reduced {b : Front} (hb : b.Valid) (p : b.Pivots)
    (dual : Bool) (k : ℤ) : rank b.diagram dual k = (reduced p).rank dual k := by
  have d := differentialLaws (diagram_valid hb) (by simp [Front.diagram])
  rw [← diagramModel_rank (by simp [Front.diagram])]
  apply (partition p).rank_reduced (model b) (invBlock b) d.sq
  · rw [pivot_matrix, inverse_self]
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  · rw [pivot_matrix, inverse_self]
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  · exact ⟨fun z a hn => d.degrees a z hn⟩
  · exact inverse_degree p d
  · ext o u
    rw [mul_inc]
    exact last_row_zero (source_last u) o
  · ext u o
    rw [proj_mul]
    exact last_row_zero (target_ends (p.mate u)).2 o
  · ext o u
    rw [mul_inc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hn : coefficient u.val z = 0
    · exact mul_eq_zero_of_right _ hn
    exact mul_eq_zero_of_left (last_row_zero (bit_mono hn _ (source_last u)) o) _
  · ext u o
    rw [Matrix.mul_assoc, proj_mul, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a.1 = oriented b.diagram
    · exact mul_eq_zero_of_left (to_target_zero ha (p.mate u)) _
    exact mul_eq_zero_of_right _ (row_zero ha o)

private theorem reduced_coeff {b : Front} (p : b.Pivots) (z a : b.Kept) :
    (reduced p).D z a = b.folded z a := by
  let f := partition p
  let D := (model b).D
  have factor : D * f.homotopy (invBlock b) * D =
      (D * f.L * invBlock b) * (f.H.transpose * D) := by
    simp only [Partition.homotopy, Matrix.mul_assoc]
  have term (u : b.Source) : (D * f.L * invBlock b) (f.keep z) u *
      (f.H.transpose * D) u (f.keep a) = -(coefficient u.val z.val * b.duplicate u a) := by
    rw [Matrix.mul_diagonal, mul_inc, proj_mul]
    change coefficient u.val z.val * b.weight u * coefficient a.val (p.mate u).val = _
    rcases source_bits u with h | h
    · have h0 : u.val.1 (b.pos 0) = false := congrArg Prod.fst h
      simp [p.incoming u a h, Front.weight, h0]
    · have h0 : u.val.1 (b.pos 0) = true := congrArg Prod.fst h
      have hz : coefficient u.val z.val = 0 := by
        by_contra hn
        exact kept_misses_end z ⟨bit_mono hn _ h0, bit_mono hn _ (source_last u)⟩
      simp [hz]
  rw [Partition.reduced_entry]
  change D (f.keep z) (f.keep a) - (D * f.homotopy (invBlock b) * D) (f.keep z) (f.keep a) = _
  rw [factor, Matrix.mul_apply]
  simp_rw [term]
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  rfl

private theorem retained_rows {b : Front} (e : b.RetainedEquiv) (o : Bool) (a : b.Kept) :
    (model b.swap).rows o (e.enh a).val = (model b).rows o a.val := by
  change (if (e.enh a).val.1 = oriented b.swap.diagram then _ else 0) =
    (if a.val.1 = oriented b.diagram then _ else 0)
  by_cases ha : a.val.1 = oriented b.diagram
  · rw [ite_eq_left ((e.oriented_iff a).mpr ha), ite_eq_left ha]
    apply congrArg (character o)
    funext k
    exact e.cut a ha k
  rw [ite_eq_right (fun h => ha ((e.oriented_iff a).mp h)), ite_eq_right ha]

private def reducedEquiv {b : Front} (p : b.Pivots) (q : b.swap.Pivots) (e : b.RetainedEquiv) :
    SignedRankEquiv (reduced p) (reduced q) where
  e := e.enh
  sign _ := 1
  sq _ := one_pow _
  hom := e.hom
  quant := e.quantum
  coeff z a := by simpa only [one_mul, mul_one, reduced_coeff] using (e.coeff z a).symm
  rowSign _ := 1
  rowSq _ := one_pow _
  rows o a := by
    simp only [Partition.reduced, mul_inc, one_mul, mul_one]
    exact retained_rows e o a

/-- Apply the matched-block reductions and then reindex the remaining signed saddles. -/
theorem rank_eq_of_triple_data {b : Front} (hb : b.Valid) (p : b.Pivots) (q : b.swap.Pivots)
    (e : b.RetainedEquiv) (dual : Bool) (k : ℤ) : rank b.diagram dual k = rank b.swap.diagram dual k := by
  have hs : b.swap.Valid := ⟨hb.1, hb.2.2.1, hb.2.1, hb.2.2.2.symm⟩
  exact (rank_eq_reduced hb p dual k).trans
    (((reducedEquiv p q e).rank_eq dual k).trans (rank_eq_reduced hs q dual k).symm)

end

end Submission.Obl.Piccirillo__leeRankPositiveTripleFront
