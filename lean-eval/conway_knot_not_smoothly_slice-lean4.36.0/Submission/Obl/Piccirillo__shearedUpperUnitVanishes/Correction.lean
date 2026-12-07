-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Correction.lean.
import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Pairing
import Submission.Obl.Piccirillo__leeRankPositiveTripleFront.Differential

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
open Submission.Obl.Piccirillo__leeFusionRetraction (vertical verticalCircles vertical_degree)
open Submission.Obl.Piccirillo__leeRankStabilization (rank_reached mem_nonempty)
open Matrix
open scoped Classical

noncomputable section

local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

/-- The all-unit term of the vertical resolution. -/
def allUnit (b : KnotBraid) : Enhancement b := ⟨vertical b, fun _ => false⟩

/-- The chosen orientation row takes value one on the all-unit enhancement. -/
theorem orientationRow_allUnit (b : KnotBraid) : orientationRow b false (allUnit b) = 1 := by
  simp only [orientationRow_eq, allUnit]
  delta LeeMovieRank.character
  simp

/-- Its quantum degree is the sum of the strand count and the writhe. -/
def topDegree (b : KnotBraid) : ℤ :=
  b.strands + (b.word.countP (· > 0) : ℤ) - b.word.countP (· < 0)

theorem vertical_quantum (b : KnotBraid) (l : Circle (vertical b) → Bool) :
    quantumDegree ⟨vertical b,l⟩ = topDegree b - 2 * xCount ⟨vertical b,l⟩ := by
  have hh := vertical_degree b l
  have hc := Nat.card_congr (verticalCircles b)
  simp only [Nat.card_fin] at hc
  unfold homDegree at hh
  unfold quantumDegree topDegree
  dsimp only at *
  omega

@[simp] theorem allUnit_quantum (b : KnotBraid) : quantumDegree (allUnit b) = topDegree b := by
  change quantumDegree ⟨vertical b, fun _ => false⟩ = _
  rw [vertical_quantum]
  delta xCount
  simp

theorem vertical_eq_allUnit (b : KnotBraid) (l : Circle (vertical b) → Bool)
    (hq : quantumDegree ⟨vertical b,l⟩ = topDegree b) :
    (⟨vertical b,l⟩ : Enhancement b) = allUnit b := by
  rw [vertical_quantum] at hq
  have hn : xCount (⟨vertical b,l⟩ : Enhancement b) = 0 := by omega
  suffices l = fun _ => false by rw [this]; rfl
  funext c
  cases h : l c with
  | false => rfl
  | true =>
    have : Nonempty {u // l u = true} := ⟨⟨c,h⟩⟩
    exact (Nat.card_pos (α := {u // l u = true})).ne' hn |>.elim

private def mat (b : KnotBraid) : Matrix (Enhancement b) (Enhancement b) ℚ := fun z a => coefficient a z

local notation "D[" b "]" => mat b

private theorem rows_closed (b : KnotBraid) (o d : Bool) (z : Enhancement b) :
    ∑ a, edge d z a * orientationRow b o a = 0 := by
  simpa only [evaluate_vertical, mul_comm] using closed_vertical (b := b) o d z

/-- It suffices to remove the all-unit coefficient in a single ordinary quantum
grading. The remaining part of the transposed Lee coboundary lies four
gradings lower, and its evaluation on an orientation cycle vanishes. -/
theorem rank_of_unit_correction (b : KnotBraid) (f : Enhancement b → ℚ)
    (hf : ∀ a, f a ≠ 0 → homDegree a = 1 ∧ quantumDegree a = topDegree b)
    (hc : ∀ a, homDegree a = 0 → quantumDegree a = topDegree b →
      (∑ z, coefficient a z * f z) = if a = allUnit b then 1 else 0) :
    0 < LeeMovieRank.rank (diagram b) true (4 - topDegree b) := by
  let R := orientationRow b false
  let Q := topDegree b
  let e (a : Enhancement b) : ℚ := if quantumDegree a % 4 = Q % 4 then R a else 0
  let t := D[b].transpose.mulVec f
  let v := e - t
  have hR (a : Enhancement b) (hn : R a ≠ 0) : a.1 = vertical b := by
    by_contra hz
    exact hn (ite_eq_right hz)
  have he (a : Enhancement b) (hn : e a ≠ 0) :
      homDegree a = 0 ∧ quantumDegree a ≤ Q ∧ quantumDegree a % 4 = Q % 4 := by
    by_cases h : quantumDegree a % 4 = Q % 4
    · have hr : R a ≠ 0 := by simpa only [e,ite_eq_left h] using hn
      obtain ⟨s,l⟩ := a
      obtain rfl := hR _ hr
      exact ⟨vertical_degree b l, by rw [vertical_quantum]; dsimp only [Q]; omega, h⟩
    · simp [e,h] at hn
  have ht (a : Enhancement b) (hn : t a ≠ 0) :
      homDegree a = 0 ∧ (quantumDegree a = Q ∨ quantumDegree a = Q - 4) := by
    change (∑ z : Enhancement b, coefficient a z * f z) ≠ 0 at hn
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hd,hz⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨hh,hq⟩ := hf _ hz
    have hh' := Submission.Obl.Piccirillo__leeRankStabilization.edge_degree
      (d := diagram b) (a := a) (z := z) hd
    change homDegree z = homDegree a + 1 at hh'
    have hq' := LeeSaddles.quantumDegree_of_coefficient_ne_zero hd
    exact ⟨by omega, by dsimp only [Q]; omega⟩
  have hu : R (allUnit b) = 1 := orientationRow_allUnit b
  have htop (a : Enhancement b) (h : quantumDegree a = Q) :
      e a = if a = allUnit b then 1 else 0 := by
    rw [show e a = R a by simp [e,h]]
    by_cases hr : R a = 0
    · rw [hr, ite_eq_right (by rintro rfl; linarith)]
    · obtain ⟨s,l⟩ := a
      obtain rfl := hR _ hr
      rw [vertical_eq_allUnit b l h, ite_eq_left rfl, hu]
  have hs (a : Enhancement b) (hn : v a ≠ 0) : homDegree a = 0 ∧ quantumDegree a ≤ Q - 4 := by
    change e a - t a ≠ 0 at hn
    have hor : e a ≠ 0 ∨ t a ≠ 0 := by
      by_contra! h
      simp [h.1,h.2] at hn
    have hh : homDegree a = 0 := hor.elim (fun h => (he _ h).1) (fun h => (ht _ h).1)
    refine ⟨hh, ?_⟩
    have hne : quantumDegree a ≠ Q := by
      intro h
      exact hn (sub_eq_zero.mpr ((htop a h).trans (hc _ hh h).symm))
    rcases hor with h | h
    · obtain ⟨_,hle,hm⟩ := he _ h
      omega
    · have := (ht _ h).2
      omega
  have hsq := Submission.Obl.Piccirillo__leeRankCancelFront.flow_square
    (Submission.Obl.Piccirillo__leeRankCancelFront.diagram_laws
      (d := diagram b) ⟨RibbonBoundary.strands_pos b,b.valid⟩ b.nonempty) true
  change D[b].transpose * D[b].transpose = 0 at hsq
  have de : D[b].transpose.mulVec e = 0 := by
    funext z
    have factor (a : Enhancement b) :
        coefficient z a * e a =
        if quantumDegree z % 4 = Q % 4 then coefficient z a * R a else 0 := by
      by_cases h : coefficient z a = 0
      · simp [h]
      · have h' := LeeSaddles.quantumDegree_of_coefficient_ne_zero h
        have hr : quantumDegree a % 4 = quantumDegree z % 4 := by omega
        simp [e,hr,mul_ite]
    change ∑ a : Enhancement b, coefficient z a * e a = 0
    simp_rw [factor]
    by_cases h : quantumDegree z % 4 = Q % 4
    · simp only [ite_eq_left h]
      exact rows_closed b false true z
    · simp [h]
  have dv : D[b].transpose.mulVec v = 0 := by
    change D[b].transpose.mulVec (e - D[b].transpose.mulVec f) = 0
    rw [Matrix.mulVec_sub, de, Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec, sub_zero]
  have DR : D[b].mulVec R = 0 := funext (rows_closed b false false)
  have pairing : R ⬝ᵥ v ≠ 0 := by
    have hpos : 0 < R ⬝ᵥ e := by
      apply Finset.sum_pos'
      · intro a _
        by_cases h : quantumDegree a % 4 = Q % 4 <;> simp [e,h,mul_self_nonneg]
      · exact ⟨allUnit b,Finset.mem_univ _,by simp [e,Q,hu]⟩
    change R ⬝ᵥ (e - D[b].transpose.mulVec f) ≠ 0
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, DR, zero_dotProduct,
      sub_zero]
    exact hpos.ne'
  let y (o : Bool) := orientationRow b o ⬝ᵥ v
  rw [rank_reached, Module.finrank_pos_iff_exists_ne_zero]
  have hy := (mem_nonempty (d := diagram b) (word_pos b) true (4 - topDegree b) y).mpr
  refine ⟨⟨y, hy ⟨v, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro a ha
    obtain ⟨hh,hq⟩ := hs a ha
    exact ⟨hh, by change 4 - topDegree b ≤ -quantumDegree a; dsimp only [Q] at hq; omega⟩
  · intro z
    change (∑ a ∈ @Finset.univ (Enhancement b) (Fintype.ofFinite _), coefficient z a * v a) = 0
    rw [Subsingleton.elim (Fintype.ofFinite (Enhancement b)) (inferInstance : Fintype (Enhancement b))]
    exact congrFun dv z
  · funext o
    change (∑ a ∈ @Finset.univ (Enhancement b) (Fintype.ofFinite _), orientationRow b o a * v a) = _
    rw [Subsingleton.elim (Fintype.ofFinite (Enhancement b)) (inferInstance : Fintype (Enhancement b))]
    rfl
  · intro hz
    exact pairing (congrFun (congrArg Subtype.val hz) false)

end

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
