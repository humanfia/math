import Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Ordinary

namespace Submission.Obl.Piccirillo__shearedGridReducedLeeRank

open Matrix
open scoped Classical
noncomputable section

variable {F I J K : Type*} [Field F]

/-- A matrix whose nonzero coefficients preserve the increasing filtration. -/
def Respects (t : J → ℤ) (s : I → ℤ) (A : Matrix J I F) : Prop :=
  ∀ j i, A j i ≠ 0 → s i ≤ t j

/-- The quantum-degree-preserving part of a filtered matrix. -/
def leading (t : J → ℤ) (s : I → ℤ) (A : Matrix J I F) : Matrix J I F :=
  fun j i => if t j = s i then A j i else 0

theorem leading_mul [Fintype J] {t : K → ℤ} {r : J → ℤ} {s : I → ℤ}
    {A : Matrix K J F} {B : Matrix J I F} (ha : Respects t r A) (hb : Respects r s B) :
    leading t s (A * B) = leading t r A * leading r s B := by
  ext k i
  rw [leading, Matrix.mul_apply, Matrix.mul_apply]
  by_cases eq : t k = s i
  · simp only [eq, ite_true]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A k j * B j i = 0
    · rcases mul_eq_zero.mp h with h | h <;> simp [leading,h]
    · obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
      have h' := ha k j a
      have h'' := hb j i b
      have e : r j = s i := by omega
      simp [leading,eq,e]
  · simp only [eq, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp only [leading]
    split_ifs with h g g <;> simp_all

theorem leading_add (t : J → ℤ) (s : I → ℤ) (A B : Matrix J I F) :
    leading t s (A + B) = leading t s A + leading t s B := by
  ext j i
  by_cases h : t j = s i <;> simp [leading,h]

theorem leading_one [DecidableEq I] (s : I → ℤ) :
    leading s s (1 : Matrix I I F) = 1 := by
  ext j i
  by_cases e : j = i
  · subst i
    simp [leading]
  · simp [leading,e]

/-- Transfer a row primitive backwards through a deformation retraction.
All matrices here act on column vectors. -/
theorem rowBoundary_of_retraction [Fintype I] [Fintype J] [DecidableEq I]
    {D : Matrix I I F} {E : Matrix J J F} {U : Matrix K I F}
    {P : Matrix J I F} {L : Matrix I J F} {H : Matrix I I F}
    (chain : E * P = P * D) (homotopy : L * P + (D * H + H * D) = 1)
    (closed : U * D = 0) {f : Matrix K J F} (hf : f * E = U * L) :
    (f * P + U * H) * D = U := by
  calc
    _ = (U * L) * P + (U * H) * D := by
      rw [Matrix.add_mul, Matrix.mul_assoc f, ← chain, ← Matrix.mul_assoc f, hf]
    _ = U * (L * P + (D * H + H * D)) := by
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc U D, closed, Matrix.zero_mul,
        zero_add, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = U := by rw [homotopy, Matrix.mul_one]

open Submission.Lib BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
open Submission.Obl.Piccirillo__leeFusionRetraction (vertical_degree)

local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

/-- The degree-zero part of the ordinary saddle matrix over a characteristic-zero field. -/
def ordinaryMatrix (b : KnotBraid) (F : Type*) [Field F] [CharZero F] :
    Matrix (Enhancement b) (Enhancement b) F :=
  leading quantumDegree quantumDegree (fun z a => (coefficient a z : F))

def unitRow (b : KnotBraid) (F : Type*) [Field F] : Matrix Unit (Enhancement b) F :=
  fun _ a => if a = allUnit b then 1 else 0

private theorem full_respects (b : KnotBraid) (F : Type*) [Field F] [CharZero F] :
    Respects (@quantumDegree b) quantumDegree (fun z a => (coefficient a z : F)) := by
  intro z a h
  have hn : coefficient a z ≠ 0 := fun e => h (by simp [e])
  have d := LeeSaddles.quantumDegree_of_coefficient_ne_zero hn
  omega

theorem ordinary_square (b : KnotBraid) (F : Type*) [Field F] [CharZero F] :
    ordinaryMatrix b F * ordinaryMatrix b F = 0 := by
  let D : Matrix (Enhancement b) (Enhancement b) ℚ := fun z a => coefficient a z
  have hD : D * D = 0 := Submission.Obl.Piccirillo__leeRankCancelFront.flow_square
    (Submission.Obl.Piccirillo__leeRankCancelFront.diagram_laws
      (d := diagram b) ⟨RibbonBoundary.strands_pos b,b.valid⟩ b.nonempty) false
  rw [ordinaryMatrix, ← leading_mul (full_respects b F) (full_respects b F)]
  change leading quantumDegree quantumDegree ((D.map (algebraMap ℚ F)) * (D.map (algebraMap ℚ F))) = 0
  rw [← Matrix.map_mul, hD]
  ext z a
  simp [leading]

/-- The ordinary saddle into the vertical all-unit tensor vanishes.
The source of a possible incoming edge has one fewer circle at that saddle. -/
theorem unitRow_closed (b : KnotBraid) (F : Type*) [Field F] [CharZero F] :
    unitRow b F * ordinaryMatrix b F = 0 := by
  classical
  ext i a
  have entry (z : Enhancement b) : unitRow b F i z * ordinaryMatrix b F z a = 0 := by
    by_cases hz : z = allUnit b
    · subst z
      simp only [unitRow, ite_true, one_mul, ordinaryMatrix, leading, allUnit_quantum]
      split_ifs with hq
      · by_contra h
        have hc : coefficient a (allUnit b) ≠ 0 := fun e => h (by simp [e])
        let R := Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.orientationRow b false
        have hh := Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.closed_vertical
          (b := b) false true a
        have closed : ∑ z : Enhancement b, coefficient a z * R z = 0 := by
          change (∑ z, Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.edge true a z *
            Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.orientationRow b false z) = 0
          simpa only [Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.evaluate_vertical,
            mul_comm] using hh
        have hu : R (allUnit b) = 1 := by
          simp [R, Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.orientationRow_eq,
            allUnit, LeeMovieRank.character]
        have supp (z : Enhancement b) (hz : z ≠ allUnit b) : coefficient a z * R z = 0 := by
          by_contra hn
          obtain ⟨hd,hr⟩ := mul_ne_zero_iff.mp hn
          have hv : z.1 = Submission.Obl.Piccirillo__leeFusionRetraction.vertical b := by
            by_contra e
            exact hr (ite_eq_right e)
          obtain ⟨s,l⟩ := z
          obtain rfl := hv
          have hg := LeeSaddles.quantumDegree_of_coefficient_ne_zero hd
          have v := vertical_quantum b l
          exact hz (vertical_eq_allUnit b l (by omega))
        rw [Fintype.sum_eq_single (allUnit b) supp, hu, mul_one] at closed
        exact hc closed
      · rfl
    · simp [unitRow,hz]
  simp [Matrix.mul_apply,entry]

/-- A primitive over a characteristic-zero coefficient field suffices for the
rational orientation rank. Only its homogeneous component is needed. -/
theorem rank_of_field_primitive (b : KnotBraid) (F : Type*) [Field F] [CharZero F]
    (f : Matrix Unit (Enhancement b) F) (hf : f * ordinaryMatrix b F = unitRow b F) :
    0 < LeeMovieRank.rank (diagram b) true (4 - topDegree b) := by
  let ι : ℚ →ₗ[ℚ] F := Algebra.linearMap ℚ F
  have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ F).injective
  let π := ι.leftInverse
  have ret (r : ℚ) : π (r : F) = r := ι.leftInverse_apply_of_inj hι r
  refine rank_of_unit_correction b
    (fun z => if TopBidegree b 1 z then π (f () z) else 0) ?_ ?_
  · exact fun z h => of_not_not fun hn => h (ite_eq_right hn)
  · intro a hh hq
    have eq := congrFun (congrFun hf ()) a
    have hline (z : Enhancement b) :
        π (f () z * ordinaryMatrix b F z a) =
        coefficient a z * (if TopBidegree b 1 z then π (f () z) else 0) := by
      by_cases hn : coefficient a z = 0
      · simp [ordinaryMatrix,leading,hn]
      · have e := Submission.Obl.Piccirillo__leeRankStabilization.edge_degree
          (d := diagram b) (a := a) (z := z) hn
        change homDegree z = homDegree a + 1 at e
        have h1 : homDegree z = 1 := by omega
        by_cases h : quantumDegree z = topDegree b
        · simp only [TopBidegree,h1,h,and_self,ite_true,ordinaryMatrix,leading,hq]
          change π (f () z * (coefficient a z : F)) = _
          rw [mul_comm, ← Rat.smul_def, map_smul]
          rfl
        · simp [TopBidegree,h1,h,hq,ordinaryMatrix,leading]
    rw [Matrix.mul_apply] at eq
    have part := congrArg π eq
    rw [map_sum] at part
    simp_rw [hline] at part
    rw [part]
    by_cases u : a = allUnit b
    · simpa [unitRow,u] using ret 1
    · simp [unitRow,u]

end
end Submission.Obl.Piccirillo__shearedGridReducedLeeRank
