import Submission.Obl.br3_ren_wang.ReferenceInformation
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowTerm

/-!
An actual ordinary window under an arbitrary dominated pruning.  The
geometric bad-count and canonical-label identities are imported from
accepted o207.  Unlike a continuity estimate, the loss is logarithmic
in the inverse retained mass, so small power retentions are allowed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.DominatedWindow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_ren_wang.ReferenceInformation
open scoped Classical

-- The product-instance workaround also appears in this tree's
-- o209/x0826 PencilEntropy, which records o157/x0782 TubeChain a4e524d1.
local instance windowPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance windowTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass ((IΩ P T × IΩ P T) × IΩ P T) :=
  Prod.instMeasurableSingletonClass

/-- Small original geometric bad mass is enough on every dominated
retained law.  Point regularity is required only of the original set. -/
theorem window_information_ge_dominated
    {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    [Nonempty (IΩ P T)] (hab : a ≤ b) (hP : P.Nonempty)
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P)
    {L β K : ℝ} (hL : 0 ≤ L) (hK : 0 < K)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hβ : ∀ x₀ ∈ P, ∑ y ∈ wY N a b P x₀,
      ∑ l ∈ (wSp N a b P T x₀ y).filter (fun l =>
        Real.exp (-L) * wν N a b P T m x₀ y l <
          νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) l),
        wν N a b P T m x₀ y l ≤ β * (wY N a b P x₀).card) :
    L - (L - Real.log (unif P m)) * (K * β) - Real.log K ≤
      information (tableMeasure q) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  let bad : Finset (IΩ P T) := univ.filter
    (fun ω => BadAt N a b P T m (Real.exp (-L)) ω.1)
  have hu := unif_pos hP hm
  have hun : unif P m ≤ 1 := by
    have hP1 : (1 : ℝ) ≤ P.card := Nat.one_le_cast.mpr hP.card_pos
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    unfold unif
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < P.card * m)).mpr
    nlinarith only [mul_le_mul hP1 hm1 (by norm_num) (Nat.cast_nonneg P.card)]
  have hbad : ∑ ω ∈ bad, unif P m ≤ β := by
    have heq : (∑ ω ∈ bad, unif P m) =
        (((incPairs P T).filter (BadAt N a b P T m (Real.exp (-L)))).card : ℝ) *
          unif P m := by
      dsimp only [bad]
      rw [sum_filter, sum_coe_sort (incPairs P T)
        (fun z => if BadAt N a b P T m (Real.exp (-L)) z then unif P m else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
    rw [heq]
    have hb := bad_count_le (T := T) hab hm hreg (Real.exp (-L)) β hβ
    have hden : (0 : ℝ) < P.card * m :=
      mul_pos (Nat.cast_pos.mpr hP.card_pos) (Nat.cast_pos.mpr hm)
    unfold unif
    rw [mul_one_div, div_le_iff₀ hden]
    linarith only [hb]
  apply information_ge_of_good_and_atom_bound (fun _ : IΩ P T => unif P m) q
    (fun _ => hu.le) hq (sum_unif hP hm hT) hqsum hK hdom hu (fun _ _ => le_rfl)
    (gLab N a b P T) (cLab N b P T) (cLab N a P T) bad
    ((Real.log_nonpos hu.le hun).trans hL) hbad
  intro ω hω _
  apply le_density_of_good (fun _ : IΩ P T => unif P m) (fun _ => hu.le)
    (gLab N a b P T) (cLab N b P T) (cLab N a P T) ω hu
  apply (good_iff hab hP hm hT hreg L ω).mpr
  simpa only [bad, mem_filter, mem_univ, true_and] using hω

end Submission.Obl.br3_ren_wang.DominatedWindow
