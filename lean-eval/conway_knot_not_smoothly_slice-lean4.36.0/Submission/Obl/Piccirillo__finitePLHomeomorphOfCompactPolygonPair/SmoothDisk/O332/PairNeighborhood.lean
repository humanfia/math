import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingSheet
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSard

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairNeighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairNeighborhood.lean:13-25, lib 73afa41051ce.
structure PairNeighborhood (S : FiniteNormalSystem q ρ d) (z w : Disk) where
  sard : PairSard S z w
  V : Set S.Parameter
  open_V : IsOpen V
  zero_mem : 0 ∈ V
  N : Set (Disk × Disk)
  open_N : IsOpen N
  mem_N : (z, w) ∈ N
  parameter_mem : ∀ a ∈ V, a ∈ sard.motion.first.V ∩ sard.motion.second.V
  source_mem : N ⊆ sard.motion.first.C.U ×ˢ sard.motion.second.C.U
  domain_mem : ∀ a ∈ V, ∀ p ∈ N,
    (a, S.perturb a p.1) ∈ sard.motion.first.J.domain ∩ sard.motion.second.J.domain
  sard_mem : ∀ a ∈ V, ∀ p ∈ N, (a, q (S.perturb a p.1)) ∈ sard.W

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_pairNeighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairNeighborhood.lean:27-75, lib 73afa41051ce.
theorem exists_pairNeighborhood {S : FiniteNormalSystem q ρ d} {z w : Disk}
    (R : PairSard S z w) (hq : Continuous q) (heq : d z = d w) :
    Nonempty (PairNeighborhood S z w) := by
  let P := R.motion
  let F : S.Parameter × (Disk × Disk) → S.Parameter × Y :=
    fun p => (p.1, P.first.H.map p.1 (d p.2.1))
  have hF : Continuous F := continuous_fst.prodMk
    (P.first.H.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd.fst)))
  let T : Set (S.Parameter × (Disk × Disk)) :=
    ((P.first.V ∩ P.second.V) ×ˢ (P.first.C.U ×ˢ P.second.C.U)) ∩
      (F ⁻¹' (P.first.J.domain ∩ P.second.J.domain)) ∩
      ((fun p => (p.1, q (P.first.H.map p.1 (d p.2.1)))) ⁻¹' R.W)
  have hT : IsOpen T :=
    (((P.first.open_V.inter P.second.open_V).prod
      (P.first.C.open_U.prod P.second.C.open_U)).inter
      (((P.first.J.open_domain hq).inter (P.second.J.open_domain hq)).preimage hF)).inter
      (R.open_W.preimage (continuous_fst.prodMk (hq.comp hF.snd)))
  have hbase : ((0 : S.Parameter), (z, w)) ∈ T := by
    refine ⟨⟨⟨⟨P.first.zero_mem, P.second.zero_mem⟩, P.first.C.mem_U, P.second.C.mem_U⟩, ?_⟩, ?_⟩
    · change ((0 : S.Parameter), P.first.H.map 0 (d z)) ∈
        P.first.J.domain ∩ P.second.J.domain
      rw [P.first.H.zero]
      exact ⟨P.first.J.mem_domain, heq.symm ▸ P.second.J.mem_domain⟩
    · change (0, q (P.first.H.map 0 (d z))) ∈ R.W
      rw [P.first.H.zero]
      exact R.mem_W
  obtain ⟨V, N, hV, hV₀, hN, hpN, hVN⟩ := mem_nhds_prod_iff'.mp (hT.mem_nhds hbase)
  have hdata (a : S.Parameter) (ha : a ∈ V) (p : Disk × Disk) (hp : p ∈ N) :=
    hVN (show (a, p) ∈ V ×ˢ N from ⟨ha, hp⟩)
  refine ⟨{
    sard := R
    V := V
    open_V := hV
    zero_mem := hV₀
    N := N
    open_N := hN
    mem_N := hpN
    parameter_mem := fun a ha => (hdata a ha (z, w) hpN).1.1.1
    source_mem := fun p hp => (hdata 0 hV₀ p hp).1.1.2
    domain_mem := ?_
    sard_mem := ?_ }⟩
  · intro a ha p hp
    have h := hdata a ha p hp
    rw [P.first.raw_eq a h.1.1.1.1 p.1 h.1.1.2.1]
    exact h.1.2
  · intro a ha p hp
    have h := hdata a ha p hp
    rw [P.first.raw_eq a h.1.1.1.1 p.1 h.1.1.2.1]
    exact h.2

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
