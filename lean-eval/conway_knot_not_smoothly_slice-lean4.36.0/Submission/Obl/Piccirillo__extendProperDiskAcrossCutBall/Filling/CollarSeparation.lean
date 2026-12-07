-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CollarSeparation.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarHeight
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.SphereExterior

/-! The bounded regular-open side of a bicollared sphere. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Topology LeanEval.KnotTheory

private theorem closure_positive {K : Set R3} (c : C(K × ℝ,R3)) (hc0 : ∀ x : K, c (x,0) = x)
    (l : C(R3,ℝ)) (hz : ∀ x, l x = 0 ↔ x ∈ K)
    (hpos : ∀ (x : K) (t : ℝ), 0 < t → 0 < l (c (x,t))) :
    closure (l ⁻¹' Ioi 0) = l ⁻¹' Ici 0 := by
  refine subset_antisymm (closure_minimal (preimage_mono Ioi_subset_Ici_self)
    (isClosed_Ici.preimage l.continuous)) ?_
  intro x hx
  rcases (show 0 ≤ l x from hx).eq_or_lt with he|h
  · let y : K := ⟨x,(hz x).mp he.symm⟩
    have hcont : Continuous (fun t : ℝ => c (y,t)) :=
      c.continuous.comp (continuous_const.prodMk continuous_id)
    have hmem : c (y,0) ∈ closure (l ⁻¹' Ioi 0) :=
      hcont.continuousAt.continuousWithinAt.mem_closure (by simp : (0 : ℝ) ∈ closure (Ioi 0))
        (fun t ht => hpos y t ht)
    rwa [hc0] at hmem
  · exact subset_closure h

private theorem frontier_positive {K : Set R3} (l : C(R3,ℝ)) (hz : ∀ x, l x = 0 ↔ x ∈ K)
    (hcl : closure (l ⁻¹' Ioi 0) = l ⁻¹' Ici 0) : frontier (l ⁻¹' Ioi 0) = K := by
  rw [(isOpen_Ioi.preimage l.continuous).frontier_eq,hcl]
  ext x
  change (0 ≤ l x ∧ ¬0 < l x) ↔ x ∈ K
  rw [← hz]
  exact ⟨fun ⟨ha,hb⟩ => le_antisymm (le_of_not_gt hb) ha,fun h => ⟨h.ge,not_lt.mpr h.le⟩⟩

/-- The central sphere is the frontier of a bounded open set. Its open side
is the whole interior of its closure, including at every point of the bicollar. -/
theorem bounded_bicollar_region {K : Set R3}
    (e : K ≃ₜ sphere (0 : R3) 1) (c : C(K × ℝ,R3))
    (hc : IsOpenEmbedding c) (hc0 : ∀ x : K, c (x,0) = x) :
    ∃ B : Set R3, IsOpen B ∧ IsCompact (closure B) ∧ frontier B = K ∧ interior (closure B) = B := by
  let := e.symm.surjective.compactSpace e.symm.continuous
  let : ConnectedSpace (sphere (0 : R3) 1) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere Bicollar.rank_euclideanSpace_three _ zero_le_one)
  let := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨l,hz,hp,hn⟩ := bicollar_height c hc hc0
  let P := l ⁻¹' Ioi 0
  let N := (-l) ⁻¹' Ioi 0
  have hzc (x : R3) : (-l) x = 0 ↔ x ∈ K := by simpa using hz x
  have cp := closure_positive c hc0 l hz (fun x t => (hp x t).mpr)
  let c' : C(K × ℝ,R3) := ⟨fun z => c (z.1,-z.2),c.continuous.comp (continuous_fst.prodMk continuous_snd.neg)⟩
  have cn := closure_positive c' (fun x => by simpa [c'] using hc0 x) (-l) hzc
    (fun x t h => by simpa [c'] using (hn x (-t)).mpr (neg_neg_of_pos h))
  have fp := frontier_positive l hz cp
  have fnn := frontier_positive (-l) hzc cn
  have heP : Pᶜ = closure N := by rw [cn]; ext x; simp [P]
  have heN : Nᶜ = closure P := by rw [cp]; ext x; simp [N]
  have regP : interior (closure P) = P := by rw [← heN,interior_compl,← heP,compl_compl]
  have regN : interior (closure N) = N := by rw [← heP,interior_compl,← heN,compl_compl]
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨R,hKR⟩ := hK.isBounded.subset_closedBall (0 : R3)
  have hP : IsOpen P := isOpen_Ioi.preimage l.continuous
  have hN : IsOpen N := isOpen_Ioi.preimage (-l).continuous
  have hd : Disjoint P N := disjoint_left.mpr (fun x hx hn => (not_lt_of_gt hx) (by simpa [N] using hn))
  have hcov : (closedBall (0 : R3) R)ᶜ ⊆ P ∪ N := by
    intro x hx
    rcases lt_trichotomy 0 (l x) with h|h|h
    · exact Or.inl h
    · exact (hx (hKR ((hz x).mp h.symm))).elim
    · exact Or.inr (by simpa [N] using h)
  have bounded {U V : Set R3} (h : (closedBall (0 : R3) R)ᶜ ⊆ U) (hd : Disjoint U V) :
      IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ hx => not_not.mp (fun hy => disjoint_left.mp hd (h hy) hx)) isClosed_closedBall)
  rcases (Bicollar.isConnected_compl_closedBall_origin_three R).isPreconnected.subset_or_subset
    hP hN hd hcov with h|h
  · exact ⟨N,hN,bounded h hd,fnn,regN⟩
  · exact ⟨P,hP,bounded h hd.symm,fp,regP⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
