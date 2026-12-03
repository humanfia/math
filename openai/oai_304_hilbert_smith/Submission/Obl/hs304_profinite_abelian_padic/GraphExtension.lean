import Submission.Obl.hs304_profinite_abelian_padic.PrimeComponent
import Submission.Obl.hs304_padic_finite_labels.Continuity

/-!
Extend a power map to the p-adic integers by taking the closure of its graph.
Compactness gives surjectivity of the first projection, and the prime-power
condition on finite quotients gives injectivity.
-/

namespace Submission.Obl.hs304_profinite_abelian_padic

open scoped Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- A power map whose generator has prime-power order modulo every open normal
subgroup extends continuously to the additive p-adic integers. -/
theorem exists_padic_power_hom [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    (p : ℕ) [Fact p.Prime] (y : K)
    (hy : ∀ U : OpenNormalSubgroup K, ∃ k : ℕ, y ^ (p ^ k) ∈ U) :
    ∃ φ : Multiplicative (PadicInt p) →* K,
      Continuous φ ∧ φ (Multiplicative.ofAdd 1) = y := by
  classical
  let P := Multiplicative (PadicInt p)
  let g : P × K := (Multiplicative.ofAdd 1, y)
  let H := (Subgroup.zpowers g).topologicalClosure
  have hHclosed : IsClosed (H : Set (P × K)) := Subgroup.isClosed_topologicalClosure _
  let : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  have hg : g ∈ H := (Subgroup.zpowers g).le_topologicalClosure
    (Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩)
  let π : H →* P := (MonoidHom.fst P K).comp H.subtype
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hresidue (U : OpenNormalSubgroup K) (k : ℕ) (hk : y ^ (p ^ k) ∈ U)
      (z : P × K) (hz : z ∈ H)
      (hz0 : PadicInt.toZModPow k z.1.toAdd = 0) : z.2 ∈ U := by
    let A : Set (P × K) := {z | PadicInt.toZModPow k z.1.toAdd = 0}
    let B : Set (P × K) := {z | z.2 ∈ U}
    have hA : IsOpen A :=
      ((Submission.Obl.hs304_padic_finite_labels.locallyConstant_toZModPow k).isOpen_fiber 0).preimage
        (continuous_toAdd.comp continuous_fst)
    have hB : IsClosed B := U.isClosed.preimage continuous_snd
    have hsub : (Subgroup.zpowers g : Set (P × K)) ⊆ Aᶜ ∪ B := by
      intro w hw
      by_cases hwA : w ∈ A
      · apply Or.inr
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
        have hn : ((p ^ k : ℕ) : ℤ) ∣ n := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ k)).mp
          change PadicInt.toZModPow k (n • (1 : PadicInt p)) = 0 at hwA
          simpa only [zsmul_one, map_intCast] using hwA
        obtain ⟨m, hm⟩ := hn
        change y ^ n ∈ U.toSubgroup
        rw [hm, zpow_mul, zpow_natCast]
        exact U.toSubgroup.zpow_mem hk m
      · exact Or.inl hwA
    have hclosure : (H : Set (P × K)) ⊆ Aᶜ ∪ B :=
      closure_minimal hsub (hA.isClosed_compl.union hB)
    exact (hclosure hz).resolve_left (by exact fun h => h hz0)
  have hinj : Function.Injective π := by
    apply (MonoidHom.ker_eq_bot_iff π).mp
    apply bot_unique
    intro z hz
    apply Subgroup.mem_bot.mpr
    have hz0 : (z : P × K).1 = 1 := hz
    apply Subtype.ext
    apply Prod.ext hz0
    by_contra hne
    obtain ⟨U, hU⟩ := exists_openNormalSubgroup_not_mem hne
    obtain ⟨k, hk⟩ := hy U
    apply hU
    exact hresidue U k hk z z.property (by simp [hz0])
  have hsurj : Function.Surjective π := by
    have hdense : DenseRange (fun n : ℤ => Multiplicative.ofAdd (n : PadicInt p)) :=
      Multiplicative.ofAdd.surjective.denseRange.comp PadicInt.denseRange_intCast continuous_ofAdd
    have hsub : Set.range (fun n : ℤ => Multiplicative.ofAdd (n : PadicInt p)) ⊆ Set.range π := by
      rintro a ⟨n, rfl⟩
      refine ⟨⟨g ^ n, H.zpow_mem hg n⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      change n • (1 : PadicInt p) = (n : PadicInt p)
      simp
    have hrange : IsClosed (Set.range π) := (isCompact_range hπ).isClosed
    exact fun a => hrange.closure_subset (closure_mono hsub (hdense a))
  let e : H ≃* P := MulEquiv.ofBijective π ⟨hinj, hsurj⟩
  have he : Continuous (e : H → P) := hπ
  have heinv : Continuous (e.symm : P → H) := he.continuous_symm_of_equiv_compact_to_t2
  let φ : P →* K := ((MonoidHom.snd P K).comp H.subtype).comp e.symm.toMonoidHom
  refine ⟨φ, continuous_snd.comp (continuous_subtype_val.comp heinv), ?_⟩
  have heg : e ⟨g, hg⟩ = Multiplicative.ofAdd 1 := rfl
  have heginv : e.symm (Multiplicative.ofAdd 1) = ⟨g, hg⟩ := by
    rw [← heg, e.symm_apply_apply]
  change (e.symm (Multiplicative.ofAdd 1)).val.2 = y
  rw [heginv]

/-- Every nontrivial profinite group admits a nontrivial continuous homomorphism
from the additive p-adic integers for some prime. -/
theorem exists_nontrivial_padic_hom [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] [Nontrivial K] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (φ : Multiplicative (PadicInt p) →* K),
      Continuous φ ∧ φ ≠ 1 := by
  obtain ⟨p, hp, y, hy, hroots⟩ := exists_nontrivial_coprime_roots (K := K)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ, hφy⟩ := exists_padic_power_hom p y
    (exists_prime_pow_mem hp hroots)
  refine ⟨p, ‹Fact p.Prime›, φ, hφ, ?_⟩
  intro htriv
  exact hy (by simpa [htriv] using hφy.symm)

end Submission.Obl.hs304_profinite_abelian_padic
