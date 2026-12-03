-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalCutFactory.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalCutFactory.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutError

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- Every later subset and transport cutoff of THIS returned root family
has the original physical cut's tail bound. The cutoff/order are chosen
after the finite family; no second decomposition is introduced. -/
def HasNominalRootTails (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    (R : NominalRootData) (s N : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ (O : Fin S.m) (F : Finset (Fin R.n)) (T : ℝ), 2 ≤ T → ∀ k : ℕ,
    ‖S.pairing O (fun v =>
      ∑ i ∈ F.filter (fun i => T * ((S.ε ^ r * S.ε ^ bstar) * s) ≤
        ‖S.Y O - (X + (S.ε ^ r * S.ε ^ bstar) • R.X i) -
          (S.c O - Cr) • localVelocity (S.ε ^ bstar) V (R.V i)‖),
        R.co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ
          (localVelocity (S.ε ^ bstar) V (R.V i))
          (X + (S.ε ^ r * S.ε ^ bstar) • R.X i) (R.η i) v)‖ ≤
      H k * T ^ (-((k : ℝ) + 1)) * N

/-- The ACTUAL central physical cut supplies the localized root family,
its original-input canonical coefficients, energy, coefficient floor and
absolute pairing errors. The observation coloring may be chosen later by
the nominal class constructor. -/
theorem exists_nominal_central_roots {S : PacketSystem} {B B' : ClassBounds}
    (hS : S.InClass B) {Rcut D C Q E P N : ℝ} {J : ℕ} {H M : ℕ → ℝ}
    (r bstar Cr : ℝ) (V X : E2) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : s = (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
    (hcut : HasCentralPhysicalCut Rcut D C Q E P J H M
      S.lam (S.ε ^ bstar) (S.ε ^ r) Cr s V X S.Φ S.input N)
    (hJ : J ≤ B'.J) (hD : D ≤ B'.R) (h4 : 4 ≤ B'.R)
    (hM : ∀ k, D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5 ≤ B'.M k)
    (hc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1)
    (hsρ : s ≤ S.ρt / S.ε ^ bstar) (hρ1 : S.ρt / S.ε ^ bstar ≤ 1)
    (hW : ∀ O, ‖nominalLocalVelocity (S.ε ^ bstar) V (S.W O)‖ ≤ Rcut)
    (hY : ∀ O, ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X
      (S.c O) (S.Y O)‖ ≤ Rcut)
    (hψ : ∀ O, PacketWindow Rcut M (S.ψ O)) :
    ∃ R : NominalRootData,
      R.AtomsIn B' s ∧
      (R.n : ℝ) ≤ C * (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ Q ∧
      (∑ i, ‖R.co i‖ ^ 2) ≤ C * N ^ 2 ∧
      (∀ i, (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-E) * N ^ 2 ≤ ‖R.co i‖ ^ 2) ∧
      (∀ i, PacketWindow 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
        (fun v => star (R.η i v) / (C : ℂ)) ∧
        R.co i = (C : ℂ) * packetTest S.lam S.Φ Cr (S.ε ^ bstar * s)
          (localVelocity (S.ε ^ bstar) V (R.V i))
          (X + (S.ε ^ r * S.ε ^ bstar) • R.X i)
          (fun v => star (R.η i v) / (C : ℂ)) S.input) ∧
      (∀ (scol : Fin S.m → ℕ) (O : Fin S.m),
        ‖S.pairing O S.input -
          ((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).pairing O
            ((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).input‖ ≤
          C * (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-P) * N) ∧
      HasNominalRootTails S r bstar Cr V X R s N H := by
  classical
  have he : 0 < S.ε := hS.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hs0 : 0 < s := by rw [hs]; positivity
  have hρ : 0 < S.ρt := by dsimp [PacketSystem.ρt]; positivity
  obtain ⟨n, Vi, Xi, η, co, col, G, _, hn, hsep, hwin, hcanon, henergy, hfloor, hout⟩ := hcut
  let R := normalizedRetainedRoots G (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col
  have hroot : R.AtomsIn B' s := normalizedRetainedRoots_atomsIn G hsv hsc V X
    Vi Xi η co col B' s D hJ hD h4 hM (fun i _ j _ => hsep i j) (fun i _ => hwin i)
  have hnR : R.n ≤ n := by
    dsimp only [R, normalizedRetainedRoots, normalizedPhysicalRoots]
    simpa only [Fintype.card_coe, Fintype.card_fin] using Finset.card_le_univ G
  refine ⟨R, hroot, (Nat.cast_le.mpr hnR).trans hn, ?_, ?_, ?_, ?_, ?_⟩
  · exact (normalizedRetainedRoots_energy G (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col).trans_le henergy
  · intro i
    exact hfloor _ (retainedEnumeration_mem G i)
  · dsimp only [R, normalizedRetainedRoots, normalizedPhysicalRoots]
    intro i
    obtain ⟨hψi, hcoi⟩ := hcanon _ (retainedEnumeration_mem G i)
    refine ⟨hψi, ?_⟩
    simpa only [localVelocity_nominalLocalVelocity hsv,
      rootPosition_nominalRootPosition hsv hsc] using hcoi
  · intro scol O
    let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
    let g : E2 → ℂ := fun v => ∑ i ∈ G, co i *
      timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi i) (Xi i) (η i) v
    have hphase := hS.2.2.2.2.2.2.2.1
    have hg := memLp_timeSynthesis G hphase.2.2.2.2.2.2 S.lam hCr (mul_pos hsv hs0)
      Vi Xi η co (fun i _ => (hwin i).2.2.1.continuous) (fun i _ => (hwin i).2.2.2.1)
    have hlin := packetTest_sub hphase.2.1 S.lam (S.c O) hρ (S.W O) (S.Y O)
      (hψ O) (PacketSystem.memLp_input hS) hg
    have hin : T.pairing O T.input = S.pairing O g :=
      PacketSystem.normalizedRetained_pairing G S r bstar Cr V X Vi Xi η co col he hlam s hs id scol O
    have herror := (hout (nominalLocalTime (S.ε ^ r) Cr (S.c O)) (S.ρt / S.ε ^ bstar)
      (nominalLocalVelocity (S.ε ^ bstar) V (S.W O))
      (nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X (S.c O) (S.Y O)) (S.ψ O)
      (hc O) hsρ hρ1 (hW O) (hY O) (hψ O)).1
    have hρeq : S.ε ^ bstar * (S.ρt / S.ε ^ bstar) = S.ρt := by field_simp
    have herror' : ‖packetTest S.lam S.Φ (S.c O) S.ρt (S.W O) (S.Y O) (S.ψ O)
        (fun v => S.input v - g v)‖ ≤
        C * (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-P) * N := by
      simpa only [localTime_nominalLocalTime hsc, localVelocity_nominalLocalVelocity hsv,
        localPosition_nominalLocalPosition hsv hsc, hρeq] using herror
    have heq : S.pairing O S.input - T.pairing O T.input =
        packetTest S.lam S.Φ (S.c O) S.ρt (S.W O) (S.Y O) (S.ψ O) (fun v => S.input v - g v) :=
      (congrArg (fun z => S.pairing O S.input - z) hin).trans hlin.symm
    exact (congrArg norm heq).le.trans herror'
  · dsimp only [HasNominalRootTails, R, normalizedRetainedRoots, normalizedPhysicalRoots]
    simp only [localVelocity_nominalLocalVelocity hsv, rootPosition_nominalRootPosition hsv hsc]
    intro O F T hT k
    let Fraw := F.image (retainedEnumeration G)
    have hFraw : Fraw ⊆ G := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact retainedEnumeration_mem G j
    have ht := (hout (nominalLocalTime (S.ε ^ r) Cr (S.c O)) (S.ρt / S.ε ^ bstar)
      (nominalLocalVelocity (S.ε ^ bstar) V (S.W O))
      (nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X (S.c O) (S.Y O)) (S.ψ O)
      (hc O) hsρ hρ1 (hW O) (hY O) (hψ O)).2 Fraw hFraw T hT k
    have hρeq : S.ε ^ bstar * (S.ρt / S.ε ^ bstar) = S.ρt := by field_simp
    simp only [localTime_nominalLocalTime hsc, localVelocity_nominalLocalVelocity hsv,
      localPosition_nominalLocalPosition hsv hsc, hρeq] at ht
    let pred : Fin n → Prop := fun i => T * ((S.ε ^ r * S.ε ^ bstar) * s) ≤
      ‖S.Y O - Xi i - (S.c O - Cr) • Vi i‖
    have hsum : (fun v => ∑ i ∈ Fraw.filter pred,
        co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi i) (Xi i) (η i) v) =
        fun v => ∑ i ∈ F.filter (fun i => pred (retainedEnumeration G i)),
          co (retainedEnumeration G i) * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ
            (Vi (retainedEnumeration G i)) (Xi (retainedEnumeration G i))
            (η (retainedEnumeration G i)) v := by
      funext v
      dsimp only [Fraw]
      rw [Finset.filter_image]
      exact Finset.sum_image (fun i _ j _ hij => retainedEnumeration_injective G hij)
    exact hsum ▸ ht

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
