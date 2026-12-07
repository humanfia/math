import Mathlib
import ChallengeDeps
import Submission.Obl.RankTrackFilling.Certificate
import Submission.Obl.RankTrackFilling.Glue
import Submission.Obl.RankFreeRibbon
import Submission.Obl.RankEraseCoefficientRibbons
set_option linter.unusedVariables false

/-!
# `Submission.RankTrackFilling`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankTrackFilling`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankTrackFilling/`
belong to this obligation.
-/

theorem Submission.RankTrackFilling : ∀ (n:ℕ) (c:Fin n → Fin 100 → Fin n) (A:Finset (Fin n)) (x:Fin n → PresentedGroup (Set.range (fun v:Fin n => (List.ofFn (fun i:Fin 100 => FreeGroup.of (c v i))).prod))),x = PresentedGroup.of → ∀ W:List (Fin n × Bool),(fun (V:List (Fin n × Bool) → PresentedGroup (Set.range (fun v:Fin n => (List.ofFn (fun i:Fin 100 => FreeGroup.of (c v i))).prod))) => (fun (R:Fin n → List (Fin n × Bool)) => (fun (S:Fin n → Bool → List (Fin n × Bool)) => V W = 1 → 0 < (W.filter (fun u => decide (u.1 ∉ A))).length → ∃ (L:Type) (_:Group L) (y:Fin n → L),(fun (Y:List (Fin n × Bool) → L) => (∀ Z:List (Fin n × Bool),(∀ u ∈ Z,u.1 ∈ A) → V Z = 1 → Y Z = 1) ∧ ∃ (N d E:ℕ) (r:Fin N → Fin n) (s:Fin N → Bool) (h:Option (Fin N) → ℕ) (q:Fin d → Option (Fin N)) (p:Option (Fin N) → List (Fin d)) (l:Fin d → Fin n × Bool) (g:Fin d → List (Fin n × Bool)) (ρ α φ:Equiv.Perm (Fin d)),(fun (B:Option (Fin N) → List (Fin n × Bool)) => (∀ T:List (L × (Fin n × Bool)),(T.map (fun e => e.1 * Y (S e.2.1 e.2.2) * e.1⁻¹)).prod = Y W → N ≤ T.length) ∧ ((∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) ∧ (∀ i,(l i).1 ∉ A ∧ ∀ u ∈ g i,u.1 ∈ A) ∧ (∀ v,¬ (Finset.univ.image (c (r v))) ⊆ A) ∧ B none = W.rotate (h none) ∧ ∀ v,B (some v) = (S (r v) (s v)).rotate (h (some v))) ∧ ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) ∧ (φ = α * ρ ∧ d = 2 * E ∧ N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i)))) ∧ (∀ i:Fin d,((List.range (Function.minimalPeriod φ i)).map (fun j => V (g ((φ ^ j) i)))).prod = 1)) (fun v => (p v).flatMap (fun i => [l i] ++ g i))) (fun Z => (Z.map (fun u => if u.2 then y u.1 else (y u.1)⁻¹)).prod)) (fun t b => (if b then R t else (R t).reverse.map (fun u => (u.1,!u.2))))) (fun t => (List.ofFn (fun i:Fin 100 => (c t i,true))))) (fun Z => (Z.map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod) := by
  classical
  intro n c A x hx W
  subst x
  change Submission.Obl.RankTrackFilling.value
      (PresentedGroup.of : Fin n → PresentedGroup
        (Submission.Lib.FixedPriceRankInfrastructure.rowRelations c)) W = 1 →
    0 < (W.filter (fun u => decide (u.1 ∉ A))).length →
    Submission.Obl.RankTrackFilling.FillingWitness c A PresentedGroup.of W
  intro hW hExt
  obtain ⟨F⟩ := Submission.Obl.RankTrackFilling.exists_fillingCertificate c A W hW
  exact Submission.Obl.RankTrackFilling.fillingWitness_of_certificate
    Submission.RankFreeRibbon Submission.RankEraseCoefficientRibbons c A W
    (Submission.Obl.RankTrackFilling.coefficientPresentation c A)
    (Submission.Obl.RankTrackFilling.coefficientOf c A)
    (Submission.Obl.RankTrackFilling.coefficient_presentation_lift c A)
    F.N F.M F.r F.s F.C F.a F.minimum F.mixed
    (fun j => ⟨F.coeff_nonempty j, F.coeff_mem j, F.coeff_null j⟩) hW hExt F.equality
