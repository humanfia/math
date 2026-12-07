import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonCyclicExtraction
import Submission.Obl.RankRibbonSubmapEuler
import Submission.Obl.RankRibbonVertexPotential
import Submission.Obl.RankEraseCoefficientRibbons.Transport
set_option linter.unusedVariables false

/-!
# `Submission.RankEraseCoefficientRibbons`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankEraseCoefficientRibbons`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankEraseCoefficientRibbons/`
belong to this obligation.
-/

theorem Submission.RankEraseCoefficientRibbons : ∀ (n N M:ℕ) (G:Type) (_:Group G) (x:Fin n → G) (A:Finset (Fin n)) (B:Option (Fin (N + M)) → List (Fin n × Bool)),(∀ v,((B v).map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod = 1) → (∀ v:Option (Fin N),0 < ((B (v.map (Fin.castAdd M))).filter (fun u => decide (u.1 ∉ A))).length) → (∀ j:Fin M,∀ u ∈ B (some (j.natAdd N)),u.1 ∈ A) → ∀ (d E:ℕ) (h:Option (Fin (N + M)) → ℕ) (q:Fin d → Option (Fin (N + M))) (p:Option (Fin (N + M)) → List (Fin d)) (l:Fin d → Fin n × Bool) (ρ α:Equiv.Perm (Fin d)),((∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) ∧ (∀ v,(p v).map l = (B v).rotate (h v)) ∧ ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) ∧ (d = 2 * E ∧ N + M + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i))))) → ∃ (d' E':ℕ) (h':Option (Fin N) → ℕ) (q':Fin d' → Option (Fin N)) (p':Option (Fin N) → List (Fin d')) (l':Fin d' → Fin n × Bool) (g':Fin d' → List (Fin n × Bool)) (ρ' α' φ':Equiv.Perm (Fin d')),((∀ v,(p' v).Nodup ∧ 0 < (p' v).length ∧ (p' v).rotate 1 = (p' v).map ρ' ∧ ∀ i,i ∈ p' v ↔ q' i = v) ∧ (∀ i,(l' i).1 ∉ A ∧ ∀ u ∈ g' i,u.1 ∈ A) ∧ ∀ v,(p' v).flatMap (fun i => [l' i] ++ g' i) = (B (v.map (Fin.castAdd M))).rotate (h' v)) ∧ ((∀ i,α' (α' i) = i) ∧ ∀ i,l' (α' i) = ((l' i).1,!(l' i).2)) ∧ (φ' = α' * ρ' ∧ d' = 2 * E' ∧ N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ')) = E' + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d' => j = α' i ∨ j = ρ' i)))) ∧ (∀ i:Fin d',((List.range (Function.minimalPeriod φ' i)).map (fun j => ((g' ((φ' ^ j) i)).map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod)).prod = 1) := by
  classical
  intro n N M G inst x A B hnull hexterior homitted d E h q p l ρ α hfull
  rcases hfull with ⟨hports, hspell, hpair, hplanar⟩
  have hfree : ∀ i, α i ≠ i := by
    intro i hi
    have hb : (l i).2 = !(l i).2 := by
      simpa only [hi] using congrArg Prod.snd (hpair.2 i)
    cases hbi : (l i).2 <;> simp [hbi] at hb
  let ev : Fin n × Bool → G := fun u => if u.2 then x u.1 else (x u.1)⁻¹
  let z : Fin d → G := fun i => ev (l i)
  have hzinv : ∀ i, z (α i) = (z i)⁻¹ := by
    intro i
    change ev (l (α i)) = (ev (l i))⁻¹
    rw [hpair.2 i]
    cases hbi : (l i).2 <;> simp [ev, hbi]
  have hvertex : ∀ v, ((p v).map z).prod = 1 := by
    intro v
    calc
      ((p v).map z).prod = (((p v).map l).map ev).prod := by
        rw [List.map_map]
        rfl
      _ = (((B v).map ev).rotate (h v)).prod := by
        rw [hspell v, List.map_rotate]
      _ = 1 := List.prod_rotate_eq_one_of_prod_eq_one (hnull v) (h v)
  obtain ⟨t, htρ, htα⟩ := Submission.RankRibbonVertexPotential
    (N + M) d E G inst q p z ρ α hports hpair.1 hfree hzinv hplanar hvertex
  obtain ⟨d', h', q', p', l', g', ρ', α', e, k, hports', hspell', hpair',
      hlabels, hrange, heα, heρ, hgaps⟩ := Submission.RankRibbonCyclicExtraction
    n N M d A B h q p l ρ α hexterior homitted hports hspell hpair
  obtain ⟨E', hplanar'⟩ := Submission.RankRibbonSubmapEuler
    (N + M) N d d' E q p q' p' ρ α ρ' α' e k hports hports'
    hpair.1 hfree hplanar heα heρ
  refine ⟨d', E', h', q', p', l', g', ρ', α', α' * ρ',
    ⟨hports', hspell'.1, hspell'.2⟩, hpair', ⟨rfl, hplanar'⟩, ?_⟩
  let b : Fin d' → G := fun i => ((g' i).map ev).prod
  let U : Fin d' → G := fun i => t (α (e i))
  have hb : ∀ i, b i = (U i)⁻¹ * U ((α' * ρ') i) := by
    intro i
    calc
      b i = Submission.Lib.PermutationPotentials.orbitProduct ρ z
          (ρ (e i)) (k i) := by
        change ((g' i).map ev).prod = _
        rw [hgaps i]
        simp only [List.map_map, Submission.Lib.PermutationPotentials.orbitProduct]
        congr 1
      _ = (U i)⁻¹ * U ((α' * ρ') i) :=
        Submission.Obl.RankEraseCoefficientRibbons.first_return_gap
          ρ α ρ' α' e k z t hpair.1 htρ htα heα (fun i => (heρ i).1) i
  intro i
  simpa only [Submission.Lib.PermutationPotentials.orbitProduct, b] using
    Submission.Obl.RankEraseCoefficientRibbons.cycle_product_of_potential
      (α' * ρ') b U hb i
