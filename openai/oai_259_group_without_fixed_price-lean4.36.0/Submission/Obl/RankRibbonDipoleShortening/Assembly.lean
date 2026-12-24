import Submission.Obl.RankRibbonDipoleShortening.Local
import Submission.Obl.RankRibbonDipoleShortening.Algebra
import Submission.Obl.RankRibbonDipoleShortening.Adapters
import Submission.Obl.RankRibbonDipoleShortening.ComponentSurgery
import Submission.Obl.RankRibbonComponentFactorization

set_option autoImplicit false

namespace Submission.Obl.RankRibbonDipoleShortening

open Submission.Lib.RankWordMatching

set_option maxHeartbeats 1200000 in
theorem shorten {n N d E : ℕ} {L : Type} [Group L]
    (c : Fin n → Fin 100 → Fin n) (y : Fin n → L) (W : Word n)
    (r : Fin N → Fin n) (s : Fin N → Bool) (h : Option (Fin N) → ℕ)
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (l : Fin d → Letter n) (g : Fin d → Word n) (ρ α φ : Equiv.Perm (Fin d))
    (hinj : ∀ v, Function.Injective (c (r v))) (hp : Ports q p ρ)
    (hout : portWord l g (p none) = W.rotate (h none))
    (hrow : ∀ v, portWord l g (p (some v)) = (signedRow c (r v) (s v)).rotate (h (some v)))
    (hα : ∀ j, α (α j) = j) (hlabel : ∀ j, l (α j) = ((l j).1, !(l j).2))
    (hsphere : φ = α * ρ ∧ d = 2 * E ∧ N + 1 + faceCount φ = E + 2 * componentCount α ρ)
    (hfaces : ∀ j : Fin d, ((List.range (Function.minimalPeriod φ j)).map
      (fun k => wordEval y (g ((φ ^ k) j)))).prod = 1)
    (hc : Connected α ρ) (i : Fin d) (v w : Fin N)
    (hi : q i = some v) (hw : q (α i) = some w) (hvw : v ≠ w) (hr : r v = r w) :
    ∃ T : List (L × (Fin n × Bool)), T.length < N ∧
      (T.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod = wordEval y W := by
  classical
  obtain ⟨rfl, hd, hsphere⟩ := hsphere
  have hfixed : ∀ j, α j ≠ j := by
    intro j hj
    have hh := congrArg Prod.snd (hlabel j)
    rw [hj] at hh
    cases h : (l j).2 <;> simp [h] at hh
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil (p none) (by
    intro he; simpa [he] using (hp none).2.1)
  have hqo : q o = none := ((hp none).2.2.2 o).mp ho
  have hoi : o ≠ i := by intro he; simpa [he, hi] using hqo
  have hoa : o ≠ α i := by intro he; simpa [he, hw] using hqo
  have houtside : ∃ j, j ≠ i ∧ j ≠ α i := ⟨o, hoi, hoa⟩
  have hnotsame : ¬ ρ.SameCycle i (α i) := by
    intro he
    have heq := sameCycle_source hp he
    rw [hi, hw] at heq
    exact hvw (Option.some.inj heq)
  obtain ⟨k₁, U, hU⟩ := rotate_to_cons (p (some v)) i (((hp (some v)).2.2.2 i).mpr hi)
  obtain ⟨k₂, V, hV⟩ := rotate_to_cons (p (some w)) (α i) (((hp (some w)).2.2.2 (α i)).mpr hw)
  have hcyU : (i :: U).rotate 1 = (i :: U).map ρ := by
    simpa only [hU] using rotated_cycle (p (some v)) ρ (hp (some v)).2.2.1 k₁
  have hcyV : (α i :: V).rotate 1 = (α i :: V).map ρ := by
    simpa only [hV] using rotated_cycle (p (some w)) ρ (hp (some w)).2.2.1 k₂
  have hUV : U ++ V ≠ [] := by
    intro he
    have hUnil : U = [] := (List.append_eq_nil_iff.mp he).1
    have hVnil : V = [] := (List.append_eq_nil_iff.mp he).2
    have hri : ρ i = i := by simpa [hUnil] using hcyU.symm
    have hra : ρ (α i) = α i := by simpa [hVnil] using hcyV.symm
    exact not_both_rotation_fixed α ρ i hα hc houtside ⟨hri, hra⟩
  obtain ⟨j₁, hj₁⟩ := portWord_rotate l g (p (some v)) k₁
  obtain ⟨j₂, hj₂⟩ := portWord_rotate l g (p (some w)) k₂
  have hvWord : (signedRow c (r v) (s v)).rotate (h (some v) + j₁) =
      l i :: (g i ++ portWord l g U) := by
    calc
      _ = (portWord l g (p (some v))).rotate j₁ := by rw [hrow, List.rotate_rotate]
      _ = portWord l g (i :: U) := by rw [← hj₁, hU]
      _ = _ := rfl
  have hwWord : (signedRow c (r v) (s w)).rotate (h (some w) + j₂) =
      ((l i).1, !(l i).2) :: (g (α i) ++ portWord l g V) := by
    calc
      _ = (portWord l g (p (some w))).rotate j₂ := by rw [hrow, hr, List.rotate_rotate]
      _ = portWord l g (α i :: V) := by rw [← hj₂, hV]
      _ = _ := by simp only [portWord, List.flatMap_cons, List.singleton_append, List.cons_append, List.nil_append, hlabel]
  have htail := row_based_inverse n c (r v) (s v) (s w)
    (h (some v) + j₁) (h (some w) + j₂) (l i)
    (g i ++ portWord l g U) (g (α i) ++ portWord l g V) (hinj v) hvWord hwWord
  let z := fun j => letterValue y (l j)
  let b := fun j => wordEval y (g j)
  let x := fun j => z j * b j
  have hz : ∀ j, z (α j) = (z j)⁻¹ := by
    intro j
    dsimp only [z]
    rw [hlabel]
    exact letterValue_inverseLetter y (l j)
  have hraw : wordEval y (portWord l g (α i :: V)) =
      (z i)⁻¹ * (wordEval y (portWord l g (i :: U)))⁻¹ * z i := by
    change z (α i) * wordEval y (g (α i) ++ portWord l g V) =
      (z i)⁻¹ * (z i * wordEval y (g i ++ portWord l g U))⁻¹ * z i
    rw [hz, htail]
    change (z i)⁻¹ * value y (inverseWord (g i ++ portWord l g U)) = _
    rw [value_inverseWord]
    group
  have hBC : ((α i :: V).map x).prod =
      (z i)⁻¹ * (((i :: U).map x).prod)⁻¹ * z i := by
    simpa only [eval_portWord] using hraw
  obtain ⟨t, e, hepair, hegauge, hebase⟩ := gauge_labels ρ α z b hα hz hfaces
  have hgi := gauge_cycle_product ρ x e t hegauge i U hcyU
  have hga := gauge_cycle_product ρ x e t hegauge (α i) V hcyV
  have hcancel : (U.map e).prod * (V.map e).prod = 1 := by
    apply Submission.Lib.PermutationPotentials.gauged_dipole_tail_cancel
      (e i) _ _ (t i) (t (α i)) (z i) (((i :: U).map x).prod) (((α i :: V).map x).prod)
    · exact hebase i
    · exact hgi
    · simpa only [List.map_cons, List.prod_cons, hepair] using hga
    · exact hBC
  obtain ⟨a, ha⟩ := gauge_port_products q p ρ hp x e t hegauge
  have hag : ∀ u, ((p u).map e).prod = a u * wordEval y (portWord l g (p u)) * (a u)⁻¹ := by
    intro u
    rw [eval_portWord]
    exact ha u
  have hports := bubble_ports N d q p ρ α i v w U V k₁ k₂ hp
    hα hi hw hvw hU hV hUV
  change ∃ (q' : Fin d → Option (Fin N)) (p' : Option (Fin N) → List (Fin d)),
    Ports q' p' (bubbleRotation α ρ i) ∧ p' (some v) = U ++ V ∧
    p' (some w) = [i, α i] ∧ ∀ u, u ≠ some v → u ≠ some w → p' u = p u at hports
  obtain ⟨q', p', hp', hpv, hpw, hprest⟩ := hports
  have hrest : ρ i ≠ i ∨ ρ (α i) ≠ α i := by
    by_contra! hf
    exact not_both_rotation_fixed α ρ i hα hc houtside hf
  have hcomp := ComponentSurgery.card_components_rewire α ρ i (α i)
    rfl (hα i) hnotsame hrest
  rw [rewire_eq_bubble α ρ i hα] at hcomp
  change componentCount α (bubbleRotation α ρ i) = componentCount α ρ + 1 at hcomp
  have hfc := bubble_face_count q p ρ α hp hα hfixed hc i v w hi hw hvw houtside
  have hnewSphere : bubbleFace α ρ i = α * bubbleRotation α ρ i ∧ d = 2 * E ∧
      N + 1 + faceCount (bubbleFace α ρ i) = E + 2 * componentCount α (bubbleRotation α ρ i) := by
    refine ⟨?_, hd, ?_⟩
    · ext j
      simp only [bubbleRotation, Equiv.Perm.mul_apply, hα]
    · omega
  have hpnone : p' none = p none := hprest none (by simp) (by simp)
  have hqo' : q' o = none := ((hp' none).2.2.2 o).mp (by simpa only [hpnone] using ho)
  obtain ⟨F, hnodup, _, hfactor⟩ := Submission.RankRibbonComponentFactorization N d E L
    inferInstance q' p' e (fun _ => 1) (bubbleRotation α ρ i) α (bubbleFace α ρ i)
    hp' hα hfixed hepair hnewSphere (by intro j; simp) o hqo'
  let B := fun u => ((p' u).map e).prod
  have hfactor' : (F.map (fun f => f.1 * (B (some f.2))⁻¹ * f.1⁻¹)).prod = B none := by
    simpa only [mul_one] using hfactor
  have hBv : B (some v) = 1 := by simpa only [B, hpv, List.map_append, List.prod_append] using hcancel
  have hBw : B (some w) = 1 := by simp [B, hpw, hepair]
  let test := fun f : L × Fin N => decide (f.2 ≠ v ∧ f.2 ≠ w)
  let P := F.filter test
  have hprod : (P.map (fun f => f.1 * (B (some f.2))⁻¹ * f.1⁻¹)).prod = B none := by
    rw [prod_filter_neutral F test (fun f => f.1 * (B (some f.2))⁻¹ * f.1⁻¹)]
    · exact hfactor'
    · intro f hf
      by_cases hv : f.2 = v
      · simp [hv, hBv]
      · by_cases hw : f.2 = w
        · simp [hw, hBw]
        · simp [test, hv, hw] at hf
  have hmem : ∀ f ∈ P, f.2 ≠ v ∧ f.2 ≠ w := by
    intro f hf
    exact of_decide_eq_true (List.mem_filter.mp hf).2
  have hnp : (P.map Prod.snd).Nodup :=
    hnodup.sublist ((List.filter_sublist).map Prod.snd)
  have hnv : v ∉ P.map Prod.snd := by
    intro hv
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hv
    exact (hmem f hf).1 he
  have hnw : w ∉ P.map Prod.snd := by
    intro hw
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hw
    exact (hmem f hf).2 he
  have hntwo : (v :: w :: P.map Prod.snd).Nodup := by simp [hvw, hnv, hnw, hnp]
  have hlen : P.length + 2 ≤ N := by
    have hbound := hntwo.length_le_card
    simp only [List.length_cons, List.length_map, Fintype.card_fin] at hbound
    omega
  have hBouter : B none = a none * wordEval y (W.rotate (h none)) * (a none)⁻¹ := by
    change ((p' none).map e).prod = _
    rw [hpnone, hag, hout]
  have hBinner : ∀ f ∈ P, B (some f.2) = a (some f.2) *
      wordEval y ((signedRow c (r f.2) (s f.2)).rotate (h (some f.2))) * (a (some f.2))⁻¹ := by
    intro f hf
    have hfv : (some f.2 : Option (Fin N)) ≠ some v := by simpa using (hmem f hf).1
    have hfw : (some f.2 : Option (Fin N)) ≠ some w := by simpa using (hmem f hf).2
    change ((p' (some f.2)).map e).prod = _
    rw [hprest (some f.2) hfv hfw, hag, hrow]
  obtain ⟨T, hlenT, hT⟩ := factor_to_rows y c W r s h B a P hBouter hBinner hprod
  exact ⟨T, by omega, hT⟩

end Submission.Obl.RankRibbonDipoleShortening
