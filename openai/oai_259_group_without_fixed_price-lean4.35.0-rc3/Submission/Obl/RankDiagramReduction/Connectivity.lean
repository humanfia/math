import Submission.Obl.RankDiagramReduction.Evaluation

set_option autoImplicit false

namespace Submission.Obl.RankDiagramReduction.Encoding

theorem same_source_connected {N d : ℕ} (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ α : Equiv.Perm (Fin d))
    (hp : portSystem q p ρ) (i j : Fin d) (hij : q i = q j) :
    Relation.EqvGen (fun a b : Fin d => b = α a ∨ b = ρ a) i j := by
  classical
  let S := Relation.EqvGen.setoid (fun a b : Fin d => b = α a ∨ b = ρ a)
  let f : Fin d → Quotient S := Quotient.mk S
  let : Nonempty (Quotient S) := ⟨f i⟩
  have hf : ∀ a, f (ρ a) = f a := by
    intro a
    exact (Quotient.sound (Relation.EqvGen.rel a (ρ a) (Or.inr rfl))).symm
  have hrot : ((p (q i)).map f).rotate 1 = (p (q i)).map f := by
    rw [← List.map_rotate, (hp (q i)).2.2.1, List.map_map]
    exact List.map_congr_left (fun a _ => hf a)
  obtain ⟨c, hc⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp hrot
  have hi : f i = c := List.eq_replicate_length.mp hc (f i)
    (List.mem_map.mpr ⟨i, (hp (q i)).2.2.2 i |>.mpr rfl, rfl⟩)
  have hj : f j = c := List.eq_replicate_length.mp hc (f j)
    (List.mem_map.mpr ⟨j, (hp (q i)).2.2.2 j |>.mpr hij.symm, rfl⟩)
  exact Quotient.exact (hi.trans hj.symm)

theorem factor_to_rows {n N d : ℕ} {L : Type} [Group L]
    (y : Fin n → L) (c : Fin n → Fin 100 → Fin n) (W : List (Fin n × Bool))
    (r : Fin N → Fin n) (s : Fin N → Bool) (h : Option (Fin N) → ℕ)
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool))
    (hout : portWord p l g none = W.rotate (h none))
    (hin : ∀ v, portWord p l g (some v) = (signedRow c (r v) (s v)).rotate (h (some v)))
    (T : List (L × Fin N))
    (heq : (T.map (fun e => e.1 * (wordEval y (portWord p l g (some e.2)))⁻¹ * e.1⁻¹)).prod =
      wordEval y (portWord p l g none)) :
    ∃ U : List (L × (Fin n × Bool)), U.length = T.length ∧
      (U.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod = wordEval y W := by
  let a := rotationPrefix y W (h none)
  let b := fun v => rotationPrefix y (signedRow c (r v) (s v)) (h (some v))
  let U := T.map (fun e => (a * e.1 * (b e.2)⁻¹, (r e.2, !(s e.2))))
  refine ⟨U, by simp [U], ?_⟩
  have hi : ∀ v, (wordEval y (portWord p l g (some v)))⁻¹ =
      (b v)⁻¹ * wordEval y (signedRow c (r v) (!(s v))) * b v := by
    intro v
    rw [hin, eval_rotate, eval_signed_not]
    simp [b, mul_assoc]
  have hterm : ∀ e : L × Fin N,
      (a * e.1 * (b e.2)⁻¹) * wordEval y (signedRow c (r e.2) (!(s e.2))) *
        (a * e.1 * (b e.2)⁻¹)⁻¹ =
      a * (e.1 * (wordEval y (portWord p l g (some e.2)))⁻¹ * e.1⁻¹) * a⁻¹ := by
    intro e
    rw [hi]
    group
  calc
    (U.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
        (T.map (fun e => a * (e.1 * (wordEval y (portWord p l g (some e.2)))⁻¹ * e.1⁻¹) * a⁻¹)).prod := by
      simp only [U, List.map_map]
      exact congrArg List.prod (List.map_congr_left (fun e _ => hterm e))
    _ = a * (T.map (fun e => e.1 * (wordEval y (portWord p l g (some e.2)))⁻¹ * e.1⁻¹)).prod * a⁻¹ :=
      prod_conjugate T _ a
    _ = wordEval y W := by
      rw [heq, hout, eval_rotate]
      change a * (a⁻¹ * wordEval y W * a) * a⁻¹ = wordEval y W
      group

theorem connected_of_component_factorization (hcomponent : ComponentFactorization)
    {n N d E : ℕ} {G L : Type} [Group G] [Group L]
    (x : Fin n → G) (y : Fin n → L) (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : List (Fin n × Bool)) (r : Fin N → Fin n)
    (s : Fin N → Bool) (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d))
    (hlift : coefficientLift A x y) (hmin : minimumRows c y W N)
    (hreal : portRealize c A W r s h q p l g ρ) (hpair : pairingFin l α)
    (hsphere : sphericalFin N d E ρ α φ) (hfaces : faceEquationsFin x g φ) :
    connectedFin ρ α := by
  classical
  have hn : p none ≠ [] := by
    intro he
    simpa [he] using (hreal.1 none).2.1
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil (p none) hn
  have hqo : q o = none := (hreal.1 none).2.2.2 o |>.mp ho
  obtain ⟨T, hnodup, hreach, heq⟩ := hcomponent N d E L inferInstance q p
    (fun i => if (l i).2 then y (l i).1 else (y (l i).1)⁻¹)
    (fun i => wordEval y (g i)) ρ α φ hreal.1 hpair.1
    (pairing_no_fixed l α hpair) (pairing_eval y l α hpair) hsphere
    (face_lift x y A l g φ hreal.2.1 hlift hfaces) o hqo
  have hv : (T.map (fun e => e.1 * (wordEval y (portWord p l g (some e.2)))⁻¹ * e.1⁻¹)).prod =
      wordEval y (portWord p l g none) := by
    simpa only [eval_portWord] using heq
  obtain ⟨U, hlen, hprod⟩ := factor_to_rows y c W r s h p l g hreal.2.2.2.1 hreal.2.2.2.2 T hv
  have hN : N ≤ T.length := by
    rw [← hlen]
    exact hmin U hprod
  have hle : T.length ≤ N := by simpa using hnodup.length_le_card
  have hcard : (T.map (fun e => e.2)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, Fintype.card_fin]
    omega
  have hall : ∀ v : Fin N, ∃ e ∈ T, e.2 = v := by
    intro v
    have hv : v ∈ (T.map (fun e => e.2)).toFinset := by rw [hcard]; exact Finset.mem_univ v
    exact List.mem_map.mp (List.mem_toFinset.mp hv)
  have hroot : ∀ i : Fin d,
      Relation.EqvGen (fun a b : Fin d => b = α a ∨ b = ρ a) o i := by
    intro i
    cases hi : q i with
    | none => exact same_source_connected q p ρ α hreal.1 o i (hqo.trans hi.symm)
    | some v =>
      obtain ⟨e, he, hev⟩ := hall v
      exact hreach e he i (hi.trans (congrArg some hev.symm))
  intro i j
  exact Relation.EqvGen.trans i o j (Relation.EqvGen.symm o i (hroot i)) (hroot j)

theorem euler_of_connected {N d E : ℕ} (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ α φ : Equiv.Perm (Fin d))
    (hp : portSystem q p ρ) (hs : sphericalFin N d E ρ α φ) (hc : connectedFin ρ α) :
    N + faceCount φ = E + 1 := by
  classical
  have hn : p none ≠ [] := by
    intro he
    simpa [he] using (hp none).2.1
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil (p none) hn
  let S := Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)
  let : Nonempty (Quotient S) := ⟨Quotient.mk S o⟩
  let : Subsingleton (Quotient S) := ⟨fun a b => Quotient.inductionOn₂ a b
    (fun i j => Quotient.sound (hc i j))⟩
  have hcard : Nat.card (Quotient S) = 1 := Nat.card_unique
  have he := hs.2.2
  change N + 1 + faceCount φ = E + 2 * Nat.card (Quotient S) at he
  rw [hcard] at he
  omega

end Submission.Obl.RankDiagramReduction.Encoding
