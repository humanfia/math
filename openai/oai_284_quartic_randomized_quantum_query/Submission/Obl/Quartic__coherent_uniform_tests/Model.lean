import Submission.Obl.Quartic__coherent_uniform_tests.Compile

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace Submission.Obl.Quartic__coherent_uniform_tests
open Matrix QueryComplexity

variable {n w : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

def reindexGateHom (e : α ≃ β) : Gate α →* Gate β where
  toFun := reindexGate e
  map_one' := by apply Subtype.ext; exact Matrix.submatrix_one_equiv e.symm
  map_mul' U V := by
    apply Subtype.ext
    exact (Matrix.submatrix_mul_equiv U.val V.val e.symm e.symm e.symm).symm

def complexGate (U : Gate α) : Matrix.unitaryGroup α ℂ :=
  ⟨U.val.map Complex.ofRealHom, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hs : star (U.val.map Complex.ofRealHom) = (star U.val).map Complex.ofRealHom := by
      ext i j
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rw [hs, ← Matrix.map_mul (f := Complex.ofRealHom), U.prop.1]
    simp⟩

def complexGateHom : Gate α →* Matrix.unitaryGroup α ℂ where
  toFun := complexGate
  map_one' := by apply Subtype.ext; simp [complexGate]
  map_mul' U V := by apply Subtype.ext; exact Matrix.map_mul (f := Complex.ofRealHom)

def standardOraclePerm (x : Fin n → Bool) : Equiv.Perm (QBasis n w) :=
  Equiv.mk (fun s => (s.1, xor s.2.1 (x s.1), s.2.2))
    (fun s => (s.1, xor s.2.1 (x s.1), s.2.2))
    (by rintro ⟨i, b, z⟩; simp [Bool.xor_assoc])
    (by rintro ⟨i, b, z⟩; simp [Bool.xor_assoc])

def standardRealOracle (x : Fin n → Bool) : Gate (QBasis n w) :=
  permGate (standardOraclePerm x)

theorem permGate_entry (e : Equiv.Perm α) (s t : α) :
    (permGate e).val s t = if s = e t then 1 else 0 := by
  have h := congrFun (permGate_single e t) s
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] using h

theorem standardOracle_model (x : Fin n → Bool) :
    (complexGate (standardRealOracle x (w := w))).val = oracle x := by
  ext s t
  simp [complexGate, standardRealOracle, Matrix.map_apply, permGate_entry,
    standardOraclePerm, oracle]

def physicalEquiv : ((Fin n × Bool) × α) ≃ QBasis n (Fintype.card α) :=
  (Equiv.prodCongr (Equiv.refl (Fin n × Bool)) (Fintype.equivFin α)).trans
    (Equiv.prodAssoc (Fin n) Bool (Fin (Fintype.card α)))

theorem physicalEquiv_oracle (x : Fin n → Bool) (s : (Fin n × Bool) × α) :
    physicalEquiv (physicalOraclePerm x s) =
      standardOraclePerm x (physicalEquiv s) := rfl

theorem reindex_physicalOracle (x : Fin n → Bool) :
    reindexGate (physicalEquiv (α := α)) (physicalOracle x) = standardRealOracle x := by
  apply Subtype.ext
  ext s t
  change (physicalOracle x).val (physicalEquiv.symm s) (physicalEquiv.symm t) = _
  rw [physicalOracle, standardRealOracle, permGate_entry, permGate_entry]
  have he : physicalEquiv.symm s = physicalOraclePerm x (physicalEquiv.symm t) ↔
      s = standardOraclePerm x t := by
    rw [Equiv.symm_apply_eq]
    rw [physicalEquiv_oracle, Equiv.apply_symm_apply]
  simp only [he]

/-- Interpret a finite word as the exact standard-bit-query model from ChallengeDeps. -/
def wordAlgorithm (S : QueryWord (Matrix.unitaryGroup (QBasis n w) ℂ))
    (init : QBasis n w) (acc : QBasis n w → Bool) : QuantumAlgorithm n w S.cost where
  U := S.between
  init := init
  accept := acc

theorem wordAlgorithm_final (S : QueryWord (Matrix.unitaryGroup (QBasis n w) ℂ))
    (init : QBasis n w) (acc : QBasis n w → Bool) (x : Fin n → Bool)
    (O : Matrix.unitaryGroup (QBasis n w) ℂ) (hO : O.val = oracle x) :
    (wordAlgorithm S init acc).finalState x = (S.eval O).val *ᵥ Pi.single init 1 := by
  have ht : ∀ t, (wordAlgorithm S init acc).stateAfter x t =
      (QueryWord.productAfter S.between O t).val *ᵥ Pi.single init 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QuantumAlgorithm.stateAfter, ih]
      change (S.between (t + 1)).val *ᵥ (oracle x *ᵥ
        ((QueryWord.productAfter S.between O t).val *ᵥ Pi.single init 1)) = _
      simp only [QueryWord.productAfter, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hO]
  exact (ht S.cost).trans (congrArg (fun U : Matrix.unitaryGroup (QBasis n w) ℂ =>
    U.val *ᵥ Pi.single init 1) (QueryWord.productAfter_between S O))

/-- The standard model preserves the full real-state acceptance law of the logical circuit. -/
theorem Program.exists_algorithm (P : Program n α) (i : Fin n) (s : α) (acc : α → Bool) :
    ∃ (w q : ℕ) (A : QuantumAlgorithm n w q), q = P.cost ∧
      ∀ x, A.acceptProb x = acceptMass ((P.run x).val *ᵥ Pi.single s 1) acc := by
  let e := physicalEquiv (n := n) (α := α)
  let f : Gate ((Fin n × Bool) × α) →* Matrix.unitaryGroup (QBasis n (Fintype.card α)) ℂ :=
    complexGateHom.comp (reindexGateHom e)
  let S := (P.compile i).map f
  let A := wordAlgorithm S (e ((i, false), s)) (fun t => acc (e.symm t).2)
  refine ⟨Fintype.card α, S.cost, A, ?_, ?_⟩
  · simp [S, Program.compile_cost]
  · intro x
    have hO : f (physicalOracle x) = complexGate (standardRealOracle x) := by
      change complexGate (reindexGate e (physicalOracle x)) = _
      rw [reindex_physicalOracle]
    have hfinal := wordAlgorithm_final S (e ((i, false), s))
      (fun t => acc (e.symm t).2) x (f (physicalOracle x))
      (by rw [hO]; exact standardOracle_model x)
    have heval : S.eval (f (physicalOracle x)) = f ((P.compile i).eval (physicalOracle x)) :=
      QueryWord.eval_map f _ _
    have hstate : ∀ t, A.finalState x (e t) =
        (clean i ((P.run x).val *ᵥ Pi.single s 1) t : ℝ) := by
      intro t
      rw [show A = wordAlgorithm S (e ((i, false), s)) (fun t => acc (e.symm t).2) from rfl,
        hfinal, heval]
      change ((complexGate (reindexGate e ((P.compile i).eval (physicalOracle x)))).val *ᵥ
        Pi.single (e ((i, false), s)) 1) (e t) = _
      let r : QBasis n (Fintype.card α) → ℝ := Pi.single (e ((i, false), s)) 1
      have hc : Pi.single (e ((i, false), s)) (1 : ℂ) =
          fun z => Complex.ofReal (r z) := by
        ext z
        simp only [r, Pi.single_apply]
        split_ifs <;> norm_num
      rw [hc]
      change (((reindexGate e ((P.compile i).eval (physicalOracle x))).val).map
        Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ r)) (e t) = _
      rw [← RingHom.map_mulVec Complex.ofRealHom]
      rw [reindexGate_apply]
      have hs : Pi.single (e ((i, false), s)) (1 : ℝ) ∘ e = Pi.single ((i, false), s) 1 := by
        ext z; simp [Pi.single_apply, e.injective.eq_iff]
      rw [hs, ← clean_single, P.compile_run]
      rfl
    unfold QuantumAlgorithm.acceptProb
    rw [← e.sum_comp]
    simp only [show ∀ t, A.accept (e t) = acc t.2 from fun t => by
      change acc (e.symm (e t)).2 = _; rw [e.symm_apply_apply],
      hstate, Complex.normSq_ofReal]
    change (∑ t : (Fin n × Bool) × α, if acc t.2 then
      (clean i ((P.run x).val *ᵥ Pi.single s 1) t) *
      (clean i ((P.run x).val *ᵥ Pi.single s 1) t) else 0) = _
    simp_rw [← pow_two]
    change acceptMass (clean i ((P.run x).val *ᵥ Pi.single s 1))
      (fun t => acc t.2) = acceptMass ((P.run x).val *ᵥ Pi.single s 1) acc
    have hm : acceptMass (Pi.single (i, false) (1 : ℝ)) (fun _ => true) = 1 := by
      simp [acceptMass, Pi.single_apply]
    have h := acceptMass_tensor (Pi.single (i, false) (1 : ℝ))
      ((P.run x).val *ᵥ Pi.single s 1) (fun _ => true) acc
    simpa only [clean, Bool.true_and, hm, one_mul] using h

end Submission.Obl.Quartic__coherent_uniform_tests
