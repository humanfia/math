import Submission.RefinedSpecialization

namespace Submission.Helpers

lemma unitIntRow_eq_succAbove_zero (q : ℕ) :
    unitIntRow q =
      finRowToInt (Fin.succAbove (0 : Fin (2 * q + 3))) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [unitIntRow, finRowToInt, Fin.succAbove]
    ring
  · simp [unitIntRow, finRowToInt, canonicalInnerRow, Fin.succAbove]

lemma generalizedTriangleCount_oddPairedIntBottom_ne_zero
    (q : ℕ)
    (htriple : IsTripleVanishing (2 * q + 2)
      (generalizedTriangleCount (2 * q + 2))) :
    generalizedTriangleCount (2 * q + 3)
        (oddPairedIntBottom q) ≠ 0 := by
  change generalizedInterlacingSum (2 * q + 2)
      (oddPairedIntBottom q)
      (generalizedTriangleCount (2 * q + 2)) ≠ 0
  rw [generalizedInterlacingSum_oddPairedIntBottom q
    (generalizedTriangleCount (2 * q + 2)) htriple,
    unitIntRow_eq_succAbove_zero,
    ← topRefinedCount_eq_generalizedTriangleCount,
    topRefinedCount_zero_eq_interlacingCount]
  exact_mod_cast Nat.ne_of_gt (interlacingCount_pos (2 * q + 2))

lemma oddPairedIntBottom_zero (q : ℕ) :
    oddPairedIntBottom q 0 = 1 := by
  simp [oddPairedIntBottom, finRowToInt, pairedBottom]

lemma oddPairedIntBottom_one (q : ℕ) :
    oddPairedIntBottom q 1 = 1 := by
  change finRowToInt (pairedBottom q) 1 = 1
  simp [finRowToInt, pairedBottom]

lemma generalizedTriangleCount_cons_one_oddPairedIntBottom (q : ℕ) :
    generalizedTriangleCount (2 * q + 4)
        (Fin.cons 1 (oddPairedIntBottom q)) = 0 := by
  have hrow :
      Fin.cons 1 (oddPairedIntBottom q) =
        (Fin.cons (1 : ℤ)
          (Fin.cons (1 : ℤ)
            (Fin.cons (1 : ℤ)
              (Fin.tail (Fin.tail (oddPairedIntBottom q)) :
                Fin (2 * q + 1) → ℤ))) :
          Fin (2 * q + 4) → ℤ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · change oddPairedIntBottom q 0 = 1
        exact oddPairedIntBottom_zero q
      · refine Fin.cases ?_ (fun l => ?_) k
        · change oddPairedIntBottom q 1 = 1
          exact oddPairedIntBottom_one q
        · rfl
  rw [hrow]
  exact generalizedTriangleCount_front_triple_zero
    (2 * q + 1) 1 _

/-- The last-variable specialization
`x ↦ G(1,2,...,2q+2,x)`. -/
noncomputable def unitEndpointValue (q : ℕ) (x : ℤ) : ℤ :=
  generalizedTriangleCount (2 * q + 3) (Fin.snoc (unitIntRow q) x)

lemma generalizedTriangleCount_snoc_oddPairedIntBottom
    (q : ℕ)
    (htriple : IsTripleVanishing (2 * q + 3)
      (generalizedTriangleCount (2 * q + 3))) :
    generalizedTriangleCount (2 * q + 4)
        (Fin.snoc (oddPairedIntBottom q)
          (-((2 * q + 3 : ℕ) : ℤ))) =
      -extendedSum (-((2 * q + 2 : ℕ) : ℤ))
        ((2 * q + 2 : ℕ) : ℤ) (unitEndpointValue q) := by
  change generalizedInterlacingSum (2 * q + 3)
      (Fin.snoc (oddPairedIntBottom q)
        (-((2 * q + 3 : ℕ) : ℤ)))
      (generalizedTriangleCount (2 * q + 3)) = _
  rw [generalizedInterlacingSum_right_matching]
  simp only [Fin.init_snoc, oddPairedIntBottom]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  let main : (Fin (2 * q + 2) → ℤ) → ℤ := fun row =>
    extendedSum ((2 * q + 2 : ℕ) : ℤ)
      (-((2 * q + 3 : ℕ) : ℤ))
      (fun x => generalizedTriangleCount (2 * q + 3)
        (Fin.snoc row x))
  have hmainTriple : IsTripleVanishing (2 * q + 2) main := by
    dsimp only [main]
    exact tripleVanishing_extendedSum (2 * q + 2)
      (fun x row => generalizedTriangleCount (2 * q + 3)
        (Fin.snoc row x))
      (fun x => tripleVanishing_snoc (2 * q + 2)
        (generalizedTriangleCount (2 * q + 3)) htriple x)
      ((2 * q + 2 : ℕ) : ℤ) (-((2 * q + 3 : ℕ) : ℤ))
  change
    generalizedInterlacingSum (2 * q + 2)
        (oddPairedIntBottom q) main -
      generalizedInterlacingSum (2 * q + 1)
        (finRowToInt (pairedBottom q))
        (fun row => generalizedTriangleCount (2 * q + 3)
          (Fin.snoc
            (Fin.snoc row ((2 * q + 2 : ℕ) : ℤ))
            ((2 * q + 2 : ℕ) : ℤ))) =
      _
  rw [generalizedInterlacingSum_oddPairedIntBottom q main hmainTriple]
  have hcorrectionTriple :
      IsTripleVanishing (2 * q + 1)
        (fun row => generalizedTriangleCount (2 * q + 3)
          (Fin.snoc
            (Fin.snoc row ((2 * q + 2 : ℕ) : ℤ))
            ((2 * q + 2 : ℕ) : ℤ))) :=
    tripleVanishing_snoc (2 * q + 1)
      (fun row => generalizedTriangleCount (2 * q + 3)
        (Fin.snoc row ((2 * q + 2 : ℕ) : ℤ)))
      (tripleVanishing_snoc (2 * q + 2)
        (generalizedTriangleCount (2 * q + 3)) htriple
        ((2 * q + 2 : ℕ) : ℤ))
      ((2 * q + 2 : ℕ) : ℤ)
  rw [generalizedInterlacingSum_pairedBottom q _ hcorrectionTriple]
  dsimp only [main]
  have hunit :
      Fin.snoc
          (finRowToInt (canonicalInnerRow q))
          ((2 * q + 2 : ℕ) : ℤ) =
        unitIntRow q := rfl
  rw [hunit]
  change
    extendedSum ((2 * q + 2 : ℕ) : ℤ)
        (-((2 * q + 3 : ℕ) : ℤ)) (unitEndpointValue q) -
      unitEndpointValue q ((2 * q + 2 : ℕ) : ℤ) =
        -extendedSum (-((2 * q + 2 : ℕ) : ℤ))
          ((2 * q + 2 : ℕ) : ℤ) (unitEndpointValue q)
  have hreverse :=
    extendedSum_reverse ((2 * q + 2 : ℕ) : ℤ)
      (-((2 * q + 3 : ℕ) : ℤ)) (unitEndpointValue q)
  rw [show -((2 * q + 3 : ℕ) : ℤ) + 1 =
      -((2 * q + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((2 * q + 2 : ℕ) : ℤ) - 1 =
      ((2 * q + 1 : ℕ) : ℤ) by push_cast; omega] at hreverse
  rw [hreverse]
  have hconcat :=
    extendedSum_concat (-((2 * q + 2 : ℕ) : ℤ))
      ((2 * q + 1 : ℕ) : ℤ)
      ((2 * q + 2 : ℕ) : ℤ) (unitEndpointValue q)
  rw [show ((2 * q + 1 : ℕ) : ℤ) + 1 =
      ((2 * q + 2 : ℕ) : ℤ) by push_cast; omega,
    extendedSum_self] at hconcat
  rw [hconcat]
  ring

lemma cyclicResidualValue_oddPairedIntBottom
    (q : ℕ)
    (hcyclic : ∀ bottom : Fin (2 * q + 3) → ℤ,
      generalizedTriangleCount (2 * q + 3) bottom =
        generalizedTriangleCount (2 * q + 3) (rotateBottom bottom))
    (htriple : IsTripleVanishing (2 * q + 3)
      (generalizedTriangleCount (2 * q + 3))) :
    cyclicResidualValue (2 * q + 2) 1 (oddPairedIntBottom q) =
      -extendedSum (-((2 * q + 2 : ℕ) : ℤ))
        ((2 * q + 2 : ℕ) : ℤ) (unitEndpointValue q) := by
  have hcyclic' : ∀ bottom : Fin (2 * q + 3) → ℤ,
      generalizedTriangleCount (2 * q + 3) bottom =
        1 * generalizedTriangleCount (2 * q + 3)
          (rotateBottom bottom) := by
    intro bottom
    simpa using hcyclic bottom
  rw [← cyclicDefectValue_eq_residual (2 * q + 2) 1 hcyclic'
    1 (oddPairedIntBottom q)]
  simp only [cyclicDefectValue, one_mul]
  rw [generalizedTriangleCount_cons_one_oddPairedIntBottom,
    zero_add]
  have hendpoint :
      (1 : ℤ) - ((2 * q + 4 : ℕ) : ℤ) =
        -((2 * q + 3 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hendpoint,
    generalizedTriangleCount_snoc_oddPairedIntBottom q htriple]

end Submission.Helpers
