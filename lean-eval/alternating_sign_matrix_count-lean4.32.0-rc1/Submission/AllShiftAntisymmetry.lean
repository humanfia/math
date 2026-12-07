import Submission.SecondShiftAntisymmetry

namespace Submission.Helpers

lemma extendedSum_preserves_shiftAntisymmetry
    (n : ℕ) (f : (Fin (n + 3) → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric (n + 1) f)
    (c d : ℤ) :
    IsShiftAntisymmetric n (fun row : Fin (n + 2) → ℤ =>
      extendedSum c d (fun z => f (Fin.snoc row z))) := by
  intro x y tail
  simp only [shiftAntisymValue]
  rw [← extendedSum_add, ← extendedSum_sub,
    ← extendedSum_add, ← extendedSum_sub, ← extendedSum_neg]
  apply congrArg (extendedSum c d)
  funext z
  have h := hanti x y (Fin.snoc tail z)
  simpa only [shiftAntisymValue, fin_snoc_cons] using h

lemma extendedSum_preserves_secondShiftAntisymmetry
    (n : ℕ) (f : (Fin (n + 4) → ℤ) → ℤ)
    (hanti : IsSecondShiftAntisymmetric (n + 1) f)
    (c d : ℤ) :
    IsSecondShiftAntisymmetric n (fun row : Fin (n + 3) → ℤ =>
      extendedSum c d (fun z => f (Fin.snoc row z))) := by
  intro a x y tail
  simp only [secondShiftAntisymValue, shiftAntisymValue]
  rw [← extendedSum_add, ← extendedSum_sub,
    ← extendedSum_add, ← extendedSum_sub, ← extendedSum_neg]
  apply congrArg (extendedSum c d)
  funext z
  have h := hanti a x y (Fin.snoc tail z)
  simpa only [secondShiftAntisymValue, shiftAntisymValue,
    fin_snoc_cons] using h

lemma snoc_preserves_shiftAntisymmetry
    (n : ℕ) (f : (Fin (n + 3) → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric (n + 1) f)
    (z : ℤ) :
    IsShiftAntisymmetric n (fun row : Fin (n + 2) → ℤ =>
      f (Fin.snoc row z)) := by
  intro x y tail
  simpa only [shiftAntisymValue, fin_snoc_cons] using
    hanti x y (Fin.snoc tail z)

lemma snoc_preserves_secondShiftAntisymmetry
    (n : ℕ) (f : (Fin (n + 4) → ℤ) → ℤ)
    (hanti : IsSecondShiftAntisymmetric (n + 1) f)
    (z : ℤ) :
    IsSecondShiftAntisymmetric n (fun row : Fin (n + 3) → ℤ =>
      f (Fin.snoc row z)) := by
  intro a x y tail
  simpa only [secondShiftAntisymValue, shiftAntisymValue,
    fin_snoc_cons] using hanti a x y (Fin.snoc tail z)

lemma generalizedInterlacingSum_preserves_secondShiftAntisymmetry :
    ∀ (n : ℕ) (f : (Fin (n + 3) → ℤ) → ℤ),
      IsShiftAntisymmetric (n + 1) f →
      IsSecondShiftAntisymmetric n f →
      IsSecondShiftAntisymmetric (n + 1)
        (generalizedInterlacingSum (n + 3) · f)
  | 0, f, hfirst, hsecond =>
      generalizedInterlacingSum_three_preserves_middle_shiftAntisymmetry
        f hfirst hsecond
  | n + 1, f, hfirst, hsecond => by
      intro a x y tail
      let initialTail : Fin (n + 1) → ℤ := Fin.init tail
      let pivot : ℤ := initialTail (Fin.last n)
      let endpoint : ℤ := tail (Fin.last (n + 1))
      let loweredTail : Fin (n + 1) → ℤ :=
        Function.update initialTail (Fin.last n) (pivot - 1)
      let fMain : (Fin (n + 3) → ℤ) → ℤ := fun row =>
        extendedSum (pivot + 1) endpoint (fun z => f (Fin.snoc row z))
      let fCorrection : (Fin (n + 3) → ℤ) → ℤ := fun row =>
        f (Fin.snoc row pivot)
      have hMainFirst : IsShiftAntisymmetric (n + 1) fMain :=
        extendedSum_preserves_shiftAntisymmetry (n + 1) f hfirst
          (pivot + 1) endpoint
      have hMainSecond : IsSecondShiftAntisymmetric n fMain :=
        extendedSum_preserves_secondShiftAntisymmetry n f hsecond
          (pivot + 1) endpoint
      have hCorrectionFirst :
          IsShiftAntisymmetric (n + 1) fCorrection :=
        snoc_preserves_shiftAntisymmetry (n + 1) f hfirst pivot
      have hCorrectionSecond :
          IsSecondShiftAntisymmetric n fCorrection :=
        snoc_preserves_secondShiftAntisymmetry n f hsecond pivot
      have hMain :=
        generalizedInterlacingSum_preserves_secondShiftAntisymmetry
          n fMain hMainFirst hMainSecond
      have hCorrection :=
        generalizedInterlacingSum_preserves_secondShiftAntisymmetry
          n fCorrection hCorrectionFirst hCorrectionSecond
      have hdecomp (u v : ℤ) :
          generalizedInterlacingSum (n + 4)
              (Fin.cons a (Fin.cons u (Fin.cons v tail))) f =
            generalizedInterlacingSum (n + 3)
                (Fin.cons a
                  (Fin.cons u (Fin.cons v initialTail))) fMain +
              generalizedInterlacingSum (n + 3)
                (Fin.cons a
                  (Fin.cons u (Fin.cons v loweredTail))) fCorrection := by
        simp only [generalizedInterlacingSum]
        change
          generalizedInterlacingSum (n + 3)
                (Fin.init
                  (Fin.cons a (Fin.cons u (Fin.cons v tail)) :
                    Fin (n + 5) → ℤ))
                fMain +
              generalizedInterlacingSum (n + 3)
                (Function.update
                  (Fin.init
                    (Fin.cons a (Fin.cons u (Fin.cons v tail)) :
                      Fin (n + 5) → ℤ))
                  (Fin.last (n + 3))
                  (pivot - 1))
                fCorrection =
            _
        have hinit :
            Fin.init
                (Fin.cons a (Fin.cons u (Fin.cons v tail)) :
                  Fin (n + 5) → ℤ) =
              Fin.cons a
                (Fin.cons u (Fin.cons v initialTail)) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · rfl
          · refine Fin.cases ?_ (fun i => ?_) i
            · rfl
            · refine Fin.cases ?_ (fun i => ?_) i
              · rfl
              · rfl
        rw [hinit]
        change
          generalizedInterlacingSum (n + 3)
                (Fin.cons a
                  (Fin.cons u (Fin.cons v initialTail))) fMain +
              generalizedInterlacingSum (n + 3)
                (Function.update
                  (Fin.cons a
                    (Fin.cons u (Fin.cons v initialTail)))
                  (Fin.last (n + 3)) (pivot - 1))
                fCorrection =
            _
        congr 2
        have hinitInitial :
            Fin.init
                (Fin.cons a (Fin.cons u (Fin.cons v initialTail)) :
                  Fin (n + 4) → ℤ) =
              Fin.cons a
                (Fin.cons u (Fin.cons v (Fin.init initialTail))) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · rfl
          · refine Fin.cases ?_ (fun i => ?_) i
            · rfl
            · refine Fin.cases ?_ (fun i => ?_) i
              · rfl
              · rfl
        dsimp [loweredTail]
        rw [fin_update_last_eq_snoc_init, fin_update_last_eq_snoc_init]
        rw [hinitInitial, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons]
      simp only [secondShiftAntisymValue, shiftAntisymValue]
      rw [hdecomp, hdecomp, hdecomp, hdecomp, hdecomp, hdecomp]
      have hMain' := hMain a x y initialTail
      have hCorrection' := hCorrection a x y loweredTail
      simp only [secondShiftAntisymValue, shiftAntisymValue] at hMain' hCorrection'
      linear_combination hMain' + hCorrection'

def IsFullyShiftAntisymmetric :
    (m : ℕ) → (((Fin m → ℤ) → ℤ) → Prop)
  | 0, _ => True
  | 1, _ => True
  | m + 2, f =>
      IsShiftAntisymmetric m f ∧
        ∀ a : ℤ,
          IsFullyShiftAntisymmetric (m + 1)
            (fun row => f (Fin.cons a row))

lemma fullyShiftAntisymmetric_add :
    ∀ (m : ℕ) (f g : (Fin m → ℤ) → ℤ),
      IsFullyShiftAntisymmetric m f →
      IsFullyShiftAntisymmetric m g →
      IsFullyShiftAntisymmetric m (fun row => f row + g row)
  | 0, _, _, _, _ => trivial
  | 1, _, _, _, _ => trivial
  | m + 2, f, g, hf, hg => by
      constructor
      · intro x y tail
        simp only [shiftAntisymValue]
        have hfxy := hf.1 x y tail
        have hgxy := hg.1 x y tail
        simp only [shiftAntisymValue] at hfxy hgxy
        linear_combination hfxy + hgxy
      · intro a
        exact fullyShiftAntisymmetric_add (m + 1)
          (fun row => f (Fin.cons a row))
          (fun row => g (Fin.cons a row)) (hf.2 a) (hg.2 a)

lemma fullyShiftAntisymmetric_smul :
    ∀ (m : ℕ) (s : ℤ) (f : (Fin m → ℤ) → ℤ),
      IsFullyShiftAntisymmetric m f →
      IsFullyShiftAntisymmetric m (fun row => s * f row)
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | m + 2, s, f, hf => by
      constructor
      · intro x y tail
        simp only [shiftAntisymValue]
        have h := hf.1 x y tail
        simp only [shiftAntisymValue] at h
        linear_combination s * h
      · intro a
        exact fullyShiftAntisymmetric_smul (m + 1) s
          (fun row => f (Fin.cons a row)) (hf.2 a)

lemma fullyShiftAntisymmetric_snoc :
    ∀ (m : ℕ) (f : (Fin (m + 1) → ℤ) → ℤ) (z : ℤ),
      IsFullyShiftAntisymmetric (m + 1) f →
      IsFullyShiftAntisymmetric m (fun row => f (Fin.snoc row z))
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | m + 2, f, z, hf => by
      constructor
      · exact snoc_preserves_shiftAntisymmetry m f hf.1 z
      · intro a
        have htail :=
          fullyShiftAntisymmetric_snoc (m + 1)
            (fun row => f (Fin.cons a row)) z (hf.2 a)
        simpa only [fin_snoc_cons] using htail

lemma fullyShiftAntisymmetric_extendedSum :
    ∀ (m : ℕ) (f : ℤ → (Fin m → ℤ) → ℤ),
      (∀ z, IsFullyShiftAntisymmetric m (f z)) →
      ∀ c d : ℤ,
        IsFullyShiftAntisymmetric m
          (fun row => extendedSum c d (fun z => f z row))
  | 0, _, _, _, _ => trivial
  | 1, _, _, _, _ => trivial
  | m + 2, f, hf, c, d => by
      constructor
      · intro x y tail
        simp only [shiftAntisymValue]
        rw [← extendedSum_add, ← extendedSum_sub,
          ← extendedSum_add, ← extendedSum_sub, ← extendedSum_neg]
        apply congrArg (extendedSum c d)
        funext z
        have h := (hf z).1 x y tail
        simpa only [shiftAntisymValue] using h
      · intro a
        exact fullyShiftAntisymmetric_extendedSum (m + 1)
          (fun z row => f z (Fin.cons a row))
          (fun z => (hf z).2 a) c d

lemma generalizedInterlacingSum_one_isShiftAntisymmetric
    (f : (Fin 1 → ℤ) → ℤ) :
    IsShiftAntisymmetric 0 (generalizedInterlacingSum 1 · f) := by
  intro x y tail
  have htail : tail = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  subst tail
  simp only [shiftAntisymValue]
  let h : ℤ → ℤ := fun z => f (fun _ : Fin 1 => z)
  have hformula (u v : ℤ) :
      generalizedInterlacingSum 1
          (Fin.cons u (Fin.cons v Fin.elim0)) f =
        extendedSum u v h := by
    rw [generalizedInterlacingSum_one_formula]
    rfl
  rw [hformula, hformula, hformula, hformula, hformula, hformula]
  have hleft :
      extendedSum x y h + extendedSum (x + 1) (y + 1) h -
          extendedSum x (y + 1) h =
        extendedSum (x + 1) y h := by
    have h₁ := extendedSum_lower_step x y h
    have h₂ := extendedSum_upper_step (x + 1) y h
    have h₃ := extendedSum_upper_step x y h
    linarith
  have hright :
      extendedSum y x h + extendedSum (y + 1) (x + 1) h -
          extendedSum y (x + 1) h =
        extendedSum (y + 1) x h := by
    have h₁ := extendedSum_lower_step y x h
    have h₂ := extendedSum_upper_step (y + 1) x h
    have h₃ := extendedSum_upper_step y x h
    linarith
  rw [hleft, hright]
  simpa only [show x + 1 - 1 = x by ring] using
    extendedSum_reverse (x + 1) y h

lemma generalizedInterlacingSum_preserves_fullShiftAntisymmetry :
    ∀ (m : ℕ) (f : (Fin m → ℤ) → ℤ),
      IsFullyShiftAntisymmetric m f →
      IsFullyShiftAntisymmetric (m + 1)
        (generalizedInterlacingSum m · f)
  | 0, _, _ => trivial
  | 1, f, _ => by
      exact ⟨generalizedInterlacingSum_one_isShiftAntisymmetric f,
        fun _ => trivial⟩
  | m + 2, f, hf => by
      constructor
      · exact generalizedInterlacingSum_preserves_shiftAntisymmetry m f hf.1
      · intro a
        constructor
        · cases m with
          | zero =>
              have hsecond :=
                generalizedInterlacingSum_two_preserves_last_shiftAntisymmetry
                  f hf.1
              intro x y tail
              simpa only [secondShiftAntisymValue] using
                hsecond a x y tail
          | succ m =>
              have hfsecond : IsSecondShiftAntisymmetric m f := by
                intro b
                exact (hf.2 b).1
              have hsecond :=
                generalizedInterlacingSum_preserves_secondShiftAntisymmetry
                  m f hf.1 hfsecond
              intro x y tail
              simpa only [secondShiftAntisymValue] using
                hsecond a x y tail
        · intro b
          let fMain : (Fin (m + 1) → ℤ) → ℤ := fun row =>
            extendedSum a (b - 1) (fun z => f (Fin.cons z row))
          let fCorrection : (Fin (m + 1) → ℤ) → ℤ := fun row =>
            f (Fin.cons b row)
          have hMainInput :
              IsFullyShiftAntisymmetric (m + 1) fMain := by
            exact fullyShiftAntisymmetric_extendedSum (m + 1)
              (fun z row => f (Fin.cons z row))
              (fun z => hf.2 z) a (b - 1)
          have hCorrectionInput :
              IsFullyShiftAntisymmetric (m + 1) fCorrection :=
            hf.2 b
          have hMain :=
            generalizedInterlacingSum_preserves_fullShiftAntisymmetry
              (m + 1) fMain hMainInput
          have hCorrection :=
            generalizedInterlacingSum_preserves_fullShiftAntisymmetry
              (m + 1) fCorrection hCorrectionInput
          have hdecomp (rest : Fin (m + 1) → ℤ) :
              generalizedInterlacingSum (m + 2)
                  (Fin.cons a (Fin.cons b rest)) f =
                generalizedInterlacingSum (m + 1)
                    (Fin.cons b rest) fMain +
                  generalizedInterlacingSum (m + 1)
                    (Fin.cons (b + 1) rest) fCorrection := by
            rw [generalizedInterlacingSum_left_recursion]
            change
              generalizedInterlacingSum (m + 1)
                    (Fin.cons b rest) fMain +
                  generalizedInterlacingSum (m + 1)
                    (Function.update (Fin.cons b rest) 0 (b + 1))
                    fCorrection =
                _
            congr 2
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp [Function.update]
          rw [show (fun rest =>
              generalizedInterlacingSum (m + 2)
                (Fin.cons a (Fin.cons b rest)) f) =
              fun rest =>
                generalizedInterlacingSum (m + 1)
                    (Fin.cons b rest) fMain +
                  generalizedInterlacingSum (m + 1)
                    (Fin.cons (b + 1) rest) fCorrection by
            funext rest
            exact hdecomp rest]
          exact fullyShiftAntisymmetric_add (m + 1)
            (fun rest =>
              generalizedInterlacingSum (m + 1)
                (Fin.cons b rest) fMain)
            (fun rest =>
              generalizedInterlacingSum (m + 1)
                (Fin.cons (b + 1) rest) fCorrection)
            (hMain.2 b) (hCorrection.2 (b + 1))

lemma generalizedTriangleCount_isFullyShiftAntisymmetric :
    ∀ m : ℕ,
      IsFullyShiftAntisymmetric m (generalizedTriangleCount m)
  | 0 => trivial
  | m + 1 =>
      generalizedInterlacingSum_preserves_fullShiftAntisymmetry m
        (generalizedTriangleCount m)
        (generalizedTriangleCount_isFullyShiftAntisymmetric m)

lemma cyclicResidualValue_isFullyShiftAntisymmetric
    (n : ℕ) (s : ℤ) :
    IsFullyShiftAntisymmetric (n + 1) (cyclicResidualValue n s) := by
  let f : (Fin (n + 1) → ℤ) → ℤ := fun tail =>
    generalizedTriangleCount (n + 2) (Fin.cons 0 tail)
  let g : (Fin (n + 1) → ℤ) → ℤ := fun tail =>
    generalizedTriangleCount (n + 2)
      (Fin.snoc tail ((0 : ℤ) - (n + 2 : ℕ)))
  have hf : IsFullyShiftAntisymmetric (n + 1) f :=
    (generalizedTriangleCount_isFullyShiftAntisymmetric (n + 2)).2 0
  have hg : IsFullyShiftAntisymmetric (n + 1) g := by
    exact fullyShiftAntisymmetric_snoc (n + 1)
      (generalizedTriangleCount (n + 2))
      ((0 : ℤ) - (n + 2 : ℕ))
      (generalizedTriangleCount_isFullyShiftAntisymmetric (n + 2))
  have hsg : IsFullyShiftAntisymmetric (n + 1)
      (fun tail => s * g tail) :=
    fullyShiftAntisymmetric_smul (n + 1) s g hg
  change IsFullyShiftAntisymmetric (n + 1)
    (fun tail => f tail + s * g tail)
  exact fullyShiftAntisymmetric_add (n + 1) f
    (fun tail => s * g tail) hf hsg

end Submission.Helpers
