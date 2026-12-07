import Submission.MultivariateSummation

namespace Submission.Helpers

open MvPolynomial

noncomputable def mvSubst
    {σ τ : Type*} (p : MvPolynomial σ ℚ)
    (q : σ → MvPolynomial τ ℚ) : MvPolynomial τ ℚ :=
  p.eval₂ C q

lemma eval_mvSubst
    {σ τ : Type*} (p : MvPolynomial σ ℚ)
    (q : σ → MvPolynomial τ ℚ) (v : τ → ℚ) :
    MvPolynomial.eval v (mvSubst p q) =
      MvPolynomial.eval (MvPolynomial.eval v ∘ q) p := by
  exact (MvPolynomial.eval_assoc q v p).symm

abbrev TwoParams (σ : Type*) := Fin 2 ⊕ σ
abbrev OneParam (σ : Type*) := Fin 1 ⊕ σ

noncomputable def isolateLastWithBounds
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    MvPolynomial (Option (Fin n ⊕ TwoParams σ)) ℚ :=
  mvSubst p fun z =>
    match z with
    | Sum.inl i =>
        Fin.lastCases (X none) (fun j => X (some (Sum.inl j))) i
    | Sum.inr s => X (some (Sum.inr (Sum.inr s)))

noncomputable def innerExtendedPolynomial
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    MvPolynomial (Fin n ⊕ TwoParams σ) ℚ :=
  mvExtendedSum (isolateLastWithBounds n p)
    (X (Sum.inr (Sum.inl 0)) + 1)
    (X (Sum.inr (Sum.inl 1)))

noncomputable def specializeLastAtPivot
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ) :
    MvPolynomial (Fin n ⊕ OneParam σ) ℚ :=
  mvSubst p fun z =>
    match z with
    | Sum.inl i =>
        Fin.lastCases (X (Sum.inr (Sum.inl 0)))
          (fun j => X (Sum.inl j)) i
    | Sum.inr s => X (Sum.inr (Sum.inr s))

noncomputable def installMainBounds
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ TwoParams σ) ℚ) :
    MvPolynomial (Fin (n + 2) ⊕ σ) ℚ :=
  mvSubst p fun z =>
    match z with
    | Sum.inl i => X (Sum.inl i.castSucc)
    | Sum.inr (Sum.inl j) =>
        Fin.cases (X (Sum.inl (Fin.last n).castSucc))
          (fun _ => X (Sum.inl (Fin.last (n + 1)))) j
    | Sum.inr (Sum.inr s) => X (Sum.inr s)

noncomputable def installPivotCorrection
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ OneParam σ) ℚ) :
    MvPolynomial (Fin (n + 2) ⊕ σ) ℚ :=
  mvSubst p fun z =>
    match z with
    | Sum.inl i =>
        Fin.lastCases
          (X (Sum.inl (Fin.last n).castSucc) - 1)
          (fun j => X (Sum.inl j.castSucc.castSucc)) i
    | Sum.inr (Sum.inl _) => X (Sum.inl (Fin.last n).castSucc)
    | Sum.inr (Sum.inr s) => X (Sum.inr s)

noncomputable def generalizedInterlacingPolynomial :
    {σ : Type*} → (n : ℕ) →
      MvPolynomial (Fin n ⊕ σ) ℚ →
      MvPolynomial (Fin (n + 1) ⊕ σ) ℚ
  | _, 0, p =>
      mvSubst p fun z =>
        match z with
        | Sum.inl i => Fin.elim0 i
        | Sum.inr s => X (Sum.inr s)
  | _, n + 1, p =>
      installMainBounds n
          (generalizedInterlacingPolynomial n
            (innerExtendedPolynomial n p)) +
        installPivotCorrection n
          (generalizedInterlacingPolynomial n
            (specializeLastAtPivot n p))

def intCastFun {σ : Type*} (v : σ → ℤ) : σ → ℚ :=
  fun i => (v i : ℚ)

def sumIntCast {σ τ : Type*} (v : σ → ℤ) (w : τ → ℤ) : σ ⊕ τ → ℚ :=
  Sum.elim (intCastFun v) (intCastFun w)

@[simp]
lemma sumIntCast_inl {σ τ : Type*} (v : σ → ℤ) (w : τ → ℤ) (i : σ) :
    sumIntCast v w (Sum.inl i) = (v i : ℚ) :=
  rfl

@[simp]
lemma sumIntCast_inr {σ τ : Type*} (v : σ → ℤ) (w : τ → ℤ) (i : τ) :
    sumIntCast v w (Sum.inr i) = (w i : ℚ) :=
  rfl

def twoParams {σ : Type*} (pivot endpoint : ℤ) (v : σ → ℤ) :
    TwoParams σ → ℤ
  | Sum.inl i => Fin.cases pivot (fun _ => endpoint) i
  | Sum.inr s => v s

def oneParam {σ : Type*} (pivot : ℤ) (v : σ → ℤ) :
    OneParam σ → ℤ
  | Sum.inl _ => pivot
  | Sum.inr s => v s

@[simp]
lemma twoParams_zero {σ : Type*} (pivot endpoint : ℤ) (v : σ → ℤ) :
    twoParams pivot endpoint v (Sum.inl 0) = pivot :=
  rfl

@[simp]
lemma twoParams_one {σ : Type*} (pivot endpoint : ℤ) (v : σ → ℤ) :
    twoParams pivot endpoint v (Sum.inl 1) = endpoint := by
  change Fin.cases pivot (fun _ : Fin 1 => endpoint) (1 : Fin 2) = endpoint
  rw [show (1 : Fin 2) = Fin.succ 0 by rfl, Fin.cases_succ]

@[simp]
lemma twoParams_right {σ : Type*} (pivot endpoint : ℤ) (v : σ → ℤ) (s : σ) :
    twoParams pivot endpoint v (Sum.inr s) = v s :=
  rfl

@[simp]
lemma oneParam_left {σ : Type*} (pivot : ℤ) (v : σ → ℤ) (i : Fin 1) :
    oneParam pivot v (Sum.inl i) = pivot :=
  rfl

@[simp]
lemma oneParam_right {σ : Type*} (pivot : ℤ) (v : σ → ℤ) (s : σ) :
    oneParam pivot v (Sum.inr s) = v s :=
  rfl

lemma isolateLastWithBounds_eval
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ)
    (row : Fin n → ℤ) (pivot endpoint x : ℤ) (v : σ → ℤ) :
    MvPolynomial.eval
        (fun o => Option.elim o (x : ℚ)
          (sumIntCast row (twoParams pivot endpoint v)))
        (isolateLastWithBounds n p) =
      MvPolynomial.eval (sumIntCast (Fin.snoc row x) v) p := by
  rw [isolateLastWithBounds, eval_mvSubst]
  apply congrArg (fun w => MvPolynomial.eval w p)
  funext z
  rcases z with i | s
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [intCastFun, sumIntCast]
    · simp [intCastFun, sumIntCast]
  · simp [intCastFun, sumIntCast, twoParams]

lemma specializeLastAtPivot_eval
    {σ : Type*} (n : ℕ) (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ)
    (row : Fin n → ℤ) (pivot : ℤ) (v : σ → ℤ) :
    MvPolynomial.eval (sumIntCast row (oneParam pivot v))
        (specializeLastAtPivot n p) =
      MvPolynomial.eval (sumIntCast (Fin.snoc row pivot) v) p := by
  rw [specializeLastAtPivot, eval_mvSubst]
  apply congrArg (fun w => MvPolynomial.eval w p)
  funext z
  rcases z with i | s
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [intCastFun, sumIntCast, oneParam]
    · simp [intCastFun, sumIntCast]
  · simp [intCastFun, sumIntCast, oneParam]

lemma installMainBounds_eval
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ TwoParams σ) ℚ)
    (bottom : Fin (n + 2) → ℤ) (v : σ → ℤ) :
    MvPolynomial.eval (sumIntCast bottom v) (installMainBounds n p) =
      MvPolynomial.eval
        (sumIntCast (Fin.init bottom)
          (twoParams (bottom (Fin.last n).castSucc)
            (bottom (Fin.last (n + 1))) v)) p := by
  rw [installMainBounds, eval_mvSubst]
  apply congrArg (fun w => MvPolynomial.eval w p)
  funext z
  rcases z with i | j
  · simp [intCastFun, sumIntCast, Fin.init]
  · rcases j with j | s
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [intCastFun, sumIntCast, twoParams]
      · have hk : k = 0 := Fin.eq_zero k
        subst k
        simp only [Function.comp_apply, Fin.cases_succ,
          MvPolynomial.eval_X, sumIntCast_inl, sumIntCast_inr,
          twoParams]
    · simp [intCastFun, sumIntCast, twoParams]

lemma installPivotCorrection_eval
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ OneParam σ) ℚ)
    (bottom : Fin (n + 2) → ℤ) (v : σ → ℤ) :
    MvPolynomial.eval (sumIntCast bottom v) (installPivotCorrection n p) =
      MvPolynomial.eval
        (sumIntCast
          (Function.update (Fin.init bottom) (Fin.last n)
            (bottom (Fin.last n).castSucc - 1))
          (oneParam (bottom (Fin.last n).castSucc) v)) p := by
  rw [installPivotCorrection, eval_mvSubst]
  apply congrArg (fun w => MvPolynomial.eval w p)
  funext z
  rcases z with i | j
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [intCastFun, sumIntCast]
    · simp [intCastFun, sumIntCast, Fin.init, Function.update]
  · rcases j with j | s
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      simp [intCastFun, sumIntCast, oneParam]
    · simp [intCastFun, sumIntCast, oneParam]

lemma innerExtendedPolynomial_eval
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ)
    (f : (Fin (n + 1) → ℤ) → (σ → ℤ) → ℤ)
    (hp : ∀ row v, MvPolynomial.eval (sumIntCast row v) p = (f row v : ℚ))
    (row : Fin n → ℤ) (pivot endpoint : ℤ) (v : σ → ℤ) :
    MvPolynomial.eval (sumIntCast row (twoParams pivot endpoint v))
        (innerExtendedPolynomial n p) =
      (extendedSum (pivot + 1) endpoint
        (fun x => f (Fin.snoc row x) v) : ℚ) := by
  apply mvExtendedSum_eval
      (v := sumIntCast row (twoParams pivot endpoint v))
      (ai := pivot + 1) (bi := endpoint)
      (f := fun x => f (Fin.snoc row x) v)
  · simp [intCastFun, sumIntCast, twoParams]
  · simp only [MvPolynomial.eval_X, sumIntCast_inr, twoParams]
    have hcase :
        Fin.cases pivot (fun _ : Fin 1 => endpoint) (1 : Fin 2) =
          endpoint := by
      rw [show (1 : Fin 2) = Fin.succ 0 by rfl, Fin.cases_succ]
    rw [hcase]
  · intro x
    rw [isolateLastWithBounds_eval, hp]

lemma specializeLastAtPivot_represents
    {σ : Type*} (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) ⊕ σ) ℚ)
    (f : (Fin (n + 1) → ℤ) → (σ → ℤ) → ℤ)
    (hp : ∀ row v, MvPolynomial.eval (sumIntCast row v) p = (f row v : ℚ))
    (row : Fin n → ℤ) (pivot : ℤ) (v : σ → ℤ) :
    MvPolynomial.eval (sumIntCast row (oneParam pivot v))
        (specializeLastAtPivot n p) =
      (f (Fin.snoc row pivot) v : ℚ) := by
  rw [specializeLastAtPivot_eval, hp]

lemma generalizedInterlacingPolynomial_eval :
    ∀ (n : ℕ) {σ : Type*}
      (p : MvPolynomial (Fin n ⊕ σ) ℚ)
      (f : (Fin n → ℤ) → (σ → ℤ) → ℤ),
      (∀ row v, MvPolynomial.eval (sumIntCast row v) p = (f row v : ℚ)) →
      ∀ (bottom : Fin (n + 1) → ℤ) (v : σ → ℤ),
        MvPolynomial.eval (sumIntCast bottom v)
            (generalizedInterlacingPolynomial n p) =
          (generalizedInterlacingSum n bottom (fun row => f row v) : ℚ) := by
  intro n
  induction n with
  | zero =>
      intro σ p f hp bottom v
      simp only [generalizedInterlacingPolynomial, generalizedInterlacingSum]
      rw [eval_mvSubst]
      have h := hp Fin.elim0 v
      rw [← h]
      apply congrArg (fun w => MvPolynomial.eval w p)
      funext z
      rcases z with i | s
      · exact Fin.elim0 i
      · simp [sumIntCast]
  | succ n ih =>
      intro σ p f hp bottom v
      let fMain :
          (Fin n → ℤ) → (TwoParams σ → ℤ) → ℤ :=
        fun row w =>
          extendedSum (w (Sum.inl 0) + 1) (w (Sum.inl 1))
            (fun x => f (Fin.snoc row x) (fun s => w (Sum.inr s)))
      let fCorrection :
          (Fin n → ℤ) → (OneParam σ → ℤ) → ℤ :=
        fun row w =>
          f (Fin.snoc row (w (Sum.inl 0)))
            (fun s => w (Sum.inr s))
      have hMain :
          ∀ row w,
            MvPolynomial.eval (sumIntCast row w)
                (innerExtendedPolynomial n p) =
              (fMain row w : ℚ) := by
        intro row w
        let pivot := w (Sum.inl 0)
        let endpoint := w (Sum.inl 1)
        let params := fun s => w (Sum.inr s)
        have hw : twoParams pivot endpoint params = w := by
          funext z
          rcases z with j | s
          · refine Fin.cases ?_ (fun k => ?_) j
            · rfl
            · have hk : k = 0 := Fin.eq_zero k
              subst k
              rfl
          · rfl
        rw [← hw]
        simpa only [fMain, pivot, endpoint, params,
          twoParams_zero, twoParams_one, twoParams_right] using
          innerExtendedPolynomial_eval n p f hp row pivot endpoint params
      have hCorrection :
          ∀ row w,
            MvPolynomial.eval (sumIntCast row w)
                (specializeLastAtPivot n p) =
              (fCorrection row w : ℚ) := by
        intro row w
        let pivot := w (Sum.inl 0)
        let params := fun s => w (Sum.inr s)
        have hw : oneParam pivot params = w := by
          funext z
          rcases z with j | s
          · have hj : j = 0 := Fin.eq_zero j
            subst j
            rfl
          · rfl
        rw [← hw]
        simpa only [fCorrection, pivot, params,
          oneParam_left, oneParam_right] using
          specializeLastAtPivot_represents n p f hp row pivot params
      simp only [generalizedInterlacingPolynomial, MvPolynomial.eval_add]
      rw [installMainBounds_eval, installPivotCorrection_eval]
      rw [ih (innerExtendedPolynomial n p) fMain hMain,
        ih (specializeLastAtPivot n p) fCorrection hCorrection]
      simp only [fMain, fCorrection, twoParams_zero, twoParams_one,
        twoParams_right, oneParam_left, oneParam_right,
        generalizedInterlacingSum]
      push_cast
      rfl

noncomputable def generalizedTrianglePolynomial :
    (n : ℕ) → MvPolynomial (Fin n ⊕ Fin 0) ℚ
  | 0 => 1
  | n + 1 =>
      generalizedInterlacingPolynomial n (generalizedTrianglePolynomial n)

lemma generalizedTrianglePolynomial_eval :
    ∀ (n : ℕ) (bottom : Fin n → ℤ) (v : Fin 0 → ℤ),
      MvPolynomial.eval (sumIntCast bottom v)
          (generalizedTrianglePolynomial n) =
        (generalizedTriangleCount n bottom : ℚ) := by
  intro n
  induction n with
  | zero =>
      intro bottom v
      simp [generalizedTrianglePolynomial, generalizedTriangleCount]
  | succ n ih =>
      intro bottom v
      rw [generalizedTrianglePolynomial, generalizedTriangleCount]
      exact generalizedInterlacingPolynomial_eval n
        (generalizedTrianglePolynomial n)
        (fun row _ => generalizedTriangleCount n row)
        (fun row w => ih row w) bottom v

noncomputable def generalizedTrianglePolynomialFin (n : ℕ) :
    MvPolynomial (Fin n) ℚ :=
  mvSubst (generalizedTrianglePolynomial n)
    (Sum.elim X Fin.elim0)

lemma generalizedTrianglePolynomialFin_eval
    (n : ℕ) (bottom : Fin n → ℤ) :
    MvPolynomial.eval (intCastFun bottom)
        (generalizedTrianglePolynomialFin n) =
      (generalizedTriangleCount n bottom : ℚ) := by
  rw [generalizedTrianglePolynomialFin, eval_mvSubst]
  have hvalues :
      MvPolynomial.eval (intCastFun bottom) ∘
          Sum.elim X Fin.elim0 =
        sumIntCast bottom Fin.elim0 := by
    funext z
    rcases z with i | j
    · simp [intCastFun, sumIntCast]
    · exact Fin.elim0 j
  rw [hvalues, generalizedTrianglePolynomial_eval]

lemma mvPolynomial_eq_of_int_eval_eq
    {σ : Type*} {p q : MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ,
      MvPolynomial.eval (intCastFun v) p =
        MvPolynomial.eval (intCastFun v) q) :
    p = q := by
  apply MvPolynomial.funext_set
    (fun _ => Set.range (fun z : ℤ => (z : ℚ)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  have hexists :
      ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
    intro i
    obtain ⟨z, hz⟩ := hx i (Set.mem_univ i)
    exact ⟨z, hz⟩
  choose v hv using hexists
  have hvalues : x = intCastFun v := by
    funext i
    exact (hv i).symm
  rw [hvalues]
  exact h v

end Submission.Helpers
