import Submission.Obl.Quartic__coherent_uniform_tests.Compile

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace Submission.Obl.Quartic__coherent_uniform_tests
open QueryComplexity Matrix

variable {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

def treeStep : DecisionTree n → Bool → DecisionTree n
  | .leaf b, _ => .leaf b
  | .node _ l r, b => if b then r else l

def treeIndex (fallback : Fin n) : DecisionTree n → Fin n
  | .leaf _ => fallback
  | .node i _ _ => i

def treeOutput : DecisionTree n → Bool
  | .leaf b => b
  | .node _ _ _ => false

theorem treeStep_depth (T : DecisionTree n) (b : Bool) :
    (treeStep T b).depth ≤ T.depth - 1 := by
  cases T with
  | leaf c => simp [treeStep, DecisionTree.depth]
  | node i l r =>
    cases b <;> simp [treeStep, DecisionTree.depth, le_max_left, le_max_right]

def treePath (T : DecisionTree n) (h : ℕ → Bool) : ℕ → DecisionTree n
  | 0 => T
  | t + 1 => treeStep (treePath T h t) (h t)

theorem treePath_congr (T : DecisionTree n) (h h' : ℕ → Bool) (t : ℕ)
    (hh : ∀ r, r < t → h r = h' r) : treePath T h t = treePath T h' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [treePath]
    rw [ih (fun r hr => hh r (by omega)), hh t (by omega)]

theorem treePath_depth (T : DecisionTree n) (h : ℕ → Bool) (t : ℕ) :
    (treePath T h t).depth ≤ T.depth - t := by
  induction t with
  | zero => simp [treePath]
  | succ t ih =>
    have hs := treeStep_depth (treePath T h t) (h t)
    simp only [treePath]
    omega

def inputPath (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool) : ℕ → DecisionTree n
  | 0 => T
  | t + 1 => treeStep (inputPath fallback T x t) (x (treeIndex fallback (inputPath fallback T x t)))

def inputAnswer (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool) (t : ℕ) : Bool :=
  x (treeIndex fallback (inputPath fallback T x t))

theorem inputPath_eq (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool) (t : ℕ) :
    treePath T (inputAnswer fallback T x) t = inputPath fallback T x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [treePath, ih, inputPath, inputAnswer]

theorem inputPath_eval (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool) (t : ℕ) :
    (inputPath fallback T x t).eval x = T.eval x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [inputPath]
    have hs : ∀ R : DecisionTree n,
        (treeStep R (x (treeIndex fallback R))).eval x = R.eval x := by
      intro R
      cases R with
      | leaf b => rfl
      | node i l r => cases h : x i <;> simp [treeStep, treeIndex, DecisionTree.eval, h]
    rw [hs, ih]

def histRead (h : Fin d → Bool) (t : ℕ) : Bool :=
  if ht : t < d then h ⟨t, ht⟩ else false

def histFlip (t : Fin d) : Equiv.Perm (Fin d → Bool) :=
  Function.Involutive.toPerm (fun h => Function.update h t (!(h t))) (by
    intro h
    ext r
    by_cases hr : r = t
    · subst r; simp
    · simp [Function.update_of_ne hr])

theorem histFlip_read (t : Fin d) (h : Fin d → Bool) (r : ℕ) (hr : r < t.val) :
    histRead (histFlip t h) r = histRead h r := by
  have hd : r < d := lt_trans hr t.isLt
  have hne : (⟨r, hd⟩ : Fin d) ≠ t := by
    intro he
    have he' : r = t.val := congrArg Fin.val he
    omega
  simp [histRead, hd, histFlip, Function.Involutive.toPerm, hne]

def treeQuery (fallback : Fin n) (tests : α → DecisionTree n) (t : Fin d) :
    BitQuery n (α × (Fin d → Bool)) where
  address s := treeIndex fallback (treePath (tests s.1) (histRead s.2) t.val)
  flip := Equiv.prodCongr (Equiv.refl α) (histFlip t)
  twice s := by
    apply Prod.ext
    · rfl
    · exact (histFlip t).left_inv s.2
  address_flip s := by
    change treeIndex fallback (treePath (tests s.1) (histRead (histFlip t s.2)) t.val) = _
    rw [treePath_congr _ _ (histRead s.2) t.val (fun r hr => histFlip_read t s.2 r hr)]

def computePrefix (fallback : Fin n) (tests : α → DecisionTree n) : ℕ → Program n (α × (Fin d → Bool))
  | 0 => .pure 1
  | t + 1 => .seq (computePrefix fallback tests t)
      (if ht : t < d then .query (treeQuery fallback tests ⟨t, ht⟩) else .pure 1)

theorem computePrefix_cost (fallback : Fin n) (tests : α → DecisionTree n) (t : ℕ) (ht : t ≤ d) :
    (computePrefix fallback tests (d := d) t).cost = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [computePrefix, show t < d by omega, Program.cost, ih (by omega)]
    omega

def prefixHist (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool) (t : ℕ) : Fin d → Bool :=
  fun r => if r.val < t then inputAnswer fallback T x r.val else false

theorem prefixHist_path (fallback : Fin n) (T : DecisionTree n) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ d) :
    treePath T (histRead (prefixHist fallback T x (d := d) t)) t = inputPath fallback T x t := by
  rw [← inputPath_eq]
  apply treePath_congr
  intro r hr
  have hd : r < d := lt_of_lt_of_le hr ht
  simp [histRead, hd, prefixHist, hr]

theorem computePrefix_single (fallback : Fin n) (tests : α → DecisionTree n)
    (x : Fin n → Bool) (s : α) (t : ℕ) (ht : t ≤ d) :
    ((computePrefix fallback tests (d := d) t).run x).val *ᵥ Pi.single (s, fun _ => false) 1 =
      Pi.single (s, prefixHist fallback (tests s) x t) 1 := by
  induction t with
  | zero =>
    simp only [computePrefix, Program.run, Submonoid.coe_one, Matrix.one_mulVec]
    rfl
  | succ t ih =>
    have htd : t < d := by omega
    simp only [computePrefix, dif_pos htd, Program.run, gate_mul_apply]
    rw [ih (by omega), permGate_single]
    congr 1
    simp only [BitQuery.equiv_apply, BitQuery.apply, treeQuery,
      Equiv.prodCongr_apply, Equiv.refl_apply, apply_ite]
    apply Prod.ext
    · simp only [apply_ite, Prod.map, Equiv.refl_apply, Prod.fst, ite_self]
    · simp only [apply_ite, Prod.map, Prod.snd]
      change (if x (treeIndex fallback (treePath (tests s)
        (histRead (prefixHist fallback (tests s) x t)) t)) then
        histFlip ⟨t, htd⟩ (prefixHist fallback (tests s) x t) else
        prefixHist fallback (tests s) x t) = prefixHist fallback (tests s) x (t + 1)
      rw [prefixHist_path _ _ _ t (by omega)]
      ext r
      by_cases hr : r.val = t
      · have he : r = (⟨t, htd⟩ : Fin d) := Fin.ext hr
        subst r
        cases ha : x (treeIndex fallback (inputPath fallback (tests s) x t)) <;>
          simp [prefixHist, histFlip, Function.Involutive.toPerm, inputAnswer, ha]
      · have he : r ≠ (⟨t, htd⟩ : Fin d) := by
          intro he
          have hv : r.val = t := congrArg Fin.val he
          exact hr hv
        have hlt : r.val < t + 1 ↔ r.val < t := by omega
        have hf : histFlip (⟨t, htd⟩ : Fin d) (prefixHist fallback (tests s) x t) r =
            prefixHist fallback (tests s) x t r := by
          change Function.update (prefixHist fallback (tests s) x t) ⟨t, htd⟩ _ r = _
          exact Function.update_of_ne he _ _
        simp only [ite_apply, hf, ite_self, prefixHist, hlt]

theorem compute_output (fallback : Fin n) (tests : α → DecisionTree n)
    (hdepth : ∀ s, (tests s).depth ≤ d) (x : Fin n → Bool) (s : α) :
    treeOutput (treePath (tests s) (histRead (prefixHist fallback (tests s) x (d := d) d)) d) =
      (tests s).eval x := by
  rw [prefixHist_path _ _ _ d le_rfl]
  have he := inputPath_eval fallback (tests s) x d
  have hd := treePath_depth (tests s) (inputAnswer fallback (tests s) x) d
  rw [inputPath_eq] at hd
  have hz : (inputPath fallback (tests s) x d).depth = 0 := by have := hdepth s; omega
  cases hT : inputPath fallback (tests s) x d with
  | leaf b => simpa [hT, treeOutput, DecisionTree.eval] using he
  | node i l r => simp [hT, DecisionTree.depth] at hz

end Submission.Obl.Quartic__coherent_uniform_tests
