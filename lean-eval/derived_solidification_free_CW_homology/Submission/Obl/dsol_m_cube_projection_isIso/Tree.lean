import Mathlib
import ChallengeDeps
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.RealVanishing
import Submission.Seed.LeanCondensed.Projects.FreeCondensed.LocalInjectivity

/-!
# The dyadic tree as a light profinite set

`tree ⊆ ℕ∪∞ × Cantor` is the closure of the graph of `treeCode : ℕ → Cantor`, where node `n` of
the binary tree (breadth-first order: children `2n+1`, `2n+2`) is coded by the binary digits of the
left endpoint of its dyadic interval `[treeA, treeB]` (of length `2^{-dyadicBlock n}`). Its ends
`{∞} × Cantor` carry degenerate intervals. `treeLeft`/`treeRight` lift `n ↦ 2n+1`/`n ↦ 2n+2`.
-/

open CategoryTheory Limits OnePoint Topology LightProfinite LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_cube_projection_isIso

/-- The Cantor-space code of node `n` of the binary tree in breadth-first order: the children of
`n` are `2n+1` (left: same code) and `2n+2` (right: bit `dyadicBlock n` set). -/
def treeCode : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | n + 1 => if n % 2 = 0 then treeCode (n / 2)
      else Function.update (treeCode (n / 2)) (dyadicBlock (n / 2)) true
termination_by n => n
decreasing_by all_goals omega

lemma treeCode_zero : treeCode 0 = fun _ => false := by
  rw [treeCode]

lemma treeCode_odd (m : ℕ) : treeCode (2 * m + 1) = treeCode m := by
  rw [treeCode]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  simp [h1, h2]

lemma treeCode_even (m : ℕ) :
    treeCode (2 * m + 2) = Function.update (treeCode m) (dyadicBlock m) true := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, treeCode]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h1, h2]

lemma nat_cases_tree (n : ℕ) : n = 0 ∨ ∃ m, m < n ∧ (n = 2 * m + 1 ∨ n = 2 * m + 2) := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · rcases k with _ | k
    · left; omega
    · right; exact ⟨k, by omega, Or.inr (by omega)⟩
  · right; exact ⟨k, by omega, Or.inl hk⟩

lemma treeCode_of_le (n i : ℕ) (h : dyadicBlock n ≤ i) : treeCode n i = false := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases nat_cases_tree n with rfl | ⟨m, hm, rfl | rfl⟩
    · simp [treeCode_zero]
    · rw [treeCode_odd]
      rw [dyadicBlock_odd] at h
      exact ih m hm i (by omega)
    · rw [treeCode_even]
      rw [dyadicBlock_even] at h
      rw [Function.update_of_ne (by omega)]
      exact ih m hm i (by omega)


/-- The dyadic value `∑ cᵢ 2^{-(i+1)}` of a Cantor point. -/
noncomputable def cantorVal (c : ℕ → Bool) : ℝ :=
  ∑' i, (fun b : Bool => if b then (1 / 2 : ℝ) ^ (i + 1) else 0) (c i)

lemma summable_half_pow : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)

lemma cantorVal_term_norm_le (c : ℕ → Bool) (i : ℕ) :
    ‖(fun b : Bool => if b then (1 / 2 : ℝ) ^ (i + 1) else 0) (c i)‖ ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  cases c i <;> simp

lemma cantorVal_summable (c : ℕ → Bool) :
    Summable (fun i => (fun b : Bool => if b then (1 / 2 : ℝ) ^ (i + 1) else 0) (c i)) :=
  Summable.of_norm_bounded summable_half_pow (cantorVal_term_norm_le c)

lemma continuous_cantorVal : Continuous cantorVal :=
  continuous_tsum (fun i => (continuous_of_discreteTopology (f := fun b : Bool =>
      if b then (1 / 2 : ℝ) ^ (i + 1) else 0)).comp (continuous_apply i))
    summable_half_pow (fun i c => cantorVal_term_norm_le c i)

lemma cantorVal_nonneg (c : ℕ → Bool) : 0 ≤ cantorVal c :=
  tsum_nonneg (fun i => by cases c i <;> simp)

lemma cantorVal_le_one (c : ℕ → Bool) : cantorVal c ≤ 1 := by
  have h : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
    rw [show (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) = fun i => (1 / 2) * (1 / 2 : ℝ) ^ i by
      funext i; ring]
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  rw [← h]
  exact Summable.tsum_le_tsum (fun i => by cases c i <;> simp) (cantorVal_summable c)
    summable_half_pow

lemma cantorVal_false : cantorVal (fun _ => false) = 0 := by
  simp [cantorVal]

lemma cantorVal_update (c : ℕ → Bool) (k : ℕ) (hk : c k = false) :
    cantorVal (Function.update c k true) = cantorVal c + (1 / 2 : ℝ) ^ (k + 1) := by
  have hfun : (fun i => (fun b : Bool => if b then (1 / 2 : ℝ) ^ (i + 1) else 0)
      (Function.update c k true i)) =
      fun i => (fun b : Bool => if b then (1 / 2 : ℝ) ^ (i + 1) else 0) (c i) +
        (if i = k then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [hk]
    · simp [hi]
  unfold cantorVal
  rw [hfun, Summable.tsum_add (cantorVal_summable c) (summable_of_ne_finset_zero
    (s := {k}) (fun i hi => by simp at hi; simp [hi])), tsum_ite_eq]

lemma cantorVal_treeCode_le (n : ℕ) :
    cantorVal (treeCode n) + (1 / 2 : ℝ) ^ dyadicBlock n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases nat_cases_tree n with rfl | ⟨m, hm, rfl | rfl⟩
    · simp [treeCode_zero, cantorVal_false]
    · rw [treeCode_odd, dyadicBlock_odd]
      have := ih m hm
      have : (1 / 2 : ℝ) ^ (dyadicBlock m + 1) ≤ (1 / 2 : ℝ) ^ dyadicBlock m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    · rw [treeCode_even, dyadicBlock_even, cantorVal_update _ _ (treeCode_of_le m _ le_rfl)]
      have := ih m hm
      have : (1 / 2 : ℝ) ^ (dyadicBlock m + 1) + (1 / 2 : ℝ) ^ (dyadicBlock m + 1) =
          (1 / 2 : ℝ) ^ dyadicBlock m := by ring
      linarith

/-- On a finite node `m`, the right child sets the bit `dyadicBlock m`. -/
def rightBit (x : OnePoint ℕ) (i : ℕ) : Bool :=
  match x with
  | ∞ => false
  | OnePoint.some m => decide (i = dyadicBlock m)

lemma continuous_rightBit (i : ℕ) : Continuous (fun x => rightBit x i) := by
  rw [OnePoint.continuous_iff_from_nat]
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (i + 1) - 1)] with m hm
  have := dyadicBlock_ge_of_ge_two_pow_sub_one (i + 1) m hm
  simp only [rightBit, decide_eq_false_iff_not]
  omega

/-- The code of the right child. -/
def flipCode (x : OnePoint ℕ) (c : ℕ → Bool) : ℕ → Bool := fun i => c i || rightBit x i

lemma continuous_flipCode :
    Continuous (fun p : OnePoint ℕ × (ℕ → Bool) => flipCode p.1 p.2) := by
  apply continuous_pi
  intro i
  have h1 : Continuous fun p : OnePoint ℕ × (ℕ → Bool) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  have h2 : Continuous fun p : OnePoint ℕ × (ℕ → Bool) => rightBit p.1 i :=
    (continuous_rightBit i).comp continuous_fst
  have h3 : Continuous fun b : Bool × Bool => b.1 || b.2 := continuous_of_discreteTopology
  exact h3.comp (h1.prodMk h2)

lemma flipCode_coe (m : ℕ) (c : ℕ → Bool) :
    flipCode (m : OnePoint ℕ) c = Function.update c (dyadicBlock m) true := by
  funext i
  by_cases hi : i = dyadicBlock m
  · subst hi; simp [flipCode, rightBit]
  · simp [flipCode, rightBit, hi]

lemma flipCode_infty (c : ℕ → Bool) : flipCode ∞ c = c := by
  funext i
  simp [flipCode, rightBit]

/-- The underlying set of the tree: the closure of the graph of `treeCode`. -/
def treeSet : Set (OnePoint ℕ × (ℕ → Bool)) :=
  {p | ∀ n : ℕ, p.1 = (n : OnePoint ℕ) → p.2 = treeCode n}

lemma isClosed_treeSet : IsClosed treeSet := by
  have : treeSet = ⋂ n : ℕ, {p : OnePoint ℕ × (ℕ → Bool) | p.1 = (n : OnePoint ℕ) → p.2 = treeCode n} := by
    ext p; simp [treeSet]
  rw [this]
  refine isClosed_iInter fun n => isClosed_imp ?_ (isClosed_eq continuous_snd continuous_const)
  have h1 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    rw [show ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = (↑) '' ({n} : Set ℕ) by simp]
    exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
  exact h1.preimage continuous_fst

/-- The ambient light profinite space `ℕ∪∞ × Cantor`. -/
noncomputable abbrev natCantor : LightProfinite.{0} := LightProfinite.of (OnePoint ℕ × (ℕ → Bool))

/-- The binary tree with its ends, as a light profinite set. -/
noncomputable abbrev tree : LightProfinite.{0} :=
  LightCondAb.closedSubLightProfinite (X := natCantor) treeSet isClosed_treeSet

/-- The Cantor set of ends. -/
noncomputable abbrev cantor : LightProfinite.{0} := LightProfinite.of (ℕ → Bool)

/-- The point. -/
noncomputable abbrev ptLP : LightProfinite.{0} := LightProfinite.of PUnit.{1}

lemma mem_treeSet_iff (p : OnePoint ℕ × (ℕ → Bool)) :
    p ∈ treeSet ↔ ∀ n : ℕ, p.1 = (n : OnePoint ℕ) → p.2 = treeCode n := Iff.rfl

/-- Build a point of the tree. -/
def treeMk (p : OnePoint ℕ × (ℕ → Bool)) (hp : p ∈ treeSet) : tree := ⟨p, hp⟩

/-- The inclusion of the tree into `ℕ∪∞ × Cantor`. -/
noncomputable def treeι : tree ⟶ natCantor :=
  LightCondAb.closedSubLightProfiniteι (X := natCantor) treeSet isClosed_treeSet

lemma treeι_apply (p : tree) : treeι p = (p : treeSet).1 := rfl

lemma continuous_treeVal : Continuous (fun p : tree => ((p : treeSet).1 : OnePoint ℕ × (ℕ → Bool))) :=
  treeι.hom.hom.continuous

lemma mem_treeSet (p : tree) : (p : treeSet).1 ∈ treeSet := (p : treeSet).2

/-- The projection of the tree onto `ℕ∪∞`. -/
noncomputable def treeProj : tree ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun p => ((p : treeSet).1.1 : OnePoint ℕ), continuous_fst.comp continuous_treeVal⟩

lemma treeProj_apply (p : tree) : treeProj p = (p : treeSet).1.1 := rfl

/-- The ends of the tree. -/
noncomputable def cantorIncl : cantor ⟶ tree :=
  ConcreteCategory.ofHom ⟨fun c => (⟨((∞ : OnePoint ℕ), (c : ℕ → Bool)), fun n h =>
    absurd h (OnePoint.infty_ne_coe n)⟩ : treeSet),
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) _⟩

lemma cantorIncl_apply (c : cantor) :
    ((cantorIncl c : tree) : treeSet).1 = ((∞ : OnePoint ℕ), (c : ℕ → Bool)) := rfl

/-- The root of the tree. -/
noncomputable def treeRoot : ptLP ⟶ tree :=
  ConcreteCategory.ofHom ⟨fun _ => (⟨(((0 : ℕ) : OnePoint ℕ), treeCode 0), fun n h => by
    rw [OnePoint.coe_eq_coe.mp h]⟩ : treeSet), continuous_const⟩

lemma treeRoot_apply (x : ptLP) :
    ((treeRoot x : tree) : treeSet).1 = (((0 : ℕ) : OnePoint ℕ), treeCode 0) := rfl

lemma oddMap_coe' (m : ℕ) : LightProfinite.oddMap (m : OnePoint ℕ) = ((2 * m + 1 : ℕ) : OnePoint ℕ) :=
  rfl

lemma oddMap_infty' : LightProfinite.oddMap (∞ : OnePoint ℕ) = (∞ : OnePoint ℕ) := rfl

lemma evenMap_coe' (m : ℕ) : LightProfinite.evenMap (m : OnePoint ℕ) = ((2 * m + 2 : ℕ) : OnePoint ℕ) :=
  rfl

lemma evenMap_infty' : LightProfinite.evenMap (∞ : OnePoint ℕ) = (∞ : OnePoint ℕ) := rfl

lemma left_mem (p : OnePoint ℕ × (ℕ → Bool)) (hp : p ∈ treeSet) :
    (LightProfinite.oddMap p.1, p.2) ∈ treeSet := by
  obtain ⟨x, c⟩ := p
  intro n hn
  cases x using OnePoint.rec with
  | infty => exact absurd hn (OnePoint.infty_ne_coe n)
  | coe m =>
    change ((2 * m + 1 : ℕ) : OnePoint ℕ) = ↑n at hn
    rw [OnePoint.coe_eq_coe] at hn
    subst hn
    change c = _
    rw [treeCode_odd]
    exact hp m rfl

lemma right_mem (p : OnePoint ℕ × (ℕ → Bool)) (hp : p ∈ treeSet) :
    (LightProfinite.evenMap p.1, flipCode p.1 p.2) ∈ treeSet := by
  obtain ⟨x, c⟩ := p
  intro n hn
  cases x using OnePoint.rec with
  | infty => exact absurd hn (OnePoint.infty_ne_coe n)
  | coe m =>
    change ((2 * m + 2 : ℕ) : OnePoint ℕ) = ↑n at hn
    rw [OnePoint.coe_eq_coe] at hn
    subst hn
    change flipCode (m : OnePoint ℕ) c = _
    rw [treeCode_even, flipCode_coe, show c = treeCode m from hp m rfl]

/-- The left child map of the tree (identity on the ends). -/
noncomputable def treeLeft : tree ⟶ tree :=
  ConcreteCategory.ofHom ⟨fun p => (⟨_, left_mem _ (mem_treeSet p)⟩ : treeSet),
    Continuous.subtype_mk ((LightProfinite.oddMap.hom.hom.continuous.comp
      (continuous_fst.comp continuous_treeVal)).prodMk (continuous_snd.comp continuous_treeVal)) _⟩

/-- The right child map of the tree (identity on the ends). -/
noncomputable def treeRight : tree ⟶ tree :=
  ConcreteCategory.ofHom ⟨fun p => (⟨_, right_mem _ (mem_treeSet p)⟩ : treeSet),
    Continuous.subtype_mk ((LightProfinite.evenMap.hom.hom.continuous.comp
      (continuous_fst.comp continuous_treeVal)).prodMk (continuous_flipCode.comp continuous_treeVal)) _⟩

lemma treeLeft_apply (p : tree) : ((treeLeft p : tree) : treeSet).1 =
    (LightProfinite.oddMap (p : treeSet).1.1, (p : treeSet).1.2) := rfl

lemma treeRight_apply (p : tree) : ((treeRight p : tree) : treeSet).1 =
    (LightProfinite.evenMap (p : treeSet).1.1, flipCode (p : treeSet).1.1 (p : treeSet).1.2) := rfl

/-- The left endpoint of the dyadic interval of a tree point. -/
noncomputable def treeA (p : tree) : ℝ := cantorVal (p : treeSet).1.2

/-- The right endpoint of the dyadic interval of a tree point. -/
noncomputable def treeB (p : tree) : ℝ :=
  cantorVal (p : treeSet).1.2 + dyadicCoeffNinf ((p : treeSet).1.1 : ℕ∪{∞})

lemma continuous_treeA : Continuous treeA :=
  continuous_cantorVal.comp (continuous_snd.comp continuous_treeVal)

lemma continuous_treeB : Continuous treeB :=
  (continuous_cantorVal.comp (continuous_snd.comp continuous_treeVal)).add
    (dyadicCoeffNinf.continuous.comp (continuous_fst.comp continuous_treeVal))

lemma dyadicCoeffNinf_nonneg (x : ℕ∪{∞}) : 0 ≤ dyadicCoeffNinf x := by
  cases x using OnePoint.rec with
  | infty => exact le_of_eq rfl
  | coe n => exact dyadicCoeff_nonneg n

lemma treeA_mem (p : tree) : treeA p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cantorVal_nonneg _, cantorVal_le_one _⟩

lemma treeB_mem (p : tree) : treeB p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨x, c⟩, hp⟩ := p
  refine ⟨add_nonneg (cantorVal_nonneg _) (dyadicCoeffNinf_nonneg _), ?_⟩
  cases x using OnePoint.rec with
  | infty =>
    change cantorVal c + 0 ≤ 1
    simpa using cantorVal_le_one c
  | coe m =>
    change cantorVal c + dyadicCoeff m ≤ 1
    rw [show c = treeCode m from hp m rfl]
    exact cantorVal_treeCode_le m

lemma treeA_left (p : tree) : treeA (treeLeft p) = treeA p := rfl

lemma treeB_right (p : tree) : treeB (treeRight p) = treeB p := by
  obtain ⟨⟨x, c⟩, hp⟩ := p
  cases x using OnePoint.rec with
  | infty =>
    change cantorVal (flipCode ∞ c) + dyadicCoeffNinf (∞ : OnePoint ℕ) = cantorVal c + dyadicCoeffNinf (∞ : OnePoint ℕ)
    rw [flipCode_infty]
  | coe m =>
    change cantorVal (flipCode (m : OnePoint ℕ) c) + dyadicCoeff (2 * m + 2) = cantorVal c + dyadicCoeff m
    have hc : c = treeCode m := hp m rfl
    rw [flipCode_coe, cantorVal_update _ _ (by rw [hc]; exact treeCode_of_le m _ le_rfl)]
    simp only [dyadicCoeff, dyadicBlock_even]
    ring

lemma treeB_left (p : tree) : treeB (treeLeft p) = treeA (treeRight p) := by
  obtain ⟨⟨x, c⟩, hp⟩ := p
  cases x using OnePoint.rec with
  | infty =>
    change cantorVal c + 0 = cantorVal (flipCode ∞ c)
    rw [flipCode_infty, add_zero]
  | coe m =>
    change cantorVal c + dyadicCoeff (2 * m + 1) = cantorVal (flipCode (m : OnePoint ℕ) c)
    have hc : c = treeCode m := hp m rfl
    rw [flipCode_coe, cantorVal_update _ _ (by rw [hc]; exact treeCode_of_le m _ le_rfl)]
    simp only [dyadicCoeff, dyadicBlock_odd]

lemma treeA_cantorIncl (c : cantor) : treeA (cantorIncl c) = treeB (cantorIncl c) := by
  change cantorVal c = cantorVal c + 0
  rw [add_zero]

lemma treeA_root (x : ptLP) : treeA (treeRoot x) = 0 := by
  change cantorVal (treeCode 0) = 0
  rw [treeCode_zero, cantorVal_false]

lemma treeB_root (x : ptLP) : treeB (treeRoot x) = 1 := by
  change cantorVal (treeCode 0) + dyadicCoeff 0 = 1
  rw [treeCode_zero, cantorVal_false, dyadicCoeff_zero, zero_add]

lemma treeLeft_proj : treeLeft ≫ treeProj = treeProj ≫ LightProfinite.oddMap := rfl

lemma treeRight_proj : treeRight ≫ treeProj = treeProj ≫ LightProfinite.evenMap := rfl

lemma treeRoot_proj : treeRoot ≫ treeProj = natPoint 0 := rfl

lemma treeProj_surjective : Function.Surjective treeProj := by
  intro x
  cases x using OnePoint.rec with
  | infty => exact ⟨cantorIncl (fun _ => false), rfl⟩
  | coe n => exact ⟨(⟨((n : OnePoint ℕ), treeCode n), fun k h => by
      rw [OnePoint.coe_eq_coe.mp h]⟩ : treeSet), rfl⟩

lemma treeProj_eq (p p' : tree) (h : treeProj p = treeProj p') :
    p = p' ∨ treeProj p = (∞ : OnePoint ℕ) := by
  obtain ⟨⟨x, c⟩, hp⟩ := p
  obtain ⟨⟨x', c'⟩, hp'⟩ := p'
  change x = x' at h
  subst h
  cases x using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe m =>
    left
    have h1 : c = treeCode m := hp m rfl
    have h2 : c' = treeCode m := hp' m rfl
    subst h1 h2
    rfl

lemma treeProj_cantorIncl (c : cantor) : treeProj (cantorIncl c) = (∞ : OnePoint ℕ) := rfl

lemma eq_cantorIncl_of_proj (p : tree) (h : treeProj p = (∞ : OnePoint ℕ)) :
    p = cantorIncl ((p : treeSet).1.2 : ℕ → Bool) := by
  obtain ⟨⟨x, c⟩, hp⟩ := p
  change x = ∞ at h
  subst h
  rfl

end Submission.Obl.dsol_m_cube_projection_isIso
