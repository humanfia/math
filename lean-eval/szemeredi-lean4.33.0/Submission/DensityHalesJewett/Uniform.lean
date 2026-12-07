import Submission.DensityHalesJewett.Multidimensional

open Combinatorics

namespace Submission.Helpers

def wordDensity (k n : ℕ) (words : Finset (Fin n → Fin k)) : ℚ :=
  (words.card : ℚ) / (k ^ n : ℚ)

lemma exists_average_add_lt {X : Type*} [Fintype X] [DecidableEq X]
    (values : X → ℚ) (baseline current ε : ℚ) (bad : X)
    (hcard : 1 < Fintype.card X)
    (haverage : ∑ point, values point = (Fintype.card X : ℚ) * current)
    (hbaseline : baseline ≤ current)
    (hbad : values bad < baseline - ε) :
    ∃ good, current + ε / (Fintype.card X - 1 : ℕ) < values good := by
  by_contra hgood
  push Not at hgood
  let gain := ε / (Fintype.card X - 1 : ℕ)
  let upper : X → ℚ := fun point =>
    if point = bad then current - ε else current + gain
  have hle : ∀ point ∈ (Finset.univ : Finset X), values point ≤ upper point := by
    intro point _
    by_cases hpoint : point = bad
    · subst point
      simp only [upper, if_pos]
      exact hbad.le.trans (sub_le_sub_right hbaseline ε)
    · simpa only [upper, hpoint, if_false, gain] using hgood point
  have hlt : ∃ point ∈ (Finset.univ : Finset X), values point < upper point := by
    refine ⟨bad, Finset.mem_univ _, ?_⟩
    simpa only [upper, if_pos] using hbad.trans_le
      (sub_le_sub_right hbaseline ε)
  have hsumlt := Finset.sum_lt_sum hle hlt
  have hsumUpper :
      ∑ point : X, upper point =
        (current - ε) + (Fintype.card X - 1 : ℕ) * (current + gain) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset X) upper (Finset.mem_univ bad)]
    simp only [upper, if_pos]
    congr 1
    calc
      ∑ point ∈ (Finset.univ.erase bad), upper point =
          ∑ _point ∈ (Finset.univ.erase bad), (current + gain) := by
            apply Finset.sum_congr rfl
            intro point hpoint
            simp only [upper, if_neg (Finset.ne_of_mem_erase hpoint)]
      _ = (Fintype.card X - 1 : ℕ) * (current + gain) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ bad)]
        simp
  have hden : ((Fintype.card X - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hcard).ne'
  have hcast : ((Fintype.card X - 1 : ℕ) : ℚ) = (Fintype.card X : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card X)]
    norm_num
  have hupper :
      (current - ε) + (Fintype.card X - 1 : ℕ) * (current + gain) =
        (Fintype.card X : ℚ) * current := by
    dsimp [gain]
    calc
      (current - ε) + (Fintype.card X - 1 : ℕ) *
            (current + ε / (Fintype.card X - 1 : ℕ)) =
          current - ε + (Fintype.card X - 1 : ℕ) * current + ε := by
            field_simp [hden]
            ring
      _ = ((Fintype.card X - 1 : ℕ) : ℚ) * current + current := by ring
      _ = (Fintype.card X : ℚ) * current := by rw [hcast]; ring
  rw [haverage, hsumUpper, hupper] at hsumlt
  exact hsumlt.false

lemma exists_mem_of_average_and_large_subset
    {X : Type*} [Fintype X] [DecidableEq X]
    (rich : Finset X) (values : X → ℚ)
    (scale : ℕ) (baseline error gain loss : ℚ)
    (hcardPos : 0 < Fintype.card X)
    (hcard : Fintype.card X ≤ scale * rich.card)
    (haverage : (Fintype.card X : ℚ) * (baseline - error) ≤ ∑ point, values point)
    (hupper : ∀ point, values point ≤ baseline + gain)
    (hsumNonneg : 0 ≤ error + gain)
    (hbudget : (scale : ℚ) * (error + gain) ≤ loss + gain) :
    ∃ point ∈ rich, baseline - loss ≤ values point := by
  have hrichCard : 0 < rich.card := by
    by_contra hrich
    have hrichZero : rich.card = 0 := Nat.eq_zero_of_not_pos hrich
    rw [hrichZero, mul_zero] at hcard
    omega
  by_contra hexists
  push Not at hexists
  let upper : X → ℚ := fun point =>
    if point ∈ rich then baseline - loss else baseline + gain
  have hpoint : ∀ point ∈ (Finset.univ : Finset X), values point ≤ upper point := by
    intro point _
    by_cases hrich : point ∈ rich
    · simpa only [upper, hrich, if_true] using (hexists point hrich).le
    · simpa only [upper, hrich, if_false] using hupper point
  obtain ⟨richPoint, hrichPoint⟩ := Finset.card_pos.mp hrichCard
  have hstrict : ∃ point ∈ (Finset.univ : Finset X), values point < upper point := by
    refine ⟨richPoint, Finset.mem_univ _, ?_⟩
    simpa only [upper, hrichPoint, if_true] using hexists richPoint hrichPoint
  have hsumlt := Finset.sum_lt_sum hpoint hstrict
  have hrichLe : rich.card ≤ Fintype.card X := Finset.card_le_univ rich
  have hsub : ((Fintype.card X - rich.card : ℕ) : ℚ) =
      (Fintype.card X : ℚ) - (rich.card : ℚ) := by
    rw [Nat.cast_sub hrichLe]
  have hsumUpper :
      ∑ point : X, upper point =
        (rich.card : ℚ) * (baseline - loss) +
          (Fintype.card X - rich.card : ℕ) * (baseline + gain) := by
    have hcomplementCard :
        ((Finset.univ : Finset X) \ rich).card = Fintype.card X - rich.card := by
      rw [Finset.card_sdiff]
      simp
    simp only [upper]
    rw [Finset.sum_ite]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_not, hcomplementCard, Finset.sum_const, nsmul_eq_mul]
  have hgap :
      (rich.card : ℚ) * (loss + gain) <
        (Fintype.card X : ℚ) * (error + gain) := by
    have havglt := haverage.trans_lt hsumlt
    rw [hsumUpper] at havglt
    rw [hsub] at havglt
    nlinarith
  have hcardRat : (Fintype.card X : ℚ) ≤ scale * rich.card := by
    exact_mod_cast hcard
  have hcardMul :
      (Fintype.card X : ℚ) * (error + gain) ≤
        ((scale : ℚ) * rich.card) * (error + gain) :=
    mul_le_mul_of_nonneg_right hcardRat hsumNonneg
  have hbudgetMul :
      ((scale : ℚ) * rich.card) * (error + gain) ≤
        (rich.card : ℚ) * (loss + gain) := by
    calc
      ((scale : ℚ) * rich.card) * (error + gain) =
          (rich.card : ℚ) * ((scale : ℚ) * (error + gain)) := by ring
      _ ≤ (rich.card : ℚ) * (loss + gain) := by
        gcongr
  exact (hgap.trans_le (hcardMul.trans hbudgetMul)).false

lemma sum_wordDensity_wordSuffixFiber (k m n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k)) :
    ∑ head : Fin m → Fin k,
        wordDensity k n (wordSuffixFiber k m n words head) =
      (k ^ m : ℚ) * wordDensity k (m + n) words := by
  have hsum :
      ∑ head : Fin m → Fin k,
          ((wordSuffixFiber k m n words head).card : ℚ) = words.card := by
    exact_mod_cast (card_eq_sum_card_wordSuffixFiber k m n words).symm
  unfold wordDensity
  rw [← Finset.sum_div, hsum, pow_add]
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  field_simp

lemma le_wordDensity_of_forall_le_wordDensity_suffixFiber
    (k m n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k)) (baseline : ℚ)
    (hfiber : ∀ head,
      baseline ≤ wordDensity k n (wordSuffixFiber k m n words head)) :
    baseline ≤ wordDensity k (m + n) words := by
  have hsum :
      ∑ _head : Fin m → Fin k, baseline ≤
        ∑ head : Fin m → Fin k,
          wordDensity k n (wordSuffixFiber k m n words head) := by
    exact Finset.sum_le_sum fun head _ => hfiber head
  rw [sum_wordDensity_wordSuffixFiber k m n hk words] at hsum
  have hpower : (0 : ℚ) < k ^ m := by positivity
  have hsum' : (k ^ m : ℚ) * baseline ≤
      (k ^ m : ℚ) * wordDensity k (m + n) words := by
    simpa [Fintype.card_fun] using hsum
  exact le_of_mul_le_mul_left hsum' hpower

@[reducible] def uniformBlockDimension (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => r + uniformBlockDimension r fuel

@[simp] lemma uniformBlockDimension_zero (r : ℕ) :
    uniformBlockDimension r 0 = 0 := rfl

@[simp] lemma uniformBlockDimension_succ (r fuel : ℕ) :
    uniformBlockDimension r (fuel + 1) = r + uniformBlockDimension r fuel := rfl

@[reducible] def uniformTailDimension (r base : ℕ) : ℕ → ℕ
  | 0 => base
  | fuel + 1 => r + uniformTailDimension r base fuel

@[simp] lemma uniformTailDimension_zero (r base : ℕ) :
    uniformTailDimension r base 0 = base := rfl

@[simp] lemma uniformTailDimension_succ (r base fuel : ℕ) :
    uniformTailDimension r base (fuel + 1) =
      r + uniformTailDimension r base fuel := rfl

noncomputable def freePrefixSubspace {k r n : ℕ} (tail : Fin n → Fin k) :
    Subspace (Fin r) (Fin k) (Fin (r + n)) where
  idxFun := Fin.addCases (fun parameter => Sum.inr parameter)
    (fun coordinate => Sum.inl (tail coordinate))
  proper parameter := ⟨Fin.castAdd n parameter, by simp⟩

@[simp] lemma freePrefixSubspace_apply {k r n : ℕ}
    (tail : Fin n → Fin k) (parameters : Fin r → Fin k) :
    freePrefixSubspace tail parameters =
      (wordBlockEquiv k r n).symm (parameters, tail) := by
  apply (wordBlockEquiv k r n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> funext coordinate
  · simp [freePrefixSubspace, Subspace.coe_apply]
  · simp [freePrefixSubspace, Subspace.coe_apply]

structure SubspaceCylinder (η α ι σ : Type*) where
  idxFun : ι → Sum α (Sum η σ)
  parameterProper : ∀ parameter, ∃ coordinate,
    idxFun coordinate = Sum.inr (Sum.inl parameter)
  tailProper : ∀ tail, ∃ coordinate,
    idxFun coordinate = Sum.inr (Sum.inr tail)

namespace SubspaceCylinder

noncomputable def toSubspace {η α ι σ : Type*}
    (cylinder : SubspaceCylinder η α ι σ)
    (tail : σ → α) : Subspace η α ι where
  idxFun coordinate :=
    match cylinder.idxFun coordinate with
    | Sum.inl value => Sum.inl value
    | Sum.inr (Sum.inl parameter) => Sum.inr parameter
    | Sum.inr (Sum.inr suffix) => Sum.inl (tail suffix)
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := cylinder.parameterProper parameter
    exact ⟨coordinate, by simp [hcoordinate]⟩

noncomputable def freePrefix (k r n : ℕ) :
    SubspaceCylinder (Fin r) (Fin k) (Fin (r + n)) (Fin n) where
  idxFun := Fin.addCases (fun parameter => Sum.inr (Sum.inl parameter))
    (fun tail => Sum.inr (Sum.inr tail))
  parameterProper parameter := ⟨Fin.castAdd n parameter, by simp⟩
  tailProper tail := ⟨Fin.natAdd r tail, by simp⟩

@[simp] lemma freePrefix_toSubspace (k r n : ℕ) (tail : Fin n → Fin k) :
    (freePrefix k r n).toSubspace tail = freePrefixSubspace tail := by
  apply Subspace.ext
  funext coordinate
  refine Fin.addCases ?_ ?_ coordinate <;>
    intro index <;> simp [freePrefix, toSubspace, freePrefixSubspace]

noncomputable def fixedPrefix {k r n s : ℕ} (head : Fin r → Fin k)
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s)) :
    SubspaceCylinder (Fin r) (Fin k) (Fin (r + n)) (Fin s) where
  idxFun := Fin.addCases (fun coordinate => Sum.inl (head coordinate)) cylinder.idxFun
  parameterProper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := cylinder.parameterProper parameter
    exact ⟨Fin.natAdd r coordinate, by simp [hcoordinate]⟩
  tailProper tail := by
    obtain ⟨coordinate, hcoordinate⟩ := cylinder.tailProper tail
    exact ⟨Fin.natAdd r coordinate, by simp [hcoordinate]⟩

@[simp] lemma fixedPrefix_toSubspace {k r n s : ℕ} (head : Fin r → Fin k)
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s))
    (tail : Fin s → Fin k) :
    (fixedPrefix head cylinder).toSubspace tail =
      fixedPrefixSubspace head (cylinder.toSubspace tail) := by
  apply Subspace.ext
  funext coordinate
  refine Fin.addCases ?_ ?_ coordinate <;>
    intro index <;> simp [fixedPrefix, toSubspace, fixedPrefixSubspace]

noncomputable def jointSubspace {k r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s)) :
    Subspace (Fin (r + s)) (Fin k) (Fin n) where
  idxFun coordinate :=
    match cylinder.idxFun coordinate with
    | Sum.inl value => Sum.inl value
    | Sum.inr (Sum.inl parameter) => Sum.inr (Fin.castAdd s parameter)
    | Sum.inr (Sum.inr tail) => Sum.inr (Fin.natAdd r tail)
  proper combined := by
    refine Fin.addCases (motive := fun combined => ∃ coordinate,
      (match cylinder.idxFun coordinate with
        | Sum.inl value => Sum.inl value
        | Sum.inr (Sum.inl parameter) => Sum.inr (Fin.castAdd s parameter)
        | Sum.inr (Sum.inr tail) => Sum.inr (Fin.natAdd r tail)) = Sum.inr combined)
      ?_ ?_ combined
    · intro parameter
      obtain ⟨coordinate, hcoordinate⟩ := cylinder.parameterProper parameter
      exact ⟨coordinate, by simp [hcoordinate]⟩
    · intro tail
      obtain ⟨coordinate, hcoordinate⟩ := cylinder.tailProper tail
      exact ⟨coordinate, by simp [hcoordinate]⟩

@[simp] lemma jointSubspace_apply {k r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s))
    (parameters : Fin r → Fin k) (tail : Fin s → Fin k) :
    jointSubspace cylinder ((wordBlockEquiv k r s).symm (parameters, tail)) =
      cylinder.toSubspace tail parameters := by
  funext coordinate
  cases hcoordinate : cylinder.idxFun coordinate with
  | inl value =>
      simp [jointSubspace, toSubspace, Subspace.coe_apply, hcoordinate]
  | inr nested =>
      rcases nested with parameter | suffix
      · simp [jointSubspace, toSubspace, Subspace.coe_apply, hcoordinate]
      · simp [jointSubspace, toSubspace, Subspace.coe_apply, hcoordinate]

noncomputable def composeParameters {η' η α ι σ : Type*}
    (cylinder : SubspaceCylinder η α ι σ)
    (subspace : Subspace η' α η) : SubspaceCylinder η' α ι σ where
  idxFun coordinate :=
    match cylinder.idxFun coordinate with
    | Sum.inl value => Sum.inl value
    | Sum.inr (Sum.inl parameter) =>
        match subspace.idxFun parameter with
        | Sum.inl value => Sum.inl value
        | Sum.inr parameter' => Sum.inr (Sum.inl parameter')
    | Sum.inr (Sum.inr tail) => Sum.inr (Sum.inr tail)
  parameterProper parameter' := by
    obtain ⟨parameter, hparameter⟩ := subspace.proper parameter'
    obtain ⟨coordinate, hcoordinate⟩ := cylinder.parameterProper parameter
    exact ⟨coordinate, by simp [hcoordinate, hparameter]⟩
  tailProper tail := by
    obtain ⟨coordinate, hcoordinate⟩ := cylinder.tailProper tail
    exact ⟨coordinate, by simp [hcoordinate]⟩

@[simp] lemma composeParameters_toSubspace {η' η α ι σ : Type*}
    (cylinder : SubspaceCylinder η α ι σ)
    (subspace : Subspace η' α η) (tail : σ → α) :
    (composeParameters cylinder subspace).toSubspace tail =
      composeSubspace (cylinder.toSubspace tail) subspace := by
  apply Subspace.ext
  funext coordinate
  cases hcoordinate : cylinder.idxFun coordinate with
  | inl value =>
      simp [composeParameters, toSubspace, composeSubspace, hcoordinate]
  | inr nested =>
      rcases nested with parameter | suffix
      · cases hparameter : subspace.idxFun parameter <;>
          simp [composeParameters, toSubspace, composeSubspace, hcoordinate, hparameter]
      · simp [composeParameters, toSubspace, composeSubspace, hcoordinate]

end SubspaceCylinder

noncomputable def cylinderSection {k r n s : ℕ}
    (cylinder : (Fin s → Fin k) → Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) (parameters : Fin r → Fin k) :
    Finset (Fin s → Fin k) :=
  Finset.univ.filter fun tail => cylinder tail parameters ∈ words

@[simp] lemma mem_cylinderSection {k r n s : ℕ}
    {cylinder : (Fin s → Fin k) → Subspace (Fin r) (Fin k) (Fin n)}
    {words : Finset (Fin n → Fin k)} {parameters : Fin r → Fin k}
    {tail : Fin s → Fin k} :
    tail ∈ cylinderSection cylinder words parameters ↔
      cylinder tail parameters ∈ words := by
  simp [cylinderSection]

noncomputable def cylinderWords {k r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s))
    (words : Finset (Fin n → Fin k)) : Finset (Fin (r + s) → Fin k) :=
  subspacePullback cylinder.jointSubspace words

@[simp] lemma mem_cylinderWords {k r n s : ℕ}
    {cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s)}
    {words : Finset (Fin n → Fin k)} {parameters : Fin r → Fin k}
    {tail : Fin s → Fin k} :
    (wordBlockEquiv k r s).symm (parameters, tail) ∈ cylinderWords cylinder words ↔
      cylinder.toSubspace tail parameters ∈ words := by
  simp [cylinderWords]

@[simp] lemma wordSuffixFiber_cylinderWords {k r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s))
    (words : Finset (Fin n → Fin k)) (parameters : Fin r → Fin k) :
    wordSuffixFiber k r s (cylinderWords cylinder words) parameters =
      cylinderSection cylinder.toSubspace words parameters := by
  ext tail
  simp

lemma lineFree_cylinderWords {k r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin n) (Fin s))
    (words : Finset (Fin n → Fin k)) (hfree : LineFree words) :
    LineFree (cylinderWords cylinder words) := by
  exact lineFree_subspacePullback cylinder.jointSubspace words hfree

@[simp] lemma cylinderSection_freePrefixSubspace {k r n : ℕ}
    (words : Finset (Fin (r + n) → Fin k)) (parameters : Fin r → Fin k) :
    cylinderSection (fun tail : Fin n → Fin k => freePrefixSubspace tail)
        words parameters =
      wordSuffixFiber k r n words parameters := by
  ext tail
  simp [freePrefixSubspace_apply]

lemma wordDensity_le_one (k n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin n → Fin k)) : wordDensity k n words ≤ 1 := by
  unfold wordDensity
  rw [div_le_one (by positivity)]
  exact_mod_cast (by simpa [Fintype.card_fun] using Finset.card_le_univ words)

lemma reciprocal_le_wordDensity_iff (k n q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (words : Finset (Fin n → Fin k)) :
    (1 : ℚ) / (q : ℚ) ≤ wordDensity k n words ↔
      k ^ n ≤ q * words.card := by
  have hk0 : (k ^ n : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  unfold wordDensity
  constructor <;> intro h
  · have h' : (k ^ n : ℚ) ≤ q * words.card := by
      field_simp at h
      exact h
    exact_mod_cast h'
  · have h' : (k ^ n : ℚ) ≤ q * words.card := by exact_mod_cast h
    field_simp
    exact h'

theorem exists_uniformBlockCylinder_aux (k r base fuel step : ℕ)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (baseline ε : ℚ) (hε : 0 < ε)
    (words : Finset (Fin (r + uniformTailDimension r base fuel) → Fin k))
    (hdensity : baseline + (step : ℚ) *
        (ε / (k ^ r - 1 : ℕ)) ≤
      wordDensity k (r + uniformTailDimension r base fuel) words)
    (hstop : 1 < baseline + (step + fuel + 1 : ℕ) *
      (ε / (k ^ r - 1 : ℕ))) :
    ∃ s : ℕ,
      ∃ cylinder : SubspaceCylinder (Fin r) (Fin k)
          (Fin (r + uniformTailDimension r base fuel)) (Fin s),
        ∀ parameters,
          baseline - ε ≤
            wordDensity k s
              (cylinderSection cylinder.toSubspace words parameters) := by
  let gain : ℚ := ε / (k ^ r - 1 : ℕ)
  have hpower : 1 < k ^ r := Nat.one_lt_pow (by omega) (by omega)
  have hcard : 1 < Fintype.card (Fin r → Fin k) := by
    simpa [Fintype.card_fun] using hpower
  have hgain : 0 < gain := by
    dsimp [gain]
    exact div_pos hε (by exact_mod_cast Nat.sub_pos_of_lt hpower)
  induction fuel generalizing step with
  | zero =>
      let tailDimension := uniformTailDimension r base 0
      let values : (Fin r → Fin k) → ℚ := fun head =>
        wordDensity k tailDimension
          (wordSuffixFiber k r tailDimension words head)
      let current := wordDensity k (r + tailDimension) words
      have hcurrent : baseline ≤ current := by
        calc
          baseline ≤ baseline + (step : ℚ) * gain :=
            le_add_of_nonneg_right (mul_nonneg (by positivity) hgain.le)
          _ ≤ current := by simpa only [gain, current,
            uniformTailDimension_zero] using hdensity
      by_cases huniform : ∀ head, baseline - ε ≤ values head
      · refine ⟨tailDimension, SubspaceCylinder.freePrefix k r tailDimension,
          fun parameters => ?_⟩
        rw [show cylinderSection
              (SubspaceCylinder.freePrefix k r tailDimension).toSubspace
              words parameters =
            cylinderSection (fun tail => freePrefixSubspace tail) words parameters by
              ext tail
              rw [mem_cylinderSection, mem_cylinderSection,
                SubspaceCylinder.freePrefix_toSubspace]]
        rw [cylinderSection_freePrefixSubspace]
        exact huniform parameters
      · push Not at huniform
        obtain ⟨bad, hbad⟩ := huniform
        have haverage : ∑ head, values head =
            (Fintype.card (Fin r → Fin k) : ℚ) * current := by
          simpa only [values, current, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_pow] using
            sum_wordDensity_wordSuffixFiber k r tailDimension (by omega) words
        obtain ⟨good, hgood⟩ :=
          exists_average_add_lt values baseline current ε bad hcard haverage hcurrent hbad
        have hhigh : baseline + ((step + 1 : ℕ) : ℚ) * gain <
            wordDensity k tailDimension
              (wordSuffixFiber k r tailDimension words good) := by
          calc
            baseline + ((step + 1 : ℕ) : ℚ) * gain =
                baseline + (step : ℚ) * gain + gain := by push_cast; ring
            _ ≤ current + gain := by
              simpa only [gain, current, add_comm, add_left_comm, add_assoc] using
                add_le_add_right hdensity gain
            _ < wordDensity k tailDimension
                (wordSuffixFiber k r tailDimension words good) := by
              simpa only [gain, Fintype.card_fun, Fintype.card_fin] using hgood
        have hover : 1 < wordDensity k tailDimension
            (wordSuffixFiber k r tailDimension words good) := by
          apply hstop.trans_le
          exact hhigh.le
        exact False.elim
          (hover.trans_le (wordDensity_le_one k tailDimension (by omega) _)).false
  | succ fuel ih =>
      let tailDimension := uniformTailDimension r base (fuel + 1)
      let values : (Fin r → Fin k) → ℚ := fun head =>
        wordDensity k tailDimension
          (wordSuffixFiber k r tailDimension words head)
      let current := wordDensity k (r + tailDimension) words
      have hcurrent : baseline ≤ current := by
        calc
          baseline ≤ baseline + (step : ℚ) * gain :=
            le_add_of_nonneg_right (mul_nonneg (by positivity) hgain.le)
          _ ≤ current := by simpa only [gain, current, tailDimension,
            uniformTailDimension_succ] using hdensity
      by_cases huniform : ∀ head, baseline - ε ≤ values head
      · refine ⟨tailDimension, SubspaceCylinder.freePrefix k r tailDimension,
          fun parameters => ?_⟩
        rw [show cylinderSection
              (SubspaceCylinder.freePrefix k r tailDimension).toSubspace
                words parameters =
            cylinderSection (fun tail => freePrefixSubspace tail) words parameters by
              ext tail
              rw [mem_cylinderSection, mem_cylinderSection,
                SubspaceCylinder.freePrefix_toSubspace]]
        rw [cylinderSection_freePrefixSubspace]
        exact huniform parameters
      · push Not at huniform
        obtain ⟨bad, hbad⟩ := huniform
        have haverage : ∑ head, values head =
            (Fintype.card (Fin r → Fin k) : ℚ) * current := by
          simpa only [values, current, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_pow] using
            sum_wordDensity_wordSuffixFiber k r tailDimension (by omega) words
        obtain ⟨good, hgood⟩ :=
          exists_average_add_lt values baseline current ε bad hcard haverage hcurrent hbad
        let nextWords := wordSuffixFiber k r tailDimension words good
        have hnextDensity : baseline + ((step + 1 : ℕ) : ℚ) * gain ≤
            wordDensity k tailDimension nextWords := by
          calc
            baseline + ((step + 1 : ℕ) : ℚ) * gain =
                baseline + (step : ℚ) * gain + gain := by push_cast; ring
            _ ≤ current + gain := by
              simpa only [gain, current, tailDimension, add_comm, add_left_comm,
                add_assoc] using add_le_add_right hdensity gain
            _ ≤ wordDensity k tailDimension nextWords := by
              simpa only [gain, values, current, nextWords, Fintype.card_fun,
                Fintype.card_fin] using hgood.le
        have hnextStop : 1 < baseline + (step + 1 + fuel + 1 : ℕ) * gain := by
          dsimp [gain]
          simpa only [show step + 1 + fuel + 1 = step + (fuel + 1) + 1 by omega] using
            hstop
        obtain ⟨s, cylinder, hcylinder⟩ :=
          ih (step + 1) nextWords hnextDensity hnextStop
        refine ⟨s, SubspaceCylinder.fixedPrefix good cylinder, fun parameters => ?_⟩
        rw [show cylinderSection (SubspaceCylinder.fixedPrefix good cylinder).toSubspace
              words parameters =
            cylinderSection
              (fun tail => fixedPrefixSubspace good (cylinder.toSubspace tail))
                words parameters by
              ext tail
              rw [mem_cylinderSection, mem_cylinderSection,
                SubspaceCylinder.fixedPrefix_toSubspace]]
        rw [show cylinderSection
            (fun tail => fixedPrefixSubspace good (cylinder.toSubspace tail))
              words parameters =
          cylinderSection cylinder.toSubspace nextWords parameters by
            ext tail
            simp [nextWords, fixedPrefixSubspace_apply, tailDimension]]
        exact hcylinder parameters

theorem elementaryUniformDenseContinuationsWithTail (k r : ℕ)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (ε : ℚ) (hε : 0 < ε) :
    ∃ fuel : ℕ, ∀ base : ℕ,
      ∀ words : Finset
          (Fin (r + uniformTailDimension r base fuel) → Fin k),
        ∃ s : ℕ,
          ∃ cylinder : SubspaceCylinder (Fin r) (Fin k)
              (Fin (r + uniformTailDimension r base fuel)) (Fin s),
            ∀ parameters,
              wordDensity k (r + uniformTailDimension r base fuel) words - ε ≤
                wordDensity k s
                  (cylinderSection cylinder.toSubspace words parameters) := by
  let gain : ℚ := ε / (k ^ r - 1 : ℕ)
  have hpower : 1 < k ^ r := Nat.one_lt_pow (by omega) (by omega)
  have hgain : 0 < gain := by
    dsimp [gain]
    exact div_pos hε (by exact_mod_cast Nat.sub_pos_of_lt hpower)
  obtain ⟨fuel, hfuel⟩ := exists_nat_gt ((1 : ℚ) / gain)
  refine ⟨fuel, fun base words => ?_⟩
  let N := r + uniformTailDimension r base fuel
  let baseline := wordDensity k N words
  have hbaseline : 0 ≤ baseline := by
    dsimp [baseline, wordDensity]
    positivity
  have hmul : 1 < (fuel : ℚ) * gain := by
    exact (div_lt_iff₀ hgain).mp hfuel
  have hstop : 1 < baseline + (0 + fuel + 1 : ℕ) * gain := by
    calc
      1 < (fuel : ℚ) * gain := hmul
      _ ≤ ((fuel + 1 : ℕ) : ℚ) * gain := by
        gcongr
        norm_num
      _ ≤ baseline + ((fuel + 1 : ℕ) : ℚ) * gain := le_add_of_nonneg_left hbaseline
      _ = baseline + ((0 + fuel + 1 : ℕ) : ℚ) * gain := by simp
  apply exists_uniformBlockCylinder_aux k r base fuel 0 hk hr baseline ε hε words
  · simp [baseline, N]
  · simpa only [gain] using hstop

theorem elementaryUniformDenseContinuations (k r : ℕ)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ words : Finset (Fin N → Fin k),
      ∃ s : ℕ,
        ∃ cylinder : SubspaceCylinder (Fin r) (Fin k) (Fin N) (Fin s),
          ∀ parameters,
            wordDensity k N words - ε ≤
              wordDensity k s
                (cylinderSection cylinder.toSubspace words parameters) := by
  obtain ⟨fuel, hfuel⟩ :=
    elementaryUniformDenseContinuationsWithTail k r hk hr ε hε
  exact ⟨r + uniformTailDimension r 0 fuel, hfuel 0⟩

noncomputable def uniformWordHeads (k m n q : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) : Finset (Fin m → Fin k) :=
  Finset.univ.filter fun head =>
    q * words.card ≤
      k ^ m * q * (wordSuffixFiber k m n words head).card + k ^ (m + n)

@[simp] lemma mem_uniformWordHeads {k m n q : ℕ}
    {words : Finset (Fin (m + n) → Fin k)} {head : Fin m → Fin k} :
    head ∈ uniformWordHeads k m n q words ↔
      q * words.card ≤
        k ^ m * q * (wordSuffixFiber k m n words head).card + k ^ (m + n) := by
  simp [uniformWordHeads]

lemma card_le_two_mul_card_uniformWordHeads (k m n q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (words : Finset (Fin (m + n) → Fin k)) :
    k ^ m ≤ 2 * q * (uniformWordHeads k m n q words).card := by
  let heads := uniformWordHeads k m n q words
  let prefixCount := k ^ m
  let suffixCount := k ^ n
  have hpoint : ∀ head ∈ (Finset.univ : Finset (Fin m → Fin k)),
      prefixCount * q * (wordSuffixFiber k m n words head).card +
          prefixCount * suffixCount ≤
        q * words.card + if head ∈ heads
          then prefixCount * (q + 1) * suffixCount else 0 := by
    intro head _
    by_cases hhead : head ∈ heads
    · have hfiber := Finset.card_le_univ (wordSuffixFiber k m n words head)
      simp only [hhead, if_true]
      have hfiber' : (wordSuffixFiber k m n words head).card ≤ suffixCount := by
        simpa [suffixCount, Fintype.card_fun] using hfiber
      calc
        prefixCount * q * (wordSuffixFiber k m n words head).card +
              prefixCount * suffixCount ≤
            prefixCount * q * suffixCount + prefixCount * suffixCount :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (prefixCount * q) hfiber') _
        _ = prefixCount * (q + 1) * suffixCount := by ring
        _ ≤ q * words.card + prefixCount * (q + 1) * suffixCount := Nat.le_add_left _ _
    · have hbad : prefixCount * q * (wordSuffixFiber k m n words head).card +
          prefixCount * suffixCount < q * words.card := by
        simpa only [heads, mem_uniformWordHeads, not_le, pow_add,
          prefixCount, suffixCount] using hhead
      simp only [hhead, if_false, add_zero]
      exact hbad.le
  have hsum := Finset.sum_le_sum hpoint
  have hsum' :
      prefixCount * q * words.card + prefixCount * (prefixCount * suffixCount) ≤
        prefixCount * (q * words.card) +
          heads.card * (prefixCount * (q + 1) * suffixCount) := by
    calc
      prefixCount * q * words.card + prefixCount * (prefixCount * suffixCount) =
          ∑ head : Fin m → Fin k,
            (prefixCount * q * (wordSuffixFiber k m n words head).card +
              prefixCount * suffixCount) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ← card_eq_sum_card_wordSuffixFiber]
        simp [prefixCount]
      _ ≤ ∑ head : Fin m → Fin k,
          (q * words.card + if head ∈ heads
            then prefixCount * (q + 1) * suffixCount else 0) := hsum
      _ = prefixCount * (q * words.card) +
          heads.card * (prefixCount * (q + 1) * suffixCount) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        have hfilter : (Finset.univ.filter fun head : Fin m → Fin k => head ∈ heads) =
            heads := by ext; simp
        rw [hfilter]
        simp [prefixCount]
  have hcancel : prefixCount * (prefixCount * suffixCount) ≤
      heads.card * (prefixCount * (q + 1) * suffixCount) := by
    have hsum'' : prefixCount * (q * words.card) + prefixCount * (prefixCount * suffixCount) ≤
        prefixCount * (q * words.card) +
          heads.card * (prefixCount * (q + 1) * suffixCount) := by
      simpa [mul_assoc] using hsum'
    exact Nat.le_of_add_le_add_left hsum''
  have hp : 0 < prefixCount := pow_pos hk m
  have hs : 0 < suffixCount := pow_pos hk n
  have hsmall : prefixCount ≤ heads.card * (q + 1) := by
    apply Nat.le_of_mul_le_mul_left (c := prefixCount * suffixCount)
    · simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel
    · exact Nat.mul_pos hp hs
  have hq' : q + 1 ≤ 2 * q := by omega
  calc
    k ^ m = prefixCount := rfl
    _ ≤ heads.card * (q + 1) := hsmall
    _ ≤ heads.card * (2 * q) := Nat.mul_le_mul_left _ hq'
    _ = 2 * q * heads.card := by simp [mul_assoc, mul_comm]
    _ = 2 * q * (uniformWordHeads k m n q words).card := rfl

lemma uniformWordHead_density {k m n q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (words : Finset (Fin (m + n) → Fin k)) (head : Fin m → Fin k)
    (hhead : head ∈ uniformWordHeads k m n q words) :
    wordDensity k (m + n) words - (1 : ℚ) / (q : ℚ) ≤
      wordDensity k n (wordSuffixFiber k m n words head) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [sub_le_iff_le_add]
  unfold wordDensity
  rw [pow_add]
  have hcross : q * words.card ≤
      k ^ m * q * (wordSuffixFiber k m n words head).card + k ^ m * k ^ n := by
    simpa [pow_add] using mem_uniformWordHeads.mp hhead
  have hrat : (q : ℚ) * words.card ≤
      (k : ℚ) ^ m * q * (wordSuffixFiber k m n words head).card +
        (k : ℚ) ^ m * (k : ℚ) ^ n := by
    exact_mod_cast hcross
  field_simp [hk0, hq0]
  ring_nf at hrat ⊢
  exact hrat

def UniformDenseContinuations (k q r : ℕ) : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, ∀ words : Finset (Fin (m + n) → Fin k),
    ∃ subspace : Subspace (Fin r) (Fin k) (Fin m),
      ∀ parameters,
        wordDensity k (m + n) words - (1 : ℚ) / (q : ℚ) ≤
          wordDensity k n (wordSuffixFiber k m n words (subspace parameters))

theorem uniformDenseContinuations (k q r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hMDHJ : MultidimensionalDensityHalesJewett k (2 * q) r) :
    UniformDenseContinuations k q r := by
  obtain ⟨m, hm⟩ := hMDHJ
  refine ⟨m, fun n words => ?_⟩
  have hheads := card_le_two_mul_card_uniformWordHeads k m n q (by omega) hq words
  obtain ⟨subspace, hsubspace⟩ := hm (uniformWordHeads k m n q words) hheads
  refine ⟨subspace, fun parameters => ?_⟩
  exact uniformWordHead_density (by omega) hq words _ (hsubspace parameters)

def UniformDenseContinuationsEpsilon (k r : ℕ) (ε : ℚ) : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, ∀ words : Finset (Fin (m + n) → Fin k),
    ∃ subspace : Subspace (Fin r) (Fin k) (Fin m),
      ∀ parameters,
        wordDensity k (m + n) words - ε ≤
          wordDensity k n (wordSuffixFiber k m n words (subspace parameters))

theorem uniformDenseContinuationsEpsilon (k r : ℕ) (hk : 2 ≤ k)
    (hDHJ : DensityHalesJewettFor k) (ε : ℚ) (hε : 0 < ε) :
    UniformDenseContinuationsEpsilon k r ε := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((1 : ℚ) / ε)
  have honeDivPos : 0 < (1 : ℚ) / ε := by positivity
  have hqpos : 0 < q := by
    exact_mod_cast honeDivPos.trans hq
  have hqone : 1 ≤ q := hqpos
  have hrecip : (1 : ℚ) / (q : ℚ) ≤ ε := by
    apply (one_div_le (by exact_mod_cast hqpos) hε).2
    exact hq.le
  have hMDHJ := multidimensionalDensityHalesJewett k hk hDHJ (2 * q) (by omega) r
  obtain ⟨m, hm⟩ := uniformDenseContinuations k q r hk hqone hMDHJ
  refine ⟨m, fun n words => ?_⟩
  obtain ⟨subspace, hsubspace⟩ := hm n words
  refine ⟨subspace, fun parameters => ?_⟩
  exact (sub_le_sub_left hrecip _).trans (hsubspace parameters)

end Submission.Helpers
