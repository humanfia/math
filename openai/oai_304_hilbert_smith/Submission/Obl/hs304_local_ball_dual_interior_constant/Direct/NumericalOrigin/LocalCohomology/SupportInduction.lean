-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/LocalCohomology/SupportInduction.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/LocalCohomology/SupportInduction.lean.
-- Adapted from this LOT tree, o181/session x0840, commit 6d4f582,
-- Submission/Lib/HS304LocalCohomology/SupportInduction.lean.
-- Inherited support induction is by session x0663 (b52fa39);
-- accepted o167 section bookkeeping is imported rather than copied.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology.Supports

/-!
# Local cohomology along coordinate subspaces

Let `I` be a complex of flasque sheaves of real vector spaces. For an open set `O`, the sections
over `V` vanishing on `O` form a subcomplex (sections supported in `V \ O`). This file proves the
inductive step behind the computation of local cohomology along coordinate subspaces:

* `half_vanishing`: if restriction from `V` to `V ⊓ N` is bijective on the cohomology supported
  off `O` (which is concentrated in one degree), then the sections supported off `O ⊔ N` are
  acyclic;
* `step_vanishOff`, `step_restrictInj`, `step_restrictSurj`: the Mayer–Vietoris sequence for the
  two halves `O ⊔ N` and `O ⊔ P` (with `P ⊓ N = ⊥`) moves the cohomology supported off `O` in
  degree `j` to the cohomology supported off `O ⊔ (P ⊔ N)` in degree `j + 1`, compatibly with
  restriction.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

/-- The union of the coordinate half-spaces `Pos i ⊔ Neg i` for `i < j`. -/
def coordOpens (Pos Neg : ℕ → Opens K) : ℕ → Opens K
  | 0 => ⊥
  | j + 1 => coordOpens Pos Neg j ⊔ (Pos j ⊔ Neg j)

variable (I)

/-- Every cocycle on `V` vanishing on `O` is the differential of a section vanishing on `O`. -/
def AcyclicOff (O : Opens K) (V : Opens K) : Prop :=
  ∀ (p q : ℤ), p + 1 = q → ∀ s : (I.X q).obj.obj (op V), VanishesOn I O s → IsCocycle I s →
    ∃ t : (I.X p).obj.obj (op V), VanishesOn I O t ∧ (I.d p q).hom.app (op V) t = s

/-- The same, in every degree `q ≠ j`. -/
def VanishOff (O : Opens K) (j : ℤ) (V : Opens K) : Prop :=
  ∀ (p q : ℤ), p + 1 = q → q ≠ j → ∀ s : (I.X q).obj.obj (op V), VanishesOn I O s →
    IsCocycle I s →
    ∃ t : (I.X p).obj.obj (op V), VanishesOn I O t ∧ (I.d p q).hom.app (op V) t = s

/-- Restriction from `V` to `V'` is injective on degree-`q` cohomology supported off `O`. -/
def RestrictInj (O : Opens K) (q : ℤ) (V V' : Opens K) (h : V' ≤ V) : Prop :=
  ∀ (p : ℤ), p + 1 = q → ∀ s : (I.X q).obj.obj (op V), VanishesOn I O s → IsCocycle I s →
    (∃ t' : (I.X p).obj.obj (op V'), VanishesOn I O t' ∧
      (I.d p q).hom.app (op V') t' = (I.X q).obj.map (homOfLE h).op s) →
    ∃ t : (I.X p).obj.obj (op V), VanishesOn I O t ∧ (I.d p q).hom.app (op V) t = s

/-- Restriction from `V` to `V'` is surjective on degree-`q` cohomology supported off `O`. -/
def RestrictSurj (O : Opens K) (q : ℤ) (V V' : Opens K) (h : V' ≤ V) : Prop :=
  ∀ (p : ℤ), p + 1 = q → ∀ s' : (I.X q).obj.obj (op V'), VanishesOn I O s' → IsCocycle I s' →
    ∃ s : (I.X q).obj.obj (op V), VanishesOn I O s ∧ IsCocycle I s ∧
      ∃ t' : (I.X p).obj.obj (op V'), VanishesOn I O t' ∧
        s' = (I.X q).obj.map (homOfLE h).op s + (I.d p q).hom.app (op V') t'

variable {I}

lemma isCocycle_sub {q : ℤ} {V : Opens K} {s t : (I.X q).obj.obj (op V)} (hs : IsCocycle I s)
    (ht : IsCocycle I t) : IsCocycle I (s - t) := by
  intro q'; rw [map_sub, hs q', ht q', sub_zero]

lemma isCocycle_add {q : ℤ} {V : Opens K} {s t : (I.X q).obj.obj (op V)} (hs : IsCocycle I s)
    (ht : IsCocycle I t) : IsCocycle I (s + t) := by
  intro q'; rw [map_add, hs q', ht q', add_zero]

lemma isCocycle_zero {q : ℤ} {V : Opens K} : IsCocycle I (0 : (I.X q).obj.obj (op V)) := by
  intro q'; rw [map_zero]

/-- If `d a₁ = d a₂` then `a₁ - a₂` is a cocycle. -/
lemma isCocycle_of_d_eq {p q : ℤ} (hpq : p + 1 = q) {V : Opens K}
    {a₁ a₂ : (I.X p).obj.obj (op V)}
    (h : (I.d p q).hom.app (op V) a₁ = (I.d p q).hom.app (op V) a₂) :
    IsCocycle I (a₁ - a₂) := by
  intro q'
  by_cases hq : p + 1 = q'
  · have : q' = q := by omega
    subst this
    rw [map_sub, h, sub_self]
  · exact d_shape hq _

/-- A cocycle restricted to an open subset is a cocycle. -/
lemma IsCocycle.res {q : ℤ} {V V' : Opens K} {s : (I.X q).obj.obj (op V)} (hs : IsCocycle I s)
    (h : V' ≤ V) : IsCocycle I ((I.X q).obj.map (homOfLE h).op s) := isCocycle_res h hs

/-- **Half vanishing.** If restriction from `V` to `V ⊓ N` is bijective on the cohomology
supported off `O` (which vanishes outside degree `j`), then the sections over `V` supported off
`O ⊔ N` are acyclic. -/
theorem half_vanishing (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O N V : Opens K} {j : ℤ}
    (hV : VanishOff I O j V) (hVN : VanishOff I O j (V ⊓ N))
    (hinj : RestrictInj I O j V (V ⊓ N) inf_le_left)
    (hsurj : RestrictSurj I O j V (V ⊓ N) inf_le_left) : AcyclicOff I (O ⊔ N) V := by
  intro p q hpq s hs hsc
  have hsO : VanishesOn I O s := hs.mono le_sup_left
  have hsN : (I.X q).obj.map (homOfLE (inf_le_left : V ⊓ N ≤ V)).op s = 0 :=
    hs.res_eq_zero _ (inf_le_right.trans le_sup_right)
  -- A primitive supported off `O`.
  obtain ⟨t₀, ht₀O, ht₀⟩ : ∃ t₀ : (I.X p).obj.obj (op V), VanishesOn I O t₀ ∧
      (I.d p q).hom.app (op V) t₀ = s := by
    by_cases hq : q = j
    · subst hq
      exact hinj p hpq s hsO hsc ⟨0, vanishesOn_zero, by rw [map_zero, hsN]⟩
    · exact hV p q hpq hq s hsO hsc
  -- Its restriction to `V ⊓ N` is a cocycle; correct it there.
  let t₀' := (I.X p).obj.map (homOfLE (inf_le_left : V ⊓ N ≤ V)).op t₀
  have ht₀'c : IsCocycle I t₀' := by
    intro q'
    by_cases hq : p + 1 = q'
    · have : q' = q := by omega
      subst this
      simp only [t₀', d_res, ht₀, hsN]
    · exact d_shape hq _
  obtain ⟨r, hrO, hrc, w', hw'O, hw'⟩ : ∃ r : (I.X p).obj.obj (op V), VanishesOn I O r ∧
      IsCocycle I r ∧ ∃ w' : (I.X (p - 1)).obj.obj (op (V ⊓ N)), VanishesOn I O w' ∧
        t₀' = (I.X p).obj.map (homOfLE (inf_le_left : V ⊓ N ≤ V)).op r +
          (I.d (p - 1) p).hom.app (op (V ⊓ N)) w' := by
    by_cases hp : p = j
    · subst hp
      exact hsurj (p - 1) (by ring) t₀' (ht₀O.res _) ht₀'c
    · obtain ⟨w', hw'O, hw'⟩ := hVN (p - 1) p (by ring) hp t₀' (ht₀O.res _) ht₀'c
      exact ⟨0, vanishesOn_zero, isCocycle_zero, w', hw'O, by rw [map_zero, zero_add, hw']⟩
  obtain ⟨w, hwO, hw⟩ := exists_extend hfl (inf_le_left : V ⊓ N ≤ V) w' hw'O
  refine ⟨t₀ - r - (I.d (p - 1) p).hom.app (op V) w, ?_, ?_⟩
  · refine VanishesOn.sup ((ht₀O.sub hrO).sub hwO.d) ?_
    unfold VanishesOn
    rw [map_sub, map_sub, ← d_res, hw]
    change t₀' - _ - _ = 0
    rw [hw']
    abel
  · rw [map_sub, map_sub, d_d, sub_zero, ht₀, hrc q, sub_zero]

lemma inf_halves_le {O P N : Opens K} (hPN : P ⊓ N = ⊥) : (O ⊔ N) ⊓ (O ⊔ P) ≤ O := by
  intro z hz
  rcases hz with ⟨h1 | h1, h2 | h2⟩
  · exact h1
  · exact h1
  · exact h2
  · have : z ∈ P ⊓ N := ⟨h2, h1⟩
    rw [hPN] at this
    exact absurd this (by simp)

lemma le_sup_halves {O P N : Opens K} : O ⊔ (P ⊔ N) ≤ (O ⊔ N) ⊔ (O ⊔ P) := by
  intro z hz
  rcases hz with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inr h)

/-- Two primitives of the same cocycle, one supported off `O ⊔ N` and the other off `O ⊔ P`,
differ by a coboundary supported off `O`: then their common correction is supported off
`O ⊔ (P ⊔ N)`. -/
lemma glue_halves (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O P N V : Opens K} (hPN : P ⊓ N = ⊥)
    {p q : ℤ} {a₁ a₂ : (I.X q).obj.obj (op V)}
    (ha₁ : VanishesOn I (O ⊔ N) a₁) (ha₂ : VanishesOn I (O ⊔ P) a₂)
    {b : (I.X p).obj.obj (op V)} (hbO : VanishesOn I O b)
    (hb : (I.d p q).hom.app (op V) b = a₁ - a₂) :
    ∃ a : (I.X q).obj.obj (op V), VanishesOn I (O ⊔ (P ⊔ N)) a ∧
      ∃ b₁ : (I.X p).obj.obj (op V), a = a₁ - (I.d p q).hom.app (op V) b₁ := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hbb⟩ := exists_mv_split hfl (O₁ := O ⊔ N) (O₂ := O ⊔ P) b
    (hbO.mono (inf_halves_le hPN))
  refine ⟨a₁ - (I.d p q).hom.app (op V) b₁, ?_, b₁, rfl⟩
  have e : a₁ - (I.d p q).hom.app (op V) b₁ = a₂ - (I.d p q).hom.app (op V) b₂ := by
    have : (I.d p q).hom.app (op V) b = (I.d p q).hom.app (op V) b₁ -
        (I.d p q).hom.app (op V) b₂ := by rw [hbb, map_sub]
    rw [hb] at this
    rw [sub_eq_sub_iff_sub_eq_sub, this]
  refine (VanishesOn.sup (ha₁.sub hb₁.d) ?_).mono le_sup_halves
  rw [e]
  exact ha₂.sub hb₂.d

/-- The vanishing part of the induction step. -/
theorem step_vanishOff (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O P N V : Opens K} {j : ℤ}
    (hPN : P ⊓ N = ⊥) (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V)
    (hV : VanishOff I O j V) : VanishOff I (O ⊔ (P ⊔ N)) (j + 1) V := by
  intro p q hpq hq u hu huc
  obtain ⟨a₁, ha₁O, ha₁⟩ := hA₁ p q hpq u (hu.mono (sup_le_sup_left le_sup_right _)) huc
  obtain ⟨a₂, ha₂O, ha₂⟩ := hA₂ p q hpq u (hu.mono (sup_le_sup_left le_sup_left _)) huc
  have he : IsCocycle I (a₁ - a₂) := isCocycle_of_d_eq hpq (ha₁.trans ha₂.symm)
  have heO : VanishesOn I O (a₁ - a₂) := (ha₁O.mono le_sup_left).sub (ha₂O.mono le_sup_left)
  obtain ⟨b, hbO, hb⟩ := hV (p - 1) p (by ring) (by omega) (a₁ - a₂) heO he
  obtain ⟨a, haO, b₁, rfl⟩ := glue_halves hfl hPN ha₁O ha₂O hbO hb
  refine ⟨_, haO, ?_⟩
  rw [map_sub, d_d, sub_zero, ha₁]

/-- The injectivity part of the induction step. -/
theorem step_restrictInj (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O P N V V' : Opens K} {j : ℤ}
    (h : V' ≤ V) (hPN : P ⊓ N = ⊥) (hA₁ : AcyclicOff I (O ⊔ N) V)
    (hA₂ : AcyclicOff I (O ⊔ P) V) (hA₁' : AcyclicOff I (O ⊔ N) V')
    (hA₂' : AcyclicOff I (O ⊔ P) V') (hinj : RestrictInj I O j V V' h) :
    RestrictInj I (O ⊔ (P ⊔ N)) (j + 1) V V' h := by
  intro p hpq u hu huc ⟨a', ha'O, ha'⟩
  have hp : p = j := by omega
  subst hp
  obtain ⟨a₁, ha₁O, ha₁⟩ := hA₁ p (p + 1) rfl u (hu.mono (sup_le_sup_left le_sup_right _)) huc
  obtain ⟨a₂, ha₂O, ha₂⟩ := hA₂ p (p + 1) rfl u (hu.mono (sup_le_sup_left le_sup_left _)) huc
  have he : IsCocycle I (a₁ - a₂) := isCocycle_of_d_eq rfl (ha₁.trans ha₂.symm)
  have heO : VanishesOn I O (a₁ - a₂) := (ha₁O.mono le_sup_left).sub (ha₂O.mono le_sup_left)
  -- On `V'`, the difference is a coboundary supported off `O`.
  have hres : ∃ c : (I.X (p - 1)).obj.obj (op V'), VanishesOn I O c ∧
      (I.d (p - 1) p).hom.app (op V') c = (I.X p).obj.map (homOfLE h).op (a₁ - a₂) := by
    let x₁ := (I.X p).obj.map (homOfLE h).op a₁ - a'
    let x₂ := (I.X p).obj.map (homOfLE h).op a₂ - a'
    have hx₁c : IsCocycle I x₁ := isCocycle_of_d_eq rfl (by rw [d_res, ha₁, ha'])
    have hx₂c : IsCocycle I x₂ := isCocycle_of_d_eq rfl (by rw [d_res, ha₂, ha'])
    have hx₁O : VanishesOn I (O ⊔ N) x₁ :=
      (ha₁O.res h).sub (ha'O.mono (sup_le_sup_left le_sup_right _))
    have hx₂O : VanishesOn I (O ⊔ P) x₂ :=
      (ha₂O.res h).sub (ha'O.mono (sup_le_sup_left le_sup_left _))
    obtain ⟨c₁, hc₁O, hc₁⟩ := hA₁' (p - 1) p (by ring) x₁ hx₁O hx₁c
    obtain ⟨c₂, hc₂O, hc₂⟩ := hA₂' (p - 1) p (by ring) x₂ hx₂O hx₂c
    refine ⟨c₁ - c₂, (hc₁O.mono le_sup_left).sub (hc₂O.mono le_sup_left), ?_⟩
    rw [map_sub, hc₁, hc₂, map_sub]
    simp only [x₁, x₂]
    abel
  obtain ⟨b, hbO, hb⟩ := hinj (p - 1) (by ring) (a₁ - a₂) heO he hres
  obtain ⟨a, haO, b₁, rfl⟩ := glue_halves hfl hPN ha₁O ha₂O hbO hb
  refine ⟨_, haO, ?_⟩
  rw [map_sub, d_d, sub_zero, ha₁]

/-- The surjectivity part of the induction step. -/
theorem step_restrictSurj (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O P N V V' : Opens K} {j : ℤ}
    (h : V' ≤ V) (hPN : P ⊓ N = ⊥) (hA₁' : AcyclicOff I (O ⊔ N) V')
    (hA₂' : AcyclicOff I (O ⊔ P) V') (hsurj : RestrictSurj I O j V V' h) :
    RestrictSurj I (O ⊔ (P ⊔ N)) (j + 1) V V' h := by
  intro p hpq u' hu' hu'c
  have hp : p = j := by omega
  clear hpq
  subst hp
  obtain ⟨a₁', ha₁'O, ha₁'⟩ := hA₁' p (p + 1) rfl u' (hu'.mono (sup_le_sup_left le_sup_right _))
    hu'c
  obtain ⟨a₂', ha₂'O, ha₂'⟩ := hA₂' p (p + 1) rfl u' (hu'.mono (sup_le_sup_left le_sup_left _))
    hu'c
  have he'c : IsCocycle I (a₁' - a₂') := isCocycle_of_d_eq rfl (ha₁'.trans ha₂'.symm)
  have he'O : VanishesOn I O (a₁' - a₂') :=
    (ha₁'O.mono le_sup_left).sub (ha₂'O.mono le_sup_left)
  obtain ⟨e, heO, hec, b', hb'O, hb'⟩ := hsurj (p - 1) (by ring) (a₁' - a₂') he'O he'c
  obtain ⟨e₁, e₂, he₁, he₂, hee⟩ := exists_mv_split hfl (O₁ := O ⊔ N) (O₂ := O ⊔ P) e
    (heO.mono (inf_halves_le hPN))
  obtain ⟨b₁', b₂', hb₁', hb₂', hbb'⟩ := exists_mv_split hfl (O₁ := O ⊔ N) (O₂ := O ⊔ P) b'
    (hb'O.mono (inf_halves_le hPN))
  have hde : (I.d p (p + 1)).hom.app (op V) e₁ = (I.d p (p + 1)).hom.app (op V) e₂ := by
    have := hec (p + 1)
    rw [hee, map_sub, sub_eq_zero] at this
    exact this
  -- The cocycle on `V`.
  refine ⟨(I.d p (p + 1)).hom.app (op V) e₁, ?_, isCocycle_d _, ?_⟩
  · refine (VanishesOn.sup he₁.d ?_).mono le_sup_halves
    rw [hde]; exact he₂.d
  -- The correction on `V'`.
  let x₁ := a₁' - (I.X p).obj.map (homOfLE h).op e₁ - (I.d (p - 1) p).hom.app (op V') b₁'
  let x₂ := a₂' - (I.X p).obj.map (homOfLE h).op e₂ - (I.d (p - 1) p).hom.app (op V') b₂'
  have hx : x₁ = x₂ := by
    have h1 : a₁' - a₂' = (I.X p).obj.map (homOfLE h).op e₁ -
        (I.X p).obj.map (homOfLE h).op e₂ + ((I.d (p - 1) p).hom.app (op V') b₁' -
          (I.d (p - 1) p).hom.app (op V') b₂') := by
      rw [hb', hee, hbb', map_sub, map_sub]
    simp only [x₁, x₂]
    rw [sub_sub, sub_sub, sub_eq_sub_iff_sub_eq_sub, h1]
    abel
  refine ⟨x₁, ?_, ?_⟩
  · refine (VanishesOn.sup ((ha₁'O.sub (he₁.res h)).sub hb₁'.d) ?_).mono le_sup_halves
    have h2 : VanishesOn I (O ⊔ P) x₂ := (ha₂'O.sub (he₂.res h)).sub hb₂'.d
    rw [← hx] at h2
    exact h2
  · simp only [x₁, map_sub, d_d, sub_zero, ha₁', d_res]
    abel

/-- **Local cohomology along coordinate subspaces.** Let `Adm j` be a family of open sets,
stable under intersecting with the coordinate half-spaces `Neg j`, `Pos j` when passing from
level `j + 1` to level `j`. Suppose that at level `0` sections are acyclic in positive degrees,
that `I` vanishes in negative degrees, and that zero-cocycles restrict bijectively between
admissible sets. Then at level `j`, the sections supported in `L_j` (vanishing on
`coordOpens Pos Neg j`) have cohomology only in degree `j`, and restriction between admissible
sets is bijective on it. -/
theorem supports_induction (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (Pos Neg : ℕ → Opens K)
    (hPN : ∀ j, Pos j ⊓ Neg j = ⊥) (Adm : ℕ → Opens K → Prop)
    (hA1 : ∀ j V, Adm (j + 1) V → Adm j (V ⊓ Neg j) ∧ Adm j (V ⊓ Pos j))
    (hA2 : ∀ j V, Adm (j + 1) V → Adm j V)
    (hneg : ∀ (q : ℤ), q < 0 → ∀ (V : Opens K) (s : (I.X q).obj.obj (op V)), s = 0)
    (hacyc : ∀ V, Adm 0 V → ∀ (p q : ℤ), p + 1 = q → 1 ≤ q → ∀ s : (I.X q).obj.obj (op V),
      IsCocycle I s → ∃ t : (I.X p).obj.obj (op V), (I.d p q).hom.app (op V) t = s)
    (hH0inj : ∀ V V' (h : V' ≤ V), Adm 0 V → Adm 0 V' → ∀ s : (I.X 0).obj.obj (op V),
      IsCocycle I s → (I.X 0).obj.map (homOfLE h).op s = 0 → s = 0)
    (hH0surj : ∀ V V' (h : V' ≤ V), Adm 0 V → Adm 0 V' → ∀ s' : (I.X 0).obj.obj (op V'),
      IsCocycle I s' → ∃ s : (I.X 0).obj.obj (op V), IsCocycle I s ∧
        (I.X 0).obj.map (homOfLE h).op s = s') :
    ∀ (j : ℕ) (V : Opens K), Adm j V → VanishOff I (coordOpens Pos Neg j) j V ∧
      ∀ (V' : Opens K) (h : V' ≤ V), Adm j V' →
        RestrictInj I (coordOpens Pos Neg j) j V V' h ∧
          RestrictSurj I (coordOpens Pos Neg j) j V V' h := by
  have hbot : ∀ {q : ℤ} {V : Opens K} (s : (I.X q).obj.obj (op V)), VanishesOn I ⊥ s :=
    fun s => vanishesOn_of_le (inf_bot_eq _)
  intro j
  induction j with
  | zero =>
    intro V hV
    change VanishOff I ⊥ 0 V ∧ ∀ (V' : Opens K) (h : V' ≤ V), Adm 0 V' →
      RestrictInj I ⊥ 0 V V' h ∧ RestrictSurj I ⊥ 0 V V' h
    refine ⟨?_, ?_⟩
    · intro p q hpq hq s _ hsc
      rcases lt_or_gt_of_ne hq with hq | hq
      · refine ⟨0, hbot _, ?_⟩
        rw [map_zero, hneg q (by exact_mod_cast hq) V s]
      · obtain ⟨t, ht⟩ := hacyc V hV p q hpq (by exact_mod_cast hq) s hsc
        exact ⟨t, hbot _, ht⟩
    · intro V' h hV'
      refine ⟨?_, ?_⟩
      · intro p hpq s _ hsc ⟨t', _, ht'⟩
        have hp : p < 0 := by omega
        rw [hneg p hp V' t', map_zero] at ht'
        have hs0 : s = 0 := hH0inj V V' h hV hV' s hsc ht'.symm
        exact ⟨0, hbot _, by rw [map_zero, hs0]⟩
      · intro p hpq s' _ hs'c
        obtain ⟨s, hsc, hs⟩ := hH0surj V V' h hV hV' s' hs'c
        exact ⟨s, hbot _, hsc, 0, hbot _, by rw [map_zero, add_zero, hs]⟩
  | succ j ih =>
    intro V hV
    have hVj := hA2 j V hV
    have hVN := (hA1 j V hV).1
    have hVP := (hA1 j V hV).2
    have half : ∀ W, Adm (j + 1) W → AcyclicOff I (coordOpens Pos Neg j ⊔ Neg j) W ∧
        AcyclicOff I (coordOpens Pos Neg j ⊔ Pos j) W := by
      intro W hW
      have hWj := hA2 j W hW
      have hWN := (hA1 j W hW).1
      have hWP := (hA1 j W hW).2
      exact ⟨half_vanishing hfl (ih W hWj).1 (ih _ hWN).1 ((ih W hWj).2 _ inf_le_left hWN).1
          ((ih W hWj).2 _ inf_le_left hWN).2,
        half_vanishing hfl (ih W hWj).1 (ih _ hWP).1 ((ih W hWj).2 _ inf_le_left hWP).1
          ((ih W hWj).2 _ inf_le_left hWP).2⟩
    obtain ⟨hA₁, hA₂⟩ := half V hV
    have hcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hcast]
      exact step_vanishOff hfl (hPN j) hA₁ hA₂ (ih V hVj).1
    · intro V' h hV'
      obtain ⟨hA₁', hA₂'⟩ := half V' hV'
      have hV'j := hA2 j V' hV'
      rw [hcast]
      exact ⟨step_restrictInj hfl h (hPN j) hA₁ hA₂ hA₁' hA₂' ((ih V hVj).2 V' h hV'j).1,
        step_restrictSurj hfl h (hPN j) hA₁' hA₂' ((ih V hVj).2 V' h hV'j).2⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology
