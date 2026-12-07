-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/Framework.lean.
import Mathlib
import Submission.Obl.hs304_compact_source_bounded.SectionDimension

/-!
# Section-level framework for local cohomology computations

We work with a `ℤ`-indexed complex `I` of sheaves of real vector spaces on a space `K` which
is a flasque resolution of the constant sheaf in the following concrete sense
(`FlasqueResolution`, `UnitSection`):

* every term is flasque, and the complex vanishes in negative degrees;
* every cocycle of positive degree is locally a coboundary;
* there is a global degree-zero cocycle `e` (the image of the constant section `1`) such that
  every degree-zero cocycle is locally a constant multiple of `e`, and `e` does not vanish on
  any nonempty open set.

We introduce acyclicity of open sets (`OpenAcyclic`), near compact sets (`NearAcyclic`),
constancy of degree-zero cocycles (`Constant`), and vanishing of cohomology with supports in
a closed set, described by its open complement (`SupportVanishing`).

The basic restriction lemmas are those of the accepted o167
(`Submission.Obl.hs304_compact_source_bounded`).
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ)

/-- A flasque complex, zero in negative degrees and locally exact in positive degrees. -/
structure FlasqueResolution : Prop where
  flasque : ∀ n : ℤ, (I.X n).IsFlasque
  exact : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q
  neg : ∀ q : ℤ, q < 0 → ∀ (W : Opens K) (x : (I.X q).obj.obj (op W)), x = 0

/-- A global degree-zero cocycle generating the degree-zero cocycles locally, and nowhere
zero. -/
structure UnitSection (e : (I.X 0).obj.obj (op ⊤)) : Prop where
  cocycle : IsCocycle I e
  locally : ∀ (W : Opens K) (c : (I.X 0).obj.obj (op W)), IsCocycle I c → ∀ x ∈ W,
    ∃ (V : Opens K) (h : V ≤ W), x ∈ V ∧ ∃ r : ℝ,
      (I.X 0).obj.map (homOfLE h).op c = r • (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e
  nonzero : ∀ V : Opens K, (V : Set K).Nonempty →
    (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e ≠ 0

/-- Every degree-`q` cocycle on the open set `U` is a coboundary on `U`. -/
def OpenAcyclic (U : Opens K) (p q : ℤ) : Prop :=
  ∀ s : (I.X q).obj.obj (op U), IsCocycle I s →
    ∃ t : (I.X p).obj.obj (op U), (I.d p q).hom.app (op U) t = s

/-- Every degree-zero cocycle on `U` is a constant multiple of the unit section. -/
def Constant (e : (I.X 0).obj.obj (op ⊤)) (U : Opens K) : Prop :=
  ∀ c : (I.X 0).obj.obj (op U), IsCocycle I c →
    ∃ r : ℝ, c = r • (I.X 0).obj.map (homOfLE (le_top : U ≤ ⊤)).op e

/-- A nonempty open set which is acyclic in positive degrees and has constant degree-zero
cocycles. -/
def Good (e : (I.X 0).obj.obj (op ⊤)) (U : Opens K) : Prop :=
  (∀ p q : ℤ, p + 1 = q → 1 ≤ q → OpenAcyclic I U p q) ∧ Constant I e U ∧ (U : Set K).Nonempty

/-- Every degree-`q` cocycle near `Z` is a coboundary near `Z`. -/
def NearAcyclic (Z : Set K) (p q : ℤ) : Prop :=
  ∀ (W : Opens K), Z ⊆ (W : Set K) → ∀ s : (I.X q).obj.obj (op W), IsCocycle I s →
    ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h

/-- Vanishing of degree-`q` cohomology with supports in the closed complement of `P`: a global
cocycle vanishing on `P` is the differential of a global cochain vanishing on `P`. -/
def SupportVanishing (P : Opens K) (p q : ℤ) : Prop :=
  ∀ s : (I.X q).obj.obj (op ⊤), IsCocycle I s →
    (I.X q).obj.map (homOfLE (le_top : P ≤ ⊤)).op s = 0 →
    ∃ u : (I.X p).obj.obj (op ⊤), (I.d p q).hom.app (op ⊤) u = s ∧
      (I.X p).obj.map (homOfLE (le_top : P ≤ ⊤)).op u = 0

variable {I}

lemma res_self {q : ℤ} {W : Opens K} (s : (I.X q).obj.obj (op W)) :
    (I.X q).obj.map (homOfLE (le_refl W)).op s = s := by
  have : (homOfLE (le_refl W)) = 𝟙 W := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  rfl

lemma res_smul {q : ℤ} {W W' : Opens K} (h : W' ≤ W) (r : ℝ) (s : (I.X q).obj.obj (op W)) :
    (I.X q).obj.map (homOfLE h).op (r • s) = r • (I.X q).obj.map (homOfLE h).op s :=
  map_smul _ r s

lemma d_smul {p q : ℤ} {W : Opens K} (r : ℝ) (s : (I.X p).obj.obj (op W)) :
    (I.d p q).hom.app (op W) (r • s) = r • (I.d p q).hom.app (op W) s :=
  map_smul _ r s

lemma isCocycle_res {q : ℤ} {W W' : Opens K} (h : W' ≤ W) {s : (I.X q).obj.obj (op W)}
    (hs : IsCocycle I s) : IsCocycle I ((I.X q).obj.map (homOfLE h).op s) := by
  intro q'
  rw [d_res, hs q', map_zero]

lemma isCocycle_d {p q : ℤ} {W : Opens K} (t : (I.X p).obj.obj (op W)) :
    IsCocycle I ((I.d p q).hom.app (op W) t) := by
  intro q'
  exact d_d t

lemma isCocycle_sub {q : ℤ} {W : Opens K} {s t : (I.X q).obj.obj (op W)}
    (hs : IsCocycle I s) (ht : IsCocycle I t) : IsCocycle I (s - t) := by
  intro q'
  rw [map_sub, hs q', ht q', sub_zero]

lemma isCocycle_smul {q : ℤ} {W : Opens K} (r : ℝ) {s : (I.X q).obj.obj (op W)}
    (hs : IsCocycle I s) : IsCocycle I (r • s) := by
  intro q'
  rw [d_smul, hs q', smul_zero]

lemma isCocycle_zero {q : ℤ} {W : Opens K} : IsCocycle I (0 : (I.X q).obj.obj (op W)) := by
  intro q'
  exact map_zero _

/-- A cocycle is determined by `d q (q + 1)`. -/
lemma isCocycle_of_d_succ {q : ℤ} {W : Opens K} {s : (I.X q).obj.obj (op W)}
    (hs : (I.d q (q + 1)).hom.app (op W) s = 0) : IsCocycle I s := by
  intro q'
  by_cases h : q + 1 = q'
  · subst h; exact hs
  · exact d_shape h s

lemma d_res_unit {e : (I.X 0).obj.obj (op ⊤)} (he : UnitSection I e) {W : Opens K} (q : ℤ) :
    (I.d 0 q).hom.app (op W) ((I.X 0).obj.map (homOfLE (le_top : W ≤ ⊤)).op e) = 0 := by
  rw [d_res, he.cocycle q, map_zero]

lemma d_sub_smul_unit {e : (I.X 0).obj.obj (op ⊤)} (he : UnitSection I e) {W : Opens K}
    (q : ℤ) (a : (I.X 0).obj.obj (op W)) (r : ℝ) :
    (I.d 0 q).hom.app (op W) (a - r • (I.X 0).obj.map (homOfLE (le_top : W ≤ ⊤)).op e) =
      (I.d 0 q).hom.app (op W) a := by
  rw [map_sub, d_smul, d_res_unit he, smul_zero, sub_zero]

lemma sections_subsingleton_of_empty (F : TopCat.Sheaf (ModuleCat.{0} ℝ) K) {W : Opens K}
    (hW : (W : Set K) = ∅) : Subsingleton (F.obj.obj (op W)) := by
  have : W = ⊥ := by
    ext x
    simp [hW]
  subst this
  exact bot_subsingleton F

/-- Two scalar multiples of a nowhere-zero section agree only for equal scalars. -/
lemma scalar_eq_of_smul_eq {e} (he : UnitSection I e) {V : Opens K} (hV : (V : Set K).Nonempty)
    {r r' : ℝ}
    (h : r • (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e =
      r' • (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e) : r = r' := by
  have h' : (r - r') • (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with h'' | h''
  · linarith
  · exact absurd h'' (he.nonzero V hV)

/-- **Constancy near a preconnected set.** A degree-zero cocycle near a preconnected set `Z`
is, near `Z`, a constant multiple of the unit section. -/
theorem nearConstant_of_isPreconnected {e} (he : UnitSection I e) {Z : Set K}
    (hZ : IsPreconnected Z) (W : Opens K) (hZW : Z ⊆ (W : Set K))
    (c : (I.X 0).obj.obj (op W)) (hc : IsCocycle I c) :
    ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ ∃ r : ℝ,
      (I.X 0).obj.map (homOfLE h).op c =
        r • (I.X 0).obj.map (homOfLE (le_top : W' ≤ ⊤)).op e := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨⊥, bot_le, Set.empty_subset _, 0, ?_⟩
    have := bot_subsingleton (I.X 0)
    exact Subsingleton.elim _ _
  have hloc : ∀ x : W, ∃ (V : Opens K) (h : V ≤ W), (x : K) ∈ V ∧ ∃ r : ℝ,
      (I.X 0).obj.map (homOfLE h).op c =
        r • (I.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op e :=
    fun x => he.locally W c hc x.1 x.2
  choose V hVW hxV r hr using hloc
  -- The local scalars agree on overlaps.
  have key : ∀ x y : W, (y : K) ∈ V x → r y = r x := by
    intro x y hy
    have hOx : V x ⊓ V y ≤ V x := inf_le_left
    have hOy : V x ⊓ V y ≤ V y := inf_le_right
    have h1 := congrArg ((I.X 0).obj.map (homOfLE hOx).op) (hr x)
    have h2 := congrArg ((I.X 0).obj.map (homOfLE hOy).op) (hr y)
    rw [res_res, res_smul, res_res] at h1 h2
    have hne : ((V x ⊓ V y : Opens K) : Set K).Nonempty := ⟨y, hy, hxV y⟩
    exact scalar_eq_of_smul_eq he hne (h2.symm.trans h1)
  have hlc : IsLocallyConstant r := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hmem : {y : W | (y : K) ∈ V x} ∈ nhds x :=
      (continuous_subtype_val.isOpen_preimage _ (V x).isOpen).mem_nhds (hxV x)
    filter_upwards [hmem] with y hy
    exact key x y hy
  -- `Z` is preconnected inside `W`.
  let Z' : Set W := Subtype.val ⁻¹' Z
  have hZ' : IsPreconnected Z' :=
    hZ.preimage_of_isOpenMap Subtype.val_injective W.isOpen.isOpenMap_subtype_val
      (by rw [Subtype.range_coe]; exact hZW)
  let x₀ : W := ⟨z₀, hZW hz₀⟩
  have hx₀ : x₀ ∈ Z' := hz₀
  let ι := {x : W // x ∈ Z'}
  let U : ι → Opens K := fun x => V x.1
  refine ⟨iSup U, iSup_le fun x => hVW x.1, ?_, r x₀, ?_⟩
  · intro z hz
    exact Opens.mem_iSup.mpr ⟨⟨⟨z, hZW hz⟩, hz⟩, hxV _⟩
  · apply TopCat.Sheaf.eq_of_locally_eq' (I.X 0) U (iSup U)
      (fun x => homOfLE (le_iSup U x)) le_rfl
    intro x
    change (I.X 0).obj.map (homOfLE (le_iSup U x)).op ((I.X 0).obj.map (homOfLE _).op c) =
      (I.X 0).obj.map (homOfLE (le_iSup U x)).op (r x₀ • (I.X 0).obj.map (homOfLE _).op e)
    rw [res_res, res_smul, res_res, hr x.1,
      hlc.apply_eq_of_isPreconnected hZ' x.2 hx₀]

/-- On a preconnected open set every degree-zero cocycle is a constant multiple of the unit
section. -/
theorem constant_of_isPreconnected {e} (he : UnitSection I e) {U : Opens K}
    (hU : IsPreconnected (U : Set K)) : Constant I e U := by
  intro c hc
  obtain ⟨W', h, hUW', r, hr⟩ := nearConstant_of_isPreconnected he hU U le_rfl c hc
  have heq : W' = U := le_antisymm h hUW'
  subst heq
  refine ⟨r, ?_⟩
  rw [res_self] at hr
  exact hr

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
