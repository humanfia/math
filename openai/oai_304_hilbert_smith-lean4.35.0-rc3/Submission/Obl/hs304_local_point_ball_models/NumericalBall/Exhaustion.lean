-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/Exhaustion.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.Framework

/-!
# From compact sets to open sets: exhaustion

Let an open set `U` be exhausted by an increasing sequence of preconnected sets `C m`, each
acyclic near itself in positive degrees, with open sets `O m ⊆ C m` covering `U`. Then `U`
is acyclic in positive degrees (`openAcyclic_of_exhaustion`).

Primitives near `C m` are corrected one after another so that consecutive ones agree near
`C m` (a Mittag-Leffler argument): in degree at least two the difference is a coboundary near
`C m` and the correction is extended by flasqueness; in degree one the difference is a constant
multiple of the unit section near the preconnected `C m`. The corrected primitives glue on the
cover `O`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

variable (I) in
/-- A primitive of a given cocycle on an open neighbourhood of `C` inside `U`. -/
structure ExhaustionStage (U : Opens K) (C : Set K) (p q : ℤ)
    (s : (I.X q).obj.obj (op U)) where
  W : Opens K
  hC : C ⊆ (W : Set K)
  hU : W ≤ U
  a : (I.X p).obj.obj (op W)
  ha : (I.d p q).hom.app (op W) a = (I.X q).obj.map (homOfLE hU).op s

lemma flasque_extend (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {o : ℤ} {W W' : Opens K} (h : W' ≤ W)
    (b : (I.X o).obj.obj (op W')) :
    ∃ b' : (I.X o).obj.obj (op W), (I.X o).obj.map (homOfLE h).op b' = b :=
  (ModuleCat.epi_iff_surjective _).mp ((hfl o).epi _) b

/-- **Exhaustion.** -/
theorem openAcyclic_of_exhaustion (hR : FlasqueResolution I) {e : (I.X 0).obj.obj (op ⊤)}
    (he : UnitSection I e) (U : Opens K) (C : ℕ → Set K) (O : ℕ → Opens K)
    (hOC : ∀ m, (O m : Set K) ⊆ C m) (hCU : ∀ m, C m ⊆ (U : Set K))
    (hCmono : ∀ m, C m ⊆ C (m + 1)) (hcover : U ≤ iSup O)
    (hconn : ∀ m, IsPreconnected (C m))
    (hnear : ∀ m (p q : ℤ), p + 1 = q → 1 ≤ q → NearAcyclic I (C m) p q)
    (p q : ℤ) (hpq : p + 1 = q) (hq : 1 ≤ q) : OpenAcyclic I U p q := by
  intro s hs
  -- The stages.
  have st0 : Nonempty (ExhaustionStage I U (C 0) p q s) := by
    obtain ⟨W, h, hCW, a, ha⟩ := hnear 0 p q hpq hq U (hCU 0) s hs
    exact ⟨⟨W, hCW, h, a, ha⟩⟩
  have step : ∀ m (st : ExhaustionStage I U (C m) p q s),
      ∃ st' : ExhaustionStage I U (C (m + 1)) p q s, ∃ (W'' : Opens K) (h₁ : W'' ≤ st'.W)
        (h₂ : W'' ≤ st.W), C m ⊆ (W'' : Set K) ∧
        (I.X p).obj.map (homOfLE h₁).op st'.a = (I.X p).obj.map (homOfLE h₂).op st.a := by
    intro m st
    obtain ⟨W₁, h₁U, hC₁, a₁, ha₁⟩ := hnear (m + 1) p q hpq hq U (hCU (m + 1)) s hs
    let δ : (I.X p).obj.obj (op (W₁ ⊓ st.W)) :=
      (I.X p).obj.map (homOfLE (inf_le_left : W₁ ⊓ st.W ≤ W₁)).op a₁ -
        (I.X p).obj.map (homOfLE (inf_le_right : W₁ ⊓ st.W ≤ st.W)).op st.a
    have hδ : IsCocycle I δ := by
      intro q'
      by_cases hq' : p + 1 = q'
      · subst hq'
        subst hpq
        simp only [δ, map_sub, d_res, ha₁, st.ha, res_res, sub_self]
      · exact d_shape hq' δ
    have hCm : C m ⊆ ((W₁ ⊓ st.W : Opens K) : Set K) :=
      fun z hz => ⟨hC₁ (hCmono m hz), st.hC hz⟩
    by_cases hp : 1 ≤ p
    · obtain ⟨W₂, h₂, hC₂, b, hb⟩ :=
        hnear m (p - 1) p (by ring) hp (W₁ ⊓ st.W) hCm δ hδ
      obtain ⟨b', hb'⟩ := flasque_extend hR.flasque (h₂.trans inf_le_left) b
      refine ⟨⟨W₁, fun z hz => hC₁ hz, h₁U,
        a₁ - (I.d (p - 1) p).hom.app (op W₁) b', ?_⟩, W₂, h₂.trans inf_le_left,
        h₂.trans inf_le_right, hC₂, ?_⟩
      · rw [map_sub, d_d, sub_zero, ha₁]
      · change (I.X p).obj.map _ (a₁ - (I.d (p - 1) p).hom.app (op W₁) b') = _
        rw [map_sub, ← d_res, hb', hb]
        simp only [δ, map_sub, res_res]
        abel
    · have hp0 : p = 0 := by omega
      subst hp0
      obtain ⟨W₂, h₂, hC₂, r, hr⟩ :=
        nearConstant_of_isPreconnected he (hconn m) (W₁ ⊓ st.W) hCm δ hδ
      refine ⟨⟨W₁, fun z hz => hC₁ hz, h₁U,
        a₁ - r • (I.X 0).obj.map (homOfLE (le_top : W₁ ≤ ⊤)).op e, ?_⟩, W₂,
        h₂.trans inf_le_left, h₂.trans inf_le_right, hC₂, ?_⟩
      · rw [d_sub_smul_unit he, ha₁]
      · change (I.X 0).obj.map _
          (a₁ - r • (I.X 0).obj.map (homOfLE (le_top : W₁ ≤ ⊤)).op e) = _
        rw [map_sub, res_smul, res_res, ← hr]
        simp only [δ, map_sub, res_res]
        abel
  choose next W'' h₁ h₂ hCW'' hagree using step
  let seq : (m : ℕ) → ExhaustionStage I U (C m) p q s := fun m =>
    Nat.rec (motive := fun m => ExhaustionStage I U (C m) p q s) st0.some
      (fun m st => next m st) m
  have hseq : ∀ m, seq (m + 1) = next m (seq m) := fun m => rfl
  have hOW : ∀ m k, m ≤ k → O m ≤ (seq k).W := by
    intro m k hmk z hz
    have hCk : C m ⊆ C k := by
      induction hmk with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hCmono _)
    exact (seq k).hC (hCk (hOC m hz))
  -- Later primitives agree with earlier ones on the earlier open sets.
  have hmono : ∀ m k (hmk : m ≤ k),
      (I.X p).obj.map (homOfLE (hOW m k hmk)).op (seq k).a =
        (I.X p).obj.map (homOfLE (hOW m m le_rfl)).op (seq m).a := by
    intro m k hmk
    induction hmk with
    | refl => rfl
    | @step k hmk ih =>
      have hC'' : C m ⊆ C k := by
        clear ih
        induction hmk with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hCmono _)
      have hO'' : O m ≤ W'' k (seq k) := fun z hz => hCW'' k (seq k) (hC'' (hOC m hz))
      have e1 := congrArg ((I.X p).obj.map (homOfLE hO'').op) (hagree k (seq k))
      rw [res_res, res_res] at e1
      rw [← ih, ← e1]
  -- Glue on the cover `O`.
  have hOU : ∀ m, O m ≤ U := fun m z hz => hCU m (hOC m hz)
  let sf : ∀ m, (I.X p).obj.obj (op (O m)) := fun m =>
    (I.X p).obj.map (homOfLE (hOW m m le_rfl)).op (seq m).a
  have hcompat : TopCat.Presheaf.IsCompatible (I.X p).obj O sf := by
    intro m k
    change (I.X p).obj.map (homOfLE (inf_le_left : O m ⊓ O k ≤ O m)).op (sf m) =
      (I.X p).obj.map (homOfLE (inf_le_right : O m ⊓ O k ≤ O k)).op (sf k)
    simp only [sf, res_res]
    rcases le_total m k with hmk | hkm
    · have e1 := congrArg ((I.X p).obj.map
        (homOfLE (inf_le_left : O m ⊓ O k ≤ O m)).op) (hmono m k hmk)
      rw [res_res, res_res] at e1
      exact e1.symm
    · have e1 := congrArg ((I.X p).obj.map
        (homOfLE (inf_le_right : O m ⊓ O k ≤ O k)).op) (hmono k m hkm)
      rw [res_res, res_res] at e1
      exact e1
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' (I.X p) O U
    (fun m => homOfLE (hOU m)) hcover sf hcompat
  refine ⟨t, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (I.X q) O U (fun m => homOfLE (hOU m)) hcover
  intro m
  rw [← d_res, ht m]
  simp only [sf]
  rw [d_res, (seq m).ha, res_res]

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
