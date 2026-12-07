import Submission.Lib.KnotMotion
import Submission.Obl.Piccirillo__inscribedPolygonRoundings
import Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence
import Submission.Obl.Piccirillo__projectVertexStep
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.Representatives
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.RoundMotion

open LeanEval.KnotTheory
open Submission.Lib.KnotMotion

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

private def inverseTop (F : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := F.Hinv
  Hinv := F.H
  continuous := F.continuous_inv
  continuous_inv := F.continuous
  inv_left := F.inv_right
  inv_right := F.inv_left
  start := by funext x; simpa [F.start] using F.inv_left 0 x

private abbrev TopRelated := LeanEval.KnotTheory.Set.UnorientedTopAmbIsotopic

private theorem topSymm {A B : Set R3} (h : TopRelated A B) : TopRelated B A := by
  obtain ⟨F, hF⟩ := h
  refine ⟨inverseTop F, ?_⟩
  change F.Hinv 1 '' B = A
  rw [← hF, Set.image_image]
  simp [F.inv_left]

private theorem topTrans {A B C : Set R3} (h : TopRelated A B) (k : TopRelated B C) :
    TopRelated A C := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := k
  refine ⟨compareFamilies F (inverseTop G), ?_⟩
  change (fun x => G.H 1 (F.H 1 x)) '' A = C
  rw [← Set.image_image, hF, hG]

private def SmoothRelated (A B : Set R3) : Prop :=
  ∃ Φ : AmbientIsotopy, Φ.H 1 '' A = B

private theorem smoothRefl (A : Set R3) : SmoothRelated A A := by
  refine ⟨{ H := fun _ x => x, Hinv := fun _ x => x, smooth := contDiff_snd,
            smooth_inv := contDiff_snd, inv_left := fun _ _ => rfl,
            inv_right := fun _ _ => rfl, start := rfl }, ?_⟩
  exact Set.image_id A

private theorem smoothSymm {A B : Set R3} (h : SmoothRelated A B) : SmoothRelated B A := by
  obtain ⟨F, hF⟩ := h
  refine ⟨invertAmbient F, ?_⟩
  change F.Hinv 1 '' B = A
  rw [← hF, Set.image_image]
  simp [F.inv_left]

private theorem smoothTrans {A B C : Set R3} (h : SmoothRelated A B) (k : SmoothRelated B C) :
    SmoothRelated A C := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := k
  refine ⟨composeAmbient F G, ?_⟩
  change (fun x => G.H 1 (F.H 1 x)) '' A = C
  rw [← Set.image_image, hF, hG]

private theorem ambient_of_motion {A B : Set R3} (h : SmoothMotion A B) : SmoothRelated A B := by
  obtain ⟨F, hPos, hVel, hStart, hEnd⟩ := h
  obtain ⟨Φ, hΦ⟩ := ambient_of_knot_path F hPos hVel 0 1
  refine ⟨Φ, ?_⟩
  rw [← hStart, ← hEnd, ← Set.range_comp]
  exact congrArg Set.range (funext hΦ)

private theorem round_chain {P Q : PLKnot} (h : Relation.EqvGen VertexStep P Q) :
    ∃ r > (0 : ℝ), ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < r →
      SmoothRelated (roundedImage P φ) (roundedImage Q φ) := by
  induction h with
  | rel P Q hStep =>
    obtain ⟨r, hr, hRound⟩ := round_projectedMotion (Piccirillo.projectVertexStep P Q hStep)
    exact ⟨r, hr, fun φ hφ => ambient_of_motion (hRound φ hφ.le)⟩
  | refl P => exact ⟨1, zero_lt_one, fun φ _ => smoothRefl (roundedImage P φ)⟩
  | symm _ _ _ ih =>
    obtain ⟨r, hr, h⟩ := ih
    exact ⟨r, hr, fun φ hφ => smoothSymm (h φ hφ)⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨r, hr, h₁⟩ := ih₁
    obtain ⟨s, hs, h₂⟩ := ih₂
    exact ⟨min r s, lt_min hr hs, fun φ hφ =>
      smoothTrans (h₁ φ (lt_min_iff.mp hφ).1) (h₂ φ (lt_min_iff.mp hφ).2)⟩

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

open Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives in
theorem Submission.Piccirillo.smoothAmbientOfRepresentatives : ∀ (P : LeanEval.KnotTheory.PLKnot) (J K : LeanEval.KnotTheory.Knot), LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative P J → LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative P K → ∃ Φ : LeanEval.KnotTheory.AmbientIsotopy, Φ.H 1 '' Set.range J.curve = Set.range K.curve := by
  intro P J K hJ hK
  obtain ⟨U, hsU, hU, a, ha, hJU⟩ := inscribedPolygonRoundings J
  obtain ⟨V, hsV, hV, b, hb, hKV⟩ := inscribedPolygonRoundings K
  have hUV := topTrans (topSymm hU) (topTrans (topAmbientOfRepresentatives hJ hK) hV)
  obtain ⟨c, hc, hChain⟩ := round_chain (vertexMovesOfTopEquivalence U V hsU hsV hUV)
  let r := min a (min b c)
  have hr : 0 < r := lt_min ha (lt_min hb hc)
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hφ : φ.rOut < r := by change r / 2 < r; linarith
  obtain ⟨hφa, hφbc⟩ := lt_min_iff.mp hφ
  obtain ⟨hφb, hφc⟩ := lt_min_iff.mp hφbc
  exact smoothTrans (ambient_of_motion (hJU φ hφa))
    (smoothTrans (hChain φ hφc) (smoothSymm (ambient_of_motion (hKV φ hφb))))
