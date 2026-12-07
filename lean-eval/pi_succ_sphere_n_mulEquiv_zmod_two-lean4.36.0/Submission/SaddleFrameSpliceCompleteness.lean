import Submission.ProductionMorseSaddleExteriorTransport
import Submission.SOStableCompleteness

/-!
# A complete interface for the saddle frame splice

In the stable range, the closed-homotopy data retained by
`SaddleRelativeFrameSpliceData` are equivalent to the single expected
`ZMod 2` frame-class identity.  The forward direction was already used by the
production saddle ledger.  Here we prove the converse using completeness of
`loopClassZ2`: choose canonical angle-loop representatives of the two input
classes, take their standard saddle splice, and construct all three closed
homotopies from equality of stable classes.

This isolates the remaining saddle winding calculation as one precise
equation without leaving arbitrary exterior loops or homotopies to choose.
-/

set_option autoImplicit false

noncomputable section

open scoped unitInterval

namespace Submission

namespace SO2AngleLoop

/-- The canonical winding-`0` or winding-`1` representative of a stable
`SO` loop class. -/
def ofZModTwo (β : ZMod 2) : SO2AngleLoop :=
  SO2AngleLoop.linear (Int.ofNat β.val)

@[simp] theorem ofZModTwo_winding (β : ZMod 2) :
    (ofZModTwo β).winding = Int.ofNat β.val :=
  rfl

/-- The canonical representative realizes the prescribed stable class. -/
theorem loopClassZ2_frame_ofZModTwo {m : ℕ} (hm : 3 ≤ m)
    (β : ZMod 2) :
    loopClassZ2 ((ofZModTwo β).frame m)
      ((ofZModTwo β).frame_closed m) = β := by
  rw [(ofZModTwo β).loopClassZ2_frame hm]
  change (β.val : ZMod 2) = β
  exact ZMod.natCast_zmod_val β

end SO2AngleLoop

namespace SaddleRelativeFrameSpliceData

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- Completeness of the production saddle frame interface.  Once the actual
three orbit classes satisfy the saddle identity, stable `SO` completeness
constructs the exterior-relative closed homotopies required by the ledger
adapter. -/
def ofOrbitFrameClassSplice
    (hn : 2 ≤ n)
    (hsplice : Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1) :
    SaddleRelativeFrameSpliceData Vbefore Vafter O₁ O₂ Ohat := by
  let L₁ := SO2AngleLoop.ofZModTwo (Vbefore.orbitFrameClass O₁)
  let L₂ := SO2AngleLoop.ofZModTwo (Vbefore.orbitFrameClass O₂)
  let S : SaddleModelContract := saddleModelContract L₁ L₂
  have hm : 3 ≤ n + 1 := by omega
  have hclass₁ :
      loopClassZ2 (Vbefore.orbitFrameLoop O₁)
          (Vbefore.orbitFrameLoop_closed O₁) =
        loopClassZ2 (S.incoming₁.frame (n + 1))
          (S.incoming₁.frame_closed (n + 1)) := by
    change Vbefore.orbitFrameClass O₁ = _
    simpa [S, L₁, L₂, saddleModelContract] using
      (SO2AngleLoop.loopClassZ2_frame_ofZModTwo hm
        (Vbefore.orbitFrameClass O₁)).symm
  have hclass₂ :
      loopClassZ2 (Vbefore.orbitFrameLoop O₂)
          (Vbefore.orbitFrameLoop_closed O₂) =
        loopClassZ2 (S.incoming₂.frame (n + 1))
          (S.incoming₂.frame_closed (n + 1)) := by
    change Vbefore.orbitFrameClass O₂ = _
    simpa [S, L₁, L₂, saddleModelContract] using
      (SO2AngleLoop.loopClassZ2_frame_ofZModTwo hm
        (Vbefore.orbitFrameClass O₂)).symm
  have hclassHat :
      loopClassZ2 (Vafter.orbitFrameLoop Ohat)
          (Vafter.orbitFrameLoop_closed Ohat) =
        loopClassZ2 (S.outgoing.frame (n + 1))
          (S.outgoing.frame_closed (n + 1)) := by
    change Vafter.orbitFrameClass Ohat = _
    rw [S.frame_class_splice hm, ← hclass₁, ← hclass₂]
    exact hsplice
  let eH₁ := exists_loopHomotopy_of_loopClassZ2_eq hm
      (Vbefore.orbitFrameLoop_closed O₁)
      (S.incoming₁.frame_closed (n + 1)) hclass₁
  let H₁ := Classical.choose eH₁
  have H₁closed := Classical.choose_spec eH₁
  let eH₂ := exists_loopHomotopy_of_loopClassZ2_eq hm
      (Vbefore.orbitFrameLoop_closed O₂)
      (S.incoming₂.frame_closed (n + 1)) hclass₂
  let H₂ := Classical.choose eH₂
  have H₂closed := Classical.choose_spec eH₂
  let eHhat := exists_loopHomotopy_of_loopClassZ2_eq hm
      (Vafter.orbitFrameLoop_closed Ohat)
      (S.outgoing.frame_closed (n + 1)) hclassHat
  let Hhat := Classical.choose eHhat
  have HhatClosed := Classical.choose_spec eHhat
  let exterior : C(I, SOGroup (n + 1)) := 1
  let H₁' : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₁)
      (exterior * S.incoming₁.frame (n + 1)) :=
    { toFun := H₁
      continuous_toFun := H₁.continuous
      map_zero_left := H₁.map_zero_left
      map_one_left := by
        intro t
        simpa [exterior] using H₁.map_one_left t }
  let H₂' : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₂)
      (exterior * S.incoming₂.frame (n + 1)) :=
    { toFun := H₂
      continuous_toFun := H₂.continuous
      map_zero_left := H₂.map_zero_left
      map_one_left := by
        intro t
        simpa [exterior] using H₂.map_one_left t }
  let Hhat' : ContinuousMap.Homotopy (Vafter.orbitFrameLoop Ohat)
      ((exterior * exterior) * S.outgoing.frame (n + 1)) :=
    { toFun := Hhat
      continuous_toFun := Hhat.continuous
      map_zero_left := Hhat.map_zero_left
      map_one_left := by
        intro t
        simpa [exterior] using Hhat.map_one_left t }
  exact {
    exterior₁ := exterior
    exterior₂ := exterior
    exterior₁_closed := by simp [exterior]
    exterior₂_closed := by simp [exterior]
    model := S
    incoming₁Homotopy := H₁'
    incoming₂Homotopy := H₂'
    outgoingHomotopy := Hhat'
    incoming₁_closed := by
      intro s
      calc
        H₁' (s, 0) = H₁ (s, 0) := rfl
        _ = H₁ (s, 1) := H₁closed s
        _ = H₁' (s, 1) := rfl
    incoming₂_closed := by
      intro s
      calc
        H₂' (s, 0) = H₂ (s, 0) := rfl
        _ = H₂ (s, 1) := H₂closed s
        _ = H₂' (s, 1) := rfl
    outgoing_closed := by
      intro s
      calc
        Hhat' (s, 0) = Hhat (s, 0) := rfl
        _ = Hhat (s, 1) := HhatClosed s
        _ = Hhat' (s, 1) := rfl }

end SaddleRelativeFrameSpliceData

end Submission
