-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.RampProcess
import Submission.Lib.IsolatedRampIndex.IndexMaps
import Submission.Lib.IsolatedRampIndex.Prism

/-! # Actions on the index space and invariance under lengthening the caps -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient
open scoped NNReal
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {φ ψ : Flow ℝ X} {N : Set X} {T W : ℝ}

def live (φ : Flow ℝ X) (N : Set X) (T : ℝ) : Set (PointedIndex φ N T) := {point _}ᶜ

/-- Only values off the exit enter the relative action filtration. -/
def action (φ : Flow ℝ X) (N : Set X) (T : ℝ) (a : X → ℝ) (v : PointedIndex φ N T) : ℝ :=
  (state _ v).elim 0 (fun x => a x.val)

theorem action_include (a : X → ℝ) (x : carrier φ N T) (hx : x ∉ exit φ N T) :
    action φ N T a (includePoint _ x) = a x.val := by
  classical simp [action,state_include,hx]

theorem action_image (hT : 0 ≤ T) (a : X → ℝ) :
    action φ N T a '' live φ N T ⊆ a '' N := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx,rfl⟩ := exists_representative (show v ≠ point _ from hv)
  exact ⟨x.val, by simpa using x.property 0 ⟨by linarith,le_rfl⟩, (action_include a x hx).symm⟩

namespace RampProcess

variable (R : RampProcess P φ ψ W)

/-- Hold the physical ramp parameter fixed while varying its two end times. -/
def fixed (p : P) : RampProcess ℝ≥0 φ ψ W where
  evolve _ := R.evolve p
  continuous := R.continuous.comp (f := fun z : (ℝ≥0 × ℝ) × (ℝ × X) =>
    ((p,z.1.2),z.2)) (by fun_prop)
  refl _ := R.refl p
  trans _ := R.trans p
  left _ := R.left p
  right _ := R.right p

def capLeft (T : ℝ) (n : ℝ≥0) : ℝ := -T - n
def capRight (W T : ℝ) (n : ℝ≥0) : ℝ := W + T + n

variable (hW : 0 ≤ W) (hT : 0 ≤ T) (h : R.Window N T) (p : P)

def capped : Segment ℝ≥0 φ ψ N T :=
  (R.fixed p).segment hW hT (fun _ => h p)
    ⟨capLeft T, by unfold capLeft; fun_prop⟩
    ⟨capRight W T, by unfold capRight; fun_prop⟩
    (fun n => by change -T-(n:ℝ)+T ≤ 0; linarith [n.property])
    (fun n => by change W+T ≤ W+T+(n:ℝ); linarith [n.property])

theorem capped_length (n : ℝ≥0) : (R.capped hW hT h p).length n = capRight W T n - capLeft T n :=
  rfl

theorem capped_path (n : ℝ≥0) (s : ℝ) (x : X) :
    (R.capped hW hT h p).path n s x = R.evolve p (capLeft T n) (capLeft T n+s) x := rfl

variable (hN : IsClosed N)

def capHomotopy (n : ℝ≥0) :
    ((R.capped hW hT h p).mapAt hT hN 0).Homotopy ((R.capped hW hT h p).mapAt hT hN n) := by
  let scale (t : unitInterval) : ℝ≥0 := ⟨(t:ℝ)*n, mul_nonneg t.property.1 n.property⟩
  have sc : Continuous scale := Continuous.subtype_mk (by fun_prop) _
  let S := R.capped hW hT h p
  refine { toFun := fun z => S.timeMap hT hN (scale z.1,z.2)
           continuous_toFun := (S.timeMap hT hN).continuous.comp ((sc.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := ?_, map_one_left := ?_ }
  · intro v
    rw [show scale 0 = 0 by ext; simp [scale]; rfl]
    rfl
  · intro v
    rw [show scale 1 = n by ext; simp [scale]; rfl]
    rfl

/-- A relation between image classes for the shortest caps automatically
holds after adding an arbitrary amount of time on each autonomous end. -/
theorem class_for_caps {k : ℕ} {z : Chains (PointedIndex φ N T) (k+1)}
    {w : Chains (PointedIndex ψ N T) (k+1)}
    (hz : bd _ k z ∈ carried (live φ N T)ᶜ k)
    (hw : inducedChain ((R.capped hW hT h p).mapAt hT hN 0) (k+1) z - w ∈
      relBoundaries (live ψ N T) (k+1)) (n : ℝ≥0) :
    inducedChain ((R.capped hW hT h p).mapAt hT hN n) (k+1) z - w ∈
      relBoundaries (live ψ N T) (k+1) := by
  apply Prism.transport_class (R.capHomotopy hW hT h p hN n) _ hz hw
  intro t v hv
  have he : v = point _ := Classical.not_not.mp hv
  rw [he]
  exact not_not.mpr rfl

end RampProcess
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
