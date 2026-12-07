-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawSamples.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawWord

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle
open scoped Classical
noncomputable section

namespace RawWord
variable {B C E T : Type} {G : Wiring B C E}

/-- Read a prescribed list of colored crossing observations by sampling the
input coloring at one point of each internal and each boundary circle. -/
structure Samples (A : RawWord B) (s : A.shape.State) (boundary : B → T)
    (word : (T → Bool) → List Leaf) where
  inside : A.shape.Inside s → T
  read : ∀ (u : T → Bool) (φ : B → Bool), φ = u ∘ boundary →
    ∃ a : A.shape.bundle.Fiber φ, a.val = ⟨s,u ∘ inside⟩ ∧ A.leaves a = word u

variable (F : Charts G) (eff : EffectiveWiring G) (A : RawWord B) (Z : RawWord C)

def jointFiber {φ : E → Bool} (θ : G.Lift φ)
    (a : A.shape.bundle.Fiber (G.left θ)) (z : Z.shape.bundle.Fiber (G.right θ)) :
    (sew F eff A Z).shape.bundle.Fiber φ :=
  ((Pattern.renumber F A.shape Z.shape).fiber φ).symm
    ((F.splitColors A.shape.bundle Z.shape.bundle φ).symm ⟨θ,a,z⟩)

theorem joint_leaves {φ : E → Bool} (θ : G.Lift φ)
    (a : A.shape.bundle.Fiber (G.left θ)) (z : Z.shape.bundle.Fiber (G.right θ)) :
    (sew F eff A Z).leaves (jointFiber F eff A Z θ a z) = A.leaves a ++ Z.leaves z := by
  let e := (Pattern.renumber F A.shape Z.shape).fiber φ
  let f := F.splitColors A.shape.bundle Z.shape.bundle φ
  let t : Joint G A.shape.bundle Z.shape.bundle φ := ⟨θ,a,z⟩
  change A.reading.leaves (A.seen.encode _ (f (e (e.symm (f.symm t)))).2.1) ++
    Z.reading.leaves (Z.seen.encode _ (f (e (e.symm (f.symm t)))).2.2) = _
  exact congrArg (fun j : Joint G A.shape.bundle Z.shape.bundle φ =>
    A.leaves j.2.1 ++ Z.leaves j.2.2)
    ((congrArg f (e.apply_symm_apply (f.symm t))).trans (f.apply_symm_apply t))

variable {A Z}
namespace Samples
variable {s : A.shape.State} {t : Z.shape.State} {left : B → T} {right : C → T}
  {wl wr : (T → Bool) → List Leaf} (x : Samples A s left wl) (y : Samples Z t right wr)
  (outer : E → T) (lift : (u : T → Bool) → G.Lift (u ∘ outer))
  (hl : ∀ u, G.left (lift u) = u ∘ left) (hr : ∀ u, G.right (lift u) = u ∘ right)
  (newPoint : Fin (F (A.shape.mate s) (Z.shape.mate t)).count → T)
  (sample : ∀ u h, ((F (A.shape.mate s) (Z.shape.mate t)).colors (u ∘ outer)
    ⟨lift u,h⟩).val = u ∘ newPoint)

/-- Sampling commutes with a gluing whose new circle colors are obtained
by sampling the common port extension. -/
def sew : Samples (RawWord.sew F eff A Z) (s,t) outer (fun u => wl u ++ wr u) where
  inside := Sum.elim (Sum.elim x.inside y.inside) newPoint
  read u φ eq := by
    subst φ
    obtain ⟨⟨a,ha⟩,rfl,wa⟩ := x.read u _ (hl u)
    obtain ⟨⟨z,hz⟩,rfl,wz⟩ := y.read u _ (hr u)
    refine ⟨jointFiber F eff A Z (lift u) ⟨_,ha⟩ ⟨_,hz⟩,?_,?_⟩
    · change (⟨(s,t),Sum.elim (Sum.elim (u ∘ x.inside) (u ∘ y.inside))
        (((F (A.shape.mate s) (Z.shape.mate t)).colors (u ∘ outer)) ⟨lift u,ha,hz⟩).val⟩ :
          (Pattern.sew F A.shape Z.shape).bundle.Gen) = _
      rw [sample]
      congr 1
      funext k
      rcases k with (i|j)|k <;> rfl
    · exact (joint_leaves F eff A Z (lift u) ⟨_,ha⟩ ⟨_,hz⟩).trans (congrArg₂ (· ++ ·) wa wz)

end Samples
end RawWord
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
