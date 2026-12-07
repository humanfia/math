-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ReadSamples.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawSamples
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionWord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawEnhancements

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside packetCircleFintype

namespace RawWord.Samples
private theorem word_injective (s : Resolution braid) :
    Function.Injective (fun u : Circle s → Bool => CompanionWord.word ⟨s,u⟩) := by
  intro u v h
  have e := (CompanionWord.arcChart.leaf_colors CompanionWord.order ⟨s,u⟩ ⟨s,v⟩).mp
    (congrArg (List.map Leaf.corners) h)
  funext p
  induction p using Quot.ind with | _ q => exact congrFun e q

variable {B : Type} [IsEmpty B] {A : RawWord B} {b : A.shape.State} {s : Resolution braid}

abbrev whole (s : Resolution braid) (u : Circle s → Bool) := CompanionWord.word ⟨s,u⟩

def noBoundary (b : B) : Circle s := isEmptyElim b

variable (X : A.Samples b (noBoundary (s := s)) (whole s))

/-- If every original crossing observation is recovered for every coloring,
each frozen circle is among the sampled points. -/
theorem onto : Function.Surjective X.inside := by
  intro c
  by_contra h
  let u : Circle s → Bool := fun q => decide (q = c)
  let v : Circle s → Bool := fun _ => false
  have eq : u ∘ X.inside = v ∘ X.inside := by
    funext i
    exact decide_eq_false (fun hi => h ⟨i,hi⟩)
  let φ : B → Bool := fun _ => false
  obtain ⟨a,ha,ra⟩ := X.read u φ (Subsingleton.elim ..)
  obtain ⟨z,hz,rz⟩ := X.read v φ (Subsingleton.elim ..)
  have az : a = z := Subtype.ext (ha.trans ((congrArg (Sigma.mk b) eq).trans hz.symm))
  have eo : u = v := word_injective s (ra.symm.trans ((congrArg A.leaves az).trans rz))
  have con := congrFun eo c
  simp [u,v] at con

def equivalence (card : Fintype.card (A.shape.Inside b) = Fintype.card (Circle s)) :
    A.shape.Inside b ≃ Circle s :=
  Equiv.ofBijective X.inside ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨X.onto,card⟩)

end RawWord.Samples

namespace CircleChart
variable {B : Type} [IsEmpty B] (A : RawWord B) (states : A.shape.State ≃ Resolution braid)
  (X : ∀ p, A.Samples p (RawWord.Samples.noBoundary (s := states p)) (RawWord.Samples.whole (states p)))
  (card : ∀ p, Fintype.card (A.shape.Inside p) = Fintype.card (Circle (states p)))

def ofSamples : CircleChart A.shape braid := ⟨states,fun p => (X p).equivalence (card p)⟩

theorem reads_samples (φ : B → Bool) (z : A.shape.bundle.Fiber φ) :
    A.leaves z = CompanionWord.word ((ofSamples A states X card).closedIndex φ z) := by
  rcases z with ⟨⟨p,f⟩,hz⟩
  let e := (X p).equivalence (card p)
  let u := f ∘ e.symm
  obtain ⟨a,ha,ra⟩ := (X p).read u φ (Subsingleton.elim ..)
  have eq : u ∘ (X p).inside = f := by
    funext i
    exact congrArg f (e.symm_apply_apply i)
  have he : a = ⟨⟨p,f⟩,hz⟩ := Subtype.ext (ha.trans (congrArg (Sigma.mk p) eq))
  exact (congrArg A.leaves he).symm.trans ra

end CircleChart
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
