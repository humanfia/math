import Submission.Obl.RankRibbonDipoleShortening.Encoding
import Submission.Obl.RankRibbonDipoleShortening.BasedRows
import Submission.Obl.RankRibbonDipoleShortening.Ports

set_option autoImplicit false

namespace Submission.Obl.RankRibbonDipoleShortening

open Submission.Lib.RankWordMatching

theorem row_based_inverse (n : ℕ) (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (b₁ b₂ : Bool) (k₁ k₂ : ℕ) (u : Fin n × Bool) (P Q : List (Fin n × Bool))
    (hc : Function.Injective (c t))
    (hP : (signedRow c t b₁).rotate k₁ = u :: P)
    (hQ : (signedRow c t b₂).rotate k₂ = (u.1, !u.2) :: Q) :
    Q = P.reverse.map (fun x => (x.1, !x.2)) := by
  exact (List.cons.inj (based_same_row_inverse c t hc b₁ b₂ k₁ k₂ u P Q hP.symm hQ.symm)).2

theorem rewire_eq_bubble {D : Type} [DecidableEq D] (α ρ : Equiv.Perm D) (i : D)
    (hα : ∀ j, α (α j) = j) : rewire ρ i (α i) = bubbleRotation α ρ i := by
  ext j
  have hh := congrArg (fun f : Equiv.Perm D => α (f j)) (rewire_face α ρ i hα)
  simpa only [Equiv.Perm.mul_apply, hα, bubbleRotation, bubbleFace, cut, cutFace] using hh

theorem bubble_ports (N d : ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ α : Equiv.Perm (Fin d)) (i : Fin d)
    (v w : Fin N) (U V : List (Fin d)) (k₁ k₂ : ℕ)
    (hp : Ports q p ρ) (hα : ∀ j, α (α j) = j)
    (hi : q i = some v) (hw : q (α i) = some w) (hvw : v ≠ w)
    (hU : (p (some v)).rotate k₁ = i :: U)
    (hV : (p (some w)).rotate k₂ = α i :: V) (hne : U ++ V ≠ []) :
    ∃ (q' : Fin d → Option (Fin N)) (p' : Option (Fin N) → List (Fin d)),
      Ports q' p' (bubbleRotation α ρ i) ∧ p' (some v) = U ++ V ∧
      p' (some w) = [i, α i] ∧ ∀ x, x ≠ some v → x ≠ some w → p' x = p x := by
  have hs : Submission.Obl.RankBigonMatching.PortSystem q p ρ :=
    ⟨fun v => ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩, fun v i => (hp v).2.2.2 i⟩
  have hvw' : (some v : Option (Fin N)) ≠ some w := by simpa using hvw
  have hs' := bubble_portSystem hs (some v) (some w) i (α i) U V hvw' hi hw
    (List.IsRotated.symm ⟨k₁, hU⟩) (List.IsRotated.symm ⟨k₂, hV⟩) hne
  rw [rewire_eq_bubble α ρ i hα] at hs'
  refine ⟨bubbleSource q (some v) (some w) i (α i),
    bubblePorts p (some v) (some w) i (α i) U V, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(hs'.cycle x).nodup, (hs'.cycle x).positive, (hs'.cycle x).rotate_one, hs'.mem_iff x⟩
  · simp [bubblePorts]
  · simp [bubblePorts, hvw, Ne.symm hvw]
  · intro x hxv hxw
    simp [bubblePorts, hxv, hxw]

end Submission.Obl.RankRibbonDipoleShortening
