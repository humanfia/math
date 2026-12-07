-- Adapted from LOT o011/x0019, CircleTransport.lean at 7e56a20 (x0085).
import Mathlib

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Set Function
open scoped unitInterval Topology

variable {X : Type*} [TopologicalSpace X]
theorem square_sides {a b c d : X} (p : Path a b) (q : Path c d) (u : Path a c) (v : Path b d)
    (F : C(I × I,X)) (hp : ∀ t, F (0,t) = p t) (hq : ∀ t, F (1,t) = q t)
    (hu : ∀ t, F (t,0) = u t) (hv : ∀ t, F (t,1) = v t) :
    (Path.Homotopic.Quotient.mk p).trans (.mk v) = (Path.Homotopic.Quotient.mk u).trans (.mk q) := by
  let s₀ := (Path.refl (0 : I)).prod Path.id
  let s₁ := (Path.refl (1 : I)).prod Path.id
  let t₀ := Path.id.prod (Path.refl (0 : I))
  let t₁ := Path.id.prod (Path.refl (1 : I))
  have h₁ : (Path.Homotopic.Quotient.mk (p.trans v)) ≍ Path.Homotopic.Quotient.mk ((s₀.trans t₁).map F.continuous) := by
    apply Path.Homotopic.hpath_hext
    intro t
    change _ = F ((s₀.trans t₁) t)
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact (hp _).symm
    · exact (hv _).symm
  have h₂ : (Path.Homotopic.Quotient.mk (u.trans q)) ≍ Path.Homotopic.Quotient.mk ((t₀.trans s₁).map F.continuous) := by
    apply Path.Homotopic.hpath_hext
    intro t
    change _ = F ((t₀.trans s₁) t)
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact (hu _).symm
    · exact (hq _).symm
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have eq := (SimplyConnectedSpace.paths_homotopic (s₀.trans t₁) (t₀.trans s₁)).map F
  exact eq_of_heq (h₁.trans ((heq_of_eq (Path.Homotopic.Quotient.eq.mpr eq)).trans h₂.symm))

end Submission.Obl.Piccirillo__wordOfGeometricBraid
