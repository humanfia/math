import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SubmersionNormals
import ChallengeDeps

open Set Function Filter Metric LeanEval.KnotTheory Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- Two coordinates can be translated together near a transverse rim and
only the first on the rest of a smooth face. The residual correction in
the first coordinate vanishes on the germ where both have been translated. -/
theorem compact_face_rim_shift {p : R3 → ℂ} (sp : ContDiff ℝ ∞ p)
    {K B W : Set R3} (ck : IsCompact K) (cb : IsCompact B) (ow : IsOpen W)
    (kw : K ⊆ W) (bw : B ⊆ W)
    (normal : ∀ x ∈ K, Surjective (fderiv ℝ (Complex.re ∘ p) x))
    (transverse : ∀ x ∈ B, Surjective (fderiv ℝ p x)) :
    ∃ P : ℂ × R3 → R3, ContDiff ℝ ∞ P ∧ (∀ x, P (0,x) = x) ∧
      (∃ C : Set R3, IsCompact C ∧ C ⊆ W ∧ ∀ t x, x ∉ C → P (t,x) = x) ∧
      (∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℂ),x), (p (P z)).re = (p z.2).re+z.1.re) ∧
      ∀ x ∈ B, ∀ᶠ z in 𝓝 ((0:ℂ),x), p (P z) = p z.2+z.1 := by
  let a := Complex.re ∘ p
  have sa : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp sp
  obtain ⟨S,sS,s₀,⟨C,cC,cw,sout⟩,shiftS⟩ := shift_of_surjective_derivative sa ck ow kw normal
  obtain ⟨T,sT,t₀,⟨D,cD,dw,tout⟩,shiftT⟩ := shift_of_surjective_derivative sp cb ow bw transverse
  let patch (z : ℂ × R3) := (a z.2+z.1.re-a (T z), T z)
  have smooth : ContDiff ℝ ∞ patch :=
    (((sa.comp contDiff_snd).add (Complex.reCLM.contDiff.comp contDiff_fst)).sub (sa.comp sT)).prodMk sT
  have base (x : R3) : patch (0,x) = (0,x) := by simp [patch,t₀]
  let P := S ∘ patch
  refine ⟨P,sS.comp smooth,fun x => by simp [P,base,s₀],⟨C ∪ D,cC.union cD,union_subset cw dw,
    fun t x hx => ?_⟩,fun x hx => ?_,fun x hx => ?_⟩
  · have out : T (t,x) = x := tout t x (fun h => hx (Or.inr h))
    change S (_,T (t,x)) = x
    rw [out]
    exact sout _ x (fun h => hx (Or.inl h))
  · have atBase : ∀ᶠ z in 𝓝 (patch ((0:ℂ),x)), a (S z) = a z.2+z.1 := base x ▸ shiftS x hx
    filter_upwards [smooth.continuous.continuousAt atBase] with z h
    change a (S (patch z)) = a z.2+z.1.re
    exact h.trans (by change a (T z) + (a z.2+z.1.re-a (T z)) = _; abel)
  · filter_upwards [shiftT x hx] with z h
    have realPart : a (T z) = a z.2+z.1.re := congrArg Complex.re h
    have noResidual : patch z = (0,T z) := by simp only [patch,realPart,sub_self]
    change p (S (patch z)) = _
    rw [noResidual,s₀,h]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
