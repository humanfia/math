import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Attainable

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical

/-- The literal incoming geometric coordinates on a specified current
law. Its raw probability credit is recorded separately, so its tag
accuracy does not grow during good-fiber retention. -/
structure IncomingGeometry {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω : Type} [Fintype Ω] (x : ExtendedLaw S D Ω)
    {Key : Type} [DecidableEq Key] (key : Ω → Key) (fine : Ω → ℤ)
    (tagError h C : ℝ) where
  shift : Fin 16
  keyGeo : Key → ℝ × (Fin 4 → ℤ)
  frame : Key → ℂ
  unit : ∀ key, ‖frame key‖ = 1
  geometric : ∀ ω, 0 < x.probability ω →
    keyGeo (key ω) = PacketSystem.bufferedKey S C S.t ((S.HP - S.t) / 2 - h)
      shift (S.c (x.site ω)) (S.W (x.site ω)) (S.Y (x.site ω))
  angle : ∀ ω, 0 < x.probability ω →
    |(apertureFrame (D (x.label ω)) / frame (key ω)).im| ≤ C * S.ε ^ h
  tags : ∀ ω₀, (((Finset.univ.filter fun ω => 0 < x.probability ω ∧
    keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤ C * S.ε ^ (-tagError)
  fine_eq : ∀ ω, fine ω = normalBin (frame (key ω))
    (S.ε ^ ((S.HP - S.t) / 2)) (S.W (x.site ω))

namespace IncomingGeometry

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  {x y : ExtendedLaw S D Ω} {Key : Type} [DecidableEq Key]
  {key : Ω → Key} {fine : Ω → ℤ} {tagError h C : ℝ}

/-- Reweighting the original sample preserves the literal incoming
geometry and reduces the occupied keys over each geometric cell. -/
noncomputable def restrict_to (I : IncomingGeometry x key fine tagError h C)
    (hsite : y.site = x.site) (hlabel : y.label = x.label)
    (hsupport : ∀ ω, 0 < y.probability ω → 0 < x.probability ω) :
    IncomingGeometry y key fine tagError h C where
  shift := I.shift
  keyGeo := I.keyGeo
  frame := I.frame
  unit := I.unit
  geometric ω hω := by rw [hsite]; exact I.geometric ω (hsupport ω hω)
  angle ω hω := by rw [hlabel]; exact I.angle ω (hsupport ω hω)
  tags ω₀ := by
    classical
    have hsub : (Finset.univ.filter fun ω => 0 < y.probability ω ∧
        I.keyGeo (key ω) = I.keyGeo (key ω₀)).image key ⊆
        (Finset.univ.filter fun ω => 0 < x.probability ω ∧
        I.keyGeo (key ω) = I.keyGeo (key ω₀)).image key := by
      intro a ha
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hmem, hpos, heq⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨hmem, hsupport ω hpos, heq⟩, rfl⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (I.tags ω₀)
  fine_eq ω := by rw [hsite]; exact I.fine_eq ω

end IncomingGeometry

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
