import Submission.Port.RealIrreducible
import Submission.Obl.equator_julia_point_separates_forward_image.Repelling
import Submission.Obl.equator_julia_point_separates_forward_image.LocalSeparation
import Submission.Obl.equator_julia_point_separates_forward_image.CompactBypass

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Function Filter Topology Metric

lemma equator_separates_compact {c z : ℂ} {Ψ : ℂ → ℂ} {R x y : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hreal : ∀ t : ℝ, t < -R → Ψ (t : ℂ) ∈ filled c)
    (hxy : x < y) (hyR : y < -R)
    (hw : ∀ v ∈ interior (filled c),
      Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filled c)) v))
    {C : Set ℂ} (hCc : IsCompact C) (hCconn : IsPreconnected C) (hCK : C ⊆ filled c)
    (hzC : z ∈ C) (hyC : Ψ (y : ℂ) ∈ C) : Ψ (x : ℂ) ∈ C := by
  by_contra hxC
  let a : ℝ := x - 1
  let b : ℝ := (x + y) / 2
  have hax : a < x := by dsimp [a]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have hby : b < y := by dsimp [b]; linarith
  have hxR : x < -R := hxy.trans hyR
  have haR : a < -R := hax.trans hxR
  have hbR : b < -R := hby.trans hyR
  let φ : ℝ → ℂ := fun t => Ψ (t : ℂ)
  let L : Set ℂ := insert z (φ '' Iic a)
  let T : Set ℂ := φ '' Icc b y
  have hφ : ContinuousOn φ (Iio (-R)) := repelling_real_continuousOn hd
  have hLc : IsCompact L := by
    rw [show L = equatorArc Ψ z a '' Icc 0 1 from equatorArc_image.symm]
    exact isCompact_Icc.image_of_continuousOn (continuousOn_equatorArc hd hlim haR)
  have hLconn : IsPreconnected L := by
    rw [show L = equatorArc Ψ z a '' Icc 0 1 from equatorArc_image.symm]
    exact isPreconnected_Icc.image _ (continuousOn_equatorArc hd hlim haR)
  have hTcont : ContinuousOn φ (Icc b y) := hφ.mono fun t ht => ht.2.trans_lt hyR
  have hTc : IsCompact T := isCompact_Icc.image_of_continuousOn hTcont
  have hTconn : IsPreconnected T := isPreconnected_Icc.image _ hTcont
  have hzL : z ∈ L := mem_insert _ _
  have hyT : Ψ (y : ℂ) ∈ T := ⟨y, ⟨hby.le, le_rfl⟩, rfl⟩
  have hLK : L ⊆ filled c := by
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact hCK hzC
    · exact hreal t (lt_of_le_of_lt ht haR)
  have hTK : T ⊆ filled c := by
    rintro w ⟨t, ht, rfl⟩
    exact hreal t (ht.2.trans_lt hyR)
  have hxL : Ψ (x : ℂ) ∉ L := by
    rintro (heq | ⟨t, ht, heq⟩)
    · exact repelling_ne_limit hd hi hlim hxR heq
    · have htx : t = x := Complex.ofReal_injective (hi (lt_of_le_of_lt ht haR) hxR heq)
      have htxa : x ≤ a := htx ▸ ht
      exact (not_le_of_gt hax) htxa
  have hxT : Ψ (x : ℂ) ∉ T := by
    rintro ⟨t, ht, heq⟩
    have htx : t = x := Complex.ofReal_injective (hi (ht.2.trans_lt hyR) hxR heq)
    have hbx : b ≤ x := htx ▸ ht.1
    exact (not_le_of_gt hxb) hbx
  let E := (C ∪ L) ∪ T
  have hEc : IsCompact E := (hCc.union hLc).union hTc
  have hEconn : IsPreconnected E :=
    (hCconn.union' ⟨z, hzC, hzL⟩ hLconn).union' ⟨Ψ (y : ℂ), Or.inl hyC, hyT⟩ hTconn
  have hEK : E ⊆ filled c := union_subset (union_subset hCK hLK) hTK
  have haE : Ψ (a : ℂ) ∈ E := Or.inl (Or.inr (Or.inr ⟨a, (show a ∈ Iic a from le_refl a), rfl⟩))
  have hbE : Ψ (b : ℂ) ∈ E := Or.inr ⟨b, ⟨le_rfl, hby.le⟩, rfl⟩
  have hxE := local_equator_separation hd hi hax hxb hbR
    (fun t ht => hreal t (ht.2.trans_lt hbR)) hw hEc hEconn hEK haE hbE
  rcases hxE with (hx | hx) | hx
  · exact hxC hx
  · exact hxL hx
  · exact hxT hx

/-- All analytic and planar-topological steps of the frozen theorem. Local
connectivity is used only to replace a connected bypass by a compact one. -/
lemma equator_separates_of_locallyConnected {c z : ℂ} {Ψ : ℂ → ℂ} {R x y : ℝ}
    [LocallyConnectedSpace (filled c)]
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hreal : ∀ t : ℝ, t < -R → Ψ (t : ℂ) ∈ filled c)
    (hxy : x < y) (hyR : y < -R)
    (hw : ∀ v ∈ interior (filled c),
      Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filled c)) v))
    {C : Set ℂ} (hCK : C ⊆ filled c) (hCconn : IsPreconnected C)
    (hzC : z ∈ C) (hyC : Ψ (y : ℂ) ∈ C) : Ψ (x : ℂ) ∈ C := by
  by_contra hxC
  obtain ⟨D, hDc, hDconn, hDK, hxD, hzD, hyD⟩ :=
    exists_compact_bypass (isCompact_filled c) hCK hCconn hxC hzC hyC
  exact hxD (equator_separates_compact hd hi hlim hreal hxy hyR hw
    hDc hDconn.isPreconnected hDK hzD hyD)

end Submission.Obl.equator_julia_point_separates_forward_image
