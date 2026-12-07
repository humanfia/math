import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Function Filter Topology Metric

lemma univalent_isOpen_image {Ψ : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ Ψ U) (hi : InjOn Ψ U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (Ψ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨ξ, hξ, rfl⟩
  have ha := hd.analyticAt (hU.mem_nhds (hVU hξ))
  have hopen : 𝓝 (Ψ ξ) ≤ map Ψ (𝓝 ξ) := by
    apply ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    have he : ∀ᶠ η in 𝓝 ξ, η = ξ := by
      filter_upwards [hc, hU.mem_nhds (hVU hξ)] with η hη hηU
      exact hi hηU (hVU hξ) hη
    have he' := he.filter_mono (nhdsWithin_le_nhds (s := {ξ}ᶜ))
    obtain ⟨η, hηeq, hηne⟩ := (he'.and self_mem_nhdsWithin).exists
    exact hηne hηeq
  exact hopen (image_mem_map (hV.mem_nhds hξ))

lemma closure_image_of_compact_closure {f : ℂ → ℂ} {V : Set ℂ}
    (hVc : IsCompact (closure V)) (hf : ContinuousOn f (closure V)) :
    closure (f '' V) = f '' closure V := by
  exact subset_antisymm
    (closure_minimal (image_mono subset_closure) (hVc.image_of_continuousOn hf).isClosed)
    hf.image_closure

lemma frontier_image_subset {f : ℂ → ℂ} {V : Set ℂ}
    (_hV : IsOpen V) (hVc : IsCompact (closure V)) (hf : ContinuousOn f (closure V))
    (him : IsOpen (f '' V)) : frontier (f '' V) ⊆ f '' frontier V := by
  rintro w ⟨hwcl, hwn⟩
  rw [closure_image_of_compact_closure hVc hf] at hwcl
  obtain ⟨ξ, hξ, rfl⟩ := hwcl
  refine ⟨ξ, ⟨hξ, ?_⟩, rfl⟩
  intro hξi
  apply hwn
  rw [him.interior_eq]
  exact ⟨ξ, interior_subset hξi, rfl⟩

/-- Open and closed rectangles in the complex plane. -/
def rectangle (a b u v : ℝ) : Set ℂ := Complex.reProdIm (Ioo a b) (Ioo u v)

def closedRectangle (a b u v : ℝ) : Set ℂ := Complex.reProdIm (Icc a b) (Icc u v)

lemma rectangle_open (a b u v : ℝ) : IsOpen (rectangle a b u v) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

lemma rectangle_closure {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    closure (rectangle a b u v) = closedRectangle a b u v := by
  simp only [rectangle, closedRectangle, Complex.closure_reProdIm, closure_Ioo hab.ne,
    closure_Ioo huv.ne]

lemma closedRectangle_compact (a b u v : ℝ) : IsCompact (closedRectangle a b u v) :=
  isCompact_Icc.reProdIm isCompact_Icc

lemma rectangle_convex (a b u v : ℝ) : Convex ℝ (rectangle a b u v) :=
  ((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo u v).linear_preimage Complex.imLm)

/-- The three sides of an upper rectangle other than its bottom real segment. -/
def upperSides (a b h : ℝ) : Set ℂ :=
  Complex.reProdIm ({a, b} : Set ℝ) (Icc 0 h) ∪ Complex.reProdIm (Icc a b) {h}

lemma upperSides_compact (a b h : ℝ) : IsCompact (upperSides a b h) :=
  ((isCompact_singleton.insert a).reProdIm isCompact_Icc).union
    (isCompact_Icc.reProdIm isCompact_singleton)

lemma upper_frontier_subset {a b h : ℝ} (hab : a < b) (hh : 0 < h) :
    frontier (rectangle a b 0 h) ⊆ Complex.reProdIm (Icc a b) {0} ∪ upperSides a b h := by
  rw [rectangle, Complex.frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hh.ne,
    frontier_Ioo hab, frontier_Ioo hh]
  rintro ξ (⟨hξr, hξi | hξi⟩ | ⟨hξr, hξi⟩)
  · exact Or.inl ⟨hξr, hξi⟩
  · exact Or.inr (Or.inr ⟨hξr, hξi⟩)
  · exact Or.inr (Or.inl ⟨hξr, hξi⟩)

lemma upperSides_inter_real {a b h : ℝ} (hh : 0 < h) {ξ : ℂ}
    (hξ : ξ ∈ Complex.reProdIm (Icc a b) {0}) (hξB : ξ ∈ upperSides a b h) :
    ξ = (a : ℂ) ∨ ξ = (b : ℂ) := by
  rcases hξB with ⟨ha | hb, _⟩ | ⟨_, hi⟩
  · left
    apply Complex.ext
    · exact ha
    · exact hξ.2
  · right
    apply Complex.ext
    · exact hb
    · exact hξ.2
  · have hi0 : ξ.im = 0 := hξ.2
    have hih : ξ.im = h := hi
    linarith

end Submission.Obl.equator_julia_point_separates_forward_image
