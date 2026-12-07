import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Topology.LocallyConstant.Basic
import Submission.Lib.PointedAlbanese
namespace Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
private theorem standard_dimension_unique {R A : Type u} [CommRing R] [CommRing A]
    [Nontrivial A] (f : R →+* A) {m n : ℕ} (hm : f.IsStandardSmoothOfRelativeDimension m)
    (hn : f.IsStandardSmoothOfRelativeDimension n) : m = n := by
  let := f.toAlgebra
  have := hm.toAlgebra
  have := hn.toAlgebra
  apply Nat.cast_injective (R := Cardinal.{u})
  exact (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := A) m).symm.trans
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := A) n)
variable {X Y : Scheme.{u}}
/-- On a nonempty source, two smooth relative dimensions must coincide. -/
theorem smooth_dimension_unique (f : X ⟶ Y) [Nonempty X] {m n : ℕ}
    (hm : SmoothOfRelativeDimension m f) (hn : SmoothOfRelativeDimension n f) : m = n := by
  let x : X := Classical.choice ‹Nonempty X›
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := hm.exists_isStandardSmoothOfRelativeDimension x
  have hloc := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f hn ⟨U, hU⟩ ⟨V, hV⟩ e
  obtain ⟨s, hs, H⟩ := (RingHom.locally_iff_isLocalization
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)) _).mp hloc
  have hcover := iSup_basicOpen_of_span_eq_top V (s : Set _) hs
  have hx' : x ∈ (⨆ t ∈ s, X.basicOpen t) := hcover.symm ▸ hx
  obtain ⟨t, ht, hxt⟩ : ∃ t ∈ s, x ∈ X.basicOpen t := by simpa using hx'
  have : Nonempty (X.basicOpen t) := ⟨⟨x, hxt⟩⟩
  have : IsLocalization.Away t Γ(X, X.basicOpen t) := hV.isLocalization_basicOpen t
  exact standard_dimension_unique _
    ((RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).right
      Γ(X, X.basicOpen t) t _ hstd) (H t ht _)
private theorem exists_local_dimension (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (V : X.Opens) (n : ℕ), x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  let g := (f.appLE U V e).hom
  let := g.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hs.toAlgebra.out
  let n := P.dimension
  have hstd : g.IsStandardSmoothOfRelativeDimension n :=
    P.isStandardSmoothOfRelativeDimension rfl
  have : IsAffine U := hU
  have : IsAffine V := hV
  have hres : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact (RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      (n := n))).arrow_mk_iso_iff (arrowResLEAppIso f U V e) |>.mpr
      (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)) g hstd)
  refine ⟨V, n, hx, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact smoothOfRelativeDimension_comp n 0 (f.resLE U V e) U.ι
local instance (n : ℕ) : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource
/-- A smooth morphism on a connected source has a single smooth relative dimension. -/
theorem exists_smooth_relative_dimension (f : X ⟶ Y) [Smooth f] [ConnectedSpace X] :
    ∃ n, SmoothOfRelativeDimension n f := by
  classical
  choose V dim hmem hdim using exists_local_dimension f
  have smaller {U W : X.Opens} {n : ℕ} (hle : W ≤ U)
      (h : SmoothOfRelativeDimension n (U.ι ≫ f)) : SmoothOfRelativeDimension n (W.ι ≫ f) := by
    rw [← X.homOfLE_ι_assoc hle]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension n) h _
  have hlc : IsLocallyConstant dim := by
    refine (IsLocallyConstant.iff_exists_open dim).mpr fun x => ?_
    refine ⟨V x, (V x).isOpen, hmem x, fun y hy => ?_⟩
    let W := V y ⊓ V x
    have : Nonempty W := ⟨⟨y, hmem y, hy⟩⟩
    exact smooth_dimension_unique (W.ι ≫ f)
      (smaller (W := W) inf_le_left (hdim y)) (smaller inf_le_right (hdim x))
  let pt : X := Classical.choice (inferInstance : Nonempty X)
  refine ⟨dim pt, IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension (dim pt))
    V ?_ (fun x => hlc.apply_eq_of_preconnectedSpace x pt ▸ hdim x)⟩
  exact eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hmem x⟩
/-- For a smooth morphism with connected source, the dimension on any nonempty base change
determines the relative dimension of the original morphism. -/
theorem smooth_relative_dimension_of_base_change {T : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    [Smooth f] [ConnectedSpace X] [Nonempty ↥(Limits.pullback (C := Scheme.{u}) f g)] {n : ℕ}
    (h : SmoothOfRelativeDimension n (Limits.pullback.snd f g)) :
    SmoothOfRelativeDimension n f := by
  obtain ⟨m, hm⟩ := exists_smooth_relative_dimension f
  have he : m = n := smooth_dimension_unique (Limits.pullback.snd f g) inferInstance h
  exact he ▸ hm
/-- On an abelian scheme over a connected base, smooth relative dimension can be
read off after any nonempty base change, in particular on the generic fiber. -/
theorem abelianScheme_dimension_of_base_change {S T : Scheme.{u}} [ConnectedSpace S]
    [Nonempty T] (A : Submission.Lib.PointedAlbanese.AbelianScheme S) (g : T ⟶ S)
    {n : ℕ} (hn : SmoothOfRelativeDimension n ((Over.pullback g).obj A.group.X).hom) :
    SmoothOfRelativeDimension n A.group.X.hom := by
  have := A.smooth
  have := A.connected
  have := GeometricallyConnected.connectedSpace (f := A.group.X.hom) A.group.X.hom.isOpenMap
  have : Nonempty ↥(Limits.pullback A.group.X.hom g) := by
    obtain ⟨x, _⟩ := (Limits.pullback.snd A.group.X.hom g).surjective (Classical.choice ‹Nonempty T›)
    exact ⟨x⟩
  exact smooth_relative_dimension_of_base_change A.group.X.hom g hn
end Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
