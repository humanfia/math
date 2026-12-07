import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Generic
import Submission.Lib.KirbyRealization.RationalEdges

/-! Choosing one forward translation direction with clearance from finitely many edge pairs. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Filter Submission.Lib.KirbyBands
open Submission.Lib.KirbyRealization
open scoped Topology Pointwise

theorem small_shift_clear {A B : Set Point} (hA : A.Finite) (hB : B.Finite)
    (hd : Disjoint (convexHull ℚ A) (convexHull ℚ B)) (w : Point) :
    ∀ᶠ t : ℚ in 𝓝 0, ∀ x ∈ convexHull ℚ A, x + t • w ∉ convexHull ℚ B := by
  let S := convexHull ℝ (castCoordinates '' A)
  let T := convexHull ℝ (castCoordinates '' B)
  have hS : IsCompact S := (hA.image _).isCompact_convexHull ℝ
  have hT : IsCompact T := (hB.image _).isCompact_convexHull ℝ
  have h0 : (0 : Fin 3 → ℝ) ∉ T-S := by
    rintro ⟨y,hy,x,hx,he⟩
    have hxy : y = x := sub_eq_zero.mp he
    exact disjoint_left.mp ((disjoint_cast_convexHulls_iff A B).mpr hd) hx (hxy ▸ hy)
  have hc : Continuous (fun t : ℚ => (t : ℝ) • castCoordinates w) := by fun_prop
  have compact : IsCompact (T-S) := by
    rw [← Set.sub_image_prod]
    exact (hT.prod hS).image (continuous_fst.sub continuous_snd)
  have hev : ∀ᶠ t : ℚ in 𝓝 0, (t : ℝ) • castCoordinates w ∉ T-S := hc.continuousAt (x := 0) (compact.isClosed.isOpen_compl.mem_nhds
    (show ((0 : ℚ) : ℝ) • castCoordinates w ∈ (T-S)ᶜ by simpa using h0))
  filter_upwards [hev] with t ht
  intro x hx hz
  apply ht
  refine ⟨_,cast_mem_convexHull hz,_,cast_mem_convexHull hx,?_⟩
  ext k
  simp [castCoordinates]

/-- No positive combination of the new direction and a nonnegative multiple of
the prescribed outward direction is a secant in an edge-pair plane. -/
def Forward (V : Finset Point) (v w : Point) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ s : ℚ, 0 < s → ∀ t : ℚ, 0 ≤ t →
    s • w + t • v ∉ Submodule.span ℚ ({a,b} : Set Point)

theorem exists_forward (V : Finset Point) (v : Point) : ∃ w, Forward V v w := by
  classical
  let F := (V ×ˢ V).image fun p => Submodule.span ℚ ({p.1,p.2} : Set Point)
  have proper : ∀ U ∈ F, U ≠ ⊤ := by
    rintro _ h
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    let P : Finset Point := {a,b}
    have h₂ : P.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
    have hh := span_lt_top_of_card_lt_finrank (R := ℚ) (s := (P : Set Point)) (by simpa using Nat.lt_succ_of_le h₂)
    simpa [P] using hh.ne
  let AF := F.image (Submodule.toAffineSubspace : Submodule ℚ Point → AffineSubspace ℚ Point)
  obtain ⟨d,hd⟩ := exists_avoid_flats AF (by
    intro D hD h
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hD
    exact proper U hU (Submodule.toAffineSubspace_injective h))
  have hdU {U : Submodule ℚ Point} (h : U ∈ F) : d ∉ U :=
    hd _ (Finset.mem_image_of_mem _ h)
  let bad (U : Submodule ℚ Point) := {s : ℚ | 0 < s ∧ v+s • d ∈ U}
  have hfin : (⋃ U ∈ F, bad U).Finite := by
    apply F.finite_toSet.biUnion
    intro U hU
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    have he : (a-b) • d ∈ U := by
      convert U.sub_mem ha.2 hb.2 using 1
      module
    exact hdU hU ((U.smul_mem_iff (sub_ne_zero.mpr hab)).mp he)
  have h0 : (0 : ℚ) ∈ (⋃ U ∈ F, bad U)ᶜ := by simp [bad]
  obtain ⟨l,u,⟨hl,hu⟩,hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hfin.isClosed.isOpen_compl.mem_nhds h0)
  let ε := u/2
  refine ⟨v + ε • d, fun a ha b hb s hs t ht hmem => ?_⟩
  let U := Submodule.span ℚ ({a,b} : Set Point)
  have hU : U ∈ F := Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  let m := s*ε/(s+t)
  have hst : 0 < s+t := by positivity
  have hm : 0 < m := by dsimp [m,ε]; positivity
  have hle : m ≤ ε := (div_le_iff₀ hst).mpr (by dsimp [ε]; nlinarith [mul_nonneg ht hu.le])
  have hmU : v + m • d ∈ U := by
    apply (U.smul_mem_iff hst.ne').mp
    convert hmem using 1
    have hh : (s+t)*m = s*ε := by dsimp [m]; field_simp
    simp only [smul_add,smul_smul,hh,add_smul]
    abel
  exact hbox (show m ∈ Ioo l u by exact ⟨hl.trans hm,hle.trans_lt (by dsimp [ε]; linarith)⟩)
    (mem_iUnion₂.mpr ⟨U,hU,hm,hmU⟩)

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
